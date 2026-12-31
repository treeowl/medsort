{-# language BangPatterns #-}
{-# language ScopedTypeVariables #-}
{-# LANGUAGE GADTs #-}

{- OPTIONS_GHC -ddump-simpl #-}

module Arrayish {- (incSort) -} where

import Data.Sequence.Internal
  ( Seq (..)
  , FingerTree (..)
  , Node (..)
  , Digit (..)
  , Elem (..)
  )
import qualified Data.Sequence as S
--import Data.Sequence (index)
import Prelude hiding (splitAt)
--import Debug.Trace
import Control.Exception (assert)
import qualified Data.List as L
import Partitioner (Chunk (..), Partitioner, newPartitioner)
import qualified Partitioner
import Med5 (Med5, newMed5)
import Arrayer (Arrayer, newArrayer)
import qualified Arrayer
import qualified Med5
import Data.Primitive.SmallArray
import SeqInternals
import Control.Monad.ST (runST)
import MergeSort (sortSplitArray)
import Data.Foldable (for_)
import Median
import Data.Functor.Compose


-- A tree of chunks annotated by total length. Every element in a chunk is
-- less than or equal to every element in the following chunks.
type Parted a = FingerTree (Chunk a)

incSort :: Ord a => Seq a -> Seq a
incSort s = incSortBy compare s

incSortBy :: (a -> a -> Ordering) -> Seq a -> Seq a
incSortBy _cmp (Seq EmptyT) = S.empty
incSortBy _cmp s@(Seq (Single _)) = s
incSortBy cmp s = assert (valid res) res
  where
    init_parted = partitionSequence cmp s
    res = Seq $ doSort cmp Zero (length s) 1 init_parted

data Depth a b where
  Zero :: Depth a (Elem a)
  Succ :: !(Depth a b) -> Depth a (Node b)

doSort :: forall a b. (a -> a -> Ordering) -> Depth a b -> Int -> Int -> Parted a -> FingerTree b
-- This is awful. It would be nicer to use some sort of appropriate functor, I imagine.
doSort cmp = go
  where
    go :: forall b'. Depth a b' -> Int -> Int -> Parted a -> FingerTree b'
    go !depth n !mSize = case n of
        0 -> emptyTree
        1 -> \p -> Single (buildItem cmp depth mSize p)
        2 -> deepA 1 one emptyTree 1 one
        3 -> deepA 2 two emptyTree 1 one
        4 -> deepA 2 two emptyTree 2 two
        5 -> deepA 3 three emptyTree 2 two
        6 -> deepA 3 three emptyTree 3 three
        _ -> case n `quotRem` 3 of
               (q,0) -> deepA 3 three (go (Succ depth) (q - 2) mSize') 3 three
               (q,1) -> deepA 2 two (go (Succ depth) (q - 1) mSize') 2 two
               (q,_) -> deepA 3 three (go (Succ depth) (q - 1) mSize') 2 two
          where !mSize' = 3 * mSize
      where
        deepA :: Int -> (Parted a -> Digit b') -> (Parted a -> FingerTree (Node b')) -> Int -> (Parted a -> Digit b') -> Parted a -> FingerTree b'
        deepA prl prg mg sfl sfg p =
            Deep (n * mSize) (prg left) (mg mid) (sfg right)
            where
              (left, mid, right) = deepSplitty prl sfl p

        -- If we inline this into deepA (which would be a much more natural way to
        -- write it), then deepA doesn't inline, which is mildly unfortunate.
        {-# NOINLINE deepSplitty #-}
        deepSplitty :: Int -> Int -> Parted a -> (Parted a, Parted a, Parted a)
        deepSplitty prl sfl p =
          case divideParted cmp (prl * mSize) p of { left :*: rest ->
          case divideParted cmp (mSize * (n - prl - sfl)) rest of { mid :*: right ->
            (left, mid, right)
          }}

        one :: Parted a -> Digit b'
        one !p = One (buildItem cmp depth mSize p)

        -- Apply the child builders outside the lazy split binding. This lets lookup
        -- read a child's cached size without forcing its input partition.
        two :: Parted a -> Digit b'
        two !p = Two (buildItem cmp depth mSize p1) (buildItem cmp depth mSize p2)
          where
            p1 :*: p2 = divideParted cmp mSize p

        three :: Parted a -> Digit b'
        three !p =
          Three (buildItem cmp depth mSize p1) (buildItem cmp depth mSize p2) (buildItem cmp depth mSize p3)
          where
            (p1, p2, p3) =
              case divideParted cmp mSize p of { p1' :*: p' ->
              case divideParted cmp mSize p' of { p2' :*: p3' ->
                (p1', p2', p3') }}

        emptyTree _p = EmptyT

buildItem :: forall a b. (a -> a -> Ordering) -> Depth a b -> Int -> Parted a -> b
-- Note: we want to avoid messing with tiny finger trees of tiny arrays, but in
-- might be tricky to prevent them altogether, particularly up at the top where
-- the 2-3 trees themselves are very small. One option might be to add some
-- more constructors for (sorted) chunks of just a few elements (e.g., 1 to 4).
buildItem cmp = go
  where
    go :: forall b'. Depth a b' -> Int -> Parted a -> b'
    go Zero !_ (Single (ChunkSorted ar)) = Elem $ indexSmallArray ar 0
    go Zero !_ (Single (ChunkUnsorted (Single ar))) = Elem $ indexSmallArray ar 0
    -- I thought we should probably sort in this situation too, but for some reason that
    -- actually slows things down (at least for now). Interesting.
    -- go depth mSize !_ (Single (ChunkUnsorted (Single ar))) = buildSmallItem depth mSize 0 (sortArray compare ar)
    go depth mSize (Single (ChunkSorted ar)) = buildSmallItem depth mSize 0 ar
    go Zero !_ !_ = error "Parted is not a singleton at the leaf"
    go (Succ depth) mSize !p =
        Node3 mSize (go depth mSize' left) (go depth mSize' mid) (go depth mSize' right)
          where
            !mSize' = mSize `quot` 3
            (left, mid, right) =
              case divideParted cmp mSize' p of { left' :*: rest ->
              case divideParted cmp mSize' rest of { mid' :*: right' ->
                 (left', mid', right') }}

-- Build a wee thing from a sorted chunk
buildSmallItem :: Depth a b -> Int -> Int -> SmallArray a -> b
buildSmallItem Zero !_ i sa = Elem $ indexSmallArray sa i
buildSmallItem (Succ depth) mSize i sa = Node3 mSize l m r
  where
    !l = buildSmallItem depth mSize' i sa
    !m = buildSmallItem depth mSize' (i + mSize') sa
    !r = buildSmallItem depth mSize' (i + 2*mSize') sa
    mSize' = mSize `quot` 3



-- Choose a pivot for a sequence, convert the sequence into a Parted, and
-- partition the Parted. While converting the sequence into a Parted requires
-- allocation, it saves us from having to walk the sequence tree a second time.
-- I'm guessing this is better, but we should verify.
partitionSequence :: Comparison a -> Seq a -> Parted a
partitionSequence cmp s = runST $ do
  arrayer <- newArrayer (max 2 (min size_s 2048)) -- TODO tuning
  med5 <- newMed5 (fromIntegral $ max 2 (min ((size_s + 4) `quot` 5) 2048))
  for_ s $ \a -> do
    Med5.insert cmp a med5
    Arrayer.insert a arrayer
  parted <- Arrayer.unsafeToChunks arrayer
  medians <- Med5.unsafeFreezeMed5 cmp med5
  let pivot = median cmp (size medians) (Compose medians)
  let (szb, sze)
        | size_s < 1000 = (max 2 (size_s `quot` 2), max 2 (size_s `quot` 4))
        | otherwise = (max 2 (min (size_s `quot` 5) 2048), max 2 (min (size_s `quot` 8) 2048))
  al <- newPartitioner szb sze pivot
  mapM_ (mapM_ (\a -> Partitioner.insert cmp a al)) parted
  Partitioner.unsafeToChunks al

  where
    size_s = length s

-- Choose a pivot for an unsorted chunk
choosePivot :: Comparison a -> FingerTree (SmallArray a) -> a
choosePivot cmp s = runST $ do
  med5 <- newMed5 (fromIntegral $ max 2 (min ((size_s + 4) `quot` 5) 2048))
  for_ (Compose s) $ \a -> Med5.insert cmp a med5
  medians <- Med5.unsafeFreezeMed5 cmp med5
  let med = median cmp (size medians) (Compose medians)
  pure med

  where
    -- We must use size here, and not length!
    size_s = size s


divideParted :: (a -> a -> Ordering) -> Int -> Parted a -> StrictPair (Parted a) (Parted a)
divideParted _cmp !_i EmptyT = EmptyT :*: EmptyT
divideParted cmp i p = assert (i >= 0) $
  case splitTreeN i p of
    Split before during after -> divideParted' cmp (i - size before) before during after

-- The chunk must be nonempty
divideParted' :: (a -> a -> Ordering) -> Int -> Parted a -> Chunk a -> Parted a -> StrictPair (Parted a) (Parted a)
divideParted' cmp = go
  where
    go i _ _ _ | i < 0 = error "negative argument"
    go i _ during _ | i > size during = error $ "index = " ++ show i ++ " size during = " ++ show (size during)
    go 0 before during after = before :*: (during `consTree` after)
    go i before during after
      | i == size during = (before `snocTree` during) :*: after
    go i before (ChunkSorted s) after
      = case splitSmallArrayAt i s of
          left :*: right -> (before `snocTree` ChunkSorted left) :*: (ChunkSorted right `consTree` after)
    go i before (ChunkUnsorted (Single ar)) after
      | length ar <= 256  -- TODO tune
      , l :*: r <- sortSplitArray cmp i ar
      = (before `snocTree` ChunkSorted l) :*: (ChunkSorted r `consTree` after)
    go i before (ChunkUnsorted s) after
      = case splitTreeN i broken of
          Split l m r -> go (i - size l) (before `appendTree0` l) m (r `appendTree0` after)
      where
        pivot = choosePivot cmp s
        broken = runST $ do
          -- TODO: tune array sizes. It doesn't seem at all trivial to decide what
          -- these should look like, because we don't know how many repeated
          -- elements there are likely to be.  Perhaps we should ~double the size
          -- of each new array for an equal bucket instead of just chaining a new
          -- one of the same size? I'll probably leave those experiments for much
          -- later.
          let (szb, sze)
               | size s < 1000 = (max 2 (size s `quot` 2), max 2 (size s `quot` 4))
               | otherwise = (max 2 (min (size s `quot` 5) 2048), max 2 (min (size s `quot` 8) 2048))
          al <- newPartitioner szb sze pivot
          mapM_ (mapM_ (\a -> Partitioner.insert cmp a al)) s
          Partitioner.unsafeToChunks al



-- | Split a small array in two. The split point should be in the *interior* of
-- the array, because we don't want empty chunks. This is checked by assertion
-- when compiled without optimization, but otherwise isn't.
splitSmallArrayAt :: Int -> SmallArray a -> StrictPair (SmallArray a) (SmallArray a)
splitSmallArrayAt i ar = assert (i > 0 && i < sizeofSmallArray ar) $
  cloneSmallArray ar 0 i :*: cloneSmallArray ar i (sizeofSmallArray ar - i)


type Comparison a = a -> a -> Ordering
