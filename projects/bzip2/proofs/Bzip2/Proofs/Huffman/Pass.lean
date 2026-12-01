import Batteries.Tactic.OpenPrivate
import Bzip2.Oracle.Compress.Huffman
import Bzip2.Proofs.Huffman.Loops

/-!
# Huffman proofs: `makeCodeLengths` in named parts

`Oracle.Compress.Huffman.makeCodeLengths` is `BZ2_hbMakeCodeLengths` (`huffman.c:63-148`) as one
`do` block with loops inside loops. The proofs speak about its parts, so this module copies each
loop as a function of its own and shows, with `rfl`, that the parts put together are the oracle's
function (`makeCodeLengths_eq`); a copy that differed from the oracle in any way would not
close that goal.

* `initWeight`: the leaf weights `freq << 8`, a zero count read as 1 (`huffman.c:79-80`);
* `heapBuild`: the leaves into the heap, one `UPHEAP` each (`huffman.c:91-96`);
* `mergeLoop`: the two lightest roots become the children of a new node, whose weight adds the
  two weights and takes one more than the greater depth (`huffman.c:100-110`, with
  `ADDWEIGHTS`, `huffman.c:29-31`);
* `lengthsLoop`: the length of a leaf is its number of steps to the root, and `tooLong` says
  that one of them exceeds `maxLen` (`huffman.c:114-121`);
* `pass`: one trip of the outer loop up to the test of `tooLong` (`huffman.c:84-123`);
* `flatten`: the weights `w` of the leaves become `1 + w / 2` (`huffman.c:142-146`);
* `outer`: the trips of the outer loop (`huffman.c:82-147`), ending at the first one without a
  length above `maxLen`.

The arrays are those of the oracle: `weight` and `parent` have `2 * alphaSize + 2` entries,
`heap` has `alphaSize + 2`, all indexed from 1 with entry 0 a sentinel. `weight` keeps the
weights of the nodes of the previous trip beyond the leaves; nothing reads them before the new
tree overwrites them.
-/

namespace Bzip2.Proofs.Huffman.Pass

open Bzip2.Oracle.Compress.Huffman
open private upHeap downHeap from Bzip2.Oracle.Compress.Huffman

/-- The weights of the leaves `1 .. alphaSize`, the count `freq[i]` (1 for a zero count) shifted
into the upper 24 bits (`huffman.c:79-80`). -/
def initWeight (freq : Array Nat) : Array Nat := Id.run do
  let alphaSize := freq.size
  let mut weight : Array Nat := Array.replicate (alphaSize * 2 + 2) 0
  for i in [0:alphaSize] do
    weight := weight.set! (i + 1) ((if freq[i]! == 0 then 1 else freq[i]!) <<< 8)
  return weight

/-- The heap, and its size, after the leaves `1 .. alphaSize` are put in one by one
(`huffman.c:91-96`). -/
def heapBuild (weight : Array Nat) (alphaSize : Nat) : Nat × Array Nat := Id.run do
  let mut nHeap := 0
  let mut heap : Array Nat := Array.replicate (alphaSize + 2) 0
  for i in [1:alphaSize + 1] do
    nHeap := nHeap + 1
    heap := heap.set! nHeap i
    heap := upHeap heap weight nHeap
  return (nHeap, heap)

/-- The state after the merging of the roots: `weight`, `nNodes`, `nHeap`, `heap` and `parent`
(`huffman.c:100-110`). -/
def mergeLoop (weight : Array Nat) (nNodes nHeap : Nat) (heap parent : Array Nat) :
    Array Nat × Nat × Nat × Array Nat × Array Nat := Id.run do
  let mut weight := weight
  let mut nNodes := nNodes
  let mut nHeap := nHeap
  let mut heap := heap
  let mut parent := parent
  while nHeap > 1 do
    let n1 := heap[1]!
    heap := heap.set! 1 heap[nHeap]!
    nHeap := nHeap - 1
    heap := downHeap heap weight nHeap 1
    let n2 := heap[1]!
    heap := heap.set! 1 heap[nHeap]!
    nHeap := nHeap - 1
    heap := downHeap heap weight nHeap 1
    nNodes := nNodes + 1
    parent := (parent.set! n1 nNodes).set! n2 nNodes
    let w1 := weight[n1]!
    let w2 := weight[n2]!
    weight := weight.set! nNodes
      (((w1 &&& 0xffffff00) + (w2 &&& 0xffffff00)) ||| (1 + max (w1 &&& 0xff) (w2 &&& 0xff)))
    nHeap := nHeap + 1
    heap := heap.set! nHeap nNodes
    heap := upHeap heap weight nHeap
  return (weight, nNodes, nHeap, heap, parent)

/-- The lengths read off `parent`: entry `i - 1` of `len` is the number of steps from leaf `i` to
a node without parent, and the flag says that one of them exceeds `maxLen`
(`huffman.c:114-121`). -/
def lengthsLoop (parent : Array Nat) (alphaSize maxLen : Nat) (len : Array Nat) :
    Array Nat × Bool := Id.run do
  let mut len := len
  let mut tooLong := false
  for i in [1:alphaSize + 1] do
    let mut j := 0
    let mut k := i
    while parent[k]! != 0 do
      k := parent[k]!
      j := j + 1
    len := len.set! (i - 1) j
    if j > maxLen then tooLong := true
  return (len, tooLong)

/-- The leaf weights scaled down: `w` becomes `1 + w / 2` for the leaves `1 .. alphaSize`
(`huffman.c:142-146`). -/
def flatten (weight : Array Nat) (alphaSize : Nat) : Array Nat := Id.run do
  let mut weight := weight
  for i in [1:alphaSize + 1] do
    weight := weight.set! i ((1 + (weight[i]! >>> 8) / 2) <<< 8)
  return weight

/-- One trip of the outer loop up to the test of `tooLong` (`huffman.c:84-123`), from the leaf
weights in `weight` and the lengths `len` of the previous trip: the weights as the merging leaves
them, the new lengths, and whether one exceeds `maxLen`. -/
def pass (weight : Array Nat) (alphaSize maxLen : Nat) (len : Array Nat) :
    Array Nat × Array Nat × Bool :=
  let weight := weight.set! 0 0
  let hb := heapBuild weight alphaSize
  let ml := mergeLoop weight alphaSize hb.1 hb.2 (Array.replicate (alphaSize * 2 + 2) 0)
  let ll := lengthsLoop ml.2.2.2.2 alphaSize maxLen len
  (ml.1, ll.1, ll.2)

/-- The code lengths `BZ2_hbMakeCodeLengths` returns: trips of the outer loop, each followed by
the scaling of the weights, up to the first trip without a length above `maxLen`
(`huffman.c:82-147`). -/
def outer (freq : Array Nat) (maxLen : Nat) : Array Nat := Id.run do
  let alphaSize := freq.size
  let mut weight := initWeight freq
  let mut len : Array Nat := Array.replicate alphaSize 0
  repeat
    let p := pass weight alphaSize maxLen len
    weight := p.1
    len := p.2.1
    if !p.2.2 then break
    weight := flatten weight alphaSize
  return len

/-- The oracle's `makeCodeLengths` is the loops above put together. -/
theorem makeCodeLengths_eq (freq : Array Nat) (maxLen : Nat) :
    makeCodeLengths freq maxLen = outer freq maxLen := by
  unfold makeCodeLengths outer pass initWeight heapBuild mergeLoop lengthsLoop flatten
  rfl

end Bzip2.Proofs.Huffman.Pass
