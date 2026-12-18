module

/-!
# `BZ2_hbMakeCodeLengths` (`huffman.c:63-148`) as Lean functions

The machine-code proof needs the Oracle's `makeCodeLengths`
(`oracle/Bzip2/Oracle/Compress/Huffman.lean:69-116`) inside Lean `module`s, which cannot import the
Oracle (its files are not modules). So this module holds a verbatim copy:

* `upHeap`, `downHeap`, `mcl`: the Oracle's private `upHeap`, `downHeap` (`Huffman.lean:41-62`)
  and its `makeCodeLengths`, word for word. `Oracle.lean` (a plain file) shows
  `makeCodeLengths freq maxLen = mcl freq maxLen` by `rfl`, so nothing here can differ from the
  Oracle.
* `initWeight`, `heapBuild`, `mergeLoop`, `lengthsLoop`, `flatten`, `pass`, `outer`: `mcl` cut
  into its loops (`mcl_eq`, by `rfl`), as `proofs/Bzip2/Proofs/Huffman/Pass.lean` does in the
  bzip2 project (Lean 4.36 + Mathlib, which this package, without Mathlib, cannot import).
* the bodies of the `while` loops (`upBody`, `downStep`, `mergeBody`, `walkBody`, `outerBody`),
  the `for` loops as folds (`initStep`, `heapStep`, `lenStep`, `flattenStep`), and the rule that
  unfolds a `while` loop one step (`forIn_loop_unfold`, Lean's `Loop.forIn_eq_of_monadTail`).
-/

public section

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths

/-! ## The Oracle's functions, copied -/

/-- `UPHEAP(z)` (`huffman.c:33-42`); the Oracle's `upHeap`, copied. -/
@[expose] def upHeap (heap weight : Array Nat) (z : Nat) : Array Nat := Id.run do
  let mut heap := heap
  let mut zz := z
  let tmp := heap[zz]!
  while weight[tmp]! < weight[heap[zz / 2]!]! do
    heap := heap.set! zz heap[zz / 2]!
    zz := zz / 2
  heap.set! zz tmp

/-- `DOWNHEAP(z)` (`huffman.c:44-59`); the Oracle's `downHeap`, copied. -/
@[expose] def downHeap (heap weight : Array Nat) (nHeap z : Nat) : Array Nat := Id.run do
  let mut heap := heap
  let mut zz := z
  let tmp := heap[zz]!
  repeat
    let mut yy := zz * 2
    if yy > nHeap then break
    if yy < nHeap && weight[heap[yy + 1]!]! < weight[heap[yy]!]! then yy := yy + 1
    if weight[tmp]! < weight[heap[yy]!]! then break
    heap := heap.set! zz heap[yy]!
    zz := yy
  heap.set! zz tmp

/-- `BZ2_hbMakeCodeLengths` (`huffman.c:63-148`); the Oracle's `makeCodeLengths`, copied. -/
@[expose] def mcl (freq : Array Nat) (maxLen : Nat) : Array Nat := Id.run do
  let alphaSize := freq.size
  let mut weight : Array Nat := Array.replicate (alphaSize * 2 + 2) 0
  for i in [0:alphaSize] do
    weight := weight.set! (i + 1) ((if freq[i]! == 0 then 1 else freq[i]!) <<< 8)
  let mut len : Array Nat := Array.replicate alphaSize 0
  repeat
    let mut nNodes := alphaSize
    let mut nHeap := 0
    let mut heap : Array Nat := Array.replicate (alphaSize + 2) 0
    let mut parent : Array Nat := Array.replicate (alphaSize * 2 + 2) 0
    weight := weight.set! 0 0
    for i in [1:alphaSize + 1] do
      nHeap := nHeap + 1
      heap := heap.set! nHeap i
      heap := upHeap heap weight nHeap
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
    let mut tooLong := false
    for i in [1:alphaSize + 1] do
      let mut j := 0
      let mut k := i
      while parent[k]! != 0 do
        k := parent[k]!
        j := j + 1
      len := len.set! (i - 1) j
      if j > maxLen then tooLong := true
    if !tooLong then break
    for i in [1:alphaSize + 1] do
      weight := weight.set! i ((1 + (weight[i]! >>> 8) / 2) <<< 8)
  return len

/-! ## `mcl` in named parts (`proofs/Bzip2/Proofs/Huffman/Pass.lean`) -/

/-- The leaf weights (`huffman.c:79-80`). -/
@[expose] def initWeight (freq : Array Nat) : Array Nat := Id.run do
  let alphaSize := freq.size
  let mut weight : Array Nat := Array.replicate (alphaSize * 2 + 2) 0
  for i in [0:alphaSize] do
    weight := weight.set! (i + 1) ((if freq[i]! == 0 then 1 else freq[i]!) <<< 8)
  return weight

/-- The heap after the leaves are put in (`huffman.c:91-96`). -/
@[expose] def heapBuild (weight : Array Nat) (alphaSize : Nat) : Nat × Array Nat := Id.run do
  let mut nHeap := 0
  let mut heap : Array Nat := Array.replicate (alphaSize + 2) 0
  for i in [1:alphaSize + 1] do
    nHeap := nHeap + 1
    heap := heap.set! nHeap i
    heap := upHeap heap weight nHeap
  return (nHeap, heap)

/-- The merging of the roots (`huffman.c:100-110`). -/
@[expose] def mergeLoop (weight : Array Nat) (nNodes nHeap : Nat) (heap parent : Array Nat) :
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

/-- The lengths read off `parent` and the flag `tooLong` (`huffman.c:114-121`). -/
@[expose] def lengthsLoop (parent : Array Nat) (alphaSize maxLen : Nat) (len : Array Nat) :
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

/-- The scaling of the leaf weights (`huffman.c:142-146`). -/
@[expose] def flatten (weight : Array Nat) (alphaSize : Nat) : Array Nat := Id.run do
  let mut weight := weight
  for i in [1:alphaSize + 1] do
    weight := weight.set! i ((1 + (weight[i]! >>> 8) / 2) <<< 8)
  return weight

/-- One trip of the outer loop up to the test of `tooLong` (`huffman.c:84-123`). -/
@[expose] def pass (weight : Array Nat) (alphaSize maxLen : Nat) (len : Array Nat) :
    Array Nat × Array Nat × Bool :=
  let weight := weight.set! 0 0
  let hb := heapBuild weight alphaSize
  let ml := mergeLoop weight alphaSize hb.1 hb.2 (Array.replicate (alphaSize * 2 + 2) 0)
  let ll := lengthsLoop ml.2.2.2.2 alphaSize maxLen len
  (ml.1, ll.1, ll.2)

/-- The trips of the outer loop (`huffman.c:82-147`). -/
@[expose] def outer (freq : Array Nat) (maxLen : Nat) : Array Nat := Id.run do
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

/-- `mcl` is its parts put together. -/
theorem mcl_eq (freq : Array Nat) (maxLen : Nat) : mcl freq maxLen = outer freq maxLen := by
  unfold mcl outer pass initWeight heapBuild mergeLoop lengthsLoop flatten
  rfl

/-! ## Unfolding `while` loops (`proofs/Bzip2/Proofs/Huffman/Loops.lean`) -/

/-- One unfolding step of a `while`/`repeat` loop in `Id`. -/
theorem forIn_loop_unfold {β : Type} (b : β) (f : Unit → β → Id (ForInStep β)) :
    forIn Lean.Loop.mk b f = (match f () b with
      | .done v => v
      | .yield v => forIn Lean.Loop.mk v f) :=
  Lean.Loop.forIn_eq_of_monadTail (m := Id) (l := Lean.Loop.mk) (b := b) (f := f)

/-- A loop whose body stops: its result. -/
theorem forIn_loop_done {β : Type} (b v : β) (f : Unit → β → Id (ForInStep β))
    (h : f () b = .done v) : forIn Lean.Loop.mk b f = v := by
  rw [forIn_loop_unfold, h]

/-- A loop whose body goes on: the loop from the next state. -/
theorem forIn_loop_yield {β : Type} (b v : β) (f : Unit → β → Id (ForInStep β))
    (h : f () b = .yield v) : forIn Lean.Loop.mk b f = forIn Lean.Loop.mk v f := by
  rw [forIn_loop_unfold, h]

/-- `a[n]!` after `set!`. -/
theorem getElem!_set! {α : Type} [Inhabited α] (a : Array α) (i n : Nat) (v : α) :
    (a.set! i v)[n]! = if i = n ∧ i < a.size then v else a[n]! := by
  by_cases hn : n < a.size
  · have hn' : n < (a.set! i v).size := by simpa using hn
    rw [getElem!_pos (a.set! i v) n hn', getElem!_pos a n hn]
    simp only [Array.set!_eq_setIfInBounds]
    by_cases h1 : i = n <;> simp [h1, hn]
  · have hn' : ¬ n < (a.set! i v).size := by simpa using hn
    rw [getElem!_neg (a.set! i v) n hn', getElem!_neg a n hn]
    have : ¬ (i = n ∧ i < a.size) := fun h => hn (h.1 ▸ h.2)
    simp [this]

/-! ## The loop bodies -/

/-- The body of `UPHEAP`'s loop (`huffman.c:37-40`) on the heap and the hole `zz`. -/
@[expose] def upBody (weight : Array Nat) (tmp : Nat) (b : Array Nat × Nat) :
    Id (ForInStep (Array Nat × Nat)) :=
  if weight[tmp]! < weight[b.1[b.2 / 2]!]! then
    pure (ForInStep.yield (b.1.set! b.2 b.1[b.2 / 2]!, b.2 / 2))
  else pure (ForInStep.done b)

/-- The loop of `upHeap` from the heap `heap` and the hole `zz`, carrying `tmp`, and the final
write of `tmp` into the last hole. -/
@[expose] def upFrom (weight : Array Nat) (tmp : Nat) (heap : Array Nat) (zz : Nat) :
    Array Nat :=
  (forIn Lean.Loop.mk ((heap, zz) : Array Nat × Nat) (fun _ b => upBody weight tmp b)).1.set!
    (forIn Lean.Loop.mk ((heap, zz) : Array Nat × Nat) (fun _ b => upBody weight tmp b)).2 tmp

theorem upHeap_eq (heap weight : Array Nat) (z : Nat) :
    upHeap heap weight z = upFrom weight heap[z]! heap z := by
  unfold upHeap upFrom upBody
  rfl

/-- One pass of `DOWNHEAP`'s loop (`huffman.c:48-57`) on the heap and the hole `zz`. -/
@[expose] def downStep (weight : Array Nat) (nHeap tmp : Nat) (_ : Unit) (s : Array Nat × Nat) :
    Id (ForInStep (Array Nat × Nat)) := do
  let heap := s.fst
  let zz := s.snd
  let mut yy := zz * 2
  if yy > nHeap then return ForInStep.done (heap, zz)
  if yy < nHeap && weight[heap[yy + 1]!]! < weight[heap[yy]!]! then yy := yy + 1
  if weight[tmp]! < weight[heap[yy]!]! then return ForInStep.done (heap, zz)
  return ForInStep.yield (heap.set! zz heap[yy]!, yy)

/-- The loop of `downHeap` from the heap and the hole `zz`, carrying `tmp`, and the final write. -/
@[expose] def downFrom (weight : Array Nat) (nHeap tmp : Nat) (heap : Array Nat) (zz : Nat) :
    Array Nat :=
  (forIn Lean.Loop.mk (heap, zz) (downStep weight nHeap tmp)).fst.set!
    (forIn Lean.Loop.mk (heap, zz) (downStep weight nHeap tmp)).snd tmp

theorem downHeap_eq (heap weight : Array Nat) (n z : Nat) :
    downHeap heap weight n z = downFrom weight n heap[z]! heap z := by
  unfold downHeap downFrom downStep
  rfl

/-- The child of `zz` with the smaller key, the right one only if strictly smaller
(`huffman.c:51-53`). -/
@[expose] def minChild (heap weight : Array Nat) (n zz : Nat) : Nat :=
  if zz * 2 < n ∧ weight[heap[zz * 2 + 1]!]! < weight[heap[zz * 2]!]! then zz * 2 + 1
  else zz * 2

theorem downStep_eq (weight : Array Nat) (n tmp : Nat) (s : Array Nat × Nat) :
    downStep weight n tmp () s =
      if s.2 * 2 > n then ForInStep.done s
      else if weight[tmp]! < weight[s.1[minChild s.1 weight n s.2]!]! then ForInStep.done s
      else ForInStep.yield (s.1.set! s.2 s.1[minChild s.1 weight n s.2]!,
        minChild s.1 weight n s.2) := by
  unfold downStep minChild
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split
  · rfl
  · split <;> split <;> rfl

/-- The state of the merge loop: `weight`, `nNodes`, `nHeap`, `heap`, `parent`. -/
abbrev MState : Type := Array Nat × Nat × Nat × Array Nat × Array Nat

/-- The weight `ADDWEIGHTS` gives (`huffman.c:29-31`). -/
@[expose] def addWeights (w1 w2 : Nat) : Nat :=
  ((w1 &&& 0xffffff00) + (w2 &&& 0xffffff00)) ||| (1 + max (w1 &&& 0xff) (w2 &&& 0xff))

/-- One pass of the merge loop (`huffman.c:101-109`). -/
@[expose] def mergeStep (weight : Array Nat) (nNodes nHeap : Nat) (heap parent : Array Nat) :
    MState :=
  let n1 := heap[1]!
  let heap := heap.set! 1 heap[nHeap]!
  let nHeap := nHeap - 1
  let heap := downHeap heap weight nHeap 1
  let n2 := heap[1]!
  let heap := heap.set! 1 heap[nHeap]!
  let nHeap := nHeap - 1
  let heap := downHeap heap weight nHeap 1
  let nNodes := nNodes + 1
  let parent := (parent.set! n1 nNodes).set! n2 nNodes
  let w1 := weight[n1]!
  let w2 := weight[n2]!
  let weight := weight.set! nNodes (addWeights w1 w2)
  let nHeap := nHeap + 1
  let heap := heap.set! nHeap nNodes
  let heap := upHeap heap weight nHeap
  (weight, nNodes, nHeap, heap, parent)

/-- The body of the merge loop: a pass while more than one root is left (`huffman.c:100`). -/
@[expose] def mergeBody (_ : Unit) (s : MState) : Id (ForInStep MState) :=
  if s.2.2.1 > 1 then pure (.yield (mergeStep s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2))
  else pure (.done s)

theorem mergeLoop_eq (weight : Array Nat) (nNodes nHeap : Nat) (heap parent : Array Nat) :
    mergeLoop weight nNodes nHeap heap parent =
      forIn Lean.Loop.mk (weight, nNodes, nHeap, heap, parent) mergeBody := by
  unfold mergeLoop mergeBody mergeStep addWeights
  rfl

/-! ## The `for` loops as folds -/

/-- The step of `initWeight` for the leaf `i + 1` (`huffman.c:79-80`). -/
@[expose] def initStep (freq : Array Nat) (weight : Array Nat) (i : Nat) : Array Nat :=
  weight.set! (i + 1) ((if freq[i]! == 0 then 1 else freq[i]!) <<< 8)

theorem initWeight_eq (freq : Array Nat) :
    initWeight freq = (List.range' 0 freq.size).foldl (initStep freq)
      (Array.replicate (freq.size * 2 + 2) 0) := by
  unfold initWeight
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, pure_bind, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one]
  rfl

/-- One leaf put into the heap: the loop body of `heapBuild` (`huffman.c:91-96`). -/
@[expose] def heapStep (weight : Array Nat) (b : Nat × Array Nat) (i : Nat) : Nat × Array Nat :=
  (b.1 + 1, upHeap (b.2.set! (b.1 + 1) i) weight (b.1 + 1))

theorem heapBuild_eq (weight : Array Nat) (α : Nat) : heapBuild weight α =
    (List.range' 1 α).foldl (heapStep weight) (0, Array.replicate (α + 2) 0) := by
  unfold heapBuild
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, pure_bind, Nat.add_sub_cancel, Nat.div_one]
  rfl

/-- The step of `flatten` for the leaf `i` (`huffman.c:143-145`). -/
@[expose] def flattenStep (weight : Array Nat) (i : Nat) : Array Nat :=
  weight.set! i ((1 + (weight[i]! >>> 8) / 2) <<< 8)

theorem flatten_eq (weight : Array Nat) (α : Nat) :
    flatten weight α = (List.range' 1 α).foldl flattenStep weight := by
  unfold flatten
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, pure_bind, Nat.add_sub_cancel, Nat.div_one]
  rfl

end Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths
