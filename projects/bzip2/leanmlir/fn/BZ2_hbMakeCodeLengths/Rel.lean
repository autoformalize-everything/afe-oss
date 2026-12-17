import BZ2_hbMakeCodeLengths.Steps3
import Bzip2.Proofs.Huffman.Outer
import Bzip2.Proofs.Huffman.Merge
import Bzip2.Proofs.Huffman.Walk

/-!
# `BZ2_hbMakeCodeLengths`: how the C's state stands for the Oracle's

The Oracle (`Bzip2.Oracle.Compress.Huffman.makeCodeLengths`, through its parts in
`Bzip2.Proofs.Huffman.Pass`) keeps `weight`, `heap` and `parent` as arrays of naturals, `parent`
with 0 for the C's -1. The C keeps them in its three local arrays (`Mem3`):
* `weight`: the C's word `j` is the Oracle's `weight[j]` (`wf`), for every `j < 516`;
* `heap`: the C's word `j` is the Oracle's `heap[j]` for `j` up to the heap's size;
* `parent`: the C's word `j` is `enc parent[j]` (-1 for 0) for the nodes `1 .. nNodes`.

`Fix` collects the slots that hold the same value from the first node on: the four arguments
and the three arrays' addresses. `FreqAt` is the input `freq`, `LenOut` what the run may change
outside the local arrays: the `alphaSize` bytes of `len`.
-/

namespace Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths

open LeanMLIR Bzip2LeanMLIR.CFG
open Bzip2.Proofs.Huffman.Loops

/-- The C's `Int32` words of an Oracle array of naturals. -/
def wf (w : Array Nat) : Nat → Int := fun j => (w[j]! : Int)

theorem wf_set {w : Array Nat} {k : Nat} (hk : k < w.size) (x : Nat) :
    wf (w.set! k x) = Function.update (wf w) k (x : Int) := by
  funext j
  simp only [wf, Function.update_apply]
  rw [getElem!_set!]
  by_cases h : j = k
  · subst h; simp [hk]
  · rw [ite_of_false (fun h' => h h'.1.symm), ite_of_false h]

theorem wf_replicate (n : Nat) : wf (Array.replicate n 0) = fun _ => 0 := by
  funext j
  simp only [wf, getElem!_replicate]
  split <;> rfl

/-- The C's `parent` word for the Oracle's entry: -1 for "no parent" (0). -/
def enc (x : Nat) : Int := if x = 0 then -1 else (x : Int)

theorem enc_zero : enc 0 = -1 := rfl
theorem enc_pos {x : Nat} (h : x ≠ 0) : enc x = (x : Int) := by simp [enc, h]

theorem Mem3.congrW {s : GlobalState} {a : Nat} {H W W' P : Nat → Int} (m : Mem3 s a H W P)
    (h : W = W') : Mem3 s a H W' P := h ▸ m

theorem Mem3.congrH {s : GlobalState} {a : Nat} {H H' W P : Nat → Int} (m : Mem3 s a H W P)
    (h : H = H') : Mem3 s a H' W P := h ▸ m

/-- The slots that keep their value: `len`, `freq`, `alphaSize`, `maxLen` and the addresses of
`heap`, `weight` and `parent`. -/
structure Fix (st : St) (a : Nat) (ln fr : Pointer) (al mx : Nat) : Prop where
  s0 : st 0 = (PoisonOr.value ln : SLLVM.Ptr)
  s1 : st 1 = (PoisonOr.value fr : SLLVM.Ptr)
  s2 : st 2 = v32 al
  s3 : st 3 = v32 mx
  s22 : st 22 = (PoisonOr.value (wP a) : SLLVM.Ptr)
  s23 : st 23 = (PoisonOr.value (hP a) : SLLVM.Ptr)
  s24 : st 24 = (PoisonOr.value (pP a) : SLLVM.Ptr)

theorem Fix.upd {st : St} {a : Nat} {ln fr : Pointer} {al mx : Nat}
    (h : Fix st a ln fr al mx) {k : Nat} (hk : 4 ≤ k ∧ k ≠ 22 ∧ k ≠ 23 ∧ k ≠ 24)
    (x : TyDenote.toType (slotTy fn.tys k)) : Fix (Function.update st k x) a ln fr al mx :=
  ⟨by rw [Function.update_of_ne (by omega)]; exact h.s0,
   by rw [Function.update_of_ne (by omega)]; exact h.s1,
   by rw [Function.update_of_ne (by omega)]; exact h.s2,
   by rw [Function.update_of_ne (by omega)]; exact h.s3,
   by rw [Function.update_of_ne (by omega)]; exact h.s22,
   by rw [Function.update_of_ne (by omega)]; exact h.s23,
   by rw [Function.update_of_ne (by omega)]; exact h.s24⟩

/-- `freq` holds the counts `F`: `F.size` 32-bit words from `fr`. -/
def FreqAt (s : GlobalState) (fr : Pointer) (F : Array Nat) : Prop :=
  ∀ k < F.size, Bits s fr.id (8 * (fr.offset.toNat + 4 * k)) 32 (BitVec.ofNat 32 F[k]!)

/-- What the run may change outside the local arrays: from `s0` to `s` the allocator and every
block other than the locals' (`a .. a + 2`) and `len`'s are the same, and `len`'s block keeps
its length and every bit outside `len[0..al)`. -/
def LenOut (s0 s : GlobalState) (a : Nat) (ln : Pointer) (al : Nat) : Prop :=
  s.alloc = s0.alloc ∧
  (∀ b : BlockId, (b.id < a ∨ a + 3 ≤ b.id) → b ≠ ln.id → s.mem.mem[b]? = s0.mem.mem[b]?) ∧
  ∃ n, ∃ B B' : BitVec (8 * n), s0.mem.mem[ln.id]? = some (.live ⟨n, B⟩) ∧
    s.mem.mem[ln.id]? = some (.live ⟨n, B'⟩) ∧
    ∀ k, (k < 8 * ln.offset.toNat ∨ 8 * (ln.offset.toNat + al) ≤ k) → B'.getLsbD k = B.getLsbD k

theorem LenOut.refl {s : GlobalState} {a : Nat} {ln : Pointer} {al : Nat} (h : Live s ln al) :
    LenOut s s a ln al := by
  obtain ⟨n, B, hb, -⟩ := h
  exact ⟨rfl, fun _ _ _ => rfl, n, B, B, hb, hb, fun _ _ => rfl⟩

theorem LenOut.same {s0 s s' : GlobalState} {a : Nat} {ln : Pointer} {al : Nat}
    (h : LenOut s0 s a ln al) (hs : Same s s' a) (hln : ln.id.id < a) : LenOut s0 s' a ln al := by
  obtain ⟨h1, h2, n, B, B', e0, e1, h3⟩ := h
  exact ⟨hs.1.trans h1, fun b hb hne => (hs.2 b hb).trans (h2 b hb hne), n, B, B', e0,
    (hs.2 ln.id (Or.inl hln)).trans e1, h3⟩

/-- A byte store inside `len[0..al)` keeps `LenOut`. -/
theorem LenOut.stored {s0 s s' : GlobalState} {a : Nat} {ln : Pointer} {al : Nat}
    (h : LenOut s0 s a ln al) {j : Nat} (hj : j < al) {v : BitVec 8}
    (hS : Stored s s' ln.id (8 * (ln.offset.toNat + j)) 8 v) : LenOut s0 s' a ln al := by
  obtain ⟨h1, h2, n, B, B', e0, e1, h3⟩ := h
  refine ⟨hS.frame.1.trans h1, fun b hb hne => (hS.get_ne hne).trans (h2 b hb hne), ?_⟩
  rcases hS.frame.2 ln.id with e | ⟨n', C, C', g1, g2, g3⟩
  · exact ⟨n, B, B', e0, e.trans e1, h3⟩
  · rw [e1] at g1
    obtain ⟨rfl, hc⟩ := live_inj g1
    subst hc
    refine ⟨n, B, C', e0, g2, fun k hk => ?_⟩
    rw [g3 k (fun ⟨_, h1, h2⟩ => by omega)]
    exact h3 k hk

theorem LenOut.live {s0 s : GlobalState} {a : Nat} {ln : Pointer} {al : Nat}
    (h : LenOut s0 s a ln al) (h0 : Live s0 ln al) : Live s ln al := by
  obtain ⟨-, -, n, B, B', e0, e1, -⟩ := h
  obtain ⟨n', B0, f0, f1⟩ := h0
  rw [e0] at f0
  obtain ⟨rfl, -⟩ := live_inj f0
  exact ⟨n, B', e1, f1⟩

/-- `len` holds the low bytes of the first `k` entries of `L`. -/
def LenAt (s : GlobalState) (ln : Pointer) (L : Array Nat) (k : Nat) : Prop :=
  ∀ j < k, Bits s ln.id (8 * (ln.offset.toNat + j)) 8 (BitVec.ofNat 8 L[j]!)

/-- Folds over `List.range' s (k + 1)`: the last step after the first `k`. -/
theorem foldl_range'_succ {β : Type} (f : β → Nat → β) (b : β) (s k : Nat) :
    (List.range' s (k + 1)).foldl f b = f ((List.range' s k).foldl f b) (s + k) := by
  rw [List.range'_concat, List.foldl_append]
  simp

end Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths
