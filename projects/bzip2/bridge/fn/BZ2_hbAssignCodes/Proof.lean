import fn.BZ2_hbAssignCodes.Lifted
import Bzip2.Bridge.Proofs.Ops
import Bzip2.Proofs.Huffman.Codes

/-!
# `BZ2_hbAssignCodes`, lifted from C, computes the oracle's codes (round 0)

`Bzip2.Bridge.Fn.BZ2_hbAssignCodes.lifted` is `BZ2_hbAssignCodes` (`huffman.c:152-166`) as
`bridge/tools/lift_llvm.py` lifts it from Clang's LLVM IR: eight blocks, two loops. This module
proves, for every input the compressor can give it (`alphaSize ≤ 258`, distinct code and length
arrays, `minLen ≤ maxLen ≤ 20`), in any `Env` (the function calls nothing):

* `hbAssignCodes_refines`: given enough fuel the run returns, with no undefined behaviour (no
  out-of-bounds or misaligned access, no signed overflow of `vec`), having changed only the code
  object, to the codes of the oracle's loops (`outerFold`, `assignLoop`'s shape) run from the
  object's contents;
* `hbAssignCodes_correct`: when every length is in `[minLen, maxLen]`, as in `sendMTFValues`,
  which passes the least and greatest length (`compress.c:482-491`), those codes are
  `Oracle.Compress.Huffman.assignCodes`'s, so `Proofs.Huffman.Codes.assignCodes_eq_spec`
  carries them to the spec.

Both theorems take `code` and `length` pointing at byte 0 of objects that are exactly the arrays
(`enc32 c`, `enc8 L`). `sendMTFValues` passes rows of two-dimensional arrays inside `EState`
(`&(s->code[t][0])`, `compress.c:490`): a caller's L3 proof needs the statement generalised to
an array at an offset inside a larger object first.

The proof follows the IR's loops: `inner` takes the inner loop's head `bb9` to its exit `bb24`
by induction on the symbols left, `outer` takes `bb7` to the return block by induction on the
lengths left; each says "there is a `k` such that, for every `fuel`, running from the head with
`fuel + k` is running from the exit with `fuel`", which composes. `vec` is kept below `2 ^ 31`
by `(vec + 2 * a) * 2 ^ s ≤ a * 2 ^ 22`. Then `outer_sim` runs the loops from two starting code
arrays side by side to show the result does not depend on the starting codes.
-/

namespace Bzip2.Bridge.Fn.BZ2_hbAssignCodes

open Bzip2.Bridge
open Bzip2.Proofs.Huffman.Codes (assignStep assignLoop assignCodes_eq_loop)
open Bzip2.Proofs.Huffman.Loops (ite_of_true ite_of_false getElem!_set!)
open Bzip2.Oracle.Compress.Huffman (assignCodes)

theorem toInt_ofNat32 (j : Nat) (h : j < 2 ^ 31) : (BitVec.ofNat 32 j).toInt = j := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  split <;> omega

theorem slt_ofNat32 (j a : Nat) (hj : j < 2 ^ 31) (ha : a < 2 ^ 31) :
    BitVec.slt (BitVec.ofNat 32 j) (BitVec.ofNat 32 a) = decide (j < a) := by
  rw [BitVec.slt, toInt_ofNat32 j hj, toInt_ofNat32 a ha]
  simp

theorem sle_ofNat32 (j a : Nat) (hj : j < 2 ^ 31) (ha : a < 2 ^ 31) :
    BitVec.sle (BitVec.ofNat 32 j) (BitVec.ofNat 32 a) = decide (j ≤ a) := by
  rw [BitVec.sle, toInt_ofNat32 j hj, toInt_ofNat32 a ha]
  simp

theorem toInt_signExtend_ofNat32 (j : Nat) (h : j < 2 ^ 31) :
    ((BitVec.ofNat 32 j).signExtend 64).toInt = j := by
  rw [BitVec.toInt_signExtend_of_le (by omega), toInt_ofNat32 j h]

theorem saddOverflow_one (v : Nat) (h : v + 1 < 2 ^ 31) :
    BitVec.saddOverflow (BitVec.ofNat 32 v) 1 = false := by
  have h1 : (1 : BitVec 32) = BitVec.ofNat 32 1 := rfl
  rw [BitVec.saddOverflow, h1, toInt_ofNat32 v (by omega), toInt_ofNat32 1 (by omega)]
  simp
  omega

theorem ofNat_add_one32 (v : Nat) : BitVec.ofNat 32 v + 1 = BitVec.ofNat 32 (v + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

theorem ofNat_shl_one32 (v : Nat) : BitVec.ofNat 32 v <<< (1 : BitVec 32).toNat =
    BitVec.ofNat 32 (v <<< 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem toNat_ofNat32 (v : Nat) (h : v < 2 ^ 32) : (BitVec.ofNat 32 v).toNat = v := by
  simp [BitVec.toNat_ofNat]; omega

theorem byte_eq (x n : Nat) (hx : x < 256) (hn : n < 2 ^ 31) :
    ((BitVec.ofNat 8 x).setWidth 32 == BitVec.ofNat 32 n) = (x == n) := by
  by_cases e : x = n
  · subst e
    simp only [BEq.rfl, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp
    omega
  · have : (BitVec.ofNat 8 x).setWidth 32 ≠ BitVec.ofNat 32 n := by
      intro h'; have := congrArg BitVec.toNat h'; simp at this; omega
    simp [this, e]

/-- The inner loop of `BZ2_hbAssignCodes` over the symbols `j ..< j + r`, for length `n`, as
the oracle's step (`assignStep`) folds it: the codes and `vec`. -/
def innerFold (L : Array Nat) (n j r : Nat) (b : Array Nat × Nat) : Array Nat × Nat :=
  (List.range' j r).foldl (assignStep L n) b

/-- The outer loop over the lengths `n ..< n + s`, `a` symbols each: the oracle's `assignLoop`,
from any codes and `vec`. -/
def outerFold (L : Array Nat) (a n s : Nat) (b : Array Nat × Nat) : Array Nat × Nat :=
  (List.range' n s).foldl (fun b n => let r := innerFold L n 0 a b; (r.1, r.2 <<< 1)) b

theorem innerFold_size (L : Array Nat) (n : Nat) :
    ∀ r j (b : Array Nat × Nat), (innerFold L n j r b).1.size = b.1.size := by
  intro r
  induction r with
  | zero => intro j b; rfl
  | succ r ih =>
    intro j b
    simp only [innerFold, List.range'_succ, List.foldl_cons] at ih ⊢
    rw [ih]
    unfold assignStep
    split <;> simp

theorem innerFold_vec (L : Array Nat) (n : Nat) :
    ∀ r j (b : Array Nat × Nat), (innerFold L n j r b).2 ≤ b.2 + r := by
  intro r
  induction r with
  | zero => intro j b; simp [innerFold]
  | succ r ih =>
    intro j b
    simp only [innerFold, List.range'_succ, List.foldl_cons] at ih ⊢
    refine (ih _ _).trans ?_
    unfold assignStep
    split <;> simp; omega

/-- Two runs of the inner loop from the same `vec` and any codes: the same `vec`, the same code
for each symbol the loop writes, and the starting code for each other symbol. -/
theorem inner_sim (L : Array Nat) (n a : Nat) :
    ∀ r j (c c' : Array Nat) (v : Nat), a ≤ c.size → a ≤ c'.size →
      (innerFold L n j r (c, v)).2 = (innerFold L n j r (c', v)).2 ∧
      ∀ i < a, if j ≤ i ∧ i < j + r ∧ L[i]! = n then
          (innerFold L n j r (c, v)).1[i]! = (innerFold L n j r (c', v)).1[i]!
        else (innerFold L n j r (c, v)).1[i]! = c[i]! ∧
          (innerFold L n j r (c', v)).1[i]! = c'[i]! := by
  intro r
  induction r with
  | zero =>
    intro j c c' v _ _
    refine ⟨rfl, fun i _ => ?_⟩
    rw [ite_of_false (by omega)]
    simp [innerFold]
  | succ r ih =>
    intro j c c' v hc hc'
    simp only [innerFold, List.range'_succ, List.foldl_cons] at ih ⊢
    by_cases hj : L[j]! = n
    · have hs : ∀ c : Array Nat, assignStep L n (c, v) j = (c.set! j v, v + 1) := by
        intro c; simp [assignStep, hj]
      rw [hs c, hs c']
      obtain ⟨hv, hi⟩ := ih (j + 1) (c.set! j v) (c'.set! j v) (v + 1)
        (by simpa using hc) (by simpa using hc')
      refine ⟨hv, fun i hia => ?_⟩
      have := hi i hia
      by_cases hij : i = j
      · subst hij
        rw [ite_of_true ⟨le_refl _, by omega, hj⟩]
        rw [ite_of_false (by omega)] at this
        rw [this.1, this.2]
        rw [getElem!_set!, getElem!_set!, ite_of_true ⟨rfl, by omega⟩, ite_of_true ⟨rfl, by omega⟩]
      · split at this
        · rw [ite_of_true (by omega)]; exact this
        · rw [ite_of_false (by omega)]
          rwa [getElem!_set!, getElem!_set!, ite_of_false (fun h => hij h.1.symm),
            ite_of_false (fun h => hij h.1.symm)] at this
    · have hs : ∀ c : Array Nat, assignStep L n (c, v) j = (c, v) := by
        intro c; simp [assignStep, hj]
      rw [hs c, hs c']
      obtain ⟨hv, hi⟩ := ih (j + 1) c c' v hc hc'
      refine ⟨hv, fun i hia => ?_⟩
      have := hi i hia
      by_cases hij : i = j
      · subst hij
        rw [ite_of_false (by omega)]
        rw [ite_of_false (by omega)] at this
        exact this
      · split at this
        · rw [ite_of_true (by omega)]; exact this
        · rw [ite_of_false (by omega)]; exact this

/-- Two runs of the outer loop from the same `vec`: the same `vec`, the same code for each
symbol whose length is among the lengths processed, the starting code for the others. -/
theorem outer_sim (L : Array Nat) (a : Nat) :
    ∀ s n (c c' : Array Nat) (v : Nat), a ≤ c.size → a ≤ c'.size →
      (outerFold L a n s (c, v)).2 = (outerFold L a n s (c', v)).2 ∧
      ∀ i < a, if n ≤ L[i]! ∧ L[i]! < n + s then
          (outerFold L a n s (c, v)).1[i]! = (outerFold L a n s (c', v)).1[i]!
        else (outerFold L a n s (c, v)).1[i]! = c[i]! ∧
          (outerFold L a n s (c', v)).1[i]! = c'[i]! := by
  intro s
  induction s with
  | zero =>
    intro n c c' v _ _
    refine ⟨rfl, fun i _ => ?_⟩
    simp [outerFold]
  | succ s ih =>
    intro n c c' v hc hc'
    obtain ⟨hv0, hi0⟩ := inner_sim L n a a 0 c c' v hc hc'
    have hs := fun (c : Array Nat) (v : Nat) => (innerFold L n 0 a (c, v)).1.size
    have size_inner : ∀ (c : Array Nat) v, (innerFold L n 0 a (c, v)).1.size = c.size := by
      intro c v
      clear ih hi0 hv0 hs
      suffices ∀ r j (b : Array Nat × Nat), (innerFold L n j r b).1.size = b.1.size from this _ _ _
      intro r
      induction r with
      | zero => intro j b; rfl
      | succ r ih =>
        intro j b
        simp only [innerFold, List.range'_succ, List.foldl_cons] at ih ⊢
        rw [ih]; unfold assignStep; split <;> simp
    simp only [outerFold, List.range'_succ, List.foldl_cons] at ih ⊢
    rw [hv0]
    obtain ⟨hv, hi⟩ := ih (n + 1) (innerFold L n 0 a (c, v)).1 (innerFold L n 0 a (c', v)).1
      ((innerFold L n 0 a (c', v)).2 <<< 1) (by rw [size_inner]; exact hc)
      (by rw [size_inner]; exact hc')
    refine ⟨hv, fun i hia => ?_⟩
    have h1 := hi i hia
    have h0 := hi0 i hia
    by_cases hli : L[i]! = n
    · rw [ite_of_true (by omega)]
      rw [ite_of_false (by omega)] at h1
      rw [ite_of_true ⟨by omega, by omega, hli⟩] at h0
      rw [h1.1, h1.2, h0]
    · split at h1
      · rw [ite_of_true (by omega)]; exact h1
      · rw [ite_of_false (by omega)] at h0
        rw [ite_of_false (by omega), h1.1, h1.2, h0.1, h0.2]
        exact ⟨rfl, rfl⟩

/-- The inner loop reads `L` only below `j + r`. -/
theorem innerFold_congr (L L' : Array Nat) (n : Nat) :
    ∀ r j (b : Array Nat × Nat), (∀ i, j ≤ i → i < j + r → L[i]! = L'[i]!) →
      innerFold L n j r b = innerFold L' n j r b := by
  intro r
  induction r with
  | zero => intro j b _; rfl
  | succ r ih =>
    intro j b h
    simp only [innerFold, List.range'_succ, List.foldl_cons] at ih ⊢
    rw [show assignStep L n b j = assignStep L' n b j by
      unfold assignStep; rw [h j le_rfl (by omega)]]
    exact ih _ _ (fun i h1 h2 => h i (by omega) (by omega))

theorem outerFold_congr (L L' : Array Nat) (a : Nat) (hL : ∀ i < a, L[i]! = L'[i]!) :
    ∀ s n (b : Array Nat × Nat), outerFold L a n s b = outerFold L' a n s b := by
  intro s
  induction s with
  | zero => intro n b; rfl
  | succ s ih =>
    intro n b
    simp only [outerFold, List.range'_succ, List.foldl_cons] at ih ⊢
    rw [innerFold_congr L L' n a 0 b (fun i _ h2 => hL i (by omega))]
    exact ih _ _

/-- **The codes are the oracle's.** When every one of the `a` symbols has a length in
`[mn, mx]`, the outer loop run on the C's code region (any starting contents, of size at least
`a`) and the C's length region gives each symbol the code `Oracle.Compress.Huffman.assignCodes`
gives it from the first `a` lengths. -/
theorem outerFold_eq_assignCodes (L c : Array Nat) (a mn mx : Nat) (hc : a ≤ c.size)
    (haL : a ≤ L.size) (hrange : ∀ i < a, mn ≤ L[i]! ∧ L[i]! ≤ mx) :
    ∀ i < a, (outerFold L a mn (mx + 1 - mn) (c, 0)).1[i]! =
      (assignCodes (L.extract 0 a) mn mx)[i]! := by
  intro i hi
  have hsz : (L.extract 0 a).size = a := by simp; omega
  have hcongr : ∀ i < a, L[i]! = (L.extract 0 a)[i]! := by
    intro i hi; simp [hi, show i < L.size by omega]
  rw [assignCodes_eq_loop]
  have : assignLoop (L.extract 0 a) mn mx =
      outerFold (L.extract 0 a) a mn (mx + 1 - mn) (Array.replicate a 0, 0) := by
    unfold assignLoop outerFold innerFold
    rw [hsz]
  rw [this, ← outerFold_congr L (L.extract 0 a) a hcongr]
  have := (outer_sim L a (mx + 1 - mn) mn c (Array.replicate a 0) 0 hc (by simp)).2 i hi
  rw [ite_of_true (by have := hrange i hi; omega)] at this
  exact this

section
variable (base : Mem) (cb : Nat) (oc : Obj)

/-- The memory with the code object holding the codes `c`. -/
def mk (c : Array Nat) : Mem := base.set! cb { oc with bytes := enc32 c }

variable {base cb oc} {lb : Nat} {ol : Obj} {L : Array Nat}

theorem mk_cb (hcb : cb < base.size) (c : Array Nat) :
    (mk base cb oc c)[cb]? = some { oc with bytes := enc32 c } := by
  simp [mk, Array.set!, hcb]

theorem mk_lb (hlb : base[lb]? = some ol) (hne : lb ≠ cb) (c : Array Nat) :
    (mk base cb oc c)[lb]? = some ol := by
  simp [mk, Array.set!, Ne.symm hne, hlb]

theorem mk_set (c c' : Array Nat) :
    (mk base cb oc c).set! cb { { oc with bytes := enc32 c } with bytes := enc32 c' } =
      mk base cb oc c' := by
  simp [mk, Array.set!]

theorem gep_len (hlb : base[lb]? = some ol) (hol : ol.bytes = enc8 L) (hll : ol.live = true)
    (hne : lb ≠ cb) (c : Array Nat) (j : Nat) (hj : j ≤ L.size) (h31 : j < 2 ^ 31) :
    (gep (.mem lb 0) [((BitVec.ofNat 32 j).signExtend 64).toInt]).run (mk base cb oc c) =
      .ok (.mem lb j, mk base cb oc c) := by
  rw [run_gep (mk_lb hlb hne c) hll
    (by simp [inbounds, hol, toInt_signExtend_ofNat32 j h31]; omega)]
  simp [toInt_signExtend_ofNat32 j h31]

theorem load_len (hlb : base[lb]? = some ol) (hol : ol.bytes = enc8 L) (hll : ol.live = true)
    (hne : lb ≠ cb) (c : Array Nat) (j : Nat) (hj : j < L.size) :
    (load 8 (.mem lb (j : Int)) 1).run (mk base cb oc c) =
      .ok (BitVec.ofNat 8 L[j]!, mk base cb oc c) := by
  apply run_load (mk_lb hlb hne c) hll (by omega) (by simp [hol]; omega) (by simp)
  rw [hol]
  exact decode8_enc8 L j hj

theorem gep_code (hcb : cb < base.size) (hcl : oc.live = true) (c : Array Nat) (j : Nat)
    (hj : j ≤ c.size) (h31 : j < 2 ^ 31) :
    (gep (.mem cb 0) [((BitVec.ofNat 32 j).signExtend 64).toInt * 4]).run (mk base cb oc c) =
      .ok (.mem cb ((j : Int) * 4), mk base cb oc c) := by
  rw [run_gep (mk_cb hcb c) hcl (by simp [inbounds, toInt_signExtend_ofNat32 j h31]; omega)]
  simp [toInt_signExtend_ofNat32 j h31]

theorem store_code (hcb : cb < base.size) (hcl : oc.live = true) (hcw : oc.writable = true)
    (c : Array Nat) (j v : Nat) (hj : j < c.size) (hv : v < 2 ^ 32) :
    (store (BitVec.ofNat 32 v) (.mem cb ((j : Int) * 4)) 4).run (mk base cb oc c) =
      .ok ((), mk base cb oc (c.set! j v)) := by
  rw [run_store (mk_cb hcb c) hcl hcw (by omega) (by simp; omega) (by omega)]
  rw [show ((j : Int) * 4).toNat = 4 * j by omega, store32_enc32 c j _ hj, mk_set,
    toNat_ofNat32 v hv]

variable (E : Env)

/-- The inner loop: from its head `bb9` with `vec` and `i = j`, the run reaches `bb24` (the
loop's exit) with the codes and `vec` of `innerFold`, having spent `k` blocks. -/
theorem inner (hcb : cb < base.size) (hcl : oc.live = true) (hcw : oc.writable = true)
    (hlb : base[lb]? = some ol) (hol : ol.bytes = enc8 L) (hll : ol.live = true) (hne : lb ≠ cb)
    (a n : Nat) (arg5 : BitVec 32) (ha : a < 2 ^ 31) (hn : n < 2 ^ 31)
    (hL : ∀ i < a, L[i]! < 256) (haL : a ≤ L.size) :
    ∀ r j (c : Array Nat) (vec : Nat), j + r = a → a ≤ c.size → vec + r < 2 ^ 31 →
    ∃ k, ∀ fuel,
      (Step.run (step E) (fuel + k) (.bb9 (BitVec.ofNat 32 vec) (BitVec.ofNat 32 j) (.mem cb 0)
          (.mem lb 0) arg5 (BitVec.ofNat 32 a) (BitVec.ofNat 32 n))).run (mk base cb oc c) =
      (Step.run (step E) fuel (.bb24 (.mem cb 0) (.mem lb 0) arg5 (BitVec.ofNat 32 a)
          (BitVec.ofNat 32 n) (BitVec.ofNat 32 (innerFold L n j r (c, vec)).2))).run
        (mk base cb oc (innerFold L n j r (c, vec)).1) := by
  intro r
  induction r with
  | zero =>
    intro j c vec hj _ _
    refine ⟨1, fun fuel => ?_⟩
    rw [run_step_succ]
    simp only [step, bb9, slt_ofNat32 j a (by omega) ha, show ¬ j < a by omega, decide_false,
      Bool.false_eq_true, ↓reduceIte, run_pure]
    rfl
  | succ r ih =>
    intro j c vec hj hc hv
    have hja : j < a := by omega
    have hcs : (c.set! j vec).size = c.size := by simp
    by_cases hLj : L[j]! = n
    · obtain ⟨k, hk⟩ := ih (j + 1) (c.set! j vec) (vec + 1) (by omega) (by omega) (by omega)
      have hb : (L[j]! == n) = true := by simpa using hLj
      refine ⟨k + 4, fun fuel => ?_⟩
      rw [show fuel + (k + 4) = fuel + k + 1 + 1 + 1 + 1 by omega]
      simp only [run_step_succ, step, bb9, slt_ofNat32 j a (by omega) ha, hja, decide_true,
        ↓reduceIte, run_pure, bb11, run_bind,
        gep_len hlb hol hll hne c j (by omega) (by omega),
        load_len hlb hol hll hne c j (by omega),
        byte_eq _ n (hL j hja) hn, hb, bb17,
        gep_code hcb hcl c j (by omega) (by omega),
        store_code hcb hcl hcw c j vec (by omega) (by omega),
        run_add_nsw (by rw [saddOverflow_one vec (by omega)]; simp), ofNat_add_one32, bb22,
        run_add_nsw (by rw [saddOverflow_one j (by omega)]; simp)]
      rw [hk fuel]
      simp [innerFold, List.range'_succ, assignStep, hLj]
    · obtain ⟨k, hk⟩ := ih (j + 1) c vec (by omega) hc (by omega)
      refine ⟨k + 3, fun fuel => ?_⟩
      rw [show fuel + (k + 3) = fuel + k + 1 + 1 + 1 by omega]
      have hne' : (L[j]! == n) = false := by simpa using hLj
      simp only [run_step_succ, step, bb9, slt_ofNat32 j a (by omega) ha, hja, decide_true,
        ↓reduceIte, run_pure, bb11, run_bind,
        gep_len hlb hol hll hne c j (by omega) (by omega),
        load_len hlb hol hll hne c j (by omega),
        byte_eq _ n (hL j hja) hn, hne', Bool.false_eq_true, bb22,
        run_add_nsw (by rw [saddOverflow_one j (by omega)]; simp), ofNat_add_one32]
      rw [hk fuel]
      simp [innerFold, List.range'_succ, assignStep, hLj]

theorem zero32 : (0 : BitVec 32) = BitVec.ofNat 32 0 := rfl

/-- The outer loop: from its head `bb7` with `n` and `vec`, the run reaches the return block
`bb28` with the codes of `outerFold`, having spent `k` blocks. `vec` stays below `2 ^ 31`: it at
most doubles, plus `a`, per length, which the bound `(vec + 2 * a) * 2 ^ s ≤ a * 2 ^ 22` carries
(with `a ≤ 258`, `a * 2 ^ 22 < 2 ^ 31`). -/
theorem outer (hcb : cb < base.size) (hcl : oc.live = true) (hcw : oc.writable = true)
    (hlb : base[lb]? = some ol) (hol : ol.bytes = enc8 L) (hll : ol.live = true) (hne : lb ≠ cb)
    (a mx : Nat) (ha : a ≤ 258) (hmx : mx ≤ 20) (hL : ∀ i < a, L[i]! < 256) (haL : a ≤ L.size) :
    ∀ s n (c : Array Nat) (vec : Nat), n + s = mx + 1 → a ≤ c.size →
      (vec + 2 * a) * 2 ^ s ≤ a * 2 ^ 22 →
    ∃ k, ∀ fuel,
      (Step.run (step E) (fuel + k) (.bb7 (BitVec.ofNat 32 n) (BitVec.ofNat 32 vec) (.mem cb 0)
          (.mem lb 0) (BitVec.ofNat 32 mx) (BitVec.ofNat 32 a))).run (mk base cb oc c) =
      (Step.run (step E) fuel .bb28).run (mk base cb oc (outerFold L a n s (c, vec)).1) := by
  have h22 : a * 2 ^ 22 < 2 ^ 31 := by
    have : a * 2 ^ 22 ≤ 258 * 2 ^ 22 := Nat.mul_le_mul_right _ ha
    omega
  intro s
  induction s with
  | zero =>
    intro n c vec hn _ _
    refine ⟨1, fun fuel => ?_⟩
    rw [run_step_succ]
    simp only [step, bb7, sle_ofNat32 n mx (by omega) (by omega), show ¬ n ≤ mx by omega,
      decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]
    rfl
  | succ s ih =>
    intro n c vec hn hc hb
    have hvb : vec + 2 * a ≤ a * 2 ^ 22 :=
      le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) hb
    obtain ⟨k1, hk1⟩ := inner E hcb hcl hcw hlb hol hll hne a n (BitVec.ofNat 32 mx) (by omega)
      (by omega) hL haL a 0 c vec (by omega) hc (by omega)
    have hv1 := innerFold_vec L n a 0 (c, vec)
    have hs1 := innerFold_size L n a 0 (c, vec)
    obtain ⟨k2, hk2⟩ := ih (n + 1) (innerFold L n 0 a (c, vec)).1
      ((innerFold L n 0 a (c, vec)).2 <<< 1) (by omega) (by simp only at hs1; omega) (by
        rw [Nat.shiftLeft_eq, pow_one, pow_succ] at *
        simp only at hv1
        nlinarith [Nat.two_pow_pos s])
    refine ⟨k2 + 1 + k1 + 1, fun fuel => ?_⟩
    rw [show fuel + (k2 + 1 + k1 + 1) = fuel + k2 + 1 + k1 + 1 by omega]
    rw [run_step_succ]
    simp only [step, bb7, sle_ofNat32 n mx (by omega) (by omega), show n ≤ mx by omega,
      decide_true, ↓reduceIte, run_pure, zero32]
    rw [hk1 (fuel + k2 + 1)]
    simp only [run_step_succ, step, bb24, run_bind,
      run_shl (show (1 : BitVec 32).toNat < 32 by decide),
      ofNat_shl_one32, run_add_nsw (by rw [saddOverflow_one n (by omega)]; simp),
      ofNat_add_one32, run_pure]
    rw [hk2 fuel]
    simp [outerFold, List.range'_succ]

theorem mk_self {m : Mem} {cb : Nat} {oc : Obj} {c : Array Nat} (h : m[cb]? = some oc)
    (hb : oc.bytes = enc32 c) : mk m cb oc c = m := by
  have hlt : cb < m.size := by
    rcases Nat.lt_or_ge cb m.size with h' | h'
    · exact h'
    · simp [Array.getElem?_eq_none h'] at h
  have : m[cb] = oc := by simpa [hlt] using h
  apply Array.ext
  · simp [mk]
  · intro i h1 h2
    simp only [mk, Array.set!]
    by_cases hi : cb = i
    · subst hi; simp [this, ← hb]
    · exact Array.getElem_setIfInBounds_ne _ hi

/-- **`BZ2_hbAssignCodes` refines the oracle's loops.** In any `Env`, called with `code` and
`length` pointing at the start of distinct live objects holding exactly an array of 32-bit and
one of 8-bit values (the code one writable), `alphaSize ≤ 258` (at most both arrays' sizes) and
`minLen ≤ maxLen ≤ 20`, the lifted C has no undefined behaviour and, given enough fuel, returns
with the code object holding the oracle loops' codes (`outerFold`, which is
`Oracle.Compress.Huffman.assignCodes`'s `assignLoop` run from the object's codes) and every
other object unchanged. -/
theorem hbAssignCodes_refines (E : Env) {m : Mem} {cb lb : Nat} {oc ol : Obj} {c L : Array Nat}
    (hc : m[cb]? = some oc) (hcb : oc.bytes = enc32 c) (hcl : oc.live = true)
    (hcw : oc.writable = true) (hl : m[lb]? = some ol) (hlb : ol.bytes = enc8 L)
    (hll : ol.live = true) (hne : lb ≠ cb)
    (a mn mx : Nat) (ha : a ≤ 258) (hmn : mn ≤ mx) (hmx : mx ≤ 20)
    (hL : ∀ i < a, L[i]! < 256) (haL : a ≤ L.size) (hac : a ≤ c.size) :
    ∃ k, ∀ fuel,
      (lifted E (fuel + k) (.mem cb 0) (.mem lb 0) (BitVec.ofNat 32 mn) (BitVec.ofNat 32 mx)
          (BitVec.ofNat 32 a)).run m =
        .ok ((), m.set! cb
          { oc with bytes := enc32 (outerFold L a mn (mx + 1 - mn) (c, 0)).1 }) := by
  have hcb' : cb < m.size := by
    rcases Nat.lt_or_ge cb m.size with h' | h'
    · exact h'
    · simp [Array.getElem?_eq_none h'] at hc
  obtain ⟨k, hk⟩ := outer E hcb' hcl hcw hl hlb hll hne a mx ha hmx hL haL (mx + 1 - mn) mn c 0
    (by omega) hac (by
      have : 2 ^ (mx + 1 - mn) ≤ 2 ^ 21 := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith)
  refine ⟨k + 1 + 1, fun fuel => ?_⟩
  rw [← mk_self hc hcb]
  rw [show fuel + (k + 1 + 1) = fuel + 1 + k + 1 by omega]
  simp only [lifted, run_step_succ, step, bb, run_pure, zero32]
  rw [hk (fuel + 1), run_step_succ]
  simp only [step, bb28, run_pure]
  simp [mk, Array.set!]

/-- **`BZ2_hbAssignCodes` is correct.** With the hypotheses of `hbAssignCodes_refines`, and
every one of the `alphaSize` lengths in `[minLen, maxLen]`: given enough fuel the lifted C
returns without undefined behaviour, having written to the code object only, and gives every
symbol the code `Oracle.Compress.Huffman.assignCodes` assigns it. -/
theorem hbAssignCodes_correct (E : Env) {m : Mem} {cb lb : Nat} {oc ol : Obj} {c L : Array Nat}
    (hc : m[cb]? = some oc) (hcb : oc.bytes = enc32 c) (hcl : oc.live = true)
    (hcw : oc.writable = true) (hl : m[lb]? = some ol) (hlb : ol.bytes = enc8 L)
    (hll : ol.live = true) (hne : lb ≠ cb)
    (a mn mx : Nat) (ha : a ≤ 258) (hmn : mn ≤ mx) (hmx : mx ≤ 20)
    (hL : ∀ i < a, L[i]! < 256) (haL : a ≤ L.size) (hac : a ≤ c.size)
    (hrange : ∀ i < a, mn ≤ L[i]! ∧ L[i]! ≤ mx) :
    ∃ k c', (∀ i < a, c'[i]! = (assignCodes (L.extract 0 a) mn mx)[i]!) ∧ ∀ fuel,
      (lifted E (fuel + k) (.mem cb 0) (.mem lb 0) (BitVec.ofNat 32 mn) (BitVec.ofNat 32 mx)
          (BitVec.ofNat 32 a)).run m = .ok ((), m.set! cb { oc with bytes := enc32 c' }) := by
  obtain ⟨k, hk⟩ := hbAssignCodes_refines E hc hcb hcl hcw hl hlb hll hne a mn mx ha hmn hmx hL
    haL hac
  exact ⟨k, _, outerFold_eq_assignCodes L c a mn mx hac haL hrange, hk⟩

end

end Bzip2.Bridge.Fn.BZ2_hbAssignCodes
