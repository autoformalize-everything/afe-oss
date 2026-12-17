import fn.BZ2_hbAssignCodes.Lifted
import fn.BZ2_hbAssignCodes.Spec
import Bzip2.Bridge.Proofs.Ops
import Bzip2.Proofs.Huffman.Codes

/-!
# `BZ2_hbAssignCodes`, lifted from C, computes the Oracle's codes

`Bzip2.Bridge.Fn.BZ2_hbAssignCodes.lifted` is `BZ2_hbAssignCodes` (`huffman.c:152-166`) as
`bridge/tools/lift_llvm.py` lifts it from Clang's LLVM IR: eight blocks, two loops. In any `Env`
(the function calls nothing and reads no global), for every call that meets `Hyps` (`Spec.lean`),
which `sendMTFValues`'s calls do (`compress.c:481-491`):

* `hbAssignCodes_refines` (L2): given enough fuel the run returns, with no undefined behaviour,
  having changed only the code object: slot `i` holds `Oracle.Compress.Huffman.assignCodes`'s
  code of symbol `i` for each `i < alphaSize` whose length is in `[minLen, maxLen]`, and every
  other byte is unchanged;
* `hbAssignCodes_correct` (L4): when every length is in `[minLen, maxLen]`, as when they are the
  least and the greatest length, which is how `sendMTFValues` computes them
  (`compress.c:482-487`), every slot holds the spec's code, `Spec.Huffman.code` (through
  `assignCodes_of_range` and `Proofs.Huffman.Codes.assignCodes_eq_spec`);
* `entry_spec`: with at least `fuelBound` fuel, `entry` meets `Spec`, what a caller may assume.

The arrays are anywhere inside any objects, as in `sendMTFValues`, which passes two rows of
`EState` (`&(s->code[t][0])`, `&(s->len[t][0])`, `compress.c:490-491`): `code` at byte `co` of
object `cb`, `length` at byte `lo` of object `lb`, possibly the same object, the two ranges
disjoint. The code array's old contents do not matter: the C never reads them.

The proof follows the IR's loops against the Oracle's own loop state: `inner` takes the inner
loop's head `bb9` to its exit `bb24` by induction on the symbols left, `outer` takes `bb7` to the
return block by induction on the lengths left. The loop state is `assignLoop`'s (codes `c`, from
`Array.replicate alphaSize 0`, and `vec`), and the code object is always its old bytes with the
slots written so far (`wr`) holding `c` (`putSlots`). Each lemma says "there is a `k`, at most
a bound, such that, for every `fuel`, running from the head with `fuel + k` is running from the
exit with `fuel`", which composes. `vec` is kept below `2 ^ 31` by
`(vec + 2 * a) * 2 ^ s ≤ a * 2 ^ 22`.
-/

namespace Bzip2.Bridge.Fn.BZ2_hbAssignCodes

open Bzip2.Bridge
open Bzip2.Proofs.Huffman.Codes (assignStep assignLoop assignCodes_eq_loop assignCodes_eq_spec)
open Bzip2.Proofs.Huffman.DecodeTables (foldl_min_le le_foldl_max)
open Bzip2.Oracle.Compress.Huffman (assignCodes)

/-! ## `BitVec` facts, as `Nat` facts -/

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

theorem zero32 : (0 : BitVec 32) = BitVec.ofNat 32 0 := rfl

/-! ## The Oracle's loops -/

/-- The inner loop of `BZ2_hbAssignCodes` over the symbols `j ..< j + r`, for length `n`, as
the Oracle's step (`assignStep`) folds it: the codes and `vec`. -/
def innerFold (L : Array Nat) (n j r : Nat) (b : Array Nat × Nat) : Array Nat × Nat :=
  (List.range' j r).foldl (assignStep L n) b

/-- The outer loop over the lengths `n ..< n + s`, `a` symbols each: the Oracle's `assignLoop`,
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

/-- From the Oracle's own start, the outer loop is the Oracle's: `assignLoop`. -/
theorem outerFold_eq_assignLoop (L : Array Nat) (mn mx : Nat) :
    outerFold L L.size mn (mx + 1 - mn) (Array.replicate L.size 0, 0) = assignLoop L mn mx := by
  unfold assignLoop outerFold innerFold
  rfl

/-- An inner loop that finds no symbol of length `n` changes nothing. -/
theorem innerFold_skip (L : Array Nat) (n : Nat) :
    ∀ r j (b : Array Nat × Nat), (∀ i, j ≤ i → i < j + r → L[i]! ≠ n) →
      innerFold L n j r b = b := by
  intro r
  induction r with
  | zero => intro j b _; rfl
  | succ r ih =>
    intro j b h
    simp only [innerFold, List.range'_succ, List.foldl_cons] at ih ⊢
    rw [show assignStep L n b j = b by simp [assignStep, h j le_rfl (by omega)]]
    exact ih _ _ (fun i h1 h2 => h i (by omega) (by omega))

/-- The outer loop over `[n, n + s + t)` is the loop over `[n, n + s)`, then over
`[n + s, n + s + t)`. -/
theorem outerFold_append (L : Array Nat) (a n s t : Nat) (b : Array Nat × Nat) :
    outerFold L a n (s + t) b = outerFold L a (n + s) t (outerFold L a n s b) := by
  unfold outerFold
  rw [← List.range'_append, List.foldl_append, Nat.one_mul]

/-- No symbol has a length in `[n, n + s)`: the outer loop leaves the codes as they are. -/
theorem outerFold_skip (L : Array Nat) (a : Nat) :
    ∀ s n (c : Array Nat) (v : Nat), (∀ i < a, ¬ (n ≤ L[i]! ∧ L[i]! < n + s)) →
      (outerFold L a n s (c, v)).1 = c ∧ (v = 0 → (outerFold L a n s (c, v)).2 = 0) := by
  intro s
  induction s with
  | zero => intro n c v _; exact ⟨rfl, id⟩
  | succ s ih =>
    intro n c v h
    have hi : innerFold L n 0 a (c, v) = (c, v) :=
      innerFold_skip L n a 0 (c, v) (fun i _ h2 hl => h i (by omega) ⟨by omega, by omega⟩)
    simp only [outerFold, List.range'_succ, List.foldl_cons] at ih ⊢
    rw [hi]
    obtain ⟨h1, h2⟩ := ih (n + 1) c (v <<< 1) (fun i hi' hl => h i hi' ⟨by omega, by omega⟩)
    exact ⟨h1, fun hv => h2 (by subst hv; rfl)⟩

/-- With every length in `[mn, mx]`, `assignCodes` from `mn` to `mx` is `assignCodes` from the
least to the greatest length: the lengths outside find no symbol, and before the least one
`vec` stays `0`. -/
theorem assignCodes_of_range (L : Array Nat) (mn mx : Nat) (hmx : mx < 32)
    (hrange : ∀ i < L.size, mn ≤ L[i]! ∧ L[i]! ≤ mx) :
    assignCodes L mn mx = assignCodes L (L.foldl min 32) (L.foldl max 0) := by
  rw [assignCodes_eq_loop, assignCodes_eq_loop, ← outerFold_eq_assignLoop,
    ← outerFold_eq_assignLoop]
  have hmem : ∀ i < L.size, L[i]! ∈ L.toList := by
    intro i hi
    rw [getElem!_pos L i hi]
    exact Array.getElem_mem_toList hi
  have hlo : ∀ i < L.size, L.foldl min 32 ≤ L[i]! := by
    intro i hi
    have := (foldl_min_le L.toList 32).2.1 _ (hmem i hi)
    rwa [Array.foldl_toList] at this
  have hhi : ∀ i < L.size, L[i]! ≤ L.foldl max 0 := by
    intro i hi
    have := (le_foldl_max L.toList 0).2.1 _ (hmem i hi)
    rwa [Array.foldl_toList] at this
  rcases Nat.eq_zero_or_pos L.size with h0 | hpos
  · rw [(outerFold_skip L L.size _ mn _ 0 (by omega)).1,
      (outerFold_skip L L.size _ (L.foldl min 32) _ 0 (by omega)).1]
  · have h0 := hrange 0 hpos
    set amin := L.foldl min 32 with hamin
    set amax := L.foldl max 0 with hamax
    have hmin_in : mn ≤ amin := by
      rcases (foldl_min_le L.toList 32).2.2 with e | e
      · rw [Array.foldl_toList] at e; omega
      · rw [Array.foldl_toList] at e
        obtain ⟨i, hi, hx⟩ := List.getElem_of_mem e
        have hi' : i < L.size := by simpa using hi
        have := (hrange i hi').1
        rw [getElem!_pos L i hi'] at this
        simp only [Array.getElem_toList] at hx
        omega
    have hmax_in : amax ≤ mx := by
      rcases (le_foldl_max L.toList 0).2.2 with e | e
      · rw [Array.foldl_toList] at e; omega
      · rw [Array.foldl_toList] at e
        obtain ⟨i, hi, hx⟩ := List.getElem_of_mem e
        have hi' : i < L.size := by simpa using hi
        have := (hrange i hi').2
        rw [getElem!_pos L i hi'] at this
        simp only [Array.getElem_toList] at hx
        omega
    have hle : amin ≤ amax := le_trans (hlo 0 hpos) (hhi 0 hpos)
    -- the lengths below the least: nothing
    rw [show mx + 1 - mn = (amin - mn) + (mx + 1 - amin) by omega, outerFold_append,
      show mn + (amin - mn) = amin by omega]
    have hlead := outerFold_skip L L.size (amin - mn) mn (Array.replicate L.size 0) 0
      (fun i hi h => by have := hlo i hi; omega)
    have hlead' : outerFold L L.size mn (amin - mn) (Array.replicate L.size 0, 0) =
        (Array.replicate L.size 0, 0) := Prod.ext hlead.1 (hlead.2 rfl)
    rw [hlead']
    -- the lengths above the greatest: nothing
    rw [show mx + 1 - amin = (amax + 1 - amin) + (mx - amax) by omega, outerFold_append,
      show amin + (amax + 1 - amin) = amax + 1 by omega]
    exact (outerFold_skip L L.size (mx - amax) (amax + 1) _ _
      (fun i hi h => by have := hhi i hi; omega)).1

/-! ## The slots written -/

/-- Storing `x` in slot `j` of `putSlots` writes that slot. -/
theorem putSlots_store (bs : Array Byte) (o n : Nat) (w : Nat → Bool) (v : Nat → Nat)
    (j x : Nat) (hj : j < n) :
    writeBytes (putSlots bs o n w v) (o + 4 * j) (encode 32 (BitVec.ofNat 32 x)) =
      putSlots bs o n (fun i => i == j || w i) (fun i => if i = j then x else v i) := by
  rw [encode32, writeBytes_four]
  apply ext!
  · simp
  · intro p hp
    have hp' : p < bs.size := by simpa using hp
    have hs0 : p < (putSlots bs o n w v).size := by simpa using hp'
    rw [get!_set! _ _ p _ (by simpa using hs0), get!_set! _ _ p _ (by simpa using hs0),
      get!_set! _ _ p _ (by simpa using hs0), get!_set! _ _ p _ hs0,
      putSlots_get bs o n w v p hp', putSlots_get bs o n _ _ p hp']
    by_cases hs : o + 4 * j ≤ p ∧ p < o + 4 * j + 4
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 4 ∧ p = o + 4 * j + k :=
        ⟨p - (o + 4 * j), by omega, by omega⟩
      have h1 : (o + 4 * j + k - o) / 4 = j := by omega
      have h2 : (o + 4 * j + k - o) % 4 = k := by omega
      have hc : o ≤ o + 4 * j + k ∧ o + 4 * j + k < o + 4 * n ∧
          ((o + 4 * j + k - o) / 4 == j || w ((o + 4 * j + k - o) / 4)) = true :=
        ⟨by omega, by omega, by simp [h1]⟩
      rw [ite_pos hc, h1, h2]
      interval_cases k <;> simp
    · rw [ite_neg (by omega), ite_neg (by omega), ite_neg (by omega), ite_neg (by omega)]
      by_cases hop : o ≤ p
      · have hne : (p - o) / 4 ≠ j := by omega
        simp [hne]
      · simp [hop]

/-- `putSlots` depends only on which of the `n` slots are written, and on their values. -/
theorem putSlots_congr (bs : Array Byte) (o n : Nat) {w w' : Nat → Bool} {v v' : Nat → Nat}
    (hw : ∀ i < n, w i = w' i) (hv : ∀ i < n, w i = true → v i = v' i) :
    putSlots bs o n w v = putSlots bs o n w' v' := by
  apply ext!
  · simp
  · intro p hp
    have hp' : p < bs.size := by simpa using hp
    rw [putSlots_get _ _ _ _ _ _ hp', putSlots_get _ _ _ _ _ _ hp']
    by_cases h : o ≤ p ∧ p < o + 4 * n
    · have hi : (p - o) / 4 < n := by omega
      have e := hw _ hi
      by_cases hwp : w ((p - o) / 4) = true
      · have hwp' : w' ((p - o) / 4) = true := by rw [← e]; exact hwp
        rw [ite_pos ⟨h.1, h.2, hwp⟩, ite_pos ⟨h.1, h.2, hwp'⟩, hv _ hi hwp]
      · have hwp' : ¬ w' ((p - o) / 4) = true := by rw [← e]; exact hwp
        rw [ite_neg (fun h' => hwp h'.2.2), ite_neg (fun h' => hwp' h'.2.2)]
    · rw [ite_neg (fun h' => h ⟨h'.1, h'.2.1⟩), ite_neg (fun h' => h ⟨h'.1, h'.2.1⟩)]

/-- No slot written: the bytes as they were. -/
theorem putSlots_none (bs : Array Byte) (o n : Nat) {w : Nat → Bool} (v : Nat → Nat)
    (hw : ∀ i < n, w i = false) : putSlots bs o n w v = bs := by
  apply ext!
  · simp
  · intro p hp
    have hp' : p < bs.size := by simpa using hp
    rw [putSlots_get _ _ _ _ _ _ hp', ite_neg]
    rintro ⟨_, h2, h3⟩
    rw [hw _ (by omega)] at h3
    exact Bool.false_ne_true h3

/-- The slots written when the outer loop is at length `n` and the inner loop at symbol `j`:
those of the symbols whose length is in `[mn, n)`, and those below `j` whose length is `n`. -/
def wr (L : Array Nat) (mn n j : Nat) (i : Nat) : Bool :=
  decide (mn ≤ L[i]! ∧ (L[i]! < n ∨ (L[i]! = n ∧ i < j)))

/-! ## The memory -/

section
variable {m : Mem} {cb co lb lo : Nat} {oc ol : Obj} {L : Array Nat} {mn mx : Nat}

/-- The memory `m` with the code object `cb` holding the bytes `B`. -/
def mk (m : Mem) (cb : Nat) (oc : Obj) (B : Array Byte) : Mem := m.set! cb { oc with bytes := B }

theorem lt_size_of_get? {α : Type} {a : Array α} {i : Nat} {x : α} (h : a[i]? = some x) :
    i < a.size := by
  rcases Nat.lt_or_ge i a.size with h' | h'
  · exact h'
  · simp [Array.getElem?_eq_none h'] at h

theorem get!_of_get? {α : Type} [Inhabited α] {a : Array α} {i : Nat} {x : α}
    (h : a[i]? = some x) : i < a.size ∧ a[i]! = x := by
  have hi := lt_size_of_get? h
  refine ⟨hi, ?_⟩
  rw [getElem!_pos a i hi]
  rw [Array.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

theorem mk_cb (hcb : cb < m.size) (B : Array Byte) :
    (mk m cb oc B)[cb]? = some { oc with bytes := B } := by
  simp [mk, Array.set!, hcb]

theorem mk_ne {b : Nat} (hne : b ≠ cb) (B : Array Byte) : (mk m cb oc B)[b]? = m[b]? := by
  simp [mk, Array.set!, Ne.symm hne]

theorem mk_set (B B' : Array Byte) :
    (mk m cb oc B).set! cb { { oc with bytes := B } with bytes := B' } = mk m cb oc B' := by
  simp [mk, Array.set!]

theorem mk_self (h : m[cb]? = some oc) : mk m cb oc oc.bytes = m := by
  have hlt := lt_size_of_get? h
  have : m[cb] = oc := by simpa [hlt] using h
  apply Array.ext
  · simp [mk]
  · intro i h1 h2
    simp only [mk, Array.set!]
    by_cases hi : cb = i
    · subst hi; simp [this]
    · exact Array.getElem_setIfInBounds_ne _ hi

/-- The object `length` points into, in the memory with the code object holding slots over its
old bytes: live, with the lengths at `lo`. When it is the code object itself, the slots do not
reach the lengths (`Hyps.disjoint`). -/
theorem len_at (h : Hyps m cb co lb lo oc ol L mn mx) (w : Nat → Bool) (v : Nat → Nat) :
    ∃ o', (mk m cb oc (putSlots oc.bytes co L.size w v))[lb]? = some o' ∧ o'.live = true ∧
      ∀ i < L.size, lo + i < o'.bytes.size ∧ o'.bytes[lo + i]! = .val (BitVec.ofNat 8 L[i]!) := by
  by_cases hlc : lb = cb
  · have hol : ol = oc := by
      have := h.len_obj; rw [hlc, h.code_obj] at this; exact (Option.some.inj this).symm
    refine ⟨{ oc with bytes := putSlots oc.bytes co L.size w v },
      by rw [hlc]; exact mk_cb (lt_size_of_get? h.code_obj) _, h.code_live, fun i hi => ?_⟩
    obtain ⟨h1, h2⟩ := get!_of_get? (h.len_bytes i hi)
    rw [hol] at h1 h2
    have hd := h.disjoint hlc
    refine ⟨by simpa using h1, ?_⟩
    simp only
    rw [putSlots_get_of_not _ _ _ _ _ _ (fun ⟨h3, h4, _⟩ => by omega), h2]
  · exact ⟨ol, by rw [mk_ne hlc]; exact h.len_obj, h.len_live,
      fun i hi => get!_of_get? (h.len_bytes i hi)⟩

/-! ### The operations, specialised -/

theorem gep_len (h : Hyps m cb co lb lo oc ol L mn mx) (w : Nat → Bool) (v : Nat → Nat) (j : Nat)
    (hj : j < L.size) :
    (gep (.mem lb lo) [((BitVec.ofNat 32 j).signExtend 64).toInt]).run
        (mk m cb oc (putSlots oc.bytes co L.size w v)) =
      .ok (.mem lb ((lo + j : Nat) : Int), mk m cb oc (putSlots oc.bytes co L.size w v)) := by
  obtain ⟨o', ho, hl, hb⟩ := len_at h w v
  have := (hb j hj).1
  have h31 : j < 2 ^ 31 := by have := h.alpha_le; omega
  rw [run_gep ho hl (by simp [inbounds, toInt_signExtend_ofNat32 j h31]; omega)]
  simp [toInt_signExtend_ofNat32 j h31]

theorem load_len (h : Hyps m cb co lb lo oc ol L mn mx) (w : Nat → Bool) (v : Nat → Nat) (j : Nat)
    (hj : j < L.size) :
    (load 8 (.mem lb ((lo + j : Nat) : Int)) 1).run (mk m cb oc (putSlots oc.bytes co L.size w v)) =
      .ok (BitVec.ofNat 8 L[j]!, mk m cb oc (putSlots oc.bytes co L.size w v)) := by
  obtain ⟨o', ho, hl, hb⟩ := len_at h w v
  obtain ⟨h1, h2⟩ := hb j hj
  apply run_load ho hl (by omega) (by simp; omega) (by simp)
  rw [show ((lo + j : Nat) : Int).toNat = lo + j by omega, readBytes_one _ _ h1, h2]
  have key : BitVec.ofNat 8 (L[j]! % 256) = BitVec.ofNat 8 L[j]! := by
    apply BitVec.eq_of_toNat_eq; simp
  simp [decode, decodeNat, key]

theorem gep_code (h : Hyps m cb co lb lo oc ol L mn mx) (w : Nat → Bool) (v : Nat → Nat) (j : Nat)
    (hj : j ≤ L.size) :
    (gep (.mem cb co) [((BitVec.ofNat 32 j).signExtend 64).toInt * 4]).run
        (mk m cb oc (putSlots oc.bytes co L.size w v)) =
      .ok (.mem cb ((co + 4 * j : Nat) : Int), mk m cb oc (putSlots oc.bytes co L.size w v)) := by
  have h31 : j < 2 ^ 31 := by have := h.alpha_le; omega
  have := h.code_size
  rw [run_gep (mk_cb (lt_size_of_get? h.code_obj) (putSlots oc.bytes co L.size w v)) h.code_live
    (by simp [inbounds, toInt_signExtend_ofNat32 j h31]; omega)]
  simp [toInt_signExtend_ofNat32 j h31]
  omega

theorem store_code (h : Hyps m cb co lb lo oc ol L mn mx) (w : Nat → Bool) (v : Nat → Nat)
    (j x : Nat) (hj : j < L.size) :
    (store (Bits.ofBitVec (BitVec.ofNat 32 x)) (.mem cb ((co + 4 * j : Nat) : Int)) 4).run
        (mk m cb oc (putSlots oc.bytes co L.size w v)) =
      .ok ((), mk m cb oc (putSlots oc.bytes co L.size (fun i => i == j || w i)
        (fun i => if i = j then x else v i))) := by
  have := h.code_size
  have := h.code_align
  rw [run_store (mk_cb (lt_size_of_get? h.code_obj) (putSlots oc.bytes co L.size w v))
    h.code_live h.code_writable (by omega) (by simp; omega) (by omega)]
  rw [show ((co + 4 * j : Nat) : Int).toNat = co + 4 * j by omega, mk_set,
    putSlots_store _ _ _ _ _ _ _ hj]

/-! ## The loops -/

variable (E : Env)

/-- The inner loop: from its head `bb9` with `vec` and `i = j`, the run reaches `bb24` (the
loop's exit) with the codes and `vec` of `innerFold`, the symbols `j ..< alphaSize` of length
`n` now written too, having spent at most `4 * r + 1` blocks. -/
theorem inner (h : Hyps m cb co lb lo oc ol L mn mx) (n : Nat) (hmn : mn ≤ n) (hn : n < 2 ^ 31)
    (arg5 : BitVec 32) :
    ∀ r j (c : Array Nat) (vec : Nat), j + r = L.size → c.size = L.size → vec + r < 2 ^ 31 →
    ∃ k, k ≤ 4 * r + 1 ∧ ∀ fuel,
      (Step.run (step E) (fuel + k) (.bb9 (BitVec.ofNat 32 vec) (BitVec.ofNat 32 j) (.mem cb co)
          (.mem lb lo) arg5 (BitVec.ofNat 32 L.size) (BitVec.ofNat 32 n))).run
        (mk m cb oc (putSlots oc.bytes co L.size (wr L mn n j) (fun i => c[i]!))) =
      (Step.run (step E) fuel (.bb24 (.mem cb co) (.mem lb lo) arg5 (BitVec.ofNat 32 L.size)
          (BitVec.ofNat 32 n) (BitVec.ofNat 32 (innerFold L n j r (c, vec)).2))).run
        (mk m cb oc (putSlots oc.bytes co L.size (wr L mn n L.size)
          (fun i => (innerFold L n j r (c, vec)).1[i]!))) := by
  have ha : L.size < 2 ^ 31 := by have := h.alpha_le; omega
  intro r
  induction r with
  | zero =>
    intro j c vec hj _ _
    have hj' : j = L.size := by omega
    subst hj'
    refine ⟨1, le_refl _, fun fuel => ?_⟩
    rw [run_step_succ]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, run_bind, step, bb9, slt_ofNat32 L.size L.size ha ha, lt_irrefl, decide_false,
      Bool.false_eq_true, ↓reduceIte, run_pure]
    rfl
  | succ r ih =>
    intro j c vec hj hc hv
    have hja : j < L.size := by omega
    have hcs : (c.set! j vec).size = L.size := by simp [hc]
    by_cases hLj : L[j]! = n
    · obtain ⟨k, hk, hkf⟩ := ih (j + 1) (c.set! j vec) (vec + 1) (by omega) hcs (by omega)
      have hb : (L[j]! == n) = true := by simpa using hLj
      have hmem : putSlots oc.bytes co L.size (fun i => i == j || wr L mn n j i)
          (fun i => if i = j then vec else c[i]!) =
          putSlots oc.bytes co L.size (wr L mn n (j + 1)) (fun i => (c.set! j vec)[i]!) := by
        apply putSlots_congr
        · intro i _
          by_cases hij : i = j
          · subst hij; simp [wr, hLj, hmn]
          · rw [show (i == j) = false by simp [hij], Bool.false_or]
            exact decide_eq_decide.mpr (by omega)
        · intro i hi _
          rw [get!_set! _ _ _ _ (by omega)]
          by_cases hij : i = j
          · subst hij; simp
          · rw [ite_neg hij, ite_neg (Ne.symm hij)]
      refine ⟨k + 4, by omega, fun fuel => ?_⟩
      rw [show fuel + (k + 4) = fuel + k + 1 + 1 + 1 + 1 by omega]
      simp only [bits_simp, Bits.run_branch, Bits.run_index, run_bind, run_step_succ, step, bb9, slt_ofNat32 j L.size (by omega) ha, hja, decide_true,
        ↓reduceIte, run_pure, bb11, run_bind,
        gep_len h _ _ j hja, load_len h _ _ j hja,
        byte_eq _ n (h.len_lt j hja) hn, hb, bb17,
        gep_code h _ _ j (by omega), store_code h _ _ j vec hja, hmem,
        run_add_nsw (by rw [saddOverflow_one vec (by omega)]; simp), ofNat_add_one32, bb22,
        run_add_nsw (by rw [saddOverflow_one j (by omega)]; simp)]
      rw [hkf fuel]
      simp [innerFold, List.range'_succ, assignStep, hLj]
    · obtain ⟨k, hk, hkf⟩ := ih (j + 1) c vec (by omega) hc (by omega)
      have hne' : (L[j]! == n) = false := by simpa using hLj
      have hw : wr L mn n j = wr L mn n (j + 1) := by
        funext i
        apply decide_eq_decide.mpr
        by_cases hij : i = j
        · subst hij; simp [hLj]
        · omega
      refine ⟨k + 3, by omega, fun fuel => ?_⟩
      rw [show fuel + (k + 3) = fuel + k + 1 + 1 + 1 by omega]
      simp only [bits_simp, Bits.run_branch, Bits.run_index, run_bind, run_step_succ, step, bb9, slt_ofNat32 j L.size (by omega) ha, hja, decide_true,
        ↓reduceIte, run_pure, bb11, run_bind,
        gep_len h _ _ j hja, load_len h _ _ j hja,
        byte_eq _ n (h.len_lt j hja) hn, hne', Bool.false_eq_true, bb22,
        run_add_nsw (by rw [saddOverflow_one j (by omega)]; simp), ofNat_add_one32]
      rw [hw, hkf fuel]
      simp [innerFold, List.range'_succ, assignStep, hLj]

/-- The outer loop: from its head `bb7` with `n` and `vec`, the run reaches the return block
`bb28` with the codes of `outerFold`, every symbol of length in `[mn, mx]` written, having spent
at most `s * (4 * alphaSize + 3) + 1` blocks. `vec` stays below `2 ^ 31`: it at most doubles,
plus `alphaSize`, per length, which the bound `(vec + 2 * a) * 2 ^ s ≤ a * 2 ^ 22` carries (with
`a ≤ 258`, `a * 2 ^ 22 < 2 ^ 31`). -/
theorem outer (h : Hyps m cb co lb lo oc ol L mn mx) :
    ∀ s n (c : Array Nat) (vec : Nat), n + s = mx + 1 → mn ≤ n → c.size = L.size →
      (vec + 2 * L.size) * 2 ^ s ≤ L.size * 2 ^ 22 →
    ∃ k, k ≤ s * (4 * L.size + 3) + 1 ∧ ∀ fuel,
      (Step.run (step E) (fuel + k) (.bb7 (BitVec.ofNat 32 n) (BitVec.ofNat 32 vec) (.mem cb co)
          (.mem lb lo) (BitVec.ofNat 32 mx) (BitVec.ofNat 32 L.size))).run
        (mk m cb oc (putSlots oc.bytes co L.size (wr L mn n 0) (fun i => c[i]!))) =
      (Step.run (step E) fuel .bb28).run
        (mk m cb oc (putSlots oc.bytes co L.size (wr L mn (mx + 1) 0)
          (fun i => (outerFold L L.size n s (c, vec)).1[i]!))) := by
  have hmx := h.max_le
  have h22 : L.size * 2 ^ 22 < 2 ^ 31 := by
    have : L.size * 2 ^ 22 ≤ 258 * 2 ^ 22 := Nat.mul_le_mul_right _ h.alpha_le
    omega
  intro s
  induction s with
  | zero =>
    intro n c vec hn _ _ _
    have hn' : n = mx + 1 := by omega
    subst hn'
    refine ⟨1, by omega, fun fuel => ?_⟩
    rw [run_step_succ]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, run_bind, step, bb7, sle_ofNat32 (mx + 1) mx (by omega) (by omega),
      show ¬ mx + 1 ≤ mx by omega, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]
    rfl
  | succ s ih =>
    intro n c vec hn hmn hc hb
    have hvb : vec + 2 * L.size ≤ L.size * 2 ^ 22 :=
      le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) hb
    obtain ⟨k1, hk1, hkf1⟩ := inner E h n hmn (by omega) (BitVec.ofNat 32 mx) L.size 0 c vec
      (by omega) hc (by omega)
    have hv1 := innerFold_vec L n L.size 0 (c, vec)
    have hs1 := innerFold_size L n L.size 0 (c, vec)
    obtain ⟨k2, hk2, hkf2⟩ := ih (n + 1) (innerFold L n 0 L.size (c, vec)).1
      ((innerFold L n 0 L.size (c, vec)).2 <<< 1) (by omega) (by omega)
      (by simp only at hs1; omega) (by
        rw [Nat.shiftLeft_eq, pow_one, pow_succ] at *
        simp only at hv1
        nlinarith [Nat.two_pow_pos s])
    have hw : putSlots oc.bytes co L.size (wr L mn n L.size)
        (fun i => (innerFold L n 0 L.size (c, vec)).1[i]!) =
        putSlots oc.bytes co L.size (wr L mn (n + 1) 0)
        (fun i => (innerFold L n 0 L.size (c, vec)).1[i]!) := by
      apply putSlots_congr
      · intro i hi
        exact decide_eq_decide.mpr (by omega)
      · intro i _ _; rfl
    refine ⟨k2 + 1 + k1 + 1, ?_, fun fuel => ?_⟩
    · have : (s + 1) * (4 * L.size + 3) + 1 = s * (4 * L.size + 3) + 1 + 1 + (4 * L.size + 1) + 1 :=
        by ring
      omega
    rw [show fuel + (k2 + 1 + k1 + 1) = fuel + k2 + 1 + k1 + 1 by omega]
    rw [run_step_succ]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, run_bind, step, bb7, sle_ofNat32 n mx (by omega) (by omega), show n ≤ mx by omega,
      decide_true, ↓reduceIte, run_pure, zero32]
    rw [hkf1 (fuel + k2 + 1)]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, run_bind, run_step_succ, step, bb24, run_bind,
      run_shl (show (1 : BitVec 32).toNat < 32 by decide),
      ofNat_shl_one32, run_add_nsw (by rw [saddOverflow_one n (by omega)]; simp),
      ofNat_add_one32, run_pure]
    rw [hw, hkf2 fuel]
    simp [outerFold, List.range'_succ]

/-! ## The function -/

/-- Enough fuel for every call that meets `Hyps`: `3 + 21 * (4 * 258 + 3)` blocks. -/
def fuelBound : Nat := 21738

/-- The run, with a bound on the fuel it needs. -/
theorem run_bounded (h : Hyps m cb co lb lo oc ol L mn mx) :
    ∃ k, k ≤ fuelBound ∧ ∀ fuel,
      (lifted E (fuel + k) (.mem cb co) (.mem lb lo) (BitVec.ofNat 32 mn) (BitVec.ofNat 32 mx)
          (BitVec.ofNat 32 L.size)).run m =
        .ok ((), m.set! cb { oc with bytes := (putSlots oc.bytes co L.size
          (fun i => decide (mn ≤ L[i]! ∧ L[i]! ≤ mx)) (fun i => (assignCodes L mn mx)[i]!)) }) := by
  have hmx := h.max_le
  have hmn := h.min_lt
  have hcl := lt_size_of_get? h.code_obj
  by_cases hle : mn ≤ mx
  · obtain ⟨k, hk, hkf⟩ := outer E h (mx + 1 - mn) mn (Array.replicate L.size 0) 0 (by omega)
      le_rfl (by simp) (by
        have : 2 ^ (mx + 1 - mn) ≤ 2 ^ 21 := Nat.pow_le_pow_right (by norm_num) (by omega)
        nlinarith)
    refine ⟨k + 1 + 1, ?_, fun fuel => ?_⟩
    · have h1 : (mx + 1 - mn) * (4 * L.size + 3) ≤ 21 * (4 * 258 + 3) :=
        Nat.mul_le_mul (by omega) (by have := h.alpha_le; omega)
      unfold fuelBound
      omega
    have hstart : putSlots oc.bytes co L.size (wr L mn mn 0)
        (fun i => (Array.replicate L.size 0)[i]!) = oc.bytes := by
      apply putSlots_none
      intro i _
      simp only [wr, decide_eq_false_iff_not]
      omega
    have hend : putSlots oc.bytes co L.size (wr L mn (mx + 1) 0)
        (fun i => (outerFold L L.size mn (mx + 1 - mn) (Array.replicate L.size 0, 0)).1[i]!) =
        putSlots oc.bytes co L.size (fun i => decide (mn ≤ L[i]! ∧ L[i]! ≤ mx))
          (fun i => (assignCodes L mn mx)[i]!) := by
      apply putSlots_congr
      · intro i _
        exact decide_eq_decide.mpr (by omega)
      · intro i _ _
        rw [outerFold_eq_assignLoop, assignCodes_eq_loop]
    conv_lhs => rw [← mk_self h.code_obj, ← hstart]
    rw [show fuel + (k + 1 + 1) = fuel + 1 + k + 1 by omega]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, run_bind, lifted, run_step_succ, step, bb, run_pure, zero32]
    rw [hkf (fuel + 1), run_step_succ]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, run_bind, step, bb28, run_pure, hend]
    simp [mk, Array.set!]
  · refine ⟨3, by unfold fuelBound; omega, fun fuel => ?_⟩
    have hnone : putSlots oc.bytes co L.size (fun i => decide (mn ≤ L[i]! ∧ L[i]! ≤ mx))
        (fun i => (assignCodes L mn mx)[i]!) = oc.bytes := by
      apply putSlots_none
      intro i _
      simp only [decide_eq_false_iff_not]
      omega
    rw [hnone]
    rw [show fuel + 3 = fuel + 1 + 1 + 1 by omega]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, run_bind, lifted, run_step_succ, step, bb, run_pure, zero32, bb7,
      sle_ofNat32 mn mx hmn (by omega), hle, decide_false, Bool.false_eq_true, ↓reduceIte,
      bb28]
    have := mk_self (m := m) (cb := cb) (oc := oc) h.code_obj
    simp only [mk] at this
    rw [this]

/-- **`BZ2_hbAssignCodes` refines the Oracle.** In any `Env`, for every call that meets `Hyps`
(`code` at byte `co` of a live, writable object with room for `alphaSize` codes, aligned;
`length` at byte `lo` of a live object holding the `alphaSize` lengths `L` there, the two ranges
disjoint; `alphaSize ≤ 258`, `0 ≤ minLen`, `maxLen ≤ 20`): given enough fuel, the lifted C
returns without undefined behaviour, and the only change to memory is to the code object: slot
`i` of the code array holds `Oracle.Compress.Huffman.assignCodes L minLen maxLen`'s code of
symbol `i`, for each `i < alphaSize` whose length is in `[minLen, maxLen]`; every other byte is
unchanged. -/
theorem hbAssignCodes_refines (h : Hyps m cb co lb lo oc ol L mn mx) :
    ∃ k, ∀ fuel,
      (lifted E (fuel + k) (.mem cb co) (.mem lb lo) (BitVec.ofNat 32 mn) (BitVec.ofNat 32 mx)
          (BitVec.ofNat 32 L.size)).run m =
        .ok ((), m.set! cb { oc with bytes := (putSlots oc.bytes co L.size
          (fun i => decide (mn ≤ L[i]! ∧ L[i]! ≤ mx)) (fun i => (assignCodes L mn mx)[i]!)) }) := by
  obtain ⟨k, _, hk⟩ := run_bounded E h
  exact ⟨k, hk⟩

/-- **`BZ2_hbAssignCodes` meets the spec (L4).** With the hypotheses of `hbAssignCodes_refines`,
and every one of the `alphaSize` lengths in `[minLen, maxLen]`, as in `sendMTFValues`, which
passes the least and the greatest length (`compress.c:482-491`): given enough fuel the lifted C
returns without undefined behaviour, and the only change to memory is that slot `i` of the code
array holds `Spec.Huffman.code L.toList i`, the spec's canonical code of symbol `i`, for every
`i < alphaSize`. It chains `hbAssignCodes_refines` with
`Proofs.Huffman.Codes.assignCodes_eq_spec`, through `assignCodes_of_range`. -/
theorem hbAssignCodes_correct (h : Hyps m cb co lb lo oc ol L mn mx)
    (hrange : ∀ i < L.size, mn ≤ L[i]! ∧ L[i]! ≤ mx) :
    ∃ k, ∀ fuel,
      (lifted E (fuel + k) (.mem cb co) (.mem lb lo) (BitVec.ofNat 32 mn) (BitVec.ofNat 32 mx)
          (BitVec.ofNat 32 L.size)).run m =
        .ok ((), m.set! cb { oc with bytes := (putSlots oc.bytes co L.size (fun _ => true)
          (Bzip2.Spec.Huffman.code L.toList)) }) := by
  obtain ⟨k, hk⟩ := hbAssignCodes_refines E h
  refine ⟨k, fun fuel => ?_⟩
  rw [hk fuel]
  have hp : putSlots oc.bytes co L.size (fun i => decide (mn ≤ L[i]! ∧ L[i]! ≤ mx))
      (fun i => (assignCodes L mn mx)[i]!) =
      putSlots oc.bytes co L.size (fun _ => true) (Bzip2.Spec.Huffman.code L.toList) := by
    apply putSlots_congr
    · intro i hi
      simp [hrange i hi]
    · intro i hi _
      rw [assignCodes_of_range L mn mx (by have := h.max_le; omega) hrange]
      have e := congrArg (fun l => l[i]?) (assignCodes_eq_spec L)
      simp only [Array.getElem?_toList, List.getElem?_map, List.getElem?_range hi,
        Option.map_some] at e
      rw [getElem!_def, e]
  rw [hp]

/-! ## What a caller may assume -/

/-- `entry`, as `Env.call` runs it, with the arguments of a call that meets `Hyps` and at least
`fuelBound` fuel: `hbAssignCodes_refines`'s result. -/
theorem entry_run (h : Hyps m cb co lb lo oc ol L mn mx) (fuel : Nat) (hfuel : fuelBound ≤ fuel) :
    (entry E fuel (callArgs cb co lb lo L mn mx)).run m =
      .ok (.void, m.set! cb { oc with bytes := (putSlots oc.bytes co L.size
        (fun i => decide (mn ≤ L[i]! ∧ L[i]! ≤ mx)) (fun i => (assignCodes L mn mx)[i]!)) }) := by
  obtain ⟨k, hk, hkf⟩ := run_bounded E h
  have e := hkf (fuel - k)
  rw [show fuel - k + k = fuel by omega] at e
  simp only [entry, callArgs, Val.asPtr, Val.asInt, ↓reduceDIte, pure_bind, run_bind, e, run_pure]

/-- **`entry` meets `Spec`** (`Spec.lean`, what a caller may assume of
`E.call "BZ2_hbAssignCodes"`), in any `Env`, given at least `fuelBound` fuel. -/
theorem entry_spec (fuel : Nat) (hfuel : fuelBound ≤ fuel) : Spec (entry E fuel) := by
  rintro args m ⟨cb, co, lb, lo, oc, ol, L, mn, mx, rfl, h⟩
  refine ⟨.void, _, entry_run E h fuel hfuel, ?_⟩
  intro cb' co' lb' lo' oc' ol' L' mn' mx' hargs h'
  refine ⟨rfl, ?_⟩
  have e := entry_run E h' fuel hfuel
  rw [← hargs, entry_run E h fuel hfuel] at e
  simpa using e

end

end Bzip2.Bridge.Fn.BZ2_hbAssignCodes
