module

public import fn.BZ2_hbCreateDecodeTables.Model
public import Bzip2ProofLib.Atoms.Huffman
public import ProofLib.VDec.V2
public import fn.BZ2_hbCreateDecodeTables.Decomp
import fn.BZ2_hbCreateDecodeTables.Arith
import ProofLib.IPM

/-!
# `BZ2_hbCreateDecodeTables` blocks 5 to 11: `huffman.c:180-183`

* 5 (`0x7c`): `pp = 0` (`w8`), `x9 = alphaSize`, `i = minLen` (`w10`), then
* 7 (`0x98`): `cmp w6, #1; b.lt` (no symbol) to 6, else 8 (`0xa0`): `j = 0` (`x11`), then
* 10 (`0xb4`): `ldrb w12, [x3, x11]; cmp w10, w12; b.ne` to 9, else
  11 (`0xc0`): `str w11, [x2, w8, sxtw #2]; w8++` (`huffman.c:183`), then
* 9 (`0xa8`): `x11++; cmp x9, x11; b.eq` to 6, else 10; `perm_inner`;
* 6 (`0x8c`): `cmp w10, w5; w10++; b.eq` to 1 (the code of `huffman.c:185`), else 7;
  `perm_outer`.

`pp` stays below `alphaSize`: `cntEq` and `cntIn` count the symbols the loops have still to
store, and the stores so far plus those are at most `alphaSize` (`perm_inner`'s bound).
-/

public section

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.BZ2_hbCreateDecodeTables

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open VDec.IR VDec.Lift VDec.V2
open Bzip2ProofLib.Atoms.Huffman Bzip2ProofLib.Decomp.BZ2_hbCreateDecodeTables

/-- The symbols `j ..< j + r` of length `i`. -/
@[expose] def cntEq (L : Array UInt8) (i j r : Nat) : Nat :=
  ((List.range' j r).filter fun j' => L[j']!.toNat == i).length

/-- The symbols of length `lo .. hi`. -/
@[expose] def cntIn (L : Array UInt8) (lo hi : Nat) : Nat :=
  ((List.range' 0 L.size).filter fun j' => decide (lo ≤ L[j']!.toNat ∧ L[j']!.toNat ≤ hi)).length

theorem cntEq_succ (L : Array UInt8) (i j r : Nat) :
    cntEq L i j (r + 1) = (if L[j]!.toNat = i then 1 else 0) + cntEq L i (j + 1) r := by
  unfold cntEq
  rw [List.range'_succ, List.filter_cons]
  by_cases h : L[j]!.toNat = i
  · simp [h]; omega
  · simp [h]

theorem filter_length_split (l : List Nat) (p q r : Nat → Bool)
    (h : ∀ x, p x = (q x || r x)) (hd : ∀ x, q x = true → r x = false) :
    (l.filter p).length = (l.filter q).length + (l.filter r).length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.filter_cons]
    have hx := h x
    have hdx := hd x
    cases hq : q x <;> cases hr : r x <;> simp_all <;> omega

theorem cntIn_split (L : Array UInt8) (i mx : Nat) (hi : i ≤ mx) :
    cntIn L i mx = cntEq L i 0 L.size + cntIn L (i + 1) mx := by
  unfold cntIn cntEq
  apply filter_length_split
  · intro x
    by_cases h1 : L[x]!.toNat = i
    · have h : i ≤ L[x]!.toNat ∧ L[x]!.toNat ≤ mx := by omega
      simp [h1, hi]
    · by_cases h2 : i + 1 ≤ L[x]!.toNat ∧ L[x]!.toNat ≤ mx
      · have h : i ≤ L[x]!.toNat ∧ L[x]!.toNat ≤ mx := by omega
        simp [h1, h2, h]
      · have h : ¬(i ≤ L[x]!.toNat ∧ L[x]!.toNat ≤ mx) := by omega
        have h1' : (L[x]!.toNat == i) = false := by simpa using h1
        simp only [h1', h2, h, decide_false, Bool.false_or]
  · intro x hx
    simp only [beq_iff_eq] at hx
    simp only [decide_eq_false_iff_not]
    omega

theorem cntIn_le (L : Array UInt8) (lo hi : Nat) : cntIn L lo hi ≤ L.size := by
  unfold cntIn
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem permStep_snd (L : Array UInt8) (i : Nat) (s : Array Nat × Nat) (j : Nat) :
    (permStep L i s j).2 = s.2 + (if L[j]!.toNat = i then 1 else 0) := by
  unfold permStep
  by_cases h : L[j]!.toNat = i <;> simp [h]

/-- The address of `perm[pp]` as block 11 forms it (`str w11, [x2, w8, sxtw #2]`). -/
theorem addr_perm (a : BitVec 64) (pp : Nat) (hpp : pp < 2 ^ 31) :
    a + BitVec.signExtend 64 (BitVec.ofNat 32 pp) <<< 2 = a + BitVec.ofNat 64 (4 * pp) := by
  have hmsb : (BitVec.ofNat 32 pp).msb = false := by
    rw [BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; simp; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem setWidth_ofNat64 (j : Nat) : BitVec.setWidth 32 (BitVec.ofNat 64 j) = BitVec.ofNat 32 j := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem ofNat32_succ (n : Nat) : BitVec.ofNat 32 n + 1#32 = BitVec.ofNat 32 (n + 1) := by
  rw [BitVec.ofNat_add]

theorem ofNat64_succ (n : Nat) : BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  rw [BitVec.ofNat_add]

/-- `cmp w10, w12` with `w12` a length byte. -/
theorem byte_eq (i : Nat) (hi : i < 2 ^ 32) (u : UInt8) :
    (BitVec.ofNat 32 i = BitVec.setWidth 32 u.toBitVec) ↔ u.toNat = i := by
  have hu : u.toNat < 256 := u.toNat_lt
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, UInt8.toNat_toBitVec] at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, UInt8.toNat_toBitVec]
    omega

/-- Block 9 (`huffman.c:182`, `j++`): on to block 6 after the last symbol, else block 10. -/
theorem perm_b9 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 a1 a2 a3 a4 a5 a6 x8 x10 : BitVec 64) (n j : Nat) (hn : n < 2 ^ 31) (hj : j < n)
    (P : SepProp)
    (hexit : j + 1 = n → P ⊢ wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 6
      [.i64 x10, .i64 a5, .i64 a6, .i64 a1, .i64 a4, .i64 a0, .i64 a3, .i64 (BitVec.ofNat 64 n),
       .i64 a2, .i64 x8] tailPost)
    (hloop : j + 1 < n → P ⊢ wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 10
      [.i64 a3, .i64 (BitVec.ofNat 64 (j + 1)), .i64 x10, .i64 (BitVec.ofNat 64 n), .i64 a2,
       .i64 x8, .i64 a5, .i64 a6, .i64 a1, .i64 a4, .i64 a0] tailPost) :
    P ⊢ wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 9
      [.i64 (BitVec.ofNat 64 j), .i64 (BitVec.ofNat 64 n), .i64 x10, .i64 a5, .i64 a3, .i64 a6,
       .i64 a1, .i64 a2, .i64 x8, .i64 a4, .i64 a0] tailPost := by
  iStart as hP
  wp_steps
  rw [ofNat64_succ]
  wp_branch hbr
  · have h : j + 1 = n := by
      simp only [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] at hbr
      have := ofNat64_inj n (j + 1) (by omega) (by omega) hbr
      omega
    iApply (hexit h)
    iFrame
  · have h : j + 1 < n := by
      simp only [AtomSep.conditionHolds_EQ_subPState, beq_eq_false_iff_ne, ne_eq] at hbr
      have : n ≠ j + 1 := fun h' => hbr (by rw [h'])
      omega
    iApply (hloop h)
    iFrame

/-- Blocks 10 and 11 for symbol `j` (`huffman.c:183`), on to block 9 with the next state. -/
theorem perm_iter {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 a1 a2 a3 a4 a5 a6 x10 : BitVec 64) (L : Array UInt8) (hLs : L.size < 2 ^ 31)
    (i : Nat) (hx10 : x10.setWidth 32 = BitVec.ofNat 32 i) (hi : i < 2 ^ 31) (dq : Dfrac)
    (R : SepProp) (j : Nat) (hj : j < L.size) (s : Array Nat × Nat) (x8 : BitVec 64)
    (hs : L.size ≤ s.1.size) (h8 : x8.setWidth 32 = BitVec.ofNat 32 s.2)
    (hpp : s.2 + (if L[j]!.toNat = i then 1 else 0) ≤ L.size)
    (hnext : ∀ x8' : BitVec 64, x8'.setWidth 32 = BitVec.ofNat 32 (permStep L i s j).2 →
      (ptsTo a2 .full (natBytes (permStep L i s j).1) ∗ ptsTo a3 dq (lenBytes L) ∗ R) ⊢
        wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 9
          [.i64 (BitVec.ofNat 64 j), .i64 (BitVec.ofNat 64 L.size), .i64 x10, .i64 a5, .i64 a3,
           .i64 a6, .i64 a1, .i64 a2, .i64 x8', .i64 a4, .i64 a0] tailPost) :
    (ptsTo a2 .full (natBytes s.1) ∗ ptsTo a3 dq (lenBytes L) ∗ R) ⊢
      wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 10
        [.i64 a3, .i64 (BitVec.ofNat 64 j), .i64 x10, .i64 (BitVec.ofNat 64 L.size), .i64 a2,
         .i64 x8, .i64 a5, .i64 a6, .i64 a1, .i64 a4, .i64 a0] tailPost := by
  iStart as ⟨hperm, hlen, hR⟩
  iFocusRo hlen at j, 1 as [hl hlenBack]
  · rw [lenBytes_length]; omega
  rw [lenBytes_get L j hj]
  wp_steps
  iApplyWand hlenBack hl as hlen
  simp only [BitVec.truncate_eq_setWidth, hx10]
  wp_branch hbr
  · -- `length[j] != i`
    have hne : L[j]!.toNat ≠ i := by
      simp only [AtomSep.conditionHolds_NE_subPState, bne_iff_ne, ne_eq] at hbr
      exact fun h => hbr ((byte_eq i (by omega) _).mpr h)
    have hs' : permStep L i s j = s := by simp [permStep, hne]
    have h9 := hnext x8 (by rw [hs']; exact h8)
    rw [hs'] at h9
    iApply (h9)
    iFrame
  · -- `length[j] == i`: `perm[pp] = j; pp++`
    have heq : L[j]!.toNat = i := by
      simp only [AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] at hbr
      exact (byte_eq i (by omega) _).mp hbr
    simp only [heq, ↓reduceIte] at hpp
    have hs' : permStep L i s j = (s.1.setIfInBounds s.2 j, s.2 + 1) := by simp [permStep, heq]
    iFocus hperm at 4 * s.2, 4 as [hp hpermBack]
    · rw [natBytes_length]; omega
    rw [natBytes_get s.1 s.2 (by omega)]
    wp_steps
    simp only [BitVec.truncate_eq_setWidth, h8, setWidth_ofNat64]
    rw [addr_perm a2 s.2 (by omega)]
    wp_steps
    iSpecialize hpermBack with (leBytes32 (BitVec.ofNat 32 j)) %(leBytes32_length _) hp
    rw [natBytes_set s.1 s.2 j (by omega)]
    wp_jump
    have h9 := hnext (BitVec.zeroExtend 64 (BitVec.truncate 32 x8 + 1#32))
      (by rw [hs', setWidth_zeroExtend, show BitVec.truncate 32 x8 = BitVec.ofNat 32 s.2 from h8,
        ofNat32_succ])
    rw [hs'] at h9
    iApply (h9)
    iFrame

/-- The loop of `huffman.c:182-183` (blocks 10, 11, 9) for the symbols `j ..< j + r + 1` and
length `i`; `K` is what the later lengths will still store. -/
theorem perm_inner {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 a1 a2 a3 a4 a5 a6 x10 : BitVec 64) (L : Array UInt8) (hLs : L.size < 2 ^ 31)
    (i : Nat) (hx10 : x10.setWidth 32 = BitVec.ofNat 32 i) (hi : i < 2 ^ 31) (K : Nat)
    (dq : Dfrac) (R : SepProp) :
    ∀ r j (s : Array Nat × Nat) (x8 : BitVec 64), j + r + 1 = L.size → L.size ≤ s.1.size →
      x8.setWidth 32 = BitVec.ofNat 32 s.2 → s.2 + cntEq L i j (r + 1) + K ≤ L.size →
      (∀ x8' : BitVec 64, x8'.setWidth 32 = BitVec.ofNat 32 (permInner L i j (r + 1) s).2 →
        (permInner L i j (r + 1) s).2 + K ≤ L.size →
        (ptsTo a2 .full (natBytes (permInner L i j (r + 1) s).1) ∗ ptsTo a3 dq (lenBytes L) ∗ R) ⊢
          wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 6
            [.i64 x10, .i64 a5, .i64 a6, .i64 a1, .i64 a4, .i64 a0, .i64 a3,
             .i64 (BitVec.ofNat 64 L.size), .i64 a2, .i64 x8'] tailPost) →
      (ptsTo a2 .full (natBytes s.1) ∗ ptsTo a3 dq (lenBytes L) ∗ R) ⊢
        wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 10
          [.i64 a3, .i64 (BitVec.ofNat 64 j), .i64 x10, .i64 (BitVec.ofNat 64 L.size), .i64 a2,
           .i64 x8, .i64 a5, .i64 a6, .i64 a1, .i64 a4, .i64 a0] tailPost := by
  intro r
  induction r with
  | zero =>
    intro j s x8 hj hs h8 hb hk
    rw [cntEq_succ] at hb
    have hc0 : cntEq L i (j + 1) 0 = 0 := rfl
    refine perm_iter a0 a1 a2 a3 a4 a5 a6 x10 L hLs i hx10 hi dq R j (by omega) s x8 hs h8
      (by omega) ?_
    intro x8' h8'
    refine perm_b9 a0 a1 a2 a3 a4 a5 a6 x8' x10 L.size j hLs (by omega) _ ?_ ?_
    · intro _
      exact hk x8' h8' (by
        rw [show permInner L i j (0 + 1) s = permStep L i s j from rfl, permStep_snd]; omega)
    · intro h; omega
  | succ r ih =>
    intro j s x8 hj hs h8 hb hk
    rw [cntEq_succ] at hb
    refine perm_iter a0 a1 a2 a3 a4 a5 a6 x10 L hLs i hx10 hi dq R j (by omega) s x8 hs h8
      (by omega) ?_
    intro x8' h8'
    refine perm_b9 a0 a1 a2 a3 a4 a5 a6 x8' x10 L.size j hLs (by omega) _ ?_ ?_
    · intro h; omega
    · intro _
      rw [permInner_succ] at hk
      exact ih (j + 1) (permStep L i s j) x8' (by omega) (by rw [permStep_size]; exact hs) h8'
        (by rw [permStep_snd]; omega) hk

/-- Block 6 (`huffman.c:181`, `i++`): on to block 1 after `maxLen`, else block 7. -/
theorem perm_b6 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 a1 a2 a3 a4 a5 a6 x8 x10 : BitVec 64) (n i mx : Nat)
    (hx10 : x10.setWidth 32 = BitVec.ofNat 32 i) (h5 : a5.setWidth 32 = BitVec.ofNat 32 mx)
    (hi : i ≤ mx) (hmx : mx < 2 ^ 31) (P : SepProp)
    (hexit : i = mx → P ⊢ wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 1
      [.i64 a6, .i64 a1, .i64 a4, .i64 a5, .i64 a0, .i64 a3] tailPost)
    (hloop : i < mx → ∀ x10' : BitVec 64, x10'.setWidth 32 = BitVec.ofNat 32 (i + 1) →
      P ⊢ wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 7
        [.i64 a6, .i64 x10', .i64 a5, .i64 a1, .i64 a3, .i64 (BitVec.ofNat 64 n), .i64 a2,
         .i64 x8, .i64 a4, .i64 a0] tailPost) :
    P ⊢ wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 6
      [.i64 x10, .i64 a5, .i64 a6, .i64 a1, .i64 a4, .i64 a0, .i64 a3, .i64 (BitVec.ofNat 64 n),
       .i64 a2, .i64 x8] tailPost := by
  iStart as hP
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, hx10, h5]
  wp_branch hbr
  · have h : i = mx := by
      simp only [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] at hbr
      exact ofNat32_inj i mx (by omega) (by omega) hbr
    iApply (hexit h)
    iFrame
  · have h : i < mx := by
      simp only [AtomSep.conditionHolds_EQ_subPState, beq_eq_false_iff_ne, ne_eq] at hbr
      have : i ≠ mx := fun h' => hbr (by rw [h'])
      omega
    iApply (hloop h (BitVec.setWidth 64 (BitVec.ofNat 32 i + 1#32))
      ((setWidth_zeroExtend _).trans (ofNat32_succ i)))
    iFrame

/-- The loop of `huffman.c:181-183` (blocks 7, 8, the inner loop, 6) for the lengths
`i .. i + r`. -/
theorem perm_outer {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 a1 a2 a3 a4 a5 a6 : BitVec 64) (L : Array UInt8) (hLs : L.size < 2 ^ 31)
    (h6 : a6.setWidth 32 = BitVec.ofNat 32 L.size) (mx : Nat)
    (h5 : a5.setWidth 32 = BitVec.ofNat 32 mx) (hmx : mx ≤ 21) (dq : Dfrac) (R : SepProp) :
    ∀ r i (s : Array Nat × Nat) (x8 x10 : BitVec 64), i + r = mx →
      x10.setWidth 32 = BitVec.ofNat 32 i → x8.setWidth 32 = BitVec.ofNat 32 s.2 →
      L.size ≤ s.1.size → s.2 + cntIn L i mx ≤ L.size →
      ((ptsTo a2 .full (natBytes (permOuter L i (r + 1) s).1) ∗ ptsTo a3 dq (lenBytes L) ∗ R) ⊢
        wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 1
          [.i64 a6, .i64 a1, .i64 a4, .i64 a5, .i64 a0, .i64 a3] tailPost) →
      (ptsTo a2 .full (natBytes s.1) ∗ ptsTo a3 dq (lenBytes L) ∗ R) ⊢
        wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 7
          [.i64 a6, .i64 x10, .i64 a5, .i64 a1, .i64 a3, .i64 (BitVec.ofNat 64 L.size), .i64 a2,
           .i64 x8, .i64 a4, .i64 a0] tailPost := by
  intro r
  induction r with
  | zero =>
    intro i s x8 x10 hir h10 h8 hs hb hk
    have hsplit := cntIn_split L i mx (by omega)
    have h6c : ∀ (s' : Array Nat × Nat) (x8' : BitVec 64), s' = permInner L i 0 L.size s →
        x8'.setWidth 32 = BitVec.ofNat 32 s'.2 →
        (ptsTo a2 .full (natBytes s'.1) ∗ ptsTo a3 dq (lenBytes L) ∗ R) ⊢
          wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 6
            [.i64 x10, .i64 a5, .i64 a6, .i64 a1, .i64 a4, .i64 a0, .i64 a3,
             .i64 (BitVec.ofNat 64 L.size), .i64 a2, .i64 x8'] tailPost := by
      intro s' x8' hs' h8'
      refine perm_b6 a0 a1 a2 a3 a4 a5 a6 x8' x10 L.size i mx h10 h5 (by omega) (by omega) _ ?_ ?_
      · intro _
        rw [show permOuter L i (0 + 1) s = permInner L i 0 L.size s from rfl, ← hs'] at hk
        exact hk
      · intro h; omega
    iStart as ⟨hperm, hlen, hR⟩
    wp_steps
    simp only [BitVec.truncate_eq_setWidth, h6]
    wp_branch hbr
    · -- no symbol: straight to block 6
      have h0 : L.size = 0 := by
        simp only [AtomSep.conditionHolds_LT_subPState] at hbr
        rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
          slt_ofNat32 L.size 1 hLs (by omega)] at hbr
        simp only [decide_eq_true_eq] at hbr; omega
      iApply (h6c s x8 (by rw [h0]; rfl) h8)
      iFrame
    · have h1 : 1 ≤ L.size := by
        simp only [AtomSep.conditionHolds_LT_subPState] at hbr
        rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
          slt_ofNat32 L.size 1 hLs (by omega)] at hbr
        simp only [decide_eq_false_iff_not, Nat.not_lt] at hbr; omega
      wp_steps
      wp_jump
      iApply (perm_inner a0 a1 a2 a3 a4 a5 a6 x10 L hLs i h10 (by omega) (cntIn L (i + 1) mx) dq R
        (L.size - 1) 0 s x8 (by omega) hs h8 (by rw [Nat.sub_add_cancel h1]; omega)
        (fun x8' h8' _ => h6c _ x8' (by rw [Nat.sub_add_cancel h1]) h8'))
      iFrame
  | succ r ih =>
    intro i s x8 x10 hir h10 h8 hs hb hk
    have hsplit := cntIn_split L i mx (by omega)
    have h6c : ∀ (s' : Array Nat × Nat) (x8' : BitVec 64), s' = permInner L i 0 L.size s →
        x8'.setWidth 32 = BitVec.ofNat 32 s'.2 → s'.2 + cntIn L (i + 1) mx ≤ L.size →
        (ptsTo a2 .full (natBytes s'.1) ∗ ptsTo a3 dq (lenBytes L) ∗ R) ⊢
          wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 6
            [.i64 x10, .i64 a5, .i64 a6, .i64 a1, .i64 a4, .i64 a0, .i64 a3,
             .i64 (BitVec.ofNat 64 L.size), .i64 a2, .i64 x8'] tailPost := by
      intro s' x8' hs' h8' hb'
      refine perm_b6 a0 a1 a2 a3 a4 a5 a6 x8' x10 L.size i mx h10 h5 (by omega) (by omega) _ ?_ ?_
      · intro h; omega
      · intro _ x10' h10'
        rw [permOuter_succ, ← hs'] at hk
        exact ih (i + 1) s' x8' x10' (by omega) h10' h8'
          (by rw [hs', permInner_size]; exact hs) hb' hk
    iStart as ⟨hperm, hlen, hR⟩
    wp_steps
    simp only [BitVec.truncate_eq_setWidth, h6]
    wp_branch hbr
    · have h0 : L.size = 0 := by
        simp only [AtomSep.conditionHolds_LT_subPState] at hbr
        rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
          slt_ofNat32 L.size 1 hLs (by omega)] at hbr
        simp only [decide_eq_true_eq] at hbr; omega
      have hc : cntEq L i 0 L.size = 0 := by rw [h0]; rfl
      iApply (h6c s x8 (by rw [h0]; rfl) h8 (by omega))
      iFrame
    · have h1 : 1 ≤ L.size := by
        simp only [AtomSep.conditionHolds_LT_subPState] at hbr
        rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
          slt_ofNat32 L.size 1 hLs (by omega)] at hbr
        simp only [decide_eq_false_iff_not, Nat.not_lt] at hbr; omega
      wp_steps
      wp_jump
      iApply (perm_inner a0 a1 a2 a3 a4 a5 a6 x10 L hLs i h10 (by omega) (cntIn L (i + 1) mx) dq R
        (L.size - 1) 0 s x8 (by omega) hs h8 (by rw [Nat.sub_add_cancel h1]; omega)
        (fun x8' h8' hb' => h6c _ x8' (by rw [Nat.sub_add_cancel h1]) h8' hb'))
      iFrame

/-- Block 5 (`huffman.c:180-181`: `pp = 0`, `i = minLen`), then the loops of
`huffman.c:181-183`. -/
theorem from5 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 a1 a2 a3 a4 a5 a6 : BitVec 64) (L : Array UInt8) (hLs : L.size < 2 ^ 31)
    (h6 : a6.setWidth 32 = BitVec.ofNat 32 L.size) (mn mx : Nat)
    (h4 : a4.setWidth 32 = BitVec.ofNat 32 mn) (h5 : a5.setWidth 32 = BitVec.ofNat 32 mx)
    (hle : mn ≤ mx) (hmx : mx ≤ 21) (P : Array Nat) (hP : L.size ≤ P.size) (dq : Dfrac)
    (R : SepProp)
    (hk : (ptsTo a2 .full (natBytes (permOuter L mn (mx + 1 - mn) (P, 0)).1) ∗
        ptsTo a3 dq (lenBytes L) ∗ R) ⊢
      wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 1
        [.i64 a6, .i64 a1, .i64 a4, .i64 a5, .i64 a0, .i64 a3] tailPost) :
    (ptsTo a2 .full (natBytes P) ∗ ptsTo a3 dq (lenBytes L) ∗ R) ⊢
      wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 5
        [.i64 a6, .i64 a4, .i64 a5, .i64 a1, .i64 a3, .i64 a2, .i64 a0] tailPost := by
  iStart as ⟨hperm, hlen, hR⟩
  wp_steps
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 a6) = BitVec.ofNat 64 L.size by
    rw [show BitVec.truncate 32 a6 = BitVec.ofNat 32 L.size from h6, zext_ofNat32 _ (by omega)]]
  wp_jump
  iApply (perm_outer a0 a1 a2 a3 a4 a5 a6 L hLs h6 mx h5 hmx dq R (mx - mn) mn (P, 0)
    (BitVec.zeroExtend 64 0#32) (BitVec.zeroExtend 64 (BitVec.truncate 32 a4)) (by omega)
    ((setWidth_zeroExtend _).trans h4) (setWidth_zeroExtend _) hP
    (by simpa using cntIn_le L mn mx)
    (by rw [show mx - mn + 1 = mx + 1 - mn by omega]; exact hk))
  iFrame

end Bzip2ProofLib.Fn.BZ2_hbCreateDecodeTables
