module

public import fn.bsW.Model
public import fn.bsW.Bits
public import Bzip2ProofLib.Atoms.Compress
public import ProofLib.VDec.V2
public import fn.bsW.Decomp
import ProofLib.IPM

/-!
# `bsW` over its AArch64 machine code

`bsW_model`: the 112 bytes clang emits for `bsW` (`bsWAtom`, the 28 instructions of
`.text.bsW` in `compress.o`, lifted to six blocks in `Decomp.lean`), called by AAPCS64 at any
placement, meet `Model.bsWModelSpec P` for every property `P` of the state the C code leaves.
The blocks, in the order the code runs them:

* block 0 (`compress.c:60`): `ldr w9, [x0, #0x284]; cmp w9, #7; b.le` — whether `bsNEEDW`'s loop
  runs (`bsLive >= 8`);
* block 1: loads `bsBuff` and `numZ`; block 2 (`body`, `loop`; `compress.c:60-66`): one pass of
  the loop: `zbits[numZ] = bsBuff >> 24`, `numZ++`, `bsBuff <<= 8`, `bsLive -= 8`, again while the
  old `bsLive` was above 15; block 3 leaves the loop;
* block 4: loads `bsBuff` when the loop did not run;
* block 5 (`tail`; `compress.c:76-77`): `bsLive += n`, `bsBuff |= v << (32 - bsLive - n)`, `ret`.

`from4` and `from1` put them together for the two outcomes of block 0, `bsW_fnV2Ok` is the whole
function over the blocks, and `bsW_model` lifts it to `AbiCallOk` with
`liftFn_abiCallOk_decompiled_noRelocs` (the atom has no relocations: `Decomp.bsW_relocs_eq`).
This is a `module` file: the IPM tactics fail in a plain one (`Model.lean`).
-/

public section

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.bsW

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open VDec.IR VDec.Lift VDec.V2
open Bzip2ProofLib.Atoms.Compress Bzip2ProofLib.Decomp.bsW

/-! ## 32-bit register arithmetic -/

theorem toInt_ofNat32 (j : Nat) (h : j < 2 ^ 31) : (BitVec.ofNat 32 j).toInt = j := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  split <;> omega

theorem sle_ofNat32 (j a : Nat) (hj : j < 2 ^ 31) (ha : a < 2 ^ 31) :
    BitVec.sle (BitVec.ofNat 32 j) (BitVec.ofNat 32 a) = decide (j ≤ a) := by
  rw [BitVec.sle, toInt_ofNat32 j hj, toInt_ofNat32 a ha]
  simp

theorem slt_ofNat32 (j a : Nat) (hj : j < 2 ^ 31) (ha : a < 2 ^ 31) :
    BitVec.slt (BitVec.ofNat 32 j) (BitVec.ofNat 32 a) = decide (j < a) := by
  rw [BitVec.slt, toInt_ofNat32 j hj, toInt_ofNat32 a ha]
  simp

/-- `sxtw` of a non-negative `Int32` (the index of `strb w8, [x9, w10, sxtw]`). -/
theorem sext_ofNat32 (m : Nat) (h : m < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 m) = BitVec.ofNat 64 m := by
  have hmsb : (BitVec.ofNat 32 m).msb = false := by
    rw [BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; simp; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem setWidth_zeroExtend (v : BitVec 32) : (BitVec.zeroExtend 64 v).setWidth 32 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth]
  have := v.isLt
  omega

/-- `numZ++` (`compress.c:63`). -/
theorem numZ_succ (a i : Nat) : BitVec.ofNat 32 (a + i) + 1#32 = BitVec.ofNat 32 (a + (i + 1)) := by
  rw [← Nat.add_assoc, BitVec.ofNat_add (a + i) 1]

/-- `bsLive -= 8` (`compress.c:65`), in the loop, where `bsLive ≥ 8`. -/
theorem live_sub8 (live i : Nat) (h : 8 * (i + 1) ≤ live) :
    BitVec.ofNat 32 (live - 8 * i) - 8#32 = BitVec.ofNat 32 (live - 8 * (i + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem shl8_succ (b : BitVec 32) (i : Nat) : b <<< (8 * i) <<< 8 = b <<< (8 * (i + 1)) := by
  rw [show 8 * (i + 1) = 8 * i + 8 by omega, BitVec.shiftLeft_add]

/-- The shift amount of `lsl w10, w2, w10` with `w10 = -(bsLive + n)`: `LSLV` takes it mod 32. -/
theorem neg_shift (r n : Nat) (h : r + n ≤ 32) :
    (0#32 - (BitVec.ofNat 32 r + BitVec.ofNat 32 n)).toNat % 32 = (32 - (r + n)) % 32 := by
  rw [← BitVec.ofNat_add]
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-! ## The bytes `bsNEEDW` writes -/

/-- Storing byte `i` at `zbits[numZ + i]` (the buffer holds `Z`, the first `i` bytes, then the
rest of `R`). -/
theorem buf_store (Z R : List (BitVec 8)) (b : BitVec 32) (i : Nat) (x : BitVec 8)
    (hx : x = ((b <<< (8 * i)) >>> 24).setWidth 8) :
    (Z ++ needwBytes b i ++ R.drop i).take (Z.length + i) ++ [x] ++
        (Z ++ needwBytes b i ++ R.drop i).drop (Z.length + i + 1) =
      Z ++ needwBytes b (i + 1) ++ R.drop (i + 1) := by
  have hl : (Z ++ needwBytes b i).length = Z.length + i := by
    simp [needwBytes_length]
  rw [needwBytes_succ, ← hx, ← hl, List.take_left' rfl, List.drop_append, List.drop_drop]
  simp

/-! ## The blocks -/

/-- One pass of `bsNEEDW`'s loop (block 2, `compress.c:61-65`) at its `i`-th iteration: write
byte `i` to `zbits[numZ + i]`, then `numZ++`, `bsBuff <<= 8`, `bsLive -= 8` (clang reloads the
three fields after the byte store, which might alias them in C), and loop (`b.gt`) while the
old `bsLive` is above 15. -/
theorem body {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 a1 a2 zp : BitVec 64) (dq : Dfrac) (Z R : List (BitVec 8)) (buff : BitVec 32)
    (live : Nat) (hlive : live ≤ 32) (hR : live / 8 ≤ R.length)
    (hZ : Z.length + live / 8 < 2 ^ 31)
    (i : Nat) (hi : i < live / 8) (x8 x10 : BitVec 64)
    (h8 : x8.setWidth 32 = buff <<< (8 * i))
    (h10 : x10.setWidth 32 = BitVec.ofNat 32 (Z.length + i))
    (hcont : ∀ x8' x10' : BitVec 64, 15 < live - 8 * i →
      x8'.setWidth 32 = buff <<< (8 * (i + 1)) →
      x10'.setWidth 32 = BitVec.ofNat 32 (Z.length + (i + 1)) →
      (ptsTo (a0 + 0x50#64) dq (leBytes64 zp) ∗
        ptsTo (a0 + 0x74#64) .full (leBytes32 (BitVec.ofNat 32 (Z.length + (i + 1)))) ∗
        ptsTo (a0 + 0x280#64) .full (leBytes32 (buff <<< (8 * (i + 1)))) ∗
        ptsTo (a0 + 0x284#64) .full (leBytes32 (BitVec.ofNat 32 (live - 8 * (i + 1)))) ∗
        ptsTo zp .full (Z ++ needwBytes buff (i + 1) ++ R.drop (i + 1))) ⊢
      wpBlock onExit cfg bsWIR allocaBase post 2 [.i64 a0, .i64 x8', .i64 x10', .i64 a1, .i64 a2]
        tailPost)
    (hexit : ∀ x9 x8' : BitVec 64, ¬ 15 < live - 8 * i →
      x9.setWidth 32 = BitVec.ofNat 32 (live - 8 * (i + 1)) →
      x8'.setWidth 32 = buff <<< (8 * (i + 1)) →
      (ptsTo (a0 + 0x50#64) dq (leBytes64 zp) ∗
        ptsTo (a0 + 0x74#64) .full (leBytes32 (BitVec.ofNat 32 (Z.length + (i + 1)))) ∗
        ptsTo (a0 + 0x280#64) .full (leBytes32 (buff <<< (8 * (i + 1)))) ∗
        ptsTo (a0 + 0x284#64) .full (leBytes32 (BitVec.ofNat 32 (live - 8 * (i + 1)))) ∗
        ptsTo zp .full (Z ++ needwBytes buff (i + 1) ++ R.drop (i + 1))) ⊢
      wpBlock onExit cfg bsWIR allocaBase post 3 [.i64 x9, .i64 a1, .i64 a0, .i64 a2, .i64 x8']
        tailPost) :
    (ptsTo (a0 + 0x50#64) dq (leBytes64 zp) ∗
      ptsTo (a0 + 0x74#64) .full (leBytes32 (BitVec.ofNat 32 (Z.length + i))) ∗
      ptsTo (a0 + 0x280#64) .full (leBytes32 (buff <<< (8 * i))) ∗
      ptsTo (a0 + 0x284#64) .full (leBytes32 (BitVec.ofNat 32 (live - 8 * i))) ∗
      ptsTo zp .full (Z ++ needwBytes buff i ++ R.drop i)) ⊢
    wpBlock onExit cfg bsWIR allocaBase post 2 [.i64 a0, .i64 x8, .i64 x10, .i64 a1, .i64 a2]
      tailPost := by
  have hlen : (Z ++ needwBytes buff i ++ R.drop i).length = Z.length + R.length := by
    simp [needwBytes_length]; omega
  iStart as ⟨hzp, hnz, hbb, hbl, hbuf⟩
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, h8, h10]
  rw [sext_ofNat32 (Z.length + i) (by omega)]
  iFocus hbuf at Z.length + i, 1 as [hb hback]
  have h1 : (List.take 1 (List.drop (Z.length + i)
      (Z ++ needwBytes buff i ++ List.drop i R))).length = 1 := by
    simp [needwBytes_length]; omega
  wp_steps
  iSpecialize hback with ([BitVec.truncate 8 (buff <<< (8 * i) >>> 24)]) %(rfl) hb
  rw [buf_store Z R buff i _ (by rw [BitVec.truncate_eq_setWidth])]
  wp_steps
  rw [shl8_succ, numZ_succ, live_sub8 live i (by omega)]
  wp_branch hbr
  · -- `b.gt` taken: the old `bsLive` was above 15, loop again
    have hgt : 15 < live - 8 * i := by
      simp only [AtomSep.conditionHolds_GT_subPState] at hbr
      rw [slt_ofNat32 15 (live - 8 * i) (by omega) (by omega)] at hbr
      simpa using hbr
    iApply (hcont _ _ hgt (setWidth_zeroExtend _) (setWidth_zeroExtend _))
    iFrame
  · -- not taken: leave the loop (block 3)
    have hle : ¬ 15 < live - 8 * i := by
      simp only [AtomSep.conditionHolds_GT_subPState] at hbr
      rw [slt_ofNat32 15 (live - 8 * i) (by omega) (by omega)] at hbr
      simpa using hbr
    iApply (hexit _ _ hle (setWidth_zeroExtend _) (setWidth_zeroExtend _))
    iFrame

/-- `bsNEEDW`'s loop (block 2) from its `i`-th iteration, with `j + 1` iterations left: it ends
with `numZ` grown by `live / 8`, `bsBuff` shifted by as many bytes and `bsLive = live % 8`, and
leaves to block 3, where `hk` takes over. -/
theorem loop {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 a1 a2 zp : BitVec 64) (dq : Dfrac) (Z R : List (BitVec 8)) (buff : BitVec 32)
    (live : Nat) (hlive : live ≤ 32) (hR : live / 8 ≤ R.length)
    (hZ : Z.length + live / 8 < 2 ^ 31)
    (hk : ∀ x9 x8 : BitVec 64, x9.setWidth 32 = BitVec.ofNat 32 (live % 8) →
      x8.setWidth 32 = buff <<< (8 * (live / 8)) →
      (ptsTo (a0 + 0x50#64) dq (leBytes64 zp) ∗
        ptsTo (a0 + 0x74#64) .full (leBytes32 (BitVec.ofNat 32 (Z.length + live / 8))) ∗
        ptsTo (a0 + 0x280#64) .full (leBytes32 (buff <<< (8 * (live / 8)))) ∗
        ptsTo (a0 + 0x284#64) .full (leBytes32 (BitVec.ofNat 32 (live % 8))) ∗
        ptsTo zp .full (Z ++ needwBytes buff (live / 8) ++ R.drop (live / 8))) ⊢
      wpBlock onExit cfg bsWIR allocaBase post 3 [.i64 x9, .i64 a1, .i64 a0, .i64 a2, .i64 x8]
        tailPost) :
    ∀ j i (x8 x10 : BitVec 64), i + j + 1 = live / 8 →
      x8.setWidth 32 = buff <<< (8 * i) →
      x10.setWidth 32 = BitVec.ofNat 32 (Z.length + i) →
      (ptsTo (a0 + 0x50#64) dq (leBytes64 zp) ∗
        ptsTo (a0 + 0x74#64) .full (leBytes32 (BitVec.ofNat 32 (Z.length + i))) ∗
        ptsTo (a0 + 0x280#64) .full (leBytes32 (buff <<< (8 * i))) ∗
        ptsTo (a0 + 0x284#64) .full (leBytes32 (BitVec.ofNat 32 (live - 8 * i))) ∗
        ptsTo zp .full (Z ++ needwBytes buff i ++ R.drop i)) ⊢
      wpBlock onExit cfg bsWIR allocaBase post 2 [.i64 a0, .i64 x8, .i64 x10, .i64 a1, .i64 a2]
        tailPost := by
  intro j
  induction j with
  | zero =>
    intro i x8 x10 hij h8 h10
    refine body a0 a1 a2 zp dq Z R buff live hlive hR hZ i (by omega) x8 x10 h8 h10 ?_ ?_
    · intro x8' x10' hgt
      exfalso
      omega
    · intro x9 x8' _ h9 h8'
      have hi1 : live / 8 = i + 1 := by omega
      have hl : live % 8 = live - 8 * (i + 1) := by omega
      rw [hi1, hl] at hk
      exact hk x9 x8' h9 h8'
  | succ j ih =>
    intro i x8 x10 hij h8 h10
    refine body a0 a1 a2 zp dq Z R buff live hlive hR hZ i (by omega) x8 x10 h8 h10 ?_ ?_
    · intro x8' x10' _ h8' h10'
      exact ih (i + 1) x8' x10' (by omega) h8' h10'
    · intro x9 x8' hle
      exfalso
      omega

/-- The postcondition of `bsWModelSpec P` at `s = a0` (with the `∗ emp` of the frame). -/
abbrev PostP (P : List (BitVec 8) → List (BitVec 8) → BitVec 32 → Nat → Prop)
    (a0 zp : BitVec 64) (dq : Dfrac) : List Val → SepProp := fun _ =>
  (∃ₛ (Z' R' : List (BitVec 8)) (buff' : BitVec 32) (live' : Nat),
    ⌜P Z' R' buff' live'⌝ ∗
    ptsTo (a0 + 0x50#64) dq (leBytes64 zp) ∗
    ptsTo (a0 + 0x74#64) .full (leBytes32 (BitVec.ofNat 32 Z'.length)) ∗
    ptsTo (a0 + 0x280#64) .full (leBytes32 buff') ∗
    ptsTo (a0 + 0x284#64) .full (leBytes32 (BitVec.ofNat 32 live')) ∗
    ptsTo zp .full (Z' ++ R')) ∗ emp

/-- Block 5 (`compress.c:76-77`): `bsLive += n` and `bsBuff |= v << (32 - bsLive - n)`, with the
shift amount `-(bsLive + n)` taken mod 32 (`lsl w10, w2, w10`), then return. Here `x9` holds
the `bsLive` `bsNEEDW` left (`r`), `x8` its `bsBuff` (`b`), and `zbits` holds `Z1 ++ R1` with
`numZ = Z1.length`. -/
theorem tail {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    (P : List (BitVec 8) → List (BitVec 8) → BitVec 32 → Nat → Prop)
    (a0 a1 a2 x8 x9 zp : BitVec 64) (dq : Dfrac) (b v b0 l0 : BitVec 32)
    (Z1 R1 : List (BitVec 8)) (n r : Nat)
    (hn : a1.setWidth 32 = BitVec.ofNat 32 n) (hv : a2.setWidth 32 = v)
    (h9 : x9.setWidth 32 = BitVec.ofNat 32 r) (h8 : x8.setWidth 32 = b) (hrn : r + n ≤ 32)
    (hP : P Z1 R1 (b ||| (v <<< ((32 - (r + n)) % 32))) (r + n)) :
    (ptsTo (a0 + 0x50#64) dq (leBytes64 zp) ∗
      ptsTo (a0 + 0x74#64) .full (leBytes32 (BitVec.ofNat 32 Z1.length)) ∗
      ptsTo (a0 + 0x280#64) .full (leBytes32 b0) ∗ ptsTo (a0 + 0x284#64) .full (leBytes32 l0) ∗
      ptsTo zp .full (Z1 ++ R1)) ⊢
    wpBlock onExit cfg bsWIR allocaBase (PostP P a0 zp dq)
      5 [.i64 x9, .i64 a1, .i64 a0, .i64 a2, .i64 x8] tailPost := by
  iStart as ⟨hzp, hnz, hbb, hbl, hbuf⟩
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, hn, hv, h9, h8]
  rw [neg_shift r n hrn, ← BitVec.ofNat_add]
  wp_ret_raw
  dsimp only [PostP]
  iSplitL [hzp hnz hbb hbl hbuf]
  · iExists Z1, R1, (b ||| (v <<< ((32 - (r + n)) % 32))), (r + n)
    iSplit
    · exact hP
    · iFrame
  · iFrame

/-- Block 4 then 5, when `bsLive ≤ 7` (`b.le` at `0x8`): `bsNEEDW` moves nothing; load `bsBuff`
and go to the tail. -/
theorem from4 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    (P : List (BitVec 8) → List (BitVec 8) → BitVec 32 → Nat → Prop)
    (a0 a1 a2 zp : BitVec 64) (dq : Dfrac) (Z R : List (BitVec 8)) (buff : BitVec 32)
    (live n : Nat) (v : BitVec 32)
    (hn1 : a1.setWidth 32 = BitVec.ofNat 32 n) (hv : a2.setWidth 32 = v)
    (hle : live ≤ 7) (hn : live % 8 + n ≤ 32)
    (hP : P (Z ++ needwBytes buff (live / 8)) (R.drop (live / 8))
      ((buff <<< (8 * (live / 8))) ||| (v <<< ((32 - (live % 8 + n)) % 32))) (live % 8 + n)) :
    (ptsTo (a0 + 0x50#64) dq (leBytes64 zp) ∗
      ptsTo (a0 + 0x74#64) .full (leBytes32 (BitVec.ofNat 32 Z.length)) ∗
      ptsTo (a0 + 0x280#64) .full (leBytes32 buff) ∗
      ptsTo (a0 + 0x284#64) .full (leBytes32 (BitVec.ofNat 32 live)) ∗
      ptsTo zp .full (Z ++ R)) ⊢
    wpBlock onExit cfg bsWIR allocaBase (PostP P a0 zp dq)
      4 [.i64 a0, .i64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 live)), .i64 a1, .i64 a2]
      tailPost := by
  have e0 : live / 8 = 0 := by omega
  have e1 : live % 8 = live := by omega
  rw [e0, e1, needwBytes_zero, List.append_nil, List.drop_zero, Nat.mul_zero,
    BitVec.shiftLeft_zero] at hP
  iStart as ⟨hzp, hnz, hbb, hbl, hbuf⟩
  wp_steps
  wp_jump
  iApply (tail P a0 a1 a2 (BitVec.zeroExtend 64 buff) (BitVec.zeroExtend 64 (BitVec.ofNat 32 live))
    zp dq buff v buff (BitVec.ofNat 32 live) Z R n live hn1 hv
    (setWidth_zeroExtend _) (setWidth_zeroExtend _) (by omega) hP)
  iFrame

/-- Blocks 1, 2, 3 and 5, when `bsLive ≥ 8`: load `bsBuff` and `numZ` (block 1), run `bsNEEDW`'s
loop (`loop`), then the tail. -/
theorem from1 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    (P : List (BitVec 8) → List (BitVec 8) → BitVec 32 → Nat → Prop)
    (a0 a1 a2 zp : BitVec 64) (dq : Dfrac) (Z R : List (BitVec 8)) (buff : BitVec 32)
    (live n : Nat) (v : BitVec 32)
    (hn1 : a1.setWidth 32 = BitVec.ofNat 32 n) (hv : a2.setWidth 32 = v)
    (hlive : live ≤ 32) (h8 : 8 ≤ live) (hn : live % 8 + n ≤ 32) (hR : live / 8 ≤ R.length)
    (hZ : Z.length + live / 8 < 2 ^ 31)
    (hP : P (Z ++ needwBytes buff (live / 8)) (R.drop (live / 8))
      ((buff <<< (8 * (live / 8))) ||| (v <<< ((32 - (live % 8 + n)) % 32))) (live % 8 + n)) :
    (ptsTo (a0 + 0x50#64) dq (leBytes64 zp) ∗
      ptsTo (a0 + 0x74#64) .full (leBytes32 (BitVec.ofNat 32 Z.length)) ∗
      ptsTo (a0 + 0x280#64) .full (leBytes32 buff) ∗
      ptsTo (a0 + 0x284#64) .full (leBytes32 (BitVec.ofNat 32 live)) ∗
      ptsTo zp .full (Z ++ R)) ⊢
    wpBlock onExit cfg bsWIR allocaBase (PostP P a0 zp dq) 1 [.i64 a0, .i64 a1, .i64 a2]
      tailPost := by
  have hk : ∀ x9 x8 : BitVec 64, x9.setWidth 32 = BitVec.ofNat 32 (live % 8) →
      x8.setWidth 32 = buff <<< (8 * (live / 8)) →
      (ptsTo (a0 + 0x50#64) dq (leBytes64 zp) ∗
        ptsTo (a0 + 0x74#64) .full (leBytes32 (BitVec.ofNat 32 (Z.length + live / 8))) ∗
        ptsTo (a0 + 0x280#64) .full (leBytes32 (buff <<< (8 * (live / 8)))) ∗
        ptsTo (a0 + 0x284#64) .full (leBytes32 (BitVec.ofNat 32 (live % 8))) ∗
        ptsTo zp .full (Z ++ needwBytes buff (live / 8) ++ R.drop (live / 8))) ⊢
      wpBlock onExit cfg bsWIR allocaBase (PostP P a0 zp dq)
        3 [.i64 x9, .i64 a1, .i64 a0, .i64 a2, .i64 x8] tailPost := by
    intro x9 x8 h9 h8'
    have hlen : BitVec.ofNat 32 (Z.length + live / 8) =
        BitVec.ofNat 32 (Z ++ needwBytes buff (live / 8)).length := by
      simp [needwBytes_length]
    rw [hlen]
    iStart as ⟨hzp, hnz, hbb, hbl, hbuf⟩
    wp_steps
    wp_jump
    iApply (tail P a0 a1 a2 x8 x9 zp dq (buff <<< (8 * (live / 8))) v (buff <<< (8 * (live / 8)))
      (BitVec.ofNat 32 (live % 8)) (Z ++ needwBytes buff (live / 8)) (R.drop (live / 8)) n
      (live % 8) hn1 hv h9 h8' (by omega) hP)
    iFrame
  have L := loop (onExit := onExit) (cfg := cfg) (allocaBase := allocaBase) (tailPost := tailPost)
    a0 a1 a2 zp dq Z R buff live hlive hR hZ hk (live / 8 - 1) 0
    (BitVec.zeroExtend 64 buff) (BitVec.zeroExtend 64 (BitVec.ofNat 32 Z.length)) (by omega)
    (by simp) (by simp)
  rw [Nat.add_zero, Nat.mul_zero, Nat.sub_zero, BitVec.shiftLeft_zero, needwBytes_zero,
    List.drop_zero, List.append_nil] at L
  iStart as ⟨hzp, hnz, hbb, hbl, hbuf⟩
  wp_steps
  wp_jump
  iApply (L)
  iFrame

theorem bsW_fnV2Ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (P : List (BitVec 8) → List (BitVec 8) → BitVec 32 → Nat → Prop) (zp : BitVec 64)
    (Z R : List (BitVec 8)) (buff : BitVec 32) (live n : Nat) (v : BitVec 32) (dq : Dfrac)
    (hlive : live ≤ 32) (hn : live % 8 + n ≤ 32) (hR : live / 8 ≤ R.length)
    (hZ : Z.length + live / 8 < 2 ^ 31)
    (hP : P (Z ++ needwBytes buff (live / 8)) (R.drop (live / 8))
      ((buff <<< (8 * (live / 8))) ||| (v <<< ((32 - (live % 8 + n)) % 32))) (live % 8 + n)) :
    FnV2Ok onExit (CallCfg.ofFn pl bsWMachCFG bsWHints 0 .sysv)
      (CodeAtomLoaded bsWAtom pl) bsWIR (bsWModelSpec P zp Z R buff live n v dq) := by
  unfold bsWModelSpec
  v2_start as [#hctx [%hargs [hzp [hnz [hbb [hbl hbuf]]]]]]
  obtain ⟨hn1, hv⟩ := hargs
  wp_steps
  wp_branch hbr
  · -- `bsLive <= 7`: nothing to move
    have hle : live ≤ 7 := by
      simp only [AtomSep.conditionHolds_LE_subPState] at hbr
      rw [sle_ofNat32 live 7 (by omega) (by omega)] at hbr
      simpa using hbr
    iApply (from4 P a0 a1 a2 zp dq Z R buff live n v hn1 hv hle hn hP)
    iFrame
  · -- `bsLive >= 8`: `bsNEEDW`'s loop
    have hgt : 8 ≤ live := by
      simp only [AtomSep.conditionHolds_LE_subPState] at hbr
      rw [sle_ofNat32 live 7 (by omega) (by omega)] at hbr
      simp only [decide_eq_false_iff_not, Nat.not_le] at hbr
      omega
    iApply (from1 P a0 a1 a2 zp dq Z R buff live n v hn1 hv hlive hgt hn hR hZ hP)
    iFrame

/-- **`bsW`, as compiled by clang -O2 for AArch64, leaves the state the C code computes.** For
every placement `pl` of its code atom (the 112 bytes of `.text.bsW` in `compress.o`), every
AAPCS64 call with `s` owning the four fields and `zbits` pointing to `Z ++ R` (`numZ = Z.length`,
`bsLive = live ≤ 32`, `live % 8 + n ≤ 32`, at least `live / 8` bytes in `R`, and
`numZ + live / 8 < 2 ^ 31` so that the index of every byte written is a non-negative `Int32`),
and every property `P` of
the state the C code leaves (`hP`: `bsNEEDW` moves `live / 8` bytes from the top of `bsBuff` to
`zbits[numZ ..]`, `bsLive` becomes `live % 8 + n`, `v` is or-ed into `bsBuff` shifted left by
`32 - bsLive - n` mod 32), the call returns to `x30` (`AbiCallOk` is total correctness: no fault,
and it terminates) with the callee-saved registers and `sp` preserved, no stack used, all other
memory unchanged, and a state with property `P`. -/
theorem bsW_model (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (P : List (BitVec 8) → List (BitVec 8) → BitVec 32 → Nat → Prop) (zp : BitVec 64)
    (Z R : List (BitVec 8)) (buff : BitVec 32) (live n : Nat) (v : BitVec 32) (dq : Dfrac)
    (hlive : live ≤ 32) (hn : live % 8 + n ≤ 32) (hR : live / 8 ≤ R.length)
    (hZ : Z.length + live / 8 < 2 ^ 31)
    (hP : P (Z ++ needwBytes buff (live / 8)) (R.drop (live / 8))
      ((buff <<< (8 * (live / 8))) ||| (v <<< ((32 - (live % 8 + n)) % 32))) (live % 8 + n)) :
    AbiCallOk onExit (pl.atomAddr bsWAtom.id) (CodeAtomLoaded bsWAtom pl)
      (bsWModelSpec P zp Z R buff live n v dq).toAbiSpec :=
  liftFn_abiCallOk_decompiled_noRelocs bsWAtom bsWMachCFG bsWHints bsWIR
    (bsWModelSpec P zp Z R buff live n v dq) Entails.rfl bsW_decompiled
    (bsW_fnV2Ok onExit pl P zp Z R buff live n v dq hlive hn hR hZ hP)
    (hchkSpec := by dsimp only [bsWModelSpec, CallSpec.fn3_void]; decide)

end Bzip2ProofLib.Fn.bsW
