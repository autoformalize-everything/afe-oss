module

public import fn.unRLE_obuf_to_output_FAST.Spec
public import fn.unRLE_obuf_to_output_FAST.Decomp
public import Bzip2ProofLib.Atoms.Bzlib
public import ProofLib.VDec.V2
public import ProofLib.VDec.IR.BV
import ProofLib.IPM

public section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Bzip2ProofLib.Fn.unRLE_obuf_to_output_FAST

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open VDec.IR VDec.Lift VDec.V2
open Bzip2ProofLib.Atoms.Bzlib Bzip2ProofLib.Decomp.unRLE_obuf_to_output_FAST

structure Context where
  s : X
  u : Input
  cfg : CallCfg
  onExit : ProcessOutcome → Prop
  base : AllocaId → X

abbrev mem (c : Context) (p : X) (a : W) :=
  memory c.s c.u (c.cfg.symAddr 0) (c.cfg.symAddr 1) p a

abbrev initial (c : Context) := mem c c.u.out c.u.avail

@[expose] def done (c : Context) : SepProp := ∃ₛ (p : X) (a : W), mem c p a

abbrev go (c : Context) (id : Nat) (args : List Val) :=
  wpBlock c.onExit c.cfg unRLE_obuf_to_output_FASTIR c.base (fun _ => done c) id args

theorem hideW (p : X) (x : W) : ptsTo p .full (leBytes32 x) ⊢ wordCell p := by
  unfold wordCell
  iStart as h
  iExists x
  iFrame

theorem hideB (p : X) (x : B) : ptsTo p .full [x] ⊢ byteCell p := by
  unfold byteCell
  iStart as h
  iExists x
  iFrame

/-- Reassemble the independent tPos and k0 cells for an eight-byte access. -/
theorem joinPos (s : X) (x y : W) :
    (ptsTo (s + 60#64) .full (leBytes32 x) ∗ ptsTo (s + 64#64) .full (leBytes32 y)) ⊢
    ptsTo (s + 60#64) .full (leBytes32 x ++ leBytes32 y) := by
  rw [ptsTo_append (by simp), BitVec.add_assoc]
  exact Entails.rfl

theorem splitPos (s : X) (x y : W) :
    ptsTo (s + 60#64) .full (leBytes32 x ++ leBytes32 y) ⊢
    (wordCell (s + 60#64) ∗ wordCell (s + 64#64)) := by
  rw [ptsTo_append (by simp), BitVec.add_assoc]
  iStart as ⟨h1, h2⟩
  iSplitL [h1]
  · iApply (hideW _ x)
    iFrame
  · iApply (hideW _ y)
    iFrame

theorem storedPos (s : X) (v : X) :
    ptsTo (s + 60#64) .full (leBytes64 v) ⊢
    (wordCell (s + 60#64) ∗ wordCell (s + 64#64)) := by
  rw [leBytes64_eq_append32]
  exact splitPos _ _ _

theorem joinCount (p : X) (a lo : W) :
    (ptsTo (p + 32#64) .full (leBytes32 a) ∗ ptsTo (p + 36#64) .full (leBytes32 lo)) ⊢
    ptsTo (p + 32#64) .full (leBytes32 a ++ leBytes32 lo) := by
  rw [ptsTo_append (by simp), BitVec.add_assoc]
  exact Entails.rfl

/-- After the paired store the next iteration needs the exact low
word (avail_out). The other word (total_out_lo32) may be hidden. -/
theorem storedCount (p : X) (a lo : W) :
    ptsTo (p + 32#64) .full (leBytes64 (a.zeroExtend 64 ||| lo.zeroExtend 64 <<< 32)) ⊢
    (ptsTo (p + 32#64) .full (leBytes32 a) ∗ wordCell (p + 36#64)) := by
  rw [leBytes64_eq_append32, ptsTo_append (by simp), BitVec.add_assoc,
    show (a.zeroExtend 64 ||| lo.zeroExtend 64 <<< 32).extractLsb' 0 32 = a by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp [hj, show j < 64 by omega]]
  iStart as ⟨ha, hl⟩
  iDestruct (hideW _ _) with [hl] as hl
  iFrame

theorem scale (x : W) : x.zeroExtend 64 <<< 2 = BitVec.ofNat 64 (4 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, toNat_zeroExtend_eq (by decide), BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  omega

theorem entry (base : X) (dq : Dfrac) (bs : List B) (idx : W)
    (bound : 4 * idx.toNat + 4 ≤ bs.length) :
    ptsTo base dq bs ⊢ ∃ₛ (v : List B), ⌜v.length = 4⌝ ∗
      ptsTo (base + (idx.zeroExtend 64 <<< 2)) dq v ∗
      (ptsTo (base + (idx.zeroExtend 64 <<< 2)) dq v -∗ ptsTo base dq bs) := by
  rw [scale]
  iStart as h
  iFocusRo h at 4 * idx.toNat, 4 as [h1 h2]
  iExists ((bs.drop (4 * idx.toNat)).take 4)
  iSplit
  · simp only [List.length_take, List.length_drop]; omega
  iFrame

abbrev cursor (u : Input) (i : Nat) := u.out + BitVec.ofNat 64 i

theorem outputByte (u : Input) (i : Nat) (h : i < u.avail.toNat) :
    buffer u ⊢ ∃ₛ (bs : List B), ⌜bs.length = 1⌝ ∗ ptsTo (cursor u i) .full bs ∗
      (∀ₛ (b : B), ptsTo (cursor u i) .full [b] -∗ buffer u) := by
  unfold buffer cursor
  iStart as ⟨%bs, %hlen, hbs⟩
  iFocus hbs at i, 1 as [h1 h2]
  iExists ((bs.drop i).take 1)
  iSplit
  · simp only [List.length_take, List.length_drop]; omega
  iSplitL [h1]
  · iFrame
  iIntros %b hb
  iSpecialize h2 with [b] %(rfl) hb
  iExists (bs.take i ++ [b] ++ bs.drop (i + 1))
  iSplit
  · simp; omega
  iFrame

/-- All links in registers come from a 32-bit load, even when the shift uses X. -/
theorem linkShift (w : W) :
    w.zeroExtend 64 >>> 8 = (w >>> 8).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_zeroExtend_eq (by decide), BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
    toNat_zeroExtend_eq (by decide)]

theorem ttBound (u : Input) (t : W)
    (h : ConditionHolds .CS (subPState t (u.size * 100000#32)) = false) :
    4 * t.toNat + 4 ≤ u.table.length := by
  rw [conditionHolds_CS_subPState_toNat, decide_eq_false_iff_not] at h
  have := u.ht
  omega

theorem randExtend (x : W) (h : x.toNat < 512) : x.signExtend 64 = x.zeroExtend 64 := by
  apply BitVec.signExtend_eq_setWidth_of_msb_false
  rw [BitVec.msb_eq_decide, decide_eq_false_iff_not]
  omega

/-- The conditional increment after loading BZ2_rNums wraps 511 to zero. -/
theorem randNext (x : W) (h : x.toNat < 512) (p : X) (flag : B) :
    ptsTo p .full (leBytes32
      (if ConditionHolds .EQ (subPState (x + 1#32) 512#32) then 0#32 else x + 1#32)) ⊢
      randomIndex p flag := by
  unfold randomIndex
  iStart as hp
  iExists (if ConditionHolds .EQ (subPState (x + 1#32) 512#32) then 0#32 else x + 1#32)
  iSplit
  · intro _
    simp only [conditionHolds_EQ_subPState, beq_iff_eq]
    split
    · decide
    · rename_i ne
      have : (x + 1#32).toNat ≠ 512 := fun he => ne (BitVec.eq_of_toNat_eq he)
      rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl] at this ⊢
      omega
  iFrame

theorem byteBound (b : B) : (b.zeroExtend 32).toNat < 256 := by
  rw [toNat_zeroExtend_eq (by decide)]
  exact b.isLt

theorem maskBound (x : W) : (x &&& 255#32).toNat < 256 := by
  rw [BitVec.toNat_and, show (255#32).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

theorem crcBound (u : Input) (ch crc : W) (h : ch.toNat < 256) :
    4 * (ch ^^^ crc >>> 24).toNat + 4 ≤ u.crc.length := by
  rw [BitVec.toNat_xor, BitVec.toNat_ushiftRight]
  have hcrc := crc.isLt
  have h' : (ch.toNat ^^^ (crc.toNat >>> 24)) < 2^8 :=
    Nat.xor_lt_two_pow h (by rw [Nat.shiftRight_eq_div_pow]; omega)
  have := u.hc
  omega

theorem roomPositive (a : W) (hne : a ≠ 0#32) : 0 < a.toNat := by
  apply Nat.pos_of_ne_zero
  exact fun h => hne (BitVec.eq_of_toNat_eq h)

theorem predRoom (a : W) (h : 0 < a.toNat) : (a - 1#32).toNat + 1 = a.toNat := by
  rw [BitVec.toNat_sub, show (1#32).toNat = 1 from rfl]; omega

theorem skipRoom (a : W) (j : Nat) (h : j < a.toNat) :
    (a - BitVec.ofNat 32 j).toNat + j = a.toNat := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := a.isLt
  omega

theorem longRun (x : W) :
    ((x &&& 255#32) + 4#32).slt 1#32 = false := by
  have := maskBound x
  rw [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_add, show (4#32).toNat = 4 from rfl]
  change decide (_ < (1 : Int)) = false
  rw [decide_eq_false_iff_not]
  split <;> omega

end Bzip2ProofLib.Fn.unRLE_obuf_to_output_FAST
