import fn.sendMTFValues.StateMtf

/-!
# `sendMTFValues`: selectors and codes

The first two assertions of this section (`compress.c:455-458`) pass from the
chosen cut to the start of the selector initialization.
-/

namespace Bzip2.Bridge.Fn.sendMTFValues

open Bzip2.Bridge

/-- Assertions 3002 and 3003 take their successful branches. -/
theorem codes_count_asserts (E : Env) (c : Call) (st : Nat) (m : Mem)
    (h : AtChosen E c st m) :
    Reach E 2 (chosenCut c st) m
      (.bb2118 (.mem c.sb c.so) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
        (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups)
        (BitVec.ofNat 32 c.nSelectors)) m := by
  have hb := assert_bounds h.1.hyps.toInputs
  have hg : c.nGroups < 8 := hb.2.1
  have hs : c.nSelectors < 32768 ∧ c.nSelectors ≤ 18002 := hb.2.2.1
  have h1 : Reach E 1 (chosenCut c st) m
      (.bb2113 (.mem c.sb c.so) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
        (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups)
        (BitVec.ofNat 32 c.nSelectors)) m := by
    refine Reach.block ?_
    have b : ((Bits.slt (Bits.ofBitVec (BitVec.ofNat 32 c.nGroups))
        (Bits.ofBitVec (8 : BitVec 32))).branch).run m = .ok (true, m) := by
      have e8 : (8 : BitVec 32) = BitVec.ofNat 32 8 := by decide
      rw [e8]
      rw [br_slt c.nGroups 8 (by omega) (by omega)]
      simp [hg]
    simp only [step, chosenCut, bb2110, run_bind, b, run_pure, ↓reduceIte]
  have h2 : Reach E 1
      (.bb2113 (.mem c.sb c.so) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
        (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups)
        (BitVec.ofNat 32 c.nSelectors)) m
      (.bb2118 (.mem c.sb c.so) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
        (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups)
        (BitVec.ofNat 32 c.nSelectors)) m := by
    refine Reach.block ?_
    have b : ((Bits.slt (Bits.ofBitVec (BitVec.ofNat 32 c.nSelectors))
        (Bits.ofBitVec (32768 : BitVec 32)) &&&
        Bits.sle (Bits.ofBitVec (BitVec.ofNat 32 c.nSelectors))
          (Bits.ofBitVec (18002 : BitVec 32))).branch).run m = .ok (true, m) := by
      have e1 : (32768 : BitVec 32) = BitVec.ofNat 32 32768 := by decide
      have e2 : (18002 : BitVec 32) = BitVec.ofNat 32 18002 := by decide
      rw [e1, e2, Bits.slt_ofBitVec, Bits.sle_ofBitVec,
        slt_ofNat32 c.nSelectors 32768 (by omega) (by omega),
        bsW.sle_ofNat32 c.nSelectors 18002 (by omega) (by omega)]
      have hand : Bits.ofBool true &&& Bits.ofBool true = Bits.ofBool true := by decide
      simp [hs.1, hs.2, hand, Bits.run_branch]
    simp only [step, bb2113, run_bind, b, run_pure, ↓reduceIte]
  simpa using h1.trans h2

end Bzip2.Bridge.Fn.sendMTFValues
