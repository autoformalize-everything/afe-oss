import X86Demo.Proofs.Instructions
import Bzip2Amd64.Call

/-!
# Integer rules for register code and near return

These are rules for the model's dispatcher. The narrow writes keep all the information
the next instruction can see, including the zero extension of a skipped CMOV.
-/

namespace Bzip2Amd64.Instructions
open X86 X86.User X86.Insn X86.User.WpEnv

/-- Unsigned low byte, with no assumption on the rest of the register. -/
def byte (v : U64) : Byte := v.slice 0 8

/-- A 32-bit write to a general register. -/
def word (v : U64) : U64 := Bits.zext 64 (v.slice 0 32)

/-- MOVZX from a byte into a 32-bit destination. -/
def extend (v : U64) : U64 := Bits.zext 64 (Bits.zext 32 (byte v))

variable {s : WpEnv} {a : IntRegs} {x : InstrState} {Q : IntRegs → Contents → Prop}
  {g src : Gpr}

theorem mov32 (k : Q (a.set g (word (a.gpr.get src))) x.mem) :
    s.Computes (.move (.mov .b32 (.reg (.low g) (.reg (.low src))))) a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

theorem movzx (k : Q (a.set g (extend (a.gpr.get src))) x.mem) :
    s.Computes (.move (.extend .unsigned .b32 g .b8 (.reg (.low src)))) a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

theorem cmp8 (k : Q { a with flags := (
    compareFlags (byte (a.gpr.get g)) (byte (a.gpr.get src)) a.flags) } x.mem) :
    s.Computes (.arithmetic (.cmp .b8 (.reg (.low g) (.reg (.low src))))) a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

theorem cmov32 {cond : Cond} (k : Q (a.set g (word
    (if cond.holds a.flags then a.gpr.get src else a.gpr.get g))) x.mem) :
    s.Computes (.move (.cmovcc cond .b32 (.inPlace g) (.reg (.low src)))) a x Q := by
  rintro r _ rfl
  refine .bind (.done rfl (.bind (.done rfl ?_)))
  change Q ((intRegs r.user).set g (word
    (if cond.holds r.flags then r.gpr.get src else r.gpr.get g))) x.mem at k
  cases h : cond.holds r.flags <;> rw [h] at k
  · refine .bind ⟨trivial, fun skip _ => ?_⟩
    cases skip <;> exact ⟨rfl, _, rfl, k⟩
  · exact ⟨rfl, _, rfl, k⟩

theorem ret {target : U64} (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (aligned : (a.gpr.get .rsp).toNat % 8 = 0) (low : (a.gpr.get .rsp).toNat < 2 ^ 47)
    (slot : PointsTo s.space s.footprint x.mem .read (a.gpr.get .rsp).toNat target.toBytes)
    (dest : target.toNat < 2 ^ 47)
    (k : Q { a.set .rsp (a.gpr.get .rsp + 8#64) with rip := target } x.mem) :
    s.Computes (.branch (.ret .b64 0#16)) a x Q := by
  rintro r o rfl
  have shadow : r.shadowEnabled = false := by
    simp [Regs.shadowEnabled, o.enforcement, CetControl.ofBits, Bits.bit]
  refine .bind (.done rfl (.bind (.bind (.done rfl ?_))))
  rw [Regs.shadowActive, shadow]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine .bind (.done (stackOffset o) (.bind ?_))
  rw [BitVec.add_zero]
  refine .mono (.loadSlot plain restarts aligned low o slot ?_) fun _ _ _ => .bind
  refine .bind (.done (moveStack o) ?_)
  let r' : Regs := { r with gpr := r.gpr.set .rsp (r.gpr.get .rsp + 8#64) }
  have o' : Ordinary s.config r' := { o with user := { o.user with } }
  refine .done rfl (.bind (.jump (target := target) o' dest ?_))
  refine .done (moveStack (o'.setRip target)) ?_
  have nop (t : Table Gpr U64) : t.set .rsp (t.get .rsp + 0#64) = t := by
    apply Table.ext
    intro g
    cases g <;> simp [Table.get_set']
  refine ⟨rfl, { (intRegs r.user).set .rsp (r.gpr.get .rsp + 8#64) with rip := target }, ?_, k⟩
  exact congrArg (fun t => { r' with gpr := t, rip := target }) (nop r'.gpr)

theorem byte_word (v : U64) : byte (word v) = byte v := by
  apply BitVec.eq_of_toNat_eq
  simp [byte, word, Bits.slice, Bits.zext]

theorem byte_extend (v : U64) : byte (extend v) = byte v := by
  apply BitVec.eq_of_toNat_eq
  simp [byte, extend, Bits.slice, Bits.zext]

theorem below (x y : Byte) (f : Flags) :
    Cond.below.holds (compareFlags x y f) = decide (x.toNat < y.toNat) := by
  simp only [Cond.holds, compareFlags, subFlags, Bits.msb, Bits.bit, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_not]
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.getLsbD, Nat.testBit, BitVec.toNat_sub, Bits.toNat, Nat.shiftRight_eq_div_pow]
  omega

theorem belowOrEqual (x y : Byte) (f : Flags) :
    Cond.belowOrEqual.holds (compareFlags x y f) = decide (x.toNat ≤ y.toNat) := by
  change (Cond.below.holds (compareFlags x y f) || (x - y == 0#8)) = _
  rw [below]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Bits.toNat,
    ← BitVec.toNat_inj, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem above (x y : Byte) (f : Flags) :
    Cond.above.holds (compareFlags x y f) = decide (y.toNat < x.toNat) := by
  change (!Cond.belowOrEqual.holds (compareFlags x y f)) = _
  rw [belowOrEqual]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

end Bzip2Amd64.Instructions
