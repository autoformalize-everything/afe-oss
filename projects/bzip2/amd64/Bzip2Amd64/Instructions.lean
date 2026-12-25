import X86Demo.Proofs.Instructions
import Bzip2Amd64.Call

/-!
# Integer rules for registers, flat data memory, jumps and return

These are rules for the model's dispatcher. The memory rules accept any address
expression, including a scaled index, under mapped-byte and alignment assumptions.
The narrow writes keep all the information the next instruction can see, including
the zero extension of a skipped CMOV.
-/

namespace Bzip2Amd64.Instructions
open X86 X86.User X86.Insn X86.User.WpEnv

/-- Unsigned low byte, with no assumption on the rest of the register. -/
def byte (v : U64) : Byte := v.slice 0 8

/-- A 32-bit write to a general register. -/
def word (v : U64) : U64 := Bits.zext 64 (v.slice 0 32)

/-- MOVZX from a byte into a 32-bit destination. -/
def extend (v : U64) : U64 := Bits.zext 64 (Bits.zext 32 (byte v))

/-- Address calculation with the current integer registers, including scaled indexes. -/
def effectiveOffset (a : IntRegs) (addr : Address) : U64 :=
  Bits.zext 64 (Bits.zext addr.width
    ((match addr.origin with
      | .rip => a.rip
      | .regs base index =>
        (base.map a.gpr.get).getD 0#64 +
          (index.map fun i => a.gpr.get i.reg <<< i.scale.shift).getD 0#64) + addr.disp))

variable {s : WpEnv} {a : IntRegs} {x : InstrState} {Q : IntRegs → Contents → Prop}
  {g src : Gpr}

theorem effectiveAddress_eq (r : Regs) (addr : Address) :
    Insn.effectiveAddress addr s.env r = .ret (effectiveOffset (intRegs r.user) addr, r) := by
  cases addr with
  | mk seg origin disp addressSize =>
    cases origin <;> rfl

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

/-- A register comparison of 32-bit integers. -/
theorem cmp32 (k : Q { a with flags :=
    (compareFlags ((a.gpr.get g).slice 0 32) ((a.gpr.get src).slice 0 32) a.flags) } x.mem) :
    s.Computes (.arithmetic (.cmp .b32 (.reg (.low g) (.reg (.low src))))) a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

/-- A register comparison of 64-bit integers. -/
theorem cmp64 (k : Q { a with flags :=
    (compareFlags (a.gpr.get g) (a.gpr.get src) a.flags) } x.mem) :
    s.Computes (.arithmetic (.cmp .b64 (.reg (.low g) (.reg (.low src))))) a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

/-- A 32-bit comparison with an immediate operand. -/
theorem cmp32Imm {v : Bits 32} (k : Q { a with flags :=
    (compareFlags ((a.gpr.get g).slice 0 32) v a.flags) } x.mem) :
    s.Computes (.arithmetic (.cmp .b32 (.reg (.low g) (.imm v)))) a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

/-- A 32-bit register ALU operation when the next step does not depend on flags. -/
theorem alu32 (op : AluOp)
    (k : ∀ f, f.df = a.flags.df → Q { a.set g (Bits.zext 64
      (op.apply ((a.gpr.get g).slice 0 32) ((a.gpr.get src).slice 0 32))) with flags := f } x.mem) :
    s.Computes (.arithmetic (.alu op .b32
      (.inPlace (.reg (.low g) (.reg (.low src)))) .set)) a x Q := by
  rintro r _ rfl
  cases op
  case add | sub => exact ⟨rfl, _, rfl, k _ (by rfl)⟩
  all_goals
    refine ⟨trivial, fun free _ => ?_⟩
    cases free
    · exact ⟨rfl, _, rfl, k _ (by rfl)⟩
    · exact ⟨trivial, fun _ _ => ⟨rfl, _, rfl, k _ (by rfl)⟩⟩

/-- The immediate form of the 32-bit ALU rule. -/
theorem alu32Imm (op : AluOp) {v : Bits 32}
    (k : ∀ f, f.df = a.flags.df → Q { a.set g (Bits.zext 64
      (op.apply ((a.gpr.get g).slice 0 32) v)) with flags := f } x.mem) :
    s.Computes (.arithmetic (.alu op .b32
      (.inPlace (.reg (.low g) (.imm v))) .set)) a x Q := by
  rintro r _ rfl
  cases op
  case add | sub => exact ⟨rfl, _, rfl, k _ (by rfl)⟩
  all_goals
    refine ⟨trivial, fun free _ => ?_⟩
    cases free
    · exact ⟨rfl, _, rfl, k _ (by rfl)⟩
    · exact ⟨trivial, fun _ _ => ⟨rfl, _, rfl, k _ (by rfl)⟩⟩

/-- A 64-bit immediate ALU operation with unconstrained flags. -/
theorem alu64Imm (op : AluOp) {v : U64}
    (k : ∀ f, f.df = a.flags.df → Q { a.set g (op.apply (a.gpr.get g) v) with flags := f } x.mem) :
    s.Computes (.arithmetic (.alu op .b64
      (.inPlace (.reg (.low g) (.imm v))) .set)) a x Q := by
  rintro r _ rfl
  cases op
  case add | sub => exact ⟨rfl, _, rfl, k _ (by rfl)⟩
  all_goals
    refine ⟨trivial, fun free _ => ?_⟩
    cases free
    · exact ⟨rfl, _, rfl, k _ (by rfl)⟩
    · exact ⟨trivial, fun _ _ => ⟨rfl, _, rfl, k _ (by rfl)⟩⟩

/-- A 32-bit INC when its flags are not live. -/
theorem inc32
    (k : ∀ f, f.df = a.flags.df → Q { a.set g (Bits.zext 64 ((a.gpr.get g).slice 0 32 + 1#32))
      with flags := f } x.mem) :
    s.Computes (.arithmetic (.unary .inc .b32 (.inPlace (.reg (.low g))) .set)) a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k _ (by rfl)⟩

/-- TEST of a 32-bit register against itself exposes ZF, SF and OF, and keeps DF. -/
theorem test32Self
    (k : ∀ f, f.zf = ((a.gpr.get g).slice 0 32 == 0#32) →
      f.sf = ((a.gpr.get g).slice 0 32).msb → f.of = false → f.df = a.flags.df →
      Q { a with flags := f } x.mem) :
    s.Computes (.arithmetic (.test .b32 (.reg (.low g)) (.reg (.low g)))) a x Q := by
  rintro r _ rfl
  change (∀ f, f.zf = ((r.gpr.get g).slice 0 32 == 0#32) →
    f.sf = ((r.gpr.get g).slice 0 32).msb → f.of = false → f.df = r.flags.df →
    Q { intRegs r.user with flags := f } x.mem) at k
  rw [← BitVec.and_self (x := (r.gpr.get g).slice 0 32)] at k
  refine ⟨trivial, fun free _ => ?_⟩
  cases free
  · exact ⟨rfl, _, rfl, k _ rfl rfl rfl (by rfl)⟩
  · exact ⟨trivial, fun _ _ => ⟨rfl, _, rfl, k _ rfl rfl rfl (by rfl)⟩⟩

/-- TEST of a low byte against an immediate exposes ZF, SF and OF, and keeps DF. -/
theorem test8Imm {v : Byte}
    (k : ∀ f, f.zf = ((byte (a.gpr.get g) &&& v) == 0#8) →
      f.sf = (byte (a.gpr.get g) &&& v).msb → f.of = false → f.df = a.flags.df →
      Q { a with flags := f } x.mem) :
    s.Computes (.arithmetic (.test .b8 (.reg (.low g)) (.imm v))) a x Q := by
  rintro r _ rfl
  change (∀ f, f.zf = (((r.gpr.get g).slice 0 8 &&& v) == 0#8) →
    f.sf = ((r.gpr.get g).slice 0 8 &&& v).msb → f.of = false → f.df = r.flags.df →
    Q { intRegs r.user with flags := f } x.mem) at k
  refine ⟨trivial, fun free _ => ?_⟩
  cases free
  · exact ⟨rfl, _, rfl, k _ rfl rfl rfl (by rfl)⟩
  · exact ⟨trivial, fun _ _ => ⟨rfl, _, rfl, k _ rfl rfl rfl (by rfl)⟩⟩

/-- LEA computes an address without touching memory or flags. -/
theorem lea32 {addr : Address}
    (k : Q (a.set g (Bits.zext 64 (Bits.zext 32 (effectiveOffset a addr)))) x.mem) :
    s.Computes (.move (.lea .b32 g addr)) a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

/-- A mapped byte at any flat data address can be located without tearing. -/
theorem byteLocation {r : Regs} {la : U64} {kind Q'} {v : Byte}
    (o : Ordinary s.config r) (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (held : PointsTo s.space s.footprint x.mem kind la.toNat [v])
    (low : la.toNat < 2 ^ 47)
    (k : ∀ loc, loc = s.space.loc kind la.toNat 1 → loc.length = 1 →
      (∀ cpu, Physical.tears cpu .ordinary (loc.headD 0) loc.length = .ret false) →
      Q' loc r x) :
    s.Runs (Sem.locate .ds la 1 kind) r x Q' := by
  have span : Span la 1 := ⟨by omega, by omega⟩
  have ⟨p, (found : s.space.lookup kind la.toNat = some p), _, _⟩ := held.head
  refine .bind (.done (o.linearAligned (.flat rfl span) span) ?_)
  refine .bind (.done (o.programAccess _) ?_)
  rw [Physical.locate, show min 1 (pageBytes - la.toNat % pageBytes) = 1 by
    unfold pageBytes; omega,
    if_pos (by rfl), Physical.locateLines, if_pos (leb_iff.2 (by unfold lineBytes; omega))]
  obtain ⟨m, mapped, rfl⟩ := Option.map_eq_some_iff.1 found
  refine .lift (.bind (.translate plain low found restarts (k _ ?_ rfl fun cpu => ?_)))
  · simp [AddressSpace.loc, found]
  · have inside : (m.frame * pageBytes + la.toNat % pageBytes) % 8 + 1 ≤ 8 := by omega
    simp [Physical.tears, Physical.tearing, Physical.within, inside]
    rfl

/-- Read a mapped byte, including the single-byte memory access of MOVZX. -/
theorem loadByte {r : Regs} {la : U64} {v : Byte} {R : Bits 8 → Regs → InstrState → Prop}
    (o : Ordinary s.config r) (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (held : PointsTo s.space s.footprint x.mem .read la.toNat [v])
    (low : la.toNat < 2 ^ 47)
    (k : R v r x) :
    s.Runs (Sem.locate .ds la 1 .read) r x
      (fun loc r y => s.Runs (Sem.load 8 loc) r y R) := by
  refine byteLocation o plain restarts held low fun loc here one whole => ?_
  refine .bind (.done rfl (.lift ?_))
  rw [Physical.load, Physical.split, whole]
  refine ⟨trivial, .inl ⟨here ▸ X86.User.WpEnv.permits_loc, fun seen same => ?_⟩⟩
  have value : v = 0#8 ||| Bits.zext 8 (seen.read (8 * loc.length) loc) <<< 0 := by
    rw [Contents.read, one, here, show (1 : Nat) = [v].length by rfl, held.seen same]
    simp [Bits.ofBytes, Bits.ofList, Bits.zext]
  rwa [value] at k

/-- MOVZX from a byte at an arbitrary flat data address, including scaled indexes. -/
theorem movzxByteMem {addr : Address} {v : Byte}
    (seg : addr.seg = .ds) (low : (effectiveOffset a addr).toNat < 2 ^ 47)
    (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (held : PointsTo s.space s.footprint x.mem .read (effectiveOffset a addr).toNat [v])
    (k : Q (a.set g (Bits.zext 64 (Bits.zext 32 v))) x.mem) :
    s.Computes (.move (.extend .unsigned .b32 g .b8 (.mem addr))) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl ?_)
  simp only [Instr.exec, Insn.Move.run, Insn.RegMem.read, Insn.readMem,
    Insn.locateMem, seg]
  refine .bind (.bind (.bind (.done (effectiveAddress_eq (s := s) r addr) ?_)))
  refine loadByte o plain restarts held low ?_
  exact .done rfl ⟨rfl, _, rfl, k⟩

/-- Locate four aligned bytes of a flat data operand in one atomic access. -/
theorem wordLocation {r : Regs} {la : U64} {kind Q'} {old : List Byte}
    (o : Ordinary s.config r) (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (held : PointsTo s.space s.footprint x.mem kind la.toNat old)
    (size : old.length = 4) (aligned : la.toNat % 4 = 0)
    (low : la.toNat + 4 ≤ 2 ^ 47)
    (k : ∀ loc, loc = s.space.loc kind la.toNat 4 → loc.length = 4 →
      (∀ cpu, Physical.tears cpu .ordinary (loc.headD 0) loc.length = .ret false) →
      Q' loc r x) :
    s.Runs (Sem.locate .ds la 4 kind) r x Q' := by
  have span : Span la 4 := ⟨by omega, by omega⟩
  have ⟨p, (found : s.space.lookup kind la.toNat = some p), _⟩ := held.at (k := 0) (by omega)
  refine .bind (.done (o.linearAligned (.flat rfl span) span) ?_)
  refine .bind (.done (o.programAccess _) ?_)
  rw [Physical.locate, show min 4 (pageBytes - la.toNat % pageBytes) = 4 by
    unfold pageBytes; omega,
    if_pos (by rfl), Physical.locateLines, if_pos (leb_iff.2 (by unfold lineBytes; omega))]
  obtain ⟨m, mapped, rfl⟩ := Option.map_eq_some_iff.1 found
  refine .lift (.bind (.translate plain (by omega) found restarts (k _ ?_ rfl fun cpu => ?_)))
  · have next j (within : j < 4) : s.space.lookup kind (la.toNat + j) =
        some (m.frame * pageBytes + la.toNat % pageBytes + j) := by
      have page : (la.toNat + j) / pageBytes = la.toNat / pageBytes := by
        unfold pageBytes; omega
      rw [AddressSpace.lookup, page, mapped, Option.map_some]
      exact congrArg some (by unfold pageBytes PAddr; omega)
    simp [AddressSpace.loc, List.range'_succ, Nat.add_assoc, next, found]
  · have div4 : (m.frame * pageBytes + la.toNat % pageBytes) % 4 = 0 := by
      unfold pageBytes; omega
    have inside : (m.frame * pageBytes + la.toNat % pageBytes) % 8 + 4 ≤ 8 := by omega
    simp [Physical.tears, Physical.tearing, Physical.within, List.range'_succ, inside]
    rfl

/-- Store an arbitrary 32-bit value at any aligned flat data address. -/
theorem storeWord {r : Regs} {la : U64} {v : Bits 32} {old : List Byte}
    {R : Unit → Regs → InstrState → Prop}
    (o : Ordinary s.config r) (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (held : PointsTo s.space s.footprint x.mem .write la.toNat old)
    (size : old.length = 4) (aligned : la.toNat % 4 = 0)
    (low : la.toNat + 4 ≤ 2 ^ 47)
    (k : R () r { x with mem := s.space.store x.mem la.toNat v.toBytes }) :
    s.Runs (Sem.locate .ds la 4 .write) r x
      (fun loc r y => s.Runs (Sem.store loc v) r y R) := by
  refine wordLocation o plain restarts held size aligned low fun loc here four whole => ?_
  refine .bind (.done rfl (.lift ?_))
  have zip : loc.place v = loc.zip v.toBytes := by
    apply List.ext_getElem <;> simp [Loc.place, Bits.toBytes, four]
  have places : (loc.place v).loc = _ := (loc.place_loc v).trans here
  rw [AddressSpace.store, show v.toBytes.length = 4 by rfl, ← here, ← zip] at k
  rw [Physical.store, Physical.split, whole]
  have writes : s.footprint.Writes (s.space.loc .write la.toNat 4) := by
    simpa only [size] using held.writes
  exact ⟨(places ▸ X86.User.WpEnv.permits_loc :), (places ▸ writes :), k⟩

/-- MOV from any 32-bit register to an aligned flat data address. -/
theorem mov32Mem {addr : Address} {old : List Byte}
    (seg : addr.seg = .ds) (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (held : PointsTo s.space s.footprint x.mem .write (effectiveOffset a addr).toNat old)
    (size : old.length = 4) (aligned : (effectiveOffset a addr).toNat % 4 = 0)
    (low : (effectiveOffset a addr).toNat + 4 ≤ 2 ^ 47)
    (k : Q a (s.space.store x.mem (effectiveOffset a addr).toNat
      ((a.gpr.get src).slice 0 32).toBytes)) :
    s.Computes (.move (.mov .b32 (.mem addr (.reg (.low src))))) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl ?_)
  simp only [Instr.exec, Insn.Move.run, Insn.TwoOperands.readRight, Insn.RegImm.read,
    Insn.TwoOperands.left, Insn.RegMem.write, Insn.writeMem, Insn.locateMem, seg]
  refine .bind (.done rfl ?_)
  refine .bind (.bind (.done (effectiveAddress_eq (s := s) r addr) ?_))
  refine storeWord o plain restarts held size aligned low ?_
  exact ⟨rfl, _, rfl, k⟩

/-- Relative near JMP on a 64-bit code segment. -/
theorem jmp {offset : U64} (low : (a.rip + offset).toNat < 2 ^ 47)
    (k : Q { a with rip := a.rip + offset } x.mem) :
    s.Computes (.branch (.jmp .b64 offset)) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl ?_)
  simp only [Instr.exec, Insn.Branch.run]
  refine .bind (.done rfl ?_)
  exact .jump o low ⟨rfl, _, rfl, k⟩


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

/-- The address of `base + index * scale + disp`, when it does not wrap. -/
theorem effectiveOffset_indexed (a : IntRegs) (seg : Seg) (base index : Gpr) (scale : Scale)
    (disp : U64)
    (fits : (a.gpr.get base).toNat + (a.gpr.get index).toNat * 2 ^ scale.shift + disp.toNat
      < 2 ^ 64) :
    (effectiveOffset a ⟨seg, .regs (some base) (some ⟨index, scale⟩), disp, .b64⟩).toNat =
      (a.gpr.get base).toNat + (a.gpr.get index).toNat * 2 ^ scale.shift + disp.toNat := by
  change BitVec.toNat _ + BitVec.toNat _ * _ + BitVec.toNat _ < _ at fits
  change BitVec.toNat _ = BitVec.toNat _ + BitVec.toNat _ * _ + BitVec.toNat _
  have h : BitVec.toNat (a.gpr.get base + a.gpr.get index <<< scale.shift + disp) =
      BitVec.toNat (a.gpr.get base) + BitVec.toNat (a.gpr.get index) * 2 ^ scale.shift +
        BitVec.toNat disp := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    generalize BitVec.toNat (a.gpr.get index) * 2 ^ scale.shift = k at fits ⊢
    omega
  rw [← h]
  have whole : ∀ v : U64, Bits.zext 64 (Bits.zext 64 v) = v := fun v => by
    simp [Bits.zext]
  exact congrArg BitVec.toNat (whole _)

theorem equal_compare {n : Nat} (x y : Bits n) (f : Flags) :
    Cond.equal.holds (compareFlags x y f) = decide (x = y) := by
  change (x - y == 0#n) = _
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have := congrArg (· + y) h
    simpa [BitVec.sub_add_cancel] using this
  · intro h
    simp [h]

theorem notEqual_compare {n : Nat} (x y : Bits n) (f : Flags) :
    Cond.notEqual.holds (compareFlags x y f) = !decide (x = y) := by
  rw [← equal_compare x y f]
  rfl

/-- Signed `>` on two 32-bit values that are not negative. -/
theorem greater_compare32 (i j : Nat) (f : Flags) (hi : i < 2 ^ 31) (hj : j < 2 ^ 31) :
    Cond.greater.holds (compareFlags (BitVec.ofNat 32 i) (BitVec.ofNat 32 j) f) =
      decide (j < i) := by
  have small : ∀ k, k < 2 ^ 31 → (BitVec.ofNat 32 k).msb = false := fun k h => by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, decide_eq_false_iff_not]
    omega
  have msb : ∀ x : Bits 32, Bits.msb x = BitVec.msb x := fun x =>
    (BitVec.msb_eq_getLsbD_last x).symm
  simp only [Cond.holds, compareFlags, subFlags, resultFlags, msb, BitVec.msb_and,
    BitVec.msb_xor, small i hi, small j hj]
  rw [BitVec.msb_eq_decide]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, beq_iff_eq,
    bne_self_eq_false, Bool.false_bne, Bool.false_and, decide_eq_false_iff_not,
    decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

end Bzip2Amd64.Instructions
