import fn.BZ2_decompress.SymbolsLookEnd

/-!
# The bits of a symbol

The two shapes of the six arms: `GET_BITS(label1, zvec, zn)`, the first bits of a symbol
(`decompress.c:89`), and `GET_BIT(label2, zj)`, one more bit (`decompress.c:95-96`). Both set
the state, run the loop of `GET_BITS`, take the bits and go to the lookup.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Oracle.Stream.Decompress.Machine (Pc Ret getBits fill)
open Bzip2.Oracle.Stream.Decompress.Parser

namespace Sym

/-- The blocks an arm of the symbols runs, at most. -/
abbrev armBound : Nat := 20000100

/-- What an arm of the symbols proves of the label `pc`. -/
def Arm (E : Env) (pc : Pc) (L : Layout) (g : Ghost) (x : Locals) (s : PState) (m : Mem) : Prop :=
  ∃ k ≤ armBound, ∃ l m',
    (∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x pc)).run m =
      (Step.run (step E) fuel l).run m') ∧
    ArmPost E pc L g s m ((armF pc).run.run s).1 ((armF pc).run.run s).2 l m'

/-- The input ran out. -/
theorem arm_needInput {E L g pc x s f m m' k} (hp : IsSym pc)
    (hf : Filled L g pc x s f m m') (hk : k ≤ armBound)
    (run : ∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x pc)).run m =
      (Step.run (step E) fuel (exitBlock L x 0)).run m')
    (h : (armF pc).run.run s = (.error .needInput, f)) : Arm E pc L g x s m := by
  refine ⟨k, hk, _, m', run, ?_⟩
  rw [h]
  have ne : pc ≠ .magic4 := by
    rintro rfl
    exact absurd hp.1 (by decide)
  unfold ArmPost
  split
  · exact absurd rfl ne
  · exact ⟨hf.frame.mono (scratch_own L s), post_needInput hf⟩

/-- The bits were there: `a` blocks to the lookup, and then what the lookup proves. -/
theorem arm_looked {E L g pc x s s' m m' l' a} {r : Except Ret Next × PState} (hp : IsSym pc)
    (F : Frame (Own L s) m m') (own : Own L s' = Own L s)
    (st : Steps E a (labelBlock L x pc) m l' m') (ha : a ≤ 100)
    (en : End E L g 20000000 s' r l' m') (h : (armF pc).run.run s = r) :
    Arm E pc L g x s m := by
  have e := End.prepend st F own en
  obtain ⟨l, m'', ⟨k, hk, run⟩, F', p⟩ := e
  refine ⟨k, by unfold armBound; omega, l, m'', run, ?_⟩
  rw [h]
  exact armPost_of_sym hp F' p

/-- The state `getBits` leaves has `s`'s fields but for the reader's. -/
theorem Filled.same {L g pc x s f m m'} (h : Filled L g pc x s f m m') :
    Own L f = Own L s ∧ f.es = s.es ∧ f.N = s.N ∧ f.zn = s.zn ∧ f.zvec = s.zvec ∧
      f.tables = s.tables ∧ f.gSel = s.gSel := by
  rw [h.eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `GET_BITS(pc, zvec, zn)` and the lookup. -/
theorem bits_arm {E L g x s m} (pc label2 : Pc) (hp : IsSym pc)
    (hfirst : idx pc = 26 ∨ idx pc = 28 ∨ idx pc = 30)
    (harm : armF pc = symBitsF pc label2)
    {head take check refill hi latch : Label}
    (hset : step E (labelBlock L x pc) = gbSet L.dp (pcCode pc) head)
    (hloop : ∀ n, x.zn = Bits.ofBitVec n →
      GbLoop (step E) L.dp n head take check refill hi latch (exitBlock L x 0))
    (lk : Bits 32 → Label)
    (htake : ∀ n, x.zn = Bits.ofBitVec n →
      step E take = gbTakeVar L.dp n (fun v => pure (.jump (lk v))))
    (hlook : ∀ (v : UInt32) (s' : PState) m',
      Mid L g { x with zvec := Bits.ofBitVec v.toBitVec } s' m' → LookOk s' →
      s'.es = s.es → s'.N = s.N → n32 s'.zvec = Bits.ofBitVec v.toBitVec →
      End E L g 20000000 s' ((lookupF label2).run.run s') (lk (Bits.ofBitVec v.toBitVec)) m')
    (hinv : Inv pc s) (hrep : Rep L g pc x s m) : Arm E pc L g x s m := by
  have hzn1 : s.zn = s.tables[s.gSel]!.minLen := hinv.first hfirst rfl
  have C0 : SymC s := SymC.of_inv hinv.toInvCommon hp
  have hzn : s.zn ≤ 20 := by
    rw [hzn1]
    exact C0.table.minLen_le
  have hx : x.zn = Bits.ofBitVec (BitVec.ofNat 32 s.zn) :=
    (hrep.body.symbols (by have := hp.1; omega) (by have := hp.2; omega)).zn
  obtain ⟨k, hk, m', hf, run⟩ := label_bits hset (hloop _ hx) hinv hrep (by omega)
  have harm' : (armF pc).run.run s =
      if s.zn ≤ (fill { s with pc := pc } s.zn).bsLive then
        (lookupF label2).run.run
          { gbDrop (fill { s with pc := pc } s.zn) s.zn with
            zvec := (gbValue (fill { s with pc := pc } s.zn) s.zn).toNat }
      else (.error .needInput, fill { s with pc := pc } s.zn) := by
    rw [harm]
    have e : (symBitsF pc label2).run.run s = ((getBits pc s.zn >>= fun v => do
        modify fun m => { m with zvec := v.toNat }
        lookupF label2) : OM Next).run.run s := rfl
    rw [e, run_getBits_bind]
    split <;> rfl
  by_cases h : s.zn ≤ (fill { s with pc := pc } s.zn).bsLive
  case neg =>
    rw [ite_eq_right h] at harm'
    exact arm_needInput (k := k) hp hf (by unfold armBound; omega)
      (fun fuel => by rw [run, ite_eq_right h]) harm'
  rw [ite_eq_left h] at harm'
  have hbl : (fill { s with pc := pc } s.zn).bsLive < 32 := hf.inv.bsLive
  obtain ⟨m'', F, hc, hr, hstep⟩ := gbTakeVar_run (L := L) (g := g) (nn := s.zn)
    (fun v => pure (.jump (lk v))) _ m' hf.core hf.reader hbl h (by omega)
  have hf' := hf.take F hc hr
  have s0 : Steps E k (labelBlock L x pc) m take m' :=
    ⟨k, le_refl _, fun fuel => by rw [run, ite_eq_left h]⟩
  have s1 : Steps E 1 take m'
      (lk (Bits.ofBitVec (gbValue (fill { s with pc := pc } s.zn) s.zn).toBitVec)) m'' := by
    refine Steps.one ?_
    rw [htake _ hx, hstep]
    rfl
  have hlt := gbValue_lt (fill { s with pc := pc } s.zn) s.zn (by omega) (by omega)
  have M := Mid.of_rep (L := L) (g := g) (x := x) (m := m'') (pc := pc)
    ⟨hf'.core, hf'.reader, hf'.body⟩ hf'.inv.toInvCommon hp
    (by rw [hf'.pc_eq]; exact hf'.state)
  obtain ⟨own, es, N, zn, _, tables, gSel⟩ := Filled.same hf'
  obtain ⟨v, hv⟩ : ∃ v, v = gbValue (fill { s with pc := pc } s.zn) s.zn := ⟨_, rfl⟩
  obtain ⟨f, hfd⟩ : ∃ f, f = gbDrop (fill { s with pc := pc } s.zn) s.zn := ⟨_, rfl⟩
  rw [← hv] at harm' s1 hlt
  rw [← hfd] at harm' M own es N zn tables gSel
  have ev : n32 v.toNat = Bits.ofBitVec v.toBitVec := by
    unfold n32
    rw [← UInt32.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have M' := M.set x.nextSym x.es x.N (Bits.ofBitVec v.toBitVec) f.nextSym f.es f.N v.toNat
  have ok : LookOk { f with zvec := v.toNat } := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show f.tables[f.gSel]!.minLen ≤ f.zn
      rw [zn, tables, gSel]
      omega
    · show f.zn ≤ 21
      omega
    · show v.toNat < 2 ^ f.zn
      rw [zn]
      exact hlt
    · show f.tables[f.gSel]!.minLen < f.zn → _
      rw [zn, tables, gSel]
      omega
  have en := hlook v { f with zvec := v.toNat } m'' M' ok es N ev
  exact arm_looked (a := k + 1) (s' := { f with zvec := v.toNat }) hp
    (hf'.frame.mono (scratch_own L s)) own (s0.trans s1) (by omega) en harm'

/-- One more bit of the code. -/
theorem shift_bit (a b : Nat) (ha : a < 1073741824) (hb : b < 2) :
    (BitVec.ofNat 32 a <<< 1) ||| BitVec.ofNat 32 b = BitVec.ofNat 32 (a * 2 + b) := by
  apply BitVec.eq_of_toNat_eq
  have e := Nat.two_pow_add_eq_or_of_lt (i := 1) (by omega : b < 2 ^ 1) a
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show a * 2 ^ 1 < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show a * 2 + b < 2 ^ 32 by omega),
    show a * 2 ^ 1 = 2 ^ 1 * a by omega, ← e]
  omega

/-- The block that takes the bit of a `GET_BIT`, going on to `lk zj zvec`. -/
abbrev takeBit (L : Layout) (x : Locals) (lk : Bits 32 → Bits 32 → Label) :
    M (Step Label (Bits 32)) :=
  gbTake L.dp (BitVec.ofNat 32 1) 1 (fun v => do
    let a ← shl false false x.zvec (Bits.ofBitVec (1 : BitVec 32))
    pure (.jump (lk v (a ||| v))))

/-- `GET_BIT(pc, zj)` and the lookup. -/
theorem bit_arm {E L g x s m} (pc : Pc) (hq : Second pc)
    (harm : armF pc = symBitF pc)
    {head take check refill hi latch : Label}
    (hset : step E (labelBlock L x pc) = gbSet L.dp (pcCode pc) head)
    (hloop : GbLoop (step E) L.dp (BitVec.ofNat 32 1) head take check refill hi latch
      (exitBlock L x 0))
    (lk : Bits 32 → Bits 32 → Label)
    (htake : step E take = takeBit L x lk)
    (hlook : ∀ (zj : Bits 32) (s' : PState) m',
      Mid L g { x with zj := zj, zvec := n32 s'.zvec } s' m' → LookOk s' →
      s'.es = s.es → s'.N = s.N →
      End E L g 20000000 s' ((lookupF pc).run.run s') (lk zj (n32 s'.zvec)) m')
    (hinv : Inv pc s) (hrep : Rep L g pc x s m) : Arm E pc L g x s m := by
  have hp := hq.sym
  have hfur : idx pc = 27 ∨ idx pc = 29 ∨ idx pc = 31 := by
    rcases hq with rfl | rfl | rfl <;> decide
  obtain ⟨fmin, f21, fz, flim⟩ := hinv.further hfur
  have C0 : SymC s := SymC.of_inv hinv.toInvCommon hp
  have hzv : x.zvec = BitVec.ofNat 32 s.zvec := hrep.body.zvec hfur
  have zsmall : s.zvec < 1073741824 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show s.zn - 1 ≤ 20 by omega)
    omega
  obtain ⟨k, hk, m', hf, run⟩ := label_bits hset hloop hinv hrep (by omega)
  have harm' : (armF pc).run.run s =
      if 1 ≤ (fill { s with pc := pc } 1).bsLive then
        (lookupF pc).run.run
          { gbDrop (fill { s with pc := pc } 1) 1 with
            zvec := (gbDrop (fill { s with pc := pc } 1) 1).zvec * 2 +
              (gbValue (fill { s with pc := pc } 1) 1).toNat }
      else (.error .needInput, fill { s with pc := pc } 1) := by
    rw [harm]
    have e : (symBitF pc).run.run s = ((getBits pc 1 >>= fun zj => do
        modify fun m => { m with zvec := m.zvec * 2 + zj.toNat }
        lookupF pc) : OM Next).run.run s := rfl
    rw [e, run_getBits_bind]
    split <;> rfl
  by_cases h : 1 ≤ (fill { s with pc := pc } 1).bsLive
  case neg =>
    rw [ite_eq_right h] at harm'
    exact arm_needInput (k := k) hp hf (by unfold armBound; omega)
      (fun fuel => by rw [run, ite_eq_right h]) harm'
  rw [ite_eq_left h] at harm'
  have hbl : (fill { s with pc := pc } 1).bsLive < 32 := hf.inv.bsLive
  obtain ⟨m'', F, hc, hr, hstep⟩ := gbTake_run (L := L) (g := g) (nn := 1) (mask := 1)
    (fun v => do
      let a ← shl false false x.zvec (Bits.ofBitVec (1 : BitVec 32))
      pure (.jump (lk v (a ||| v)))) _ m' hf.core hf.reader hbl h (by omega) rfl
  have hf' := hf.take F hc hr
  have hlt := gbValue_lt (fill { s with pc := pc } 1) 1 (by omega) (by omega)
  have M := Mid.of_rep (L := L) (g := g) (x := x) (m := m'') (pc := pc)
    ⟨hf'.core, hf'.reader, hf'.body⟩ hf'.inv.toInvCommon hp
    (by rw [hf'.pc_eq]; exact hf'.state)
  obtain ⟨own, es, N, zn, zvec, tables, gSel⟩ := Filled.same hf'
  obtain ⟨v, hv⟩ : ∃ v, v = gbValue (fill { s with pc := pc } 1) 1 := ⟨_, rfl⟩
  obtain ⟨f, hfd⟩ : ∃ f, f = gbDrop (fill { s with pc := pc } 1) 1 := ⟨_, rfl⟩
  rw [← hv] at harm' hstep hlt
  rw [← hfd] at harm' M own es N zn zvec tables gSel
  have vlt : v.toNat < 2 := by simpa using hlt
  have ev : Bits.ofBitVec v.toBitVec = n32 v.toNat := by
    unfold n32
    rw [← UInt32.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have sh : (shl false false x.zvec (Bits.ofBitVec (1 : BitVec 32))).run m'' =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 s.zvec <<< 1), m'') := by
    rw [hzv]
    exact run_shl (by decide)
  have code : Bits.ofBitVec (BitVec.ofNat 32 s.zvec <<< 1) ||| Bits.ofBitVec v.toBitVec =
      n32 (s.zvec * 2 + v.toNat) := by
    rw [ev]
    show Bits.ofBitVec (BitVec.ofNat 32 s.zvec <<< 1) ||| Bits.ofBitVec (BitVec.ofNat 32 v.toNat) = _
    rw [Bits.or_ofBitVec, shift_bit _ _ zsmall vlt]
  have s0 : Steps E k (labelBlock L x pc) m take m' :=
    ⟨k, le_refl _, fun fuel => by rw [run, ite_eq_left h]⟩
  have s1 : Steps E 1 take m'
      (lk (Bits.ofBitVec v.toBitVec) (n32 (s.zvec * 2 + v.toNat))) m'' := by
    refine Steps.one ?_
    rw [htake]
    show (gbTake L.dp (BitVec.ofNat 32 1) 1 _).run m' = _
    rw [hstep]
    simp only [run_bind, sh, ok_bind, run_pure, code]
  have zz : f.zvec * 2 + v.toNat = s.zvec * 2 + v.toNat := by rw [zvec]
  rw [zz] at harm'
  have M' := M.set x.nextSym x.es x.N (n32 (s.zvec * 2 + v.toNat)) f.nextSym f.es f.N
    (s.zvec * 2 + v.toNat)
  have M'' := M'.setZj (Bits.ofBitVec v.toBitVec)
  have ok : LookOk { f with zvec := s.zvec * 2 + v.toNat } := by
    have e : 2 ^ s.zn = 2 ^ (s.zn - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show f.tables[f.gSel]!.minLen ≤ f.zn
      rw [zn, tables, gSel]
      omega
    · show f.zn ≤ 21
      omega
    · show s.zvec * 2 + v.toNat < 2 ^ f.zn
      rw [zn]
      omega
    · show f.tables[f.gSel]!.minLen < f.zn →
        2 * (f.tables[f.gSel]!.limit[f.zn - 1]! + 1) ≤ ((s.zvec * 2 + v.toNat : Nat) : Int)
      rw [zn, tables, gSel]
      intro _
      omega
  have en := hlook (Bits.ofBitVec v.toBitVec) { f with zvec := s.zvec * 2 + v.toNat } m'' M'' ok
    es N
  exact arm_looked (a := k + 1) (s' := { f with zvec := s.zvec * 2 + v.toNat }) hp
    (hf'.frame.mono (scratch_own L s)) own (s0.trans s1) (by omega) en harm'

end Sym

end Bzip2.Bridge.Fn.BZ2_decompress
