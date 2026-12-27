import fn.BZ2_decompress.HeaderFields
import fn.BZ2_decompress.StateMagic4
import fn.BZ2_decompress.StateEnv

/-!
# `magic4`: the block size byte and the block arrays

`decompress.c:206-220`: a byte outside `'1'` to `'9'` is `BZ_DATA_ERROR_MAGIC`; then one array
is allocated in fast mode and two in small mode, both before either is checked.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Oracle.Stream.Decompress.Machine (Pc Ret getBits fill)
open Bzip2.Oracle.Stream.Decompress.Parser
open Bzip2.Bridge.Fn.BZ2_bzDecompressInit (Allocation Region Address)
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)

/-! ## The input loop, with the frame that the allocator contract asks for -/

/-- `magic4_bits` with the narrower frame `BeforeAlloc`. -/
theorem magic4_bits_frame (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hinv : Inv .magic4 s) (hrep : Rep L g .magic4 x s m) :
    ∃ k, k ≤ 8 ∧ ∃ m',
      Frame (BeforeAlloc L) m m' ∧
      Core L g (fill { s with pc := .magic4 } 8) m' ∧
      Reader L g (fill { s with pc := .magic4 } 8) m' ∧
      Inv .magic4 (fill { s with pc := .magic4 } 8) ∧
      At m' L.db (L.d + 8) (encode 32 (pcCode .magic4)) ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .magic4)).run m =
        (Step.run (step E) fuel
          (if 8 ≤ (fill { s with pc := .magic4 } 8).bsLive then magic4_takeBlock L x
           else exitBlock L x 0)).run m' := by
  have hstep : step E (labelBlock L x .magic4) =
      gbSet L.dp (pcCode .magic4)
        (.g0 (.bb668 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
          x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn
          x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)) := rfl
  obtain ⟨m1, F1, st1, run1⟩ := state_store hstep hrep.core
  have F1' := F1.mono (StateW_scratch L)
  have hc1 : Core L g { s with pc := .magic4 } m1 :=
    (hrep.core.frame F1' fun _ _ h => h).congr rfl rfl rfl rfl rfl
  have hr1 : Reader L g { s with pc := .magic4 } m1 :=
    let r := hrep.reader.frame hrep.core F1 fun _ _ h => h
    ⟨r.buff, r.live, r.availIn, r.totalLo, r.totalHi, r.cursor,
      fun l => let i := r.input l; ⟨i.obj, i.bytes, i.d, i.s_, i.work⟩⟩
  have hbl := hinv.bsLive
  have hpos := hinv.pos_le
  have hav := hinv.avail
  obtain ⟨k, hk, m2, F2, hc2, hr2, run2⟩ := gb_loop (magic4_loop E L x)
    { s with pc := .magic4 } m1 hc1 hr1 hbl hpos hav (by omega : 8 ≤ 24)
  obtain ⟨e, p1, p2, p3⟩ := fill_spec 8 { s with pc := .magic4 } hpos
  have eq : fill { s with pc := .magic4 } 8 = withReader s .magic4
      (fill { s with pc := .magic4 } 8).bsBuff (fill { s with pc := .magic4 } 8).bsLive
      (fill { s with pc := .magic4 } 8).pos := e.eq
  have hlive : (fill { s with pc := .magic4 } 8).bsLive < 32 := by
    rcases p3 with h | h
    · rw [h]; exact hbl
    · omega
  have hi2 := hinv.withReader .magic4 (fill { s with pc := .magic4 } 8).bsBuff
    (fill { s with pc := .magic4 } 8).bsLive (fill { s with pc := .magic4 } 8).pos p1 p2 hlive
  rw [← eq] at hi2
  have Fa : Frame (BeforeAlloc L) m m1 := F1.mono fun b k h => Or.inl h
  have Fb : Frame (BeforeAlloc L) m1 m2 := F2.mono fun b k h => by
    unfold GbW Bytes at h
    unfold BeforeAlloc Bytes
    omega
  have st2 : At m2 L.db (L.d + 8) (encode 32 (pcCode .magic4)) := by
    refine F2.at_ st1 fun j j1 j2 c => ?_
    have hds := hrep.core.ds
    unfold Disj at hds
    rw [enc32_length] at j2
    unfold GbW Bytes at c
    omega
  refine ⟨k + 1, by omega, m2, Fa.trans Fb, hc2, hr2, hi2, st2, fun fuel => ?_⟩
  rw [show fuel + (k + 1) = fuel + k + 1 by omega, run_step_succ, run1]
  simp only [ok_bind]
  rw [run2]
  rfl

/-! ## The sizes passed to `BZALLOC` -/

theorem level_mul (level : Nat) (lo : 1 ≤ level) (hi : level ≤ 9) (m : Mem) :
    (mul true false (Bits.ofBitVec (BitVec.ofNat 32 level))
      (Bits.ofBitVec (100000 : BitVec 32))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (100000 * level)), m) := by
  interval_cases level <;> rfl

theorem level_wide (level : Nat) (lo : 1 ≤ level) (hi : level ≤ 9) (c : BitVec 64)
    (n : Nat) (m : Mem)
    (hc : c = 4 ∧ n = 4 * (100000 * level) ∨ c = 2 ∧ n = 2 * (100000 * level)) :
    ∃ w : BitVec 64,
      (mul false false (Bits.ofBitVec ((BitVec.ofNat 32 (100000 * level)).signExtend 64))
        (Bits.ofBitVec c)).run m = .ok (Bits.ofBitVec w, m) ∧
      w.setWidth 32 = BitVec.ofNat 32 n := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> interval_cases level <;> exact ⟨_, rfl, rfl⟩

theorem level_half (level : Nat) (lo : 1 ≤ level) (hi : level ≤ 9) (m : Mem) :
    ∃ (a b : BitVec 32) (w : BitVec 64),
      (add true false (Bits.ofBitVec (1 : BitVec 32))
        (Bits.ofBitVec (BitVec.ofNat 32 (100000 * level)))).run m = .ok (Bits.ofBitVec a, m) ∧
      (ashr (Bits.ofBitVec a) (Bits.ofBitVec (1 : BitVec 32))).run m =
        .ok (Bits.ofBitVec b, m) ∧
      (mul false false (Bits.ofBitVec (b.signExtend 64))
        (Bits.ofBitVec (1 : BitVec 64))).run m = .ok (Bits.ofBitVec w, m) ∧
      w.setWidth 32 = BitVec.ofNat 32 ((1 + 100000 * level) / 2) := by
  interval_cases level <;> exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩

/-! ## The pointer an allocation returns -/

theorem alloc_usable {E L a n m r} (h : Allocates E L a n m r) : Usable r.memory r.ptr := by
  unfold Allocation.ptr
  cases ht : r.target with
  | none => exact trivial
  | some d => exact (h.region d ht).1.usable

theorem alloc_null (r : Allocation) : (r.ptr == Ptr.null) = !r.target.isSome := by
  unfold Allocation.ptr
  cases r.target <;> rfl

theorem alloc_matches {a : Bzip2.Oracle.Stream.Alloc} {r : Allocation} (h : r.Matches a) :
    (match a.take with
      | some a => (true, a)
      | none => (false, a.afterFailure)) = (r.target.isSome, r.after) := by
  unfold Allocation.Matches at h
  cases ht : a.take with
  | none =>
    rw [ht] at h
    simp [h.1, h.2]
  | some a' =>
    rw [ht] at h
    simp [h.1, h.2]

/-- The allocator leaves the `DState` alone. -/
theorem heap_keep {L s m m' o bs} (ha : HeapApart L s) (F : GrowingFrame L.heap m m')
    (h : At m L.db (L.d + o) bs) (hn : o + bs.length ≤ 64144) : At m' L.db (L.d + o) bs :=
  F.at_ h fun k k1 k2 c => ha.d k c ⟨by omega, by omega⟩

/-- A store into the `DState` leaves the other fields. -/
theorem field_keep {m : Mem} {b d o o' : Nat} {bs bs' : List Byte} (h : At m b (d + o) bs)
    (hd : o + bs.length ≤ o' ∨ o' + bs'.length ≤ o) :
    At (putBytes m b (d + o') bs') b (d + o) bs :=
  h.put (by unfold Disj; omega)

/-! ## From the byte to the arrays -/

/-- What is written after the byte has been taken. -/
def MagicW (L : Layout) : Nat → Nat → Prop := fun b k =>
  Bytes L.db (L.d + 40) 4 b k ∨ Bytes L.db (L.d + 3152) 24 b k ∨ L.heap b k

theorem MagicW_reach (L : Layout) (s : PState) : ∀ b k, MagicW L b k → Reach L s b k := by
  intro b k h
  rcases h with h | h | h
  · refine Or.inl (Or.inl ?_)
    unfold Bytes at h ⊢
    omega
  · refine Or.inl (Or.inl ?_)
    unfold Bytes at h ⊢
    omega
  · exact Or.inr h

theorem BeforeAlloc_reach (L : Layout) (s : PState) :
    ∀ b k, BeforeAlloc L b k → Reach L s b k := by
  intro b k h
  unfold BeforeAlloc Bytes at h
  refine Or.inl ?_
  unfold Own Bytes
  omega

/-- The reader of the state with the arrays, after writes of `MagicW`. -/
theorem Reader.magic {L L' g s f s' m m'} (h : Reader L g f m) (hc : Core L g f m)
    (F : GrowingFrame (MagicW L) m m') (ha : HeapApart L s)
    (same : L' = { L with tb := L'.tb, t := L'.t, lb := L'.lb, l := L'.l })
    (hb : s'.bsBuff = f.bsBuff) (hl : s'.bsLive = f.bsLive) (hp : s'.pos = f.pos)
    (he : s'.inEnd = f.inEnd) (hinp : s'.inp = f.inp)
    (le : s.pos ≤ f.pos) (ee : f.inEnd = s.inEnd)
    (work : ∀ k, f.pos ≤ k → k < f.inEnd → ¬ WorkBytes L' s' L.ib (L.io + k)) :
    Reader L' g s' m' := by
  have hds := hc.ds
  unfold Disj at hds
  have e1 : L'.db = L.db := by rw [same]
  have e2 : L'.d = L.d := by rw [same]
  have e3 : L'.sb = L.sb := by rw [same]
  have e4 : L'.s = L.s := by rw [same]
  have e5 : L'.ib = L.ib := by rw [same]
  have e6 : L'.io = L.io := by rw [same]
  have e7 : L'.inputStart = L.inputStart := by rw [same]
  have e8 : L'.initialNext = L.initialNext := by rw [same]
  have keepD : ∀ o bs, At m L.db (L.d + o) bs → 32 ≤ o → o + bs.length ≤ 40 →
      At m' L.db (L.d + o) bs := by
    intro o bs hv h1 h2
    refine F.at_ hv fun k k1 k2 c => ?_
    rcases c with c | c | c
    · unfold Bytes at c; omega
    · unfold Bytes at c; omega
    · exact ha.d k c ⟨by omega, by omega⟩
  have keepS : ∀ o bs, At m L.sb o bs → L.s ≤ o → o + bs.length ≤ L.s + 80 →
      At m' L.sb o bs := by
    intro o bs hv h1 h2
    refine F.at_ hv fun k k1 k2 c => ?_
    rcases c with c | c | c
    · unfold Bytes at c; omega
    · unfold Bytes at c; omega
    · exact ha.s_ k c ⟨by omega, by omega⟩
  have nb : L'.nextBytes s'.pos = L.nextBytes f.pos := by
    unfold Layout.nextBytes
    rw [e5, e6, e7, e8, hp]
  have cur : Cursor L' s'.pos s'.inEnd m' := by
    refine ⟨by rw [e7, hp]; exact h.cursor.start, by rw [nb]; exact h.cursor.len, ?_, ?_⟩
    · rw [nb, e3, e4]
      exact keepS _ _ h.cursor.slot le_rfl (by rw [h.cursor.len]; omega)
    · intro lt
      rw [hp, he] at lt
      rw [nb, e5, e6, hp]
      exact h.cursor.ready lt
  refine
    { buff := by rw [e1, e2, hb]; exact keepD 32 _ h.buff (by omega) (by simp only [enc32_length]; omega),
      live := by rw [e1, e2, hl]; exact keepD 36 _ h.live (by omega) (by simp only [enc32_length]; omega),
      availIn := by
        rw [e3, e4, he, hp]
        exact keepS _ _ h.availIn (by omega) (by rw [enc32_length]; omega),
      totalLo := by
        rw [e3, e4, hp]
        exact keepS _ _ h.totalLo (by omega) (by rw [enc32_length]; omega),
      totalHi := by
        rw [e3, e4, hp]
        exact keepS _ _ h.totalHi (by omega) (by rw [enc32_length]; omega),
      cursor := cur,
      input := fun lt => ?_ }
  rw [hp, he] at lt
  have i := h.input lt
  obtain ⟨o, ho, hlive, hs⟩ := i.obj
  obtain ⟨o', q1, q2, _, _, q3, _⟩ := F.obj _ _ ho
  refine
    { obj := ⟨o', by rw [e5]; exact q1, q2.trans hlive, by rw [e6, he]; omega⟩,
      bytes := fun k k1 k2 => ?_,
      d := by rw [e5, e6, e1, e2, hp, he]; exact i.d,
      s_ := by rw [e5, e6, e3, e4, hp, he]; exact i.s_,
      work := fun k k1 k2 => ?_ }
  · rw [hp] at k1
    rw [he] at k2
    rw [e5, e6, hinp]
    refine F.at_ (i.bytes k k1 k2) fun j j1 j2 c => ?_
    simp only [List.length_singleton] at j2
    have hj : j = L.io + k := by omega
    subst hj
    rcases c with c | c | c
    · have := i.d
      unfold Disj at this
      unfold Bytes at c
      omega
    · have := i.d
      unfold Disj at this
      unfold Bytes at c
      omega
    · exact ha.input k (by omega) (by omega) c
  · rw [hp] at k1
    rw [he] at k2
    rw [e5, e6]
    exact work k k1 k2

theorem Body.ofLevel {L g x s m}
    (level : At m L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 s.blockSize100k))) :
    Body L g .blkhdr1 x s m := by
  refine
    { allocator := fun a => absurd a (by decide), level := fun _ => level,
      blockCrc := fun a => absurd a (by decide), randomised := fun a => absurd a (by decide),
      origPtr := fun a => absurd a (by decide), combinedCrc := fun a => absurd a (by decide),
      map1 := fun a => absurd a (by decide), map2 := fun a => absurd a (by decide),
      seqToUnseq := fun a => absurd a (by decide), nInUse := fun a => absurd a (by decide),
      nGroups := fun a => absurd a (by decide), nSelectors := fun a => absurd a (by decide),
      selectorMtf := fun a => absurd a (by decide), selector := fun a => absurd a (by decide),
      coding := fun a => absurd a (by decide), row := fun a => absurd a (by decide),
      symbols := fun a => absurd a (by decide), run := fun a => absurd a (by decide),
      zvec := fun a => absurd a (by decide) }

/-! ## The arm -/

/-- What `levelByte` does after `GET_BITS` (`decompress.c:207-220`). -/
def afterLevel (v : UInt32) : OM Pc := do
  if v < 0x31 || v > 0x39 then Machine.stop .dataErrorMagic
  modify fun m => { m with blockSize100k := v.toNat - 0x30 }
  if (← Machine.gets (·.small)) then
    let ok ← modifyGet fun m =>
      let (ok16, a) := match m.alloc.take with
        | some a => (true, a)
        | none => (false, m.alloc.afterFailure)
      let (ok4, a) := match a.take with
        | some a => (true, a)
        | none => (false, a.afterFailure)
      (ok16 && ok4, { m with alloc := a, hasLl16 := ok16, hasLl4 := ok4 })
    if !ok then Machine.stop .memError
  else
    let ok ← modifyGet fun m =>
      match m.alloc.take with
      | some a => (true, { m with alloc := a, hasTt := true })
      | none => (false, { m with alloc := m.alloc.afterFailure, hasTt := false })
    if !ok then Machine.stop .memError
  pure .blkhdr1

theorem magic4_modify_bind {α : Type} (f : PState → PState) (k : PUnit → OM α) (s : PState) :
    ((modify f : OM PUnit) >>= k).run.run s = (k ⟨⟩).run.run (f s) := rfl

theorem magic4_gets_bind {α β : Type} (f : PState → α) (k : α → OM β) (s : PState) :
    (Machine.gets f >>= k).run.run s = (k (f s)).run.run s := rfl

theorem levelByte_eq : levelByte = getBits .magic4 8 >>= afterLevel := rfl

theorem afterLevel_bad (v : UInt32) (s : PState) (h : v.toNat < 49 ∨ 57 < v.toNat) :
    (Next.label <$> afterLevel v).run.run s = (.error .dataErrorMagic, s) := by
  have c : (v < 0x31 || v > 0x39) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt, UInt32.lt_iff_toNat_lt]
    exact h
  unfold afterLevel
  rw [ite_eq_left c]
  rfl

theorem afterLevel_small (v : UInt32) (s : PState) (lo : 49 ≤ v.toNat) (hi : v.toNat ≤ 57)
    (mode : s.small = true) (r₁ r₂ : Allocation) (h₁ : r₁.Matches s.alloc)
    (h₂ : r₂.Matches r₁.after) :
    (Next.label <$> afterLevel v).run.run s =
      (if r₁.target.isSome && r₂.target.isSome then .ok (.label .blkhdr1)
        else .error .memError,
       { s with blockSize100k := v.toNat - 48, alloc := r₂.after,
                hasLl16 := r₁.target.isSome, hasLl4 := r₂.target.isSome }) := by
  have c : (v < 0x31 || v > 0x39) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt, UInt32.lt_iff_toNat_lt,
      show (0x31 : UInt32).toNat = 49 from rfl, show (0x39 : UInt32).toNat = 57 from rfl]
    omega
  have m₁ := alloc_matches h₁
  have m₂ := alloc_matches h₂
  unfold afterLevel
  simp only [c, Bool.false_eq_true, ↓reduceIte, pure_bind, map_bind, magic4_modify_bind,
    magic4_gets_bind, run_modifyGet_bind, mode, m₁, m₂]
  cases r₁.target.isSome && r₂.target.isSome <;> rfl

theorem afterLevel_fast (v : UInt32) (s : PState) (lo : 49 ≤ v.toNat) (hi : v.toNat ≤ 57)
    (mode : s.small = false) (r : Allocation) (h : r.Matches s.alloc) :
    (Next.label <$> afterLevel v).run.run s =
      (if r.target.isSome then .ok (.label .blkhdr1) else .error .memError,
       { s with blockSize100k := v.toNat - 48, alloc := r.after,
                hasTt := r.target.isSome }) := by
  have c : (v < 0x31 || v > 0x39) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt, UInt32.lt_iff_toNat_lt,
      show (0x31 : UInt32).toNat = 49 from rfl, show (0x39 : UInt32).toNat = 57 from rfl]
    omega
  unfold Allocation.Matches at h
  unfold afterLevel
  cases ht : s.alloc.take with
  | none =>
    rw [ht] at h
    simp only [c, Bool.false_eq_true, ↓reduceIte, pure_bind, map_bind, magic4_modify_bind,
      magic4_gets_bind, run_modifyGet_bind, mode, ht, h.1, h.2, Option.isSome_none]
    rfl
  | some a =>
    rw [ht] at h
    simp only [c, Bool.false_eq_true, ↓reduceIte, pure_bind, map_bind, magic4_modify_bind,
      magic4_gets_bind, run_modifyGet_bind, mode, ht, h.1, h.2]
    rfl

/-- The state relation's fixed part once the arrays are recorded. -/
theorem Core.magic {L g s f s' m m'} {tb t lb l : Nat} (h : Core L g f m)
    (F : GrowingFrame (MagicW L) m m') (ha : HeapApart L s)
    (small : s'.small = f.small) (talign : t % 8 = 0)
    (ttReg : s'.hasTt = true → Reg m' tb t (4 * cap s') ∧ Disj tb t (4 * cap s') L.db L.d 64144 ∧
      Disj tb t (4 * cap s') L.sb L.s 80 ∧ Disj tb t (4 * cap s') L.pb 0 6)
    (llReg : s'.hasLl16 = true → Reg m' tb t (2 * cap s') ∧
      Disj tb t (2 * cap s') L.db L.d 64144 ∧ Disj tb t (2 * cap s') L.sb L.s 80 ∧
      Disj tb t (2 * cap s') L.pb 0 6)
    (ll4Reg : s'.hasLl4 = true → Reg m' lb l ((1 + cap s') / 2) ∧
      Disj lb l ((1 + cap s') / 2) L.db L.d 64144 ∧
      Disj lb l ((1 + cap s') / 2) L.sb L.s 80 ∧ Disj lb l ((1 + cap s') / 2) L.pb 0 6 ∧
      Disj lb l ((1 + cap s') / 2) tb t (2 * cap s'))
    (ll4Bits : s'.hasLl4 = true → IntBytes m' lb l ((1 + cap s') / 2))
    (tt : At m' L.db (L.d + 3152) (encodePtr (if s'.hasTt then .mem tb t else .null)))
    (ll16 : At m' L.db (L.d + 3160) (encodePtr (if s'.hasLl16 then .mem tb t else .null)))
    (ll4 : At m' L.db (L.d + 3168) (encodePtr (if s'.hasLl4 then .mem lb l else .null))) :
    Core { L with tb := tb, t := t, lb := lb, l := l } g s' m' := by
  have keep : ∀ o bs, At m L.db (L.d + o) bs →
      o + bs.length ≤ 40 ∨ 44 ≤ o ∧ o + bs.length ≤ 3152 → At m' L.db (L.d + o) bs := by
    intro o bs hv ho
    refine F.at_ hv fun k k1 k2 c => ?_
    rcases c with c | c | c
    · unfold Bytes at c; omega
    · unfold Bytes at c; omega
    · exact ha.d k c ⟨by omega, by omega⟩
  exact
    { dreg := F.reg h.dreg, sreg := F.reg h.sreg, preg := F.reg h.preg, dalign := h.dalign,
      salign := h.salign, talign := talign, ds := h.ds, pd := h.pd, ps := h.ps,
      ttReg := ttReg, llReg := llReg, ll4Reg := ll4Reg, ll4Bits := ll4Bits,
      strm := keep 0 _ h.strm (Or.inl (by rw [encodePtr_length]; omega)),
      currBlockNo := keep 48 _ h.currBlockNo (Or.inr (by rw [enc32_length]; omega)),
      verbosity := keep 52 _ h.verbosity (Or.inr (by rw [enc32_length]; omega)),
      combinedCRC := by
        refine F.at_ h.combinedCRC fun k k1 k2 c => ?_
        dsimp only at k1 k2
        rw [enc32_length] at k2
        rcases c with c | c | c
        · unfold Bytes at c; omega
        · unfold Bytes at c; omega
        · exact ha.d k c ⟨by omega, by omega⟩,
      small := by
        rw [small]
        exact keep 44 _ h.small (Or.inr (by simp only [List.length_singleton]; omega)),
      tt := tt, ll16 := ll16, ll4 := ll4 }

/-- What the cleanup needs, when an allocation gave no memory: the arrays that were allocated are
recorded, and the others are null. -/
theorem Failed.magic {L g s f s' m m'} {tb t lb l : Nat} (h : Core L g f m)
    (st : At m L.db (L.d + 8) (encode 32 (pcCode s'.pc)))
    (F : GrowingFrame (MagicW L) m m') (ha : HeapApart L s)
    (tt : At m' L.db (L.d + 3152) (encodePtr (if s'.hasTt then .mem tb t else .null)))
    (ll16 : At m' L.db (L.d + 3160) (encodePtr (if s'.hasLl16 then .mem tb t else .null)))
    (ll4 : At m' L.db (L.d + 3168) (encodePtr (if s'.hasLl4 then .mem lb l else .null))) :
    Failed { L with tb := tb, t := t, lb := lb, l := l } s' m' := by
  have keep : ∀ o bs, At m L.db (L.d + o) bs → o + bs.length ≤ 40 → At m' L.db (L.d + o) bs := by
    intro o bs hv ho
    refine F.at_ hv fun k k1 k2 c => ?_
    rcases c with c | c | c
    · unfold Bytes at c; omega
    · unfold Bytes at c; omega
    · exact ha.d k c ⟨by omega, by omega⟩
  exact ⟨F.reg h.dreg, F.reg h.sreg, keep 0 _ h.strm (by rw [encodePtr_length]; omega),
    tt, ll16, ll4, keep 8 _ st (by rw [enc32_length]; omega)⟩

theorem GrowingFrame.size_le {W m m'} (h : GrowingFrame W m m') : m.size ≤ m'.size := by
  by_contra c
  have lt : m'.size < m.size := by omega
  obtain ⟨o, ho, _⟩ := h.obj m'.size _ (Array.getElem?_eq_getElem lt)
  simp at ho

/-- The block size byte and the block arrays (`decompress.c:206-220`), for all inputs: a bad
byte, both modes, and every outcome of the allocator. -/
theorem armSpec_magic4 (E : Env) : ArmSpec E .magic4 13 := by
  intro hcallees L g x s m hstack hinv hrep henv _
  let f := fill { s with pc := .magic4 } 8
  have harm : (armF .magic4).run.run s =
      if 8 ≤ f.bsLive then (Next.label <$> afterLevel (gbValue f 8)).run.run (gbDrop f 8)
      else (.error .needInput, f) := by
    have e : armF .magic4 = getBits .magic4 8 >>= fun v => Next.label <$> afterLevel v := by
      simp only [armF, arm, levelByte_eq, map_bind]
    rw [e, run_getBits_bind]
  obtain ⟨e, p1, _, _⟩ := fill_spec 8 { s with pc := .magic4 } hinv.pos_le
  have fe : f = withReader s .magic4 f.bsBuff f.bsLive f.pos := e.eq
  have fsmall : f.small = s.small := (congrArg (fun a : PState => a.small) fe).trans rfl
  have fend : f.inEnd = s.inEnd := (congrArg (fun a : PState => a.inEnd) fe).trans rfl
  have fpos : s.pos ≤ f.pos := p1
  have none0 := hinv.noArrays (by decide)
  have ftt : f.hasTt = false := (congrArg (fun a : PState => a.hasTt) fe).trans none0.1
  have f16 : f.hasLl16 = false := (congrArg (fun a : PState => a.hasLl16) fe).trans none0.2.1
  have f4 : f.hasLl4 = false := (congrArg (fun a : PState => a.hasLl4) fe).trans none0.2.2
  have falloc : f.alloc = s.alloc := (congrArg (fun a : PState => a.alloc) fe).trans rfl
  have noWork : ∀ (s' : PState), s'.hasTt = false → s'.hasLl16 = false → s'.hasLl4 = false →
      Workspaces L L m s' := by
    intro s' a b c
    exact ⟨rfl, fun h => absurd h (by simp [a]), fun h => absurd h (by simp [b]),
      fun h => absurd h (by simp [c])⟩
  have noBlocks : ∀ (s' : PState) (m' : Mem), s'.hasTt = false → s'.hasLl16 = false →
      s'.hasLl4 = false → Shape s' ∧ Blocks L s' m' := fun s' m' a b c =>
    ⟨⟨by simp [a, b, c], by simp [a]⟩, Blocks.none ⟨a, b, c⟩⟩
  by_cases ready : 8 ≤ f.bsLive
  case neg =>
    obtain ⟨k, hk, m', run, F, P⟩ := magic4_needInput E L g x s m hinv hrep (by
      show f.bsLive < 8
      omega)
    refine ⟨k, by omega, exitBlock L x 0, m', run,
      (F.mono fun _ _ => Or.inl).growing, L, ?_, ?_, .of_frame F, P⟩
    all_goals rw [harm, ite_eq_right ready]
    · exact noWork f ftt f16 f4
    · exact noBlocks f _ ftt f16 f4
  obtain ⟨k, hk, m', F0, hc, hr, hi, hst, run⟩ := magic4_bits_frame E L g x s m hinv hrep
  -- the taking block and the first range check
  have hbl : f.bsLive < 32 := hi.bsLive
  let u := gbValue f 8
  have hu : u.toNat < 256 := gbValue_lt f 8 (by omega) (by omega)
  let tail : Bits 32 → M (Step Label (Bits 32)) := fun v => do
    let p ← gep L.dp [40]
    store v p 8
    let q ← gep L.dp [40]
    let w ← load 32 q 8
    if (← (Bits.slt w (Bits.ofBitVec (49 : BitVec 32))).branch) then
      pure (.jump (exitBlock L x (BitVec.ofInt 32 (-5))))
    else
      pure (.jump (magic4_highBlock L x))
  obtain ⟨m₀, Ft, hc', hr', htake⟩ := gbTake_run (L := L) (g := g) (nn := 8) (mask := 255)
    tail f m' hc hr hbl ready (by decide) (by decide)
  have st0 : At m₀ L.db (L.d + 8) (encode 32 (pcCode .magic4)) := by
    refine Ft.at_ hst fun j j1 j2 c => ?_
    have hds := hrep.core.ds
    unfold Disj at hds
    rw [enc32_length] at j2
    unfold GbW Bytes at c
    omega
  have fpc : (gbDrop f 8).pc = .magic4 := (congrArg (fun a : PState => a.pc) fe).trans rfl
  have fail0 : Failed L (gbDrop f 8) m₀ := hc'.failed (by rw [fpc]; exact st0)
  let mA := putBytes m₀ L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 u.toNat))
  have ev : BitVec.ofNat 32 u.toNat = u.toBitVec := by
    rw [← UInt32.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hlow : (step E (magic4_takeBlock L x)).run m' =
      .ok (.jump (if u.toNat < 49 then exitBlock L x (BitVec.ofInt 32 (-5))
        else magic4_highBlock L x), mA) := by
    have e : step E (magic4_takeBlock L x) = gbTake L.dp (BitVec.ofNat 32 8) 255 tail := rfl
    rw [e, htake, ← ev]
    exact magic4_low_run L x m₀ u.toNat hc'.dreg hc'.dalign hu
  have Fput : ∀ (mm : Mem) (w : BitVec 32),
      Frame (BeforeAlloc L) mm (putBytes mm L.db (L.d + 40) (encode 32 w)) := by
    intro mm w
    refine (frame_put mm L.db (L.d + 40) (encode 32 w)).mono fun b k ⟨h1, h2, h3⟩ => ?_
    rw [enc32_length] at h3
    refine Or.inr (Or.inl ?_)
    unfold Bytes
    omega
  have FtB : Frame (BeforeAlloc L) m' m₀ := Ft.mono fun b k h => by
    unfold GbW Bytes at h
    unfold BeforeAlloc Bytes
    omega
  have FA : Frame (BeforeAlloc L) m mA := (F0.trans FtB).trans (Fput m₀ _)
  have rA : Frame (BeforeAlloc L) m' mA := FtB.trans (Fput m₀ _)
  have failA : Failed L (gbDrop f 8) mA := fail0.frame (frame_put m₀ L.db (L.d + 40) _)
    fun k ⟨_, _, h3⟩ => by
      rw [enc32_length] at h3
      omega
  -- ending with a bad byte
  have badPost : ∀ (mm : Mem) (n : Nat), n ≤ 5 → Frame (BeforeAlloc L) m mm →
      Failed L (gbDrop f 8) mm → u.toNat < 49 ∨ 57 < u.toNat →
      (∀ fuel, (Step.run (step E) (fuel + n) (magic4_takeBlock L x)).run m' =
        (Step.run (step E) fuel (exitBlock L x (BitVec.ofInt 32 (-5)))).run mm) →
      ∃ k ≤ 13, ∃ l m'',
        (∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .magic4)).run m =
          (Step.run (step E) fuel l).run m'') ∧
        ArmPost E .magic4 L g s m ((armF .magic4).run.run s).1 ((armF .magic4).run.run s).2
          l m'' := by
    intro mm n hn F fail bad go
    have res : (armF .magic4).run.run s = (.error .dataErrorMagic, gbDrop f 8) := by
      rw [harm, ite_eq_left ready]
      exact afterLevel_bad u _ bad
    refine ⟨k + n, by omega, exitBlock L x (BitVec.ofInt 32 (-5)), mm, fun fuel => ?_, ?_⟩
    · rw [show fuel + (k + n) = fuel + n + k by omega, run, ite_eq_left ready, go]
    · rw [res]
      exact ⟨(F.mono (BeforeAlloc_reach L s)).growing, L, noWork _ ftt f16 f4,
        noBlocks _ _ ftt f16 f4, .of_frame F, x, rfl,
        fail⟩
  by_cases low : u.toNat < 49
  · refine badPost mA 1 (by omega) FA failA (Or.inl low) fun fuel => ?_
    rw [run_step_succ, hlow, ite_eq_left low]
  have hatA : At mA L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 u.toNat)) :=
    at_put (hc'.dreg.sub (o' := L.d + 40) (n' := 4) (by omega) (by omega))
      (by rw [enc32_length])
  have hhigh := magic4_high_run E L x mA u.toNat hc'.dreg.put hc'.dalign hatA hu
  have two : ∀ fuel, (Step.run (step E) (fuel + 2) (magic4_takeBlock L x)).run m' =
      (Step.run (step E) fuel
        (if 57 < u.toNat then exitBlock L x (BitVec.ofInt 32 (-5))
          else magic4_subBlock L x)).run mA := by
    intro fuel
    rw [show fuel + 2 = fuel + 1 + 1 from rfl, run_step_succ, hlow, ite_eq_right low]
    simp only [ok_bind]
    rw [run_step_succ, hhigh]
  by_cases high : 57 < u.toNat
  · refine badPost mA 2 (by omega) FA failA (Or.inr high) fun fuel => ?_
    rw [two, ite_eq_left high]
  -- an accepted byte: the block size, then the mode
  have lo49 : 49 ≤ u.toNat := by omega
  have hi57 : u.toNat ≤ 57 := by omega
  let level := u.toNat - 48
  have lvlo : 1 ≤ level := by show 1 ≤ u.toNat - 48; omega
  have lvhi : level ≤ 9 := by show u.toNat - 48 ≤ 9; omega
  let m₁ := putBytes mA L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 level))
  have smallA : At mA L.db (L.d + 44) [boolByte s.small] := by
    have h := hc'.small
    rw [show (gbDrop f 8).small = s.small from fsmall] at h
    exact field_keep h (Or.inr (by rw [enc32_length]))
  have hsub := magic4_sub_run E L x mA u.toNat s.small hc'.dreg.put hc'.dalign hatA smallA
    lo49 hi57
  have three : ∀ fuel, (Step.run (step E) (fuel + 3) (magic4_takeBlock L x)).run m' =
      (Step.run (step E) fuel
        (if s.small then magic4_smallAllocBlock L x else magic4_fastAllocBlock L x)).run m₁ := by
    intro fuel
    rw [show fuel + 3 = fuel + 1 + 2 from rfl, two, ite_eq_right high, run_step_succ, hsub]
  have FB : Frame (BeforeAlloc L) m m₁ := FA.trans (Fput mA _)
  have hat1 : At m₁ L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 level)) :=
    at_put (hc'.dreg.put.sub (o' := L.d + 40) (n' := 4) (by omega) (by omega))
      (by rw [enc32_length])
  have read : ReadsLevel s level :=
    ⟨u, gbDrop f 8, by rw [getBits_run, ite_eq_left ready], rfl⟩
  have apart := henv.apart rfl
  have d1 : Reg m₁ L.db L.d 64144 := hc'.dreg.put.put
  have s1 : Reg m₁ L.sb L.s 80 := hc'.sreg.put.put
  have da := hc'.dalign
  have sa := hc'.salign
  have fields := hrep.beforeAlloc FB
  have F01 : GrowingFrame (MagicW L) m₀ m₁ := by
    have P : ∀ (mm : Mem) (w : BitVec 32),
        Frame (MagicW L) mm (putBytes mm L.db (L.d + 40) (encode 32 w)) := by
      intro mm w
      refine (frame_put mm L.db (L.d + 40) (encode 32 w)).mono fun b k ⟨h1, h2, h3⟩ => ?_
      rw [enc32_length] at h3
      exact Or.inl ⟨h1, h2, h3⟩
    exact ((P m₀ _).trans (P mA _)).growing
  have pput : ∀ (mm : Mem) (o : Nat) (p : Ptr), 3152 ≤ o → o + 8 ≤ 3176 →
      Frame (MagicW L) mm (putBytes mm L.db (L.d + o) (encodePtr p)) := by
    intro mm o p h1 h2
    refine (frame_put mm L.db (L.d + o) (encodePtr p)).mono fun b k ⟨a, b', c⟩ => ?_
    rw [encodePtr_length] at c
    refine Or.inr (Or.inl ?_)
    unfold Bytes
    omega
  have nullSlot : ∀ (o : Nat), 3152 ≤ o → o + 8 ≤ 3176 →
      At m₀ L.db (L.d + o) (encodePtr .null) → At m₁ L.db (L.d + o) (encodePtr .null) := by
    intro o h1 _ h
    exact field_keep (field_keep h (Or.inr (by rw [enc32_length]; omega)))
      (Or.inr (by rw [enc32_length]; omega))
  have tt0 : At m₀ L.db (L.d + 3152) (encodePtr .null) := by
    have h := hc'.tt
    rwa [show (gbDrop f 8).hasTt = false from ftt] at h
  have ll160 : At m₀ L.db (L.d + 3160) (encodePtr .null) := by
    have h := hc'.ll16
    rwa [show (gbDrop f 8).hasLl16 = false from f16] at h
  have ll40 : At m₀ L.db (L.d + 3168) (encodePtr .null) := by
    have h := hc'.ll4
    rwa [show (gbDrop f 8).hasLl4 = false from f4] at h
  have tt1 := nullSlot 3152 (by omega) (by omega) tt0
  have ll161 := nullSlot 3160 (by omega) (by omega) ll160
  have ll41 := nullSlot 3168 (by omega) (by omega) ll40
  have work0 : ∀ k, f.pos ≤ k → k < f.inEnd → ¬ Bytes L.pb 0 6 L.ib (L.io + k) := by
    intro k k1 k2 c
    rw [fend] at k2
    exact (hrep.reader.input (by omega)).work k (by omega) k2 (Or.inl c)
  have inv : ∀ (s' : PState), s'.pos = f.pos → s'.inEnd = f.inEnd → s'.inp = f.inp →
      s'.bsLive = f.bsLive - 8 → s'.inUse16 = f.inUse16 → s'.blockSize100k = level →
      (s'.hasTt = !s'.small ∧ s'.hasLl16 = s'.small ∧ s'.hasLl4 = s'.small) →
      Inv .blkhdr1 s' := by
    intro s' h1 h2 h3 h4 h5 h6 h7
    refine Inv.ofFields (by decide) (by decide) (by rw [h1, h2]; exact hi.pos_le)
      (by rw [h2, h3]; exact hi.inEnd_le) (by rw [h1, h2]; exact hi.avail)
      (by rw [h4]; omega) (by rw [h5]; exact hi.inUse16_size) (by rw [h6]; exact ⟨lvlo, lvhi⟩)
      h7 (fun a => absurd a (by decide)) (fun a => absurd a (by decide))
      (fun a => absurd a (by decide))
  cases mode : s.small
  case false =>
    obtain ⟨r, ha, call, _⟩ := henv.fastAlloc hcallees hrep hstack FB mode read lvlo lvhi hat1
    let s' : PState := { gbDrop f 8 with
      blockSize100k := level, alloc := r.after, hasTt := r.target.isSome }
    have res : (armF .magic4).run.run s =
        (if r.target.isSome then .ok (.label .blkhdr1) else .error .memError, s') := by
      rw [harm, ite_eq_left ready]
      exact afterLevel_fast u (gbDrop f 8) lo49 hi57 (fsmall.trans mode) r
        (by rw [show (gbDrop f 8).alloc = s.alloc from falloc]; exact ha.matchesOracle)
    let md := putBytes r.memory L.db (L.d + 3152) (encodePtr r.ptr)
    have dr : Reg r.memory L.db L.d 64144 := ha.frame.reg d1
    have G : GrowingFrame (MagicW L) m₀ md :=
      (F01.trans (ha.frame.mono fun _ _ h => Or.inr (Or.inr h))).trans
        (pput r.memory 3152 r.ptr (by omega) (by omega)).growing
    have levelr := heap_keep apart ha.frame hat1 (by rw [enc32_length]; omega)
    have leveld : At md L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 level)) :=
      field_keep levelr (Or.inl (by rw [enc32_length]; omega))
    have slot : At md L.db (L.d + 3152) (encodePtr r.ptr) :=
      at_put (dr.sub (o' := L.d + 3152) (n' := 8) (by omega) (by omega))
        (by rw [encodePtr_length])
    have usable : Usable md r.ptr :=
      (pput r.memory 3152 r.ptr (by omega) (by omega)).usable (alloc_usable ha)
    have hblock : (step E (magic4_fastAllocBlock L x)).run m₁ =
        .ok (.jump (if r.target.isSome then labelBlock L x .blkhdr1
          else exitBlock L x (BitVec.ofInt 32 (-3))), md) := by
      obtain ⟨g56, l56, g72, l72⟩ := fields.loads s1 sa
      have g40 : (gep L.dp [40]).run m₁ = .ok (.mem L.db ((L.d : Int) + 40), m₁) :=
        run_gep1 d1 40 (by omega) (by omega) (by omega) (by omega)
      have l40 : (load 32 (.mem L.db ((L.d : Int) + 40)) 8).run m₁ =
          .ok (Bits.ofBitVec (BitVec.ofNat 32 level), m₁) :=
        run_load32 (z := (L.d : Int) + 40) (k := L.d + 40) (a := 8) d1 (by omega) hat1
          (by omega)
      obtain ⟨w, wide, trunc⟩ := level_wide level lvlo lvhi 4 _ m₁ (Or.inl ⟨rfl, rfl⟩)
      have g3152 : (gep L.dp [3152]).run r.memory =
          .ok (.mem L.db ((L.d : Int) + 3152), r.memory) :=
        run_gep1 dr 3152 (by omega) (by omega) (by omega) (by omega)
      have st : (storePtr r.ptr (.mem L.db ((L.d : Int) + 3152)) 8).run r.memory =
          .ok ((), md) :=
        run_storePtr' (z := (L.d : Int) + 3152) (k := L.d + 3152) dr (by omega) (by omega)
          (by omega) (by omega)
      have dd : Reg md L.db L.d 64144 := dr.put
      have g3152' : (gep L.dp [3152]).run md = .ok (.mem L.db ((L.d : Int) + 3152), md) :=
        run_gep1 dd 3152 (by omega) (by omega) (by omega) (by omega)
      have ld : (loadPtr (.mem L.db ((L.d : Int) + 3152)) 8).run md = .ok (r.ptr, md) :=
        run_loadPtr' (z := (L.d : Int) + 3152) (k := L.d + 3152) dd (by omega) slot (by omega)
      have eqn : (ptrEq E r.ptr Ptr.null).run md =
          .ok (Bits.ofBool (r.ptr == Ptr.null), md) := run_ptrEq usable trivial
      change (bb786 E L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
        x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec
        x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm).run m₁ = _
      unfold allocArgs at call
      simp only [bb786, run_bind, g56, l56, g72, l72, g40, l40, level_mul level lvlo lvhi,
        Bits.signExtend_ofBitVec, wide, Bits.setWidth_ofBitVec, trunc, ok_bind, call, Val.asPtr,
        run_pure, g3152, st, g3152', ld, eqn, alloc_null]
      cases r.target.isSome <;> rfl
    let L' : Layout := { L with
      tb := r.target.elim L.tb Address.block, t := r.target.elim L.t Address.offset }
    have placed : ∀ d, r.target = some d →
        Placed L m d.block d.offset (4 * (100000 * level)) := fun d h =>
      (ha.region d h).2.mono (by rw [FB.size])
    have work : Workspaces L L' m s' := by
      refine ⟨rfl, fun h => ?_, fun h => absurd h (by simp [s', gbDrop, f16]),
        fun h => absurd h (by simp [s', gbDrop, f4])⟩
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h
      simp only [L', hd, Option.elim_some]
      exact placed d hd
    have blocks : Shape s' ∧ Blocks L' s' md := by
      have e16 : s'.hasLl16 = false := f16
      have e4 : s'.hasLl4 = false := f4
      refine ⟨⟨fun _ => lvlo, fun _ => ⟨e16, e4⟩⟩, fun h => ?_, by simp [e16], by simp [e4],
        by simp [e4]⟩
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h
      simp only [L', hd, Option.elim_some]
      exact (ha.ownedRegion hd).preserves (pput r.memory 3152 r.ptr (by omega) (by omega)).obj
    have new : NewObjects E .magic4 L L' m s' md := by
      refine ⟨fun c => absurd c (by decide), fun _ => ⟨_, .store (.alloc (.store .start FB)
        (by omega) ha) (pput r.memory 3152 r.ptr (by omega) (by omega)), ?_, ?_⟩⟩
      · cases r.target <;> simp
      · cases hd : r.target with
        | none => simp
        | some d => simp [ArrayObj, s', L', hd]
    have four : ∀ fuel, (Step.run (step E) (fuel + 4) (magic4_takeBlock L x)).run m' =
        (Step.run (step E) fuel (if r.target.isSome then labelBlock L x .blkhdr1
          else exitBlock L x (BitVec.ofInt 32 (-3)))).run md := by
      intro fuel
      rw [show fuel + 4 = fuel + 1 + 3 from rfl, three, mode]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [run_step_succ, hblock]
    refine ⟨k + 4, by omega, _, md, fun fuel => by
      rw [show fuel + (k + 4) = fuel + 4 + k by omega, run, ite_eq_left ready, four], ?_⟩
    rw [res]
    refine ⟨((FB.mono (BeforeAlloc_reach L s)).growing).trans
      (((ha.frame.mono fun _ _ h => Or.inr h)).trans
        ((pput r.memory 3152 r.ptr (by omega) (by omega)).mono (MagicW_reach L s)).growing),
      L', work, blocks, new, ?_⟩
    cases ht : r.target with
    | none =>
      have has : s'.hasTt = false := by simp [s', ht]
      have e16 : s'.hasLl16 = false := f16
      have e4 : s'.hasLl4 = false := f4
      have fail : Failed L' s' md := by
        refine Failed.magic (tb := L'.tb) (t := L'.t) (lb := L.lb) (l := L.l) hc'
          (by rw [show s'.pc = .magic4 from fpc]; exact st0) G apart ?_ ?_ ?_
        · rw [has]
          have h := slot
          rwa [show r.ptr = .null by simp [Allocation.ptr, ht]] at h
        · rw [e16]
          exact field_keep (heap_keep apart ha.frame ll161 (by rw [encodePtr_length]; omega))
            (Or.inr (by rw [encodePtr_length]))
        · rw [e4]
          exact field_keep (heap_keep apart ha.frame ll41 (by rw [encodePtr_length]; omega))
            (Or.inr (by rw [encodePtr_length]; omega))
      exact ⟨x, rfl, fail⟩
    | some d =>
      simp only [Option.isSome_some, ↓reduceIte]
      have reg := (ha.region d ht).1
      have pl := placed d ht
      obtain ⟨a1, a2, a3, a4⟩ := pl.apart (by omega) apart hrep
      have hcap : cap s' = 100000 * level := rfl
      have has : s'.hasTt = true := by simp [s', ht]
      have e16 : s'.hasLl16 = false := f16
      have e4 : s'.hasLl4 = false := f4
      have eL : L' = { L with tb := d.block, t := d.offset } := by simp [L', ht]
      have hcore : Core L' g s' md := by
        rw [eL]
        refine Core.magic (tb := d.block) (t := d.offset) (lb := L.lb) (l := L.l) hc' G apart
          rfl reg.1 (fun _ => ?_) (fun h => absurd h (by simp [e16]))
          (fun h => absurd h (by simp [e4])) (fun h => absurd h (by simp [e4])) ?_ ?_ ?_
        · rw [hcap]
          refine ⟨?_, a1, a2, a3⟩
          obtain ⟨_, obj, ho, hl, hw, hb⟩ := reg
          exact Reg.put ⟨obj, ho, hl, hw, hb⟩
        · rw [has]
          have h := slot
          rwa [show r.ptr = .mem d.block d.offset by
            simp [Allocation.ptr, ht, Address.ptr]] at h
        · rw [e16]
          exact field_keep (heap_keep apart ha.frame ll161 (by rw [encodePtr_length]; omega))
            (Or.inr (by rw [encodePtr_length]))
        · rw [e4]
          exact field_keep (heap_keep apart ha.frame ll41 (by rw [encodePtr_length]; omega))
            (Or.inr (by rw [encodePtr_length]; omega))
      have hreader : Reader L' g s' md := by
        refine Reader.magic (s := s) hr' hc' G apart (by rw [eL]) rfl rfl rfl rfl rfl fpos fend
          fun k k1 k2 c => ?_
        rw [eL] at c
        rcases c with c | ⟨_, c⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact work0 k k1 k2 c
        · have k3 : k < s.inEnd := by rw [← fend]; exact k2
          exact a4 k (le_trans fpos k1) k3 c
        · exact absurd h (by simp [e16])
        · exact absurd h (by simp [e4])
      have hinv' : Inv .blkhdr1 s' := by
        refine inv s' rfl rfl rfl rfl rfl rfl ?_
        have sm : s'.small = false := fsmall.trans mode
        rw [sm, has, e16, e4]
        exact ⟨rfl, rfl, rfl⟩
      exact ⟨g, x, rfl, rfl, rfl, rfl, rfl, hinv', hcore, hreader, Body.ofLevel leveld⟩
  case true =>
    obtain ⟨r₁, r₂, ha, hb, bytes, call1, call2, _, disj⟩ :=
      henv.smallAlloc hcallees hrep hstack FB mode read lvlo lvhi hat1
    let s' : PState := { gbDrop f 8 with
      blockSize100k := level, alloc := r₂.after, hasLl16 := r₁.target.isSome,
      hasLl4 := r₂.target.isSome }
    have res : (armF .magic4).run.run s =
        (if r₁.target.isSome && r₂.target.isSome then .ok (.label .blkhdr1)
          else .error .memError, s') := by
      rw [harm, ite_eq_left ready]
      exact afterLevel_small u (gbDrop f 8) lo49 hi57 (fsmall.trans mode) r₁ r₂
        (by rw [show (gbDrop f 8).alloc = s.alloc from falloc]; exact ha.matchesOracle)
        hb.matchesOracle
    let m₂ := putBytes r₁.memory L.db (L.d + 3160) (encodePtr r₁.ptr)
    let m₃ := putBytes r₂.memory L.db (L.d + 3168) (encodePtr r₂.ptr)
    have dr1 : Reg r₁.memory L.db L.d 64144 := ha.frame.reg d1
    have d2 : Reg m₂ L.db L.d 64144 := dr1.put
    have dr2 : Reg r₂.memory L.db L.d 64144 := hb.frame.reg d2
    have d3 : Reg m₃ L.db L.d 64144 := dr2.put
    have P2 := pput r₁.memory 3160 r₁.ptr (by omega) (by omega)
    have P3 := pput r₂.memory 3168 r₂.ptr (by omega) (by omega)
    have G : GrowingFrame (MagicW L) m₀ m₃ :=
      (((F01.trans (ha.frame.mono fun _ _ h => Or.inr (Or.inr h))).trans P2.growing).trans
        (hb.frame.mono fun _ _ h => Or.inr (Or.inr h))).trans P3.growing
    have slot2 : At m₂ L.db (L.d + 3160) (encodePtr r₁.ptr) :=
      at_put (dr1.sub (o' := L.d + 3160) (n' := 8) (by omega) (by omega))
        (by rw [encodePtr_length])
    have slot16 : At m₃ L.db (L.d + 3160) (encodePtr r₁.ptr) :=
      field_keep (heap_keep apart hb.frame slot2 (by rw [encodePtr_length]; omega))
        (Or.inl (by rw [encodePtr_length]))
    have slot4 : At m₃ L.db (L.d + 3168) (encodePtr r₂.ptr) :=
      at_put (dr2.sub (o' := L.d + 3168) (n' := 8) (by omega) (by omega))
        (by rw [encodePtr_length])
    have use1 : Usable m₃ r₁.ptr :=
      P3.usable (hb.frame.usable (P2.usable (alloc_usable ha)))
    have use2 : Usable m₃ r₂.ptr := P3.usable (alloc_usable hb)
    have levelr1 := heap_keep apart ha.frame hat1 (by rw [enc32_length]; omega)
    have level2 : At m₂ L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 level)) :=
      field_keep levelr1 (Or.inl (by rw [enc32_length]; omega))
    have level3 : At m₃ L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 level)) :=
      field_keep (heap_keep apart hb.frame level2 (by rw [enc32_length]; omega))
        (Or.inl (by rw [enc32_length]; omega))
    have fields2 : AllocatorFields L m₂ := ha.nextFields fields apart hrep.core.ds
    have s2 : Reg m₂ L.sb L.s 80 := (ha.frame.reg s1).put
    let allocd : Label := .g0 (.bb780 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors
      x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec
      x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)
    have hblock : (step E (magic4_smallAllocBlock L x)).run m₁ =
        .ok (.jump (if r₁.target.isSome then allocd
          else exitBlock L x (BitVec.ofInt 32 (-3))), m₃) := by
      obtain ⟨g56, l56, g72, l72⟩ := fields.loads s1 sa
      obtain ⟨g56', l56', g72', l72'⟩ := fields2.loads s2 sa
      have g40 : (gep L.dp [40]).run m₁ = .ok (.mem L.db ((L.d : Int) + 40), m₁) :=
        run_gep1 d1 40 (by omega) (by omega) (by omega) (by omega)
      have l40 : (load 32 (.mem L.db ((L.d : Int) + 40)) 8).run m₁ =
          .ok (Bits.ofBitVec (BitVec.ofNat 32 level), m₁) :=
        run_load32 (z := (L.d : Int) + 40) (k := L.d + 40) (a := 8) d1 (by omega) hat1
          (by omega)
      have g40' : (gep L.dp [40]).run m₂ = .ok (.mem L.db ((L.d : Int) + 40), m₂) :=
        run_gep1 d2 40 (by omega) (by omega) (by omega) (by omega)
      have l40' : (load 32 (.mem L.db ((L.d : Int) + 40)) 8).run m₂ =
          .ok (Bits.ofBitVec (BitVec.ofNat 32 level), m₂) :=
        run_load32 (z := (L.d : Int) + 40) (k := L.d + 40) (a := 8) d2 (by omega) level2
          (by omega)
      obtain ⟨w, wide, trunc⟩ := level_wide level lvlo lvhi 2 _ m₁ (Or.inr ⟨rfl, rfl⟩)
      obtain ⟨a, b, w2, hadd, hshr, hmul, trunc2⟩ := level_half level lvlo lvhi m₂
      have g3160 : (gep L.dp [3160]).run r₁.memory =
          .ok (.mem L.db ((L.d : Int) + 3160), r₁.memory) :=
        run_gep1 dr1 3160 (by omega) (by omega) (by omega) (by omega)
      have st1 : (storePtr r₁.ptr (.mem L.db ((L.d : Int) + 3160)) 8).run r₁.memory =
          .ok ((), m₂) :=
        run_storePtr' (z := (L.d : Int) + 3160) (k := L.d + 3160) dr1 (by omega) (by omega)
          (by omega) (by omega)
      have g3168 : (gep L.dp [3168]).run r₂.memory =
          .ok (.mem L.db ((L.d : Int) + 3168), r₂.memory) :=
        run_gep1 dr2 3168 (by omega) (by omega) (by omega) (by omega)
      have st2 : (storePtr r₂.ptr (.mem L.db ((L.d : Int) + 3168)) 8).run r₂.memory =
          .ok ((), m₃) :=
        run_storePtr' (z := (L.d : Int) + 3168) (k := L.d + 3168) dr2 (by omega) (by omega)
          (by omega) (by omega)
      have g3160' : (gep L.dp [3160]).run m₃ = .ok (.mem L.db ((L.d : Int) + 3160), m₃) :=
        run_gep1 d3 3160 (by omega) (by omega) (by omega) (by omega)
      have ld : (loadPtr (.mem L.db ((L.d : Int) + 3160)) 8).run m₃ = .ok (r₁.ptr, m₃) :=
        run_loadPtr' (z := (L.d : Int) + 3160) (k := L.d + 3160) d3 (by omega) slot16 (by omega)
      have eqn : (ptrEq E r₁.ptr Ptr.null).run m₃ =
          .ok (Bits.ofBool (r₁.ptr == Ptr.null), m₃) := run_ptrEq use1 trivial
      change (bb749 E L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
        x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec
        x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm).run m₁ = _
      have call2' : (callInd E (.fn L.allocName)
          (allocArgs L ((1 + 100000 * level) / 2))).run m₂ =
          .ok (.ptr r₂.ptr, r₂.memory) := call2
      unfold allocArgs at call1 call2'
      simp only [bb749, run_bind, g56, l56, g72, l72, g40, l40, level_mul level lvlo lvhi,
        Bits.signExtend_ofBitVec, wide, Bits.setWidth_ofBitVec, trunc, ok_bind, call1, call2',
        Val.asPtr, run_pure, g3160, st1, g56', l56', g72', l72', g40', l40', hadd, hshr, hmul,
        trunc2, g3168, st2, g3160', ld, eqn, alloc_null]
      cases r₁.target.isSome <;> rfl
    have hblock2 : (step E allocd).run m₃ =
        .ok (.jump (if r₂.target.isSome then labelBlock L x .blkhdr1
          else exitBlock L x (BitVec.ofInt 32 (-3))), m₃) := by
      have g3168 : (gep L.dp [3168]).run m₃ = .ok (.mem L.db ((L.d : Int) + 3168), m₃) :=
        run_gep1 d3 3168 (by omega) (by omega) (by omega) (by omega)
      have ld : (loadPtr (.mem L.db ((L.d : Int) + 3168)) 8).run m₃ = .ok (r₂.ptr, m₃) :=
        run_loadPtr' (z := (L.d : Int) + 3168) (k := L.d + 3168) d3 (by omega) slot4 (by omega)
      have eqn : (ptrEq E r₂.ptr Ptr.null).run m₃ =
          .ok (Bits.ofBool (r₂.ptr == Ptr.null), m₃) := run_ptrEq use2 trivial
      change (bb780 E L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
        x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec
        x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm).run m₃ = _
      simp only [bb780, run_bind, g3168, ld, eqn, alloc_null, ok_bind]
      cases r₂.target.isSome <;> rfl
    let L' : Layout := { L with
      tb := r₁.target.elim L.tb Address.block, t := r₁.target.elim L.t Address.offset,
      lb := r₂.target.elim L.lb Address.block, l := r₂.target.elim L.l Address.offset }
    have placed1 : ∀ d, r₁.target = some d →
        Placed L m d.block d.offset (2 * (100000 * level)) := fun d h =>
      (ha.region d h).2.mono (by rw [FB.size])
    have size2 : m.size ≤ m₂.size := by
      rw [← FB.size, P2.size]
      exact ha.frame.size_le
    have placed2 : ∀ d, r₂.target = some d →
        Placed L m d.block d.offset ((1 + 100000 * level) / 2) := fun d h =>
      (hb.region d h).2.mono size2
    have work : Workspaces L L' m s' := by
      refine ⟨rfl, fun h => absurd h (by simp [s', gbDrop, ftt]), fun h => ?_, fun h => ?_⟩
      · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h
        simp only [L', hd, Option.elim_some]
        exact placed1 d hd
      · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h
        simp only [L', hd, Option.elim_some]
        exact placed2 d hd
    have blocks : Shape s' ∧ Blocks L' s' m₃ := by
      have et : s'.hasTt = false := ftt
      refine ⟨⟨fun _ => lvlo, by simp [et]⟩, by simp [et], fun h => ?_, fun h => ?_,
        fun h h' => ?_⟩
      · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h
        simp only [L', hd, Option.elim_some]
        exact (((ha.ownedRegion hd).preserves P2.obj).preserves hb.frame.obj).preserves P3.obj
      · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h
        simp only [L', hd, Option.elim_some]
        exact (hb.ownedRegion hd).preserves P3.obj
      · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h
        obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.mp h'
        simp only [L', hd, hd', Option.elim_some]
        exact disj d d' hd hd'
    have new : NewObjects E .magic4 L L' m s' m₃ := by
      refine ⟨fun c => absurd c (by decide), fun _ => ⟨_, .store (.alloc (.store (.alloc
        (.store .start FB) (by omega) ha) P2) (by omega) hb) P3, ?_, ?_⟩⟩
      · cases r₁.target <;> cases r₂.target <;> simp
      · cases h1 : r₁.target <;> cases h2 : r₂.target <;> simp [ArrayObj, s', L', h1, h2]
    have total : GrowingFrame (Reach L s) m m₃ :=
      ((((FB.mono (BeforeAlloc_reach L s)).growing.trans
        (ha.frame.mono fun _ _ h => Or.inr h)).trans
        (P2.mono (MagicW_reach L s)).growing).trans
        (hb.frame.mono fun _ _ h => Or.inr h)).trans (P3.mono (MagicW_reach L s)).growing
    have four : ∀ fuel, (Step.run (step E) (fuel + 4) (magic4_takeBlock L x)).run m' =
        (Step.run (step E) fuel (if r₁.target.isSome then allocd
          else exitBlock L x (BitVec.ofInt 32 (-3)))).run m₃ := by
      intro fuel
      rw [show fuel + 4 = fuel + 1 + 3 from rfl, three, mode]
      simp only [↓reduceIte]
      rw [run_step_succ, hblock]
    have fail : Failed L' s' m₃ := by
      refine Failed.magic (tb := L'.tb) (t := L'.t) (lb := L'.lb) (l := L'.l) hc'
        (by rw [show s'.pc = .magic4 from fpc]; exact st0) G apart ?_ ?_ ?_
      · rw [show s'.hasTt = false from ftt]
        exact field_keep (heap_keep apart hb.frame
          (field_keep (heap_keep apart ha.frame tt1 (by rw [encodePtr_length]; omega))
            (Or.inl (by rw [encodePtr_length])))
          (by rw [encodePtr_length]; omega)) (Or.inl (by rw [encodePtr_length]; omega))
      · have h := slot16
        rwa [show r₁.ptr = if s'.hasLl16 then .mem L'.tb L'.t else .null by
          cases c : r₁.target <;> simp [s', L', c, Allocation.ptr, Address.ptr]] at h
      · have h := slot4
        rwa [show r₂.ptr = if s'.hasLl4 then .mem L'.lb L'.l else .null by
          cases c : r₂.target <;> simp [s', L', c, Allocation.ptr, Address.ptr]] at h
    cases h1 : r₁.target with
    | none =>
      refine ⟨k + 4, by omega, exitBlock L x (BitVec.ofInt 32 (-3)), m₃, fun fuel => ?_, ?_⟩
      · rw [show fuel + (k + 4) = fuel + 4 + k by omega, run, ite_eq_left ready, four, h1]
        rfl
      · rw [res, h1]
        exact ⟨total, L', work, blocks, new, x, rfl, fail⟩
    | some e₁ =>
      have five : ∀ fuel, (Step.run (step E) (fuel + 5) (magic4_takeBlock L x)).run m' =
          (Step.run (step E) fuel (if r₂.target.isSome then labelBlock L x .blkhdr1
            else exitBlock L x (BitVec.ofInt 32 (-3)))).run m₃ := by
        intro fuel
        rw [show fuel + 5 = fuel + 1 + 4 from rfl, four, h1]
        simp only [Option.isSome_some, ↓reduceIte]
        rw [run_step_succ, hblock2]
      refine ⟨k + 5, by omega, _, m₃, fun fuel => by
        rw [show fuel + (k + 5) = fuel + 5 + k by omega, run, ite_eq_left ready, five], ?_⟩
      rw [res, h1]
      refine ⟨total, L', work, blocks, new, ?_⟩
      cases h2 : r₂.target with
      | none => exact ⟨x, rfl, fail⟩
      | some e₂ =>
        simp only [Option.isSome_some, Bool.and_self, ↓reduceIte]
        have reg1 := (ha.region e₁ h1).1
        have reg2 := (hb.region e₂ h2).1
        obtain ⟨a1, a2, a3, a4⟩ := (placed1 e₁ h1).apart (by omega) apart hrep
        obtain ⟨b1, b2, b3, b4⟩ := (placed2 e₂ h2).apart (by omega) apart hrep
        have hcap : cap s' = 100000 * level := rfl
        have e16 : s'.hasLl16 = true := by simp [s', h1]
        have e4 : s'.hasLl4 = true := by simp [s', h2]
        have ett : s'.hasTt = false := ftt
        have eL : L' = { L with
            tb := e₁.block, t := e₁.offset, lb := e₂.block, l := e₂.offset } := by
          simp [L', h1, h2]
        have hcore : Core L' g s' m₃ := by
          rw [eL]
          refine Core.magic (tb := e₁.block) (t := e₁.offset) (lb := e₂.block) (l := e₂.offset)
            hc' G apart rfl reg1.1 (fun h => absurd h (by simp [ett])) (fun _ => ?_)
            (fun _ => ?_) (fun _ => ?_) ?_ ?_ ?_
          · rw [hcap]
            refine ⟨?_, a1, a2, a3⟩
            obtain ⟨_, obj, ho, hl, hw, hbd⟩ := reg1
            have r : Reg r₁.memory e₁.block e₁.offset (2 * (100000 * level)) :=
              ⟨obj, ho, hl, hw, hbd⟩
            exact (hb.frame.reg r.put).put
          · rw [hcap]
            refine ⟨?_, b1, b2, b3, disj e₁ e₂ h1 h2⟩
            obtain ⟨_, obj, ho, hl, hw, hbd⟩ := reg2
            exact Reg.put ⟨obj, ho, hl, hw, hbd⟩
          · rw [hcap]
            refine (bytes e₂ h2).frame
              (frame_put r₂.memory L.db (L.d + 3168) (encodePtr r₂.ptr)).growing
              fun k k1 k2 ⟨c1, c2, c3⟩ => ?_
            rw [encodePtr_length] at c3
            unfold Disj at b1
            omega
          · rw [ett]
            exact field_keep (heap_keep apart hb.frame
              (field_keep (heap_keep apart ha.frame tt1 (by rw [encodePtr_length]; omega))
                (Or.inl (by rw [encodePtr_length])))
              (by rw [encodePtr_length]; omega)) (Or.inl (by rw [encodePtr_length]; omega))
          · rw [e16]
            have h := slot16
            rwa [show r₁.ptr = .mem e₁.block e₁.offset by
              simp [Allocation.ptr, h1, Address.ptr]] at h
          · rw [e4]
            have h := slot4
            rwa [show r₂.ptr = .mem e₂.block e₂.offset by
              simp [Allocation.ptr, h2, Address.ptr]] at h
        have hreader : Reader L' g s' m₃ := by
          refine Reader.magic (s := s) hr' hc' G apart (by rw [eL]) rfl rfl rfl rfl rfl fpos fend
            fun k k1 k2 c => ?_
          rw [eL] at c
          have k3 : k < s.inEnd := by rw [← fend]; exact k2
          rcases c with c | ⟨h, _⟩ | ⟨_, c⟩ | ⟨_, c⟩
          · exact work0 k k1 k2 c
          · exact absurd h (by simp [ett])
          · exact a4 k (le_trans fpos k1) k3 c
          · exact b4 k (le_trans fpos k1) k3 c
        have hinv' : Inv .blkhdr1 s' := by
          refine inv s' rfl rfl rfl rfl rfl rfl ?_
          have sm : s'.small = true := fsmall.trans mode
          rw [sm, ett, e16, e4]
          exact ⟨rfl, rfl, rfl⟩
        exact ⟨g, x, rfl, rfl, rfl, rfl, rfl, hinv', hcore, hreader, Body.ofLevel level3⟩

end Bzip2.Bridge.Fn.BZ2_decompress
