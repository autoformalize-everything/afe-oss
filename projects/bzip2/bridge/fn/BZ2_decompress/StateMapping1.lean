import fn.BZ2_decompress.StateArm

/-!
# The arm `mapping1`: a loop resumed in its middle

`decompress.c:266-284`: one bit of the coarse symbol map (`bb1862` to `bb1939`). While `i < 16`
the label is `mapping1` again. Then `inUse` is cleared (`clear_run`, the loop of
`decompress.c:274`), the first `i` with `inUse16[i]` is searched (`search_run`, the loops of
`decompress.c:276-281`) and the run goes on to `mapping2`; with no such `i`, `makeMaps_d` leaves
`nInUse = 0` and the call returns `BZ_DATA_ERROR`.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes putBytes_get? writeBytes_size)
open Bzip2.Oracle.Stream.Decompress.Machine (Pc Ret getBits fill)
open Bzip2.Oracle.Stream.Decompress.Parser

namespace Mapping1

/-! ## The blocks of the two loops -/

/-- The head of the loop that clears `inUse`, at `k`. -/
def clearBlock (L : Layout) (x : Locals) (k : Bits 32) : Label :=
  Label.g0 (.bb1942 k L.dp L.pp x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
    x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
    x.gBase x.gPerm)

/-- Its body. -/
def clearBody (L : Layout) (x : Locals) (k : Bits 32) : Label :=
  Label.g0 (.bb1944 L.dp L.pp x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
    x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
    x.gBase x.gPerm k)

/-- The head of the search over `inUse16`, at `i = k`. -/
def searchBlock (L : Layout) (x : Locals) (jv k : Bits 32) : Label :=
  Label.g0 (.bb1951 jv k L.dp L.pp x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
    x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
    x.gBase x.gPerm)

/-- The test of `inUse16[k]`. -/
def searchTest (L : Layout) (x : Locals) (jv k : Bits 32) : Label :=
  Label.g0 (.bb1953 L.dp L.pp x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
    x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
    x.gBase x.gPerm jv k)

/-- The head of the loop over `j`, at `j = 0`. -/
def innerBlock (L : Layout) (x : Locals) (k : Bits 32) : Label :=
  Label.g0 (.bb1960 (Bits.ofBitVec (0 : BitVec 32)) k L.dp L.pp x.t x.alphaSize x.nGroups x.nSelectors
    x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
    x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)

/-- `i++`. -/
def skipBlock (L : Layout) (x : Locals) (jv k : Bits 32) : Label :=
  Label.g0 (.bb2044 jv k L.dp L.pp x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
    x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
    x.gBase x.gPerm)

/-- After the search found nothing: `makeMaps_d`. -/
def mapsBlock (L : Layout) (x : Locals) (jv k : Bits 32) : Label :=
  Label.g0 (.bb2046 L.dp L.pp x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
    x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
    x.gBase x.gPerm jv k)

theorem sext_index (k : Nat) (h : k < 2 ^ 31) (m : Mem) :
    ((Bits.ofBitVec (BitVec.ofNat 32 k)).signExtend 64).index.run m = .ok ((k : Int), m) := by
  rw [Bits.signExtend_ofBitVec, Bits.run_index,
    Fn.BZ2_hbCreateDecodeTables.toInt_signExtend_ofNat32 k h]

/-- **The loop that clears `inUse`** (`decompress.c:274`), from `k`. -/
theorem clear_run (E : Env) (L : Layout) (x : Locals) : ∀ (n k : Nat) (m : Mem), k + n = 256 →
    Reg m L.db L.d 64144 →
    ∃ m', Frame (Bytes L.db (L.d + 3196 + k) n) m m' ∧
      (∀ j, k ≤ j → j < 256 → At m' L.db (L.d + 3196 + j) [.val 0]) ∧
      ∀ fuel, (Step.run (step E) (fuel + (2 * n + 1)) (clearBlock L x (Bits.ofBitVec (BitVec.ofNat 32 k)))).run m =
        (Step.run (step E) fuel
          (searchBlock L x x.j (Bits.ofBitVec (BitVec.ofNat 32 0)))).run m' := by
  intro n
  induction n with
  | zero =>
    intro k m hk _
    obtain rfl : k = 256 := by omega
    refine ⟨m, Frame.refl _ _, fun j h1 h2 => by omega, fun fuel => ?_⟩
    have h : (step E (clearBlock L x (Bits.ofBitVec (BitVec.ofNat 32 256)))).run m =
        .ok (.jump (searchBlock L x x.j (Bits.ofBitVec (BitVec.ofNat 32 0))), m) := rfl
    rw [show fuel + (2 * 0 + 1) = fuel + 1 by omega, run_step_succ, h]
  | succ n ih =>
    intro k m hk hD
    have h1 : (step E (clearBlock L x (Bits.ofBitVec (BitVec.ofNat 32 k)))).run m =
        .ok (.jump (clearBody L x (Bits.ofBitVec (BitVec.ofNat 32 k))), m) := by
      have c : BitVec.slt (BitVec.ofNat 32 k) 256 = true := by
        rw [show (256 : BitVec 32) = BitVec.ofNat 32 256 from rfl,
          Fn.BZ2_hbCreateDecodeTables.slt_ofNat32 k 256 (by omega) (by omega)]
        exact decide_eq_true (by omega)
      show (bb1942 E (Bits.ofBitVec (BitVec.ofNat 32 k)) L.dp L.pp x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
          x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
          x.gLimit x.gBase x.gPerm).run m = _
      unfold bb1942
      simp only [run_bind, Bits.slt_ofBitVec, c, Bits.run_branch, ↓reduceIte, run_pure]
      all_goals rfl
    set m1 := putBytes m L.db (L.d + 3196 + k) [.val 0] with hm1
    have h2 : (step E (clearBody L x (Bits.ofBitVec (BitVec.ofNat 32 k)))).run m =
        .ok (.jump (clearBlock L x (Bits.ofBitVec (BitVec.ofNat 32 (k + 1)))), m1) := by
      have g0 : (gep L.dp [3196]).run m = .ok (.mem L.db ((L.d : Int) + 3196), m) :=
        run_gep1 hD 3196 (by omega) (by omega) (by omega) (by omega)
      have g1 : (gep (.mem L.db ((L.d : Int) + 3196)) [(k : Int)]).run m =
          .ok (.mem L.db ((L.d : Int) + 3196 + k), m) :=
        run_gep1 hD k (by omega) (by omega) (by omega) (by omega)
      have s0 : (store (Bits.ofBitVec (0 : BitVec 8)) (.mem L.db ((L.d : Int) + 3196 + k)) 1).run m =
          .ok ((), m1) := run_store8 (k := L.d + 3196 + k) hD (by omega) (by omega) (by omega)
      have a0 : (add true false (Bits.ofBitVec (BitVec.ofNat 32 k))
          (Bits.ofBitVec (1 : BitVec 32))).run m1 =
          .ok (Bits.ofBitVec (BitVec.ofNat 32 (k + 1)), m1) := by
        rw [run_add_nsw (by
          rw [show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl]
          exact sadd_small k 1 (by omega) (by omega)), BitVec.ofNat_add]
        rfl
      show (bb1944 E L.dp L.pp x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
          x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
          x.gLimit x.gBase x.gPerm (Bits.ofBitVec (BitVec.ofNat 32 k))).run m = _
      unfold bb1944
      simp only [run_bind, g0, sext_index k (by omega), g1, s0, a0, run_pure]
      all_goals rfl
    obtain ⟨m', F, hz, run⟩ := ih (k + 1) m1 (by omega) (hm1 ▸ hD.put)
    have F1 : Frame (Bytes L.db (L.d + 3196 + k) (n + 1)) m m1 :=
      (Frame.refl _ _).put fun j j1 j2 => by
        simp only [List.length_singleton] at j2
        exact ⟨rfl, by omega, by omega⟩
    refine ⟨m', F1.trans (F.mono fun b j ⟨c1, c2, c3⟩ => ⟨c1, by omega, by omega⟩),
      fun j j1 j2 => ?_, fun fuel => ?_⟩
    · by_cases e : j = k
      · subst e
        have a : At m1 L.db (L.d + 3196 + j) [.val 0] :=
          at_put (hD.sub (o' := L.d + 3196 + j) (n' := 1) (by omega) (by omega)) (le_refl _)
        refine F.at_ a fun i i1 i2 c => ?_
        obtain ⟨_, c2, _⟩ := c
        simp only [List.length_singleton] at i2
        omega
      · exact hz j (by omega) j2
    · rw [show fuel + (2 * (n + 1) + 1) = fuel + (2 * n + 1) + 1 + 1 by omega, run_step_succ, h1]
      simp only [ok_bind]
      rw [run_step_succ, h2]
      simp only [ok_bind]
      exact run fuel

/-- **The search over `inUse16`** (`decompress.c:276-281`), from `i = k`: at `mapping2` for the
first `i` with `inUse16[i]`, or at `makeMaps_d`. The memory is not written. -/
theorem search_run (E : Env) (L : Layout) (x : Locals) (a : Array Bool) (m : Mem)
    (hD : Reg m L.db L.d 64144) (ha : ∀ i < 16, At m L.db (L.d + 3452 + i) [boolByte a[i]!]) :
    ∀ (n k : Nat) (jv : Bits 32), k + n = 16 → ∃ c ≤ 3 * n + 3, ∃ jv', ∀ fuel,
      (Step.run (step E) (fuel + c) (searchBlock L x jv (Bits.ofBitVec (BitVec.ofNat 32 k)))).run m =
        (Step.run (step E) fuel
          (if firstSet a k < 16 then
            labelBlock L { x with i := Bits.ofBitVec (BitVec.ofNat 32 (firstSet a k)),
                                  j := Bits.ofBitVec (BitVec.ofNat 32 0) } .mapping2
          else mapsBlock L x jv' (Bits.ofBitVec (BitVec.ofNat 32 16)))).run m := by
  intro n
  induction n with
  | zero =>
    intro k jv hk
    obtain rfl : k = 16 := by omega
    refine ⟨1, by omega, jv, fun fuel => ?_⟩
    have h : (step E (searchBlock L x jv (Bits.ofBitVec (BitVec.ofNat 32 16)))).run m =
        .ok (.jump (mapsBlock L x jv (Bits.ofBitVec (BitVec.ofNat 32 16))), m) := rfl
    have f : firstSet a 16 = 16 := by rw [firstSet]; rfl
    rw [run_step_succ, h, f, ite_eq_right (by omega)]
  | succ n ih =>
    intro k jv hk
    have h1 : (step E (searchBlock L x jv (Bits.ofBitVec (BitVec.ofNat 32 k)))).run m =
        .ok (.jump (searchTest L x jv (Bits.ofBitVec (BitVec.ofNat 32 k))), m) := by
      have c : BitVec.slt (BitVec.ofNat 32 k) 16 = true := by
        rw [show (16 : BitVec 32) = BitVec.ofNat 32 16 from rfl,
          Fn.BZ2_hbCreateDecodeTables.slt_ofNat32 k 16 (by omega) (by omega)]
        exact decide_eq_true (by omega)
      show (bb1951 E jv (Bits.ofBitVec (BitVec.ofNat 32 k)) L.dp L.pp x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
          x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
          x.gLimit x.gBase x.gPerm).run m = _
      unfold bb1951
      simp only [run_bind, Bits.slt_ofBitVec, c, Bits.run_branch, ↓reduceIte, run_pure]
      all_goals rfl
    have h2 : (step E (searchTest L x jv (Bits.ofBitVec (BitVec.ofNat 32 k)))).run m =
        .ok (.jump (if a[k]! then innerBlock L x (Bits.ofBitVec (BitVec.ofNat 32 k))
          else skipBlock L x jv (Bits.ofBitVec (BitVec.ofNat 32 k))), m) := by
      have g0 : (gep L.dp [3452]).run m = .ok (.mem L.db ((L.d : Int) + 3452), m) :=
        run_gep1 hD 3452 (by omega) (by omega) (by omega) (by omega)
      have g1 : (gep (.mem L.db ((L.d : Int) + 3452)) [(k : Int)]).run m =
          .ok (.mem L.db ((L.d : Int) + 3452 + k), m) :=
        run_gep1 hD k (by omega) (by omega) (by omega) (by omega)
      have l0 : (load 8 (.mem L.db ((L.d : Int) + 3452 + k)) 1).run m =
          .ok (Bits.ofBitVec (if a[k]! then 1 else 0 : BitVec 8), m) :=
        run_load8 (k := L.d + 3452 + k) hD (by omega) (ha k (by omega))
      have c : (Bits.ofBitVec (if a[k]! then 1 else 0 : BitVec 8)).ne (Bits.ofBitVec (0 : BitVec 8)) =
          Bits.ofBool a[k]! := by
        rw [Bits.ne_ofBitVec]
        cases a[k]! <;> rfl
      show (bb1953 E L.dp L.pp x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
          x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
          x.gLimit x.gBase x.gPerm jv (Bits.ofBitVec (BitVec.ofNat 32 k))).run m = _
      unfold bb1953
      simp only [run_bind, g0, sext_index k (by omega), g1, l0, c, Bits.run_branch]
      cases a[k]! <;> rfl
    have f : firstSet a k = if a[k]! then k else firstSet a (k + 1) := by
      rw [firstSet, ite_eq_left (by omega)]
    cases hak : a[k]!
    case true =>
      rw [hak] at h2 f
      have h3 : (step E (innerBlock L x (Bits.ofBitVec (BitVec.ofNat 32 k)))).run m =
          .ok (.jump (labelBlock L { x with i := Bits.ofBitVec (BitVec.ofNat 32 k),
                                            j := Bits.ofBitVec (BitVec.ofNat 32 0) } .mapping2), m) :=
        rfl
      have e : firstSet a k = k := f
      refine ⟨3, by omega, jv, fun fuel => ?_⟩
      rw [e, ite_eq_left (by omega), show fuel + 3 = fuel + 1 + 1 + 1 from rfl, run_step_succ, h1]
      simp only [ok_bind]
      rw [run_step_succ, h2]
      simp only [ok_bind, ↓reduceIte]
      rw [run_step_succ, h3]
    case false =>
      rw [hak] at h2 f
      have e : firstSet a k = firstSet a (k + 1) := f
      have h3 : (step E (skipBlock L x jv (Bits.ofBitVec (BitVec.ofNat 32 k)))).run m =
          .ok (.jump (searchBlock L x jv (Bits.ofBitVec (BitVec.ofNat 32 (k + 1)))), m) := by
        have a0 : (add true false (Bits.ofBitVec (BitVec.ofNat 32 k))
            (Bits.ofBitVec (1 : BitVec 32))).run m =
            .ok (Bits.ofBitVec (BitVec.ofNat 32 (k + 1)), m) := by
          rw [run_add_nsw (by
            rw [show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl]
            exact sadd_small k 1 (by omega) (by omega)), BitVec.ofNat_add]
          rfl
        show (bb2044 E jv (Bits.ofBitVec (BitVec.ofNat 32 k)) L.dp L.pp x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
          x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
          x.gLimit x.gBase x.gPerm).run m = _
        unfold bb2044
        simp only [run_bind, a0, run_pure]
        all_goals rfl
      obtain ⟨c, hc, jv', run⟩ := ih (k + 1) jv (by omega)
      refine ⟨c + 3, by omega, jv', fun fuel => ?_⟩
      rw [e, show fuel + (c + 3) = fuel + c + 1 + 1 + 1 by omega, run_step_succ, h1]
      simp only [ok_bind]
      rw [run_step_succ, h2]
      simp only [ok_bind, Bool.false_eq_true, ↓reduceIte]
      rw [run_step_succ, h3]
      simp only [ok_bind]
      exact run fuel

end Mapping1

/-! ## The arm -/

/-- The bytes the two loops and `makeMaps_d` write: `nInUse`, `inUse` and `inUse16`
(`bzlib_private.h:394-396`). -/
def MapW (L : Layout) : Nat → Nat → Prop := Bytes L.db (L.d + 3192) 276

theorem Core.frame_map {L g s m m'} (h : Core L g s m) (F : Frame (MapW L) m m') :
    Core L g s m' := by
  have hds := h.ds
  unfold Disj at hds
  have keep : ∀ o bs, At m L.db o bs → (o + bs.length ≤ L.d + 3192 ∨ L.d + 3468 ≤ o) →
      At m' L.db o bs := by
    intro o bs ha h1
    refine F.at_ ha fun k k1 k2 c => ?_
    obtain ⟨_, c2, c3⟩ := c
    omega
  have keepE : ∀ o p, At m L.db (L.d + o) (encodePtr p) → o + 8 ≤ 3192 ∨ 3468 ≤ o →
      At m' L.db (L.d + o) (encodePtr p) := fun o p h h1 =>
    keep _ _ h (by rw [encodePtr_length]; omega)
  have keepI : ∀ o (v : BitVec 32), At m L.db (L.d + o) (encode 32 v) → o + 4 ≤ 3192 →
      At m' L.db (L.d + o) (encode 32 v) := fun o v h h1 =>
    keep _ _ h (by rw [enc32_length]; omega)
  exact ⟨F.reg h.dreg, F.reg h.sreg, F.reg h.preg, h.dalign, h.salign, h.talign, h.ds, h.pd, h.ps,
    fun a => ⟨F.reg (h.ttReg a).1, (h.ttReg a).2⟩, fun a => ⟨F.reg (h.llReg a).1, (h.llReg a).2⟩,
    fun a => ⟨F.reg (h.ll4Reg a).1, (h.ll4Reg a).2⟩,
    h.frame_ll4 F (by
      intro b k hw
      left
      unfold MapW Bytes at hw
      unfold Bytes
      omega),
    keep _ _ h.strm (Or.inl (by rw [encodePtr_length]; omega)), keepI _ _ h.currBlockNo (by omega),
    keepI _ _ h.verbosity (by omega),
    keepI _ _ h.combinedCRC (by omega),
    keep _ _ h.small (Or.inl (by simp only [List.length_singleton]; omega)),
    keepE _ _ h.tt (by omega), keepE _ _ h.ll16 (by omega), keepE _ _ h.ll4 (by omega)⟩

theorem Reader.frame_map {L g s m m'} (h : Reader L g s m) (hc : Core L g s m)
    (F : Frame (MapW L) m m') : Reader L g s m' := by
  have hds := hc.ds
  unfold Disj at hds
  have keepD : ∀ o bs, At m L.db o bs → o + bs.length ≤ L.d + 3192 → At m' L.db o bs := by
    intro o bs ha h1
    refine F.at_ ha fun k k1 k2 c => ?_
    obtain ⟨c1, c2, c3⟩ := c
    omega
  have keepS : ∀ o bs, At m L.sb o bs → L.s ≤ o → o + bs.length ≤ L.s + 80 → At m' L.sb o bs := by
    intro o bs ha h1 h2
    refine F.at_ ha fun k k1 k2 c => ?_
    obtain ⟨c1, c2, c3⟩ := c
    omega
  refine
    { buff := keepD _ _ h.buff (by rw [enc32_length]; omega),
      live := keepD _ _ h.live (by rw [enc32_length]; omega),
      availIn := keepS _ _ h.availIn (by omega) (by simp only [enc32_length]; omega),
      totalLo := keepS _ _ h.totalLo (by omega) (by simp only [enc32_length]; omega),
      totalHi := keepS _ _ h.totalHi (by omega) (by simp only [enc32_length]; omega),
      cursor := h.cursor.keep keepS,
      input := fun l => ?_ }
  have hi := h.input l
  obtain ⟨o, ho, hl, hs⟩ := hi.obj
  obtain ⟨o', h1, h2, _, _, h3, _⟩ := F.obj _ _ ho
  refine ⟨⟨o', h1, h2.trans hl, by omega⟩, fun k k1 k2 => ?_, hi.d, hi.s_, hi.work⟩
  refine F.at_ (hi.bytes k k1 k2) fun j j1 j2 c => ?_
  obtain ⟨c1, c2, c3⟩ := c
  have := hi.d
  simp only [Disj, List.length_singleton] at this j2
  omega

/-- The four fields of `Body` that the labels of the symbol map read besides the map. -/
theorem keep_header {L : Layout} {m m' : Mem} (F : Frame (MapW L) m m') {o : Nat} {bs : List Byte}
    (h : At m L.db (L.d + o) bs) (ho : o + bs.length ≤ 3192) : At m' L.db (L.d + o) bs := by
  refine F.at_ h fun k k1 k2 c => ?_
  obtain ⟨_, c2, _⟩ := c
  omega

/-- A bit, as the block compares it. -/
theorem bit_eq (v : UInt32) (h : v.toNat < 2) :
    ((v.toBitVec.setWidth 8).setWidth 32 == (1 : BitVec 32)) = (v == 1) := by
  rcases (by omega : v.toNat = 0 ∨ v.toNat = 1) with e | e
  · obtain rfl : v = 0 := UInt32.toNat_inj.mp e
    rfl
  · obtain rfl : v = 1 := UInt32.toNat_inj.mp e
    rfl

theorem set_get (a : Array Bool) (i k : Nat) (b : Bool) (hi : i < a.size) (hk : k < a.size) :
    (a.set! i b)[k]! = if i = k then b else a[k]! := by
  rw [getElem!_pos (a.set! i b) k (by simpa using hk), getElem!_pos a k hk]
  simp only [Array.set!_eq_setIfInBounds]
  exact Array.getElem_setIfInBounds (by simpa using hk)

theorem firstSet_spec (a : Array Bool) : ∀ n i, i + n = 16 → firstSet a i < 16 →
    a[firstSet a i]! = true := by
  intro n
  induction n with
  | zero =>
    intro i hi h
    obtain rfl : i = 16 := by omega
    rw [firstSet] at h
    simp at h
  | succ n ih =>
    intro i hi h
    rw [firstSet, ite_eq_left (by omega)] at h ⊢
    split at h
    next c => rw [ite_eq_left c]; exact c
    next c => rw [ite_eq_right c]; exact ih (i + 1) (by omega) h

/-- What `Parser.arm` does after the bit of `mapping1`. -/
theorem after_bit (t : PState) (uc : UInt32) :
    (Next.label <$> (do
        modify fun m => { m with inUse16 := m.inUse16.set! m.i (uc == 1), i := m.i + 1 }
        if (← Machine.test fun m => m.i < 16) then pure Pc.mapping1
        else
          modify fun m => { m with usedBytes := #[], i := firstSet m.inUse16 0, j := 0 }
          if (← Machine.test fun m => m.i < 16) then pure .mapping2 else mapDone) : OM Next).run.run t =
      if t.i + 1 < 16 then
        (.ok (.label .mapping1), { t with inUse16 := t.inUse16.set! t.i (uc == 1), i := t.i + 1 })
      else if firstSet (t.inUse16.set! t.i (uc == 1)) 0 < 16 then
        (.ok (.label .mapping2), { t with inUse16 := t.inUse16.set! t.i (uc == 1), usedBytes := #[],
                                          i := firstSet (t.inUse16.set! t.i (uc == 1)) 0, j := 0 })
      else
        (.error .dataError, { t with inUse16 := t.inUse16.set! t.i (uc == 1), usedBytes := #[],
                                     i := firstSet (t.inUse16.set! t.i (uc == 1)) 0, j := 0 }) := by
  obtain ⟨t1, e1⟩ : ∃ z : PState,
      z = { t with inUse16 := t.inUse16.set! t.i (uc == 1), i := t.i + 1 } := ⟨_, rfl⟩
  obtain ⟨t2, e2⟩ : ∃ z : PState,
      z = { t1 with usedBytes := #[], i := firstSet t1.inUse16 0, j := 0 } := ⟨_, rfl⟩
  have e3 : ({ t with
        inUse16 := t.inUse16.set! t.i (uc == 1), usedBytes := #[],
        i := firstSet (t.inUse16.set! t.i (uc == 1)) 0, j := 0 } : PState) = t2 := by
    rw [e2, e1]
  have e4 : t.inUse16.set! t.i (uc == 1) = t1.inUse16 := by rw [e1]
  have e5 : t.i + 1 = t1.i := by rw [e1]
  have step1 : (Next.label <$> (do
        modify fun m => { m with inUse16 := m.inUse16.set! m.i (uc == 1), i := m.i + 1 }
        if (← Machine.test fun m => m.i < 16) then pure Pc.mapping1
        else
          modify fun m => { m with usedBytes := #[], i := firstSet m.inUse16 0, j := 0 }
          if (← Machine.test fun m => m.i < 16) then pure .mapping2 else mapDone) : OM Next).run.run t =
      (Next.label <$> (if decide (t1.i < 16) = true then pure Pc.mapping1
        else do
          modify fun m => { m with usedBytes := #[], i := firstSet m.inUse16 0, j := 0 }
          if (← Machine.test fun m => m.i < 16) then pure .mapping2 else mapDone) : OM Next).run.run t1 := by
    rw [e1]
    rfl
  have e7 : ({ t with inUse16 := t1.inUse16, i := t1.i } : PState) = t1 := by rw [e1]
  rw [step1, e3, e4, e5, e7]
  by_cases h1 : t1.i < 16
  · rw [ite_eq_left h1, decide_eq_true h1]
    rfl
  · rw [ite_eq_right h1, decide_eq_false h1]
    have step2 : (Next.label <$> (if false = true then pure Pc.mapping1
          else do
            modify fun m => { m with usedBytes := #[], i := firstSet m.inUse16 0, j := 0 }
            if (← Machine.test fun m => m.i < 16) then pure .mapping2 else mapDone) : OM Next).run.run t1 =
        (Next.label <$> (if decide (t2.i < 16) = true then pure Pc.mapping2 else mapDone) : OM Next).run.run
          t2 := by
      rw [e2]
      rfl
    have e6 : firstSet t1.inUse16 0 = t2.i := by rw [e2]
    rw [step2, e6]
    by_cases h2 : t2.i < 16
    · rw [ite_eq_left h2, decide_eq_true h2]
      rfl
    · rw [ite_eq_right h2, decide_eq_false h2]
      have hu : t2.usedBytes = #[] := by rw [e2]
      have : (mapDone).run.run t2 = (.error .dataError, t2) := by
        have c : t2.usedBytes.isEmpty = true := by rw [hu]; rfl
        show (if t2.usedBytes.isEmpty = true then (Machine.stop .dataError : Machine.M Pc)
          else pure Pc.selector1).run.run t2 = _
        rw [c]
        rfl
      show (Next.label <$> (mapDone) : OM Next).run.run t2 = _
      rw [ExceptT.run_map, StateT.run_map, this]
      rfl

open Mapping1 in
/-- **`ArmSpec` for `mapping1`**, within 600 blocks. -/
theorem armSpec_mapping1 (E : Env) : ArmSpec E .mapping1 600 := by
  intro callees L g x s m hroom hinv hrep _ _
  have hmap := hinv.map1 rfl
  have hloop : GbLoop (step E) L.dp (BitVec.ofNat 32 1)
      (Label.g0 (.bb1862 L.dp L.pp x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
          x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
          x.gMinlen x.gLimit x.gBase x.gPerm x.i))
      (Label.g0 (.bb1866 L.dp L.pp x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
          x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
          x.gMinlen x.gLimit x.gBase x.gPerm x.i))
      (Label.g0 (.bb1878 L.dp L.pp x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
          x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
          x.gMinlen x.gLimit x.gBase x.gPerm x.i))
      (Label.g0 (.bb1885 L.dp L.pp x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
          x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
          x.gMinlen x.gLimit x.gBase x.gPerm x.i))
      (Label.g0 (.bb1920 L.dp L.pp x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
          x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
          x.gMinlen x.gLimit x.gBase x.gPerm x.i))
      (Label.g0 (.bb1926 L.dp L.pp x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
          x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
          x.gMinlen x.gLimit x.gBase x.gPerm x.i))
      (exitBlock L x 0) := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hstep : step E (labelBlock L x .mapping1) =
      gbSet L.dp (pcCode .mapping1)
        (Label.g0 (.bb1862 L.dp L.pp x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
            x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
            x.gMinlen x.gLimit x.gBase x.gPerm x.i)) := rfl
  obtain ⟨k, hk, m', hf, run⟩ := label_bits hstep hloop hinv hrep (by omega)
  have harm : (armF .mapping1).run.run s =
      if 1 ≤ (fill { s with pc := .mapping1 } 1).bsLive then
        let v := gbValue (fill { s with pc := .mapping1 } 1) 1
        let t := gbDrop (fill { s with pc := .mapping1 } 1) 1
        if t.i + 1 < 16 then
          (.ok (.label .mapping1), { t with inUse16 := t.inUse16.set! t.i (v == 1), i := t.i + 1 })
        else if firstSet (t.inUse16.set! t.i (v == 1)) 0 < 16 then
          (.ok (.label .mapping2), { t with inUse16 := t.inUse16.set! t.i (v == 1), usedBytes := #[],
                                            i := firstSet (t.inUse16.set! t.i (v == 1)) 0, j := 0 })
        else
          (.error .dataError, { t with inUse16 := t.inUse16.set! t.i (v == 1), usedBytes := #[],
                                       i := firstSet (t.inUse16.set! t.i (v == 1)) 0, j := 0 })
      else (.error .needInput, fill { s with pc := .mapping1 } 1) := by
    have e : armF .mapping1 = getBits .mapping1 1 >>= fun uc =>
        Next.label <$> (do
          modify fun m => { m with inUse16 := m.inUse16.set! m.i (uc == 1), i := m.i + 1 }
          if (← Machine.test fun m => m.i < 16) then pure Pc.mapping1
          else
            modify fun m => { m with usedBytes := #[], i := firstSet m.inUse16 0, j := 0 }
            if (← Machine.test fun m => m.i < 16) then pure .mapping2 else mapDone) := by
      simp only [armF, arm, map_bind]
    rw [e, run_getBits_bind]
    split
    · exact after_bit _ _
    · rfl
  have own : ∀ {a}, Frame (Scratch L) m a → Frame (Own L s) m a := fun F =>
    F.mono (scratch_own L s)
  by_cases h : 1 ≤ (fill { s with pc := .mapping1 } 1).bsLive
  case neg =>
    refine ⟨k, by omega, exitBlock L x 0, m', fun fuel => ?_, own hf.frame, ?_⟩
    · rw [run, ite_eq_right h]
    · rw [harm, ite_eq_right h]
      exact post_needInput hf
  have hbl : (fill { s with pc := .mapping1 } 1).bsLive < 32 := hf.inv.bsLive
  obtain ⟨m2, F2, hc2, hr2, htake⟩ := gbTake_run (L := L) (g := g) (nn := 1) (mask := 1)
    (fun v => do
      let c := Bits.eq ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (1 : BitVec 32))
      if (← c.branch) then
        pure (.jump (Label.g0 (.bb1930 L.dp L.pp x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
            x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
            x.gMinlen x.gLimit x.gBase x.gPerm x.i)))
      else
        pure (.jump (Label.g0 (.bb1934 L.dp L.pp x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
            x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
            x.gMinlen x.gLimit x.gBase x.gPerm x.i))))
    _ m' hf.core hf.reader hbl h (by omega) (by decide)
  have hf' := hf.take F2 hc2 hr2
  have hblock : (step E (Label.g0 (.bb1866 L.dp L.pp x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
      x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
      x.gLimit x.gBase x.gPerm x.i))).run m' =
      (gbTake L.dp (BitVec.ofNat 32 1) 1 (fun v => do
        let c := Bits.eq ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (1 : BitVec 32))
        if (← c.branch) then
          pure (.jump (Label.g0 (.bb1930 L.dp L.pp x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
              x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
              x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.i)))
        else
          pure (.jump (Label.g0 (.bb1934 L.dp L.pp x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
              x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
              x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.i))))).run m' := rfl
  have hlt := gbValue_lt (fill { s with pc := .mapping1 } 1) 1 (by omega) (by omega)
  have hbit := bit_eq _ hlt
  rw [htake] at hblock
  simp only [run_bind, Bits.setWidth_ofBitVec, Bits.eq_ofBitVec, Bits.run_branch] at hblock
  rw [hbit] at hblock
  -- the state, and the part of it the blocks read
  set f := fill { s with pc := .mapping1 } 1 with hfdef
  obtain ⟨v, hv⟩ : ∃ v, v = gbValue f 1 := ⟨_, rfl⟩
  rw [← hv] at hblock
  have ei : (gbDrop f 1).i = s.i := by rw [hf'.eq]
  have eu : (gbDrop f 1).inUse16 = s.inUse16 := by rw [hf'.eq]
  have hD2 := hc2.dreg
  have hi : s.i < 16 := hmap.1
  have hsz : s.inUse16.size = 16 := hmap.2
  set m3 := putBytes m2 L.db (L.d + 3452 + s.i) [boolByte (v == 1)] with hm3
  have hbody := hrep.body.map1 rfl
  have hx : x.i = Bits.ofBitVec (BitVec.ofNat 32 s.i) := hbody.1
  have hstore : (step E (if (v == 1) = true then
      Label.g0 (.bb1930 L.dp L.pp x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
          x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
          x.gMinlen x.gLimit x.gBase x.gPerm x.i)
      else
      Label.g0 (.bb1934 L.dp L.pp x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
          x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
          x.gMinlen x.gLimit x.gBase x.gPerm x.i))).run m2 = .ok (.jump (Label.g0 (.bb1939 L.dp L.pp x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
              x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
              x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.i)), m3) := by
    have g0 : (gep L.dp [3452]).run m2 = .ok (.mem L.db ((L.d : Int) + 3452), m2) :=
      run_gep1 hD2 3452 (by omega) (by omega) (by omega) (by omega)
    have g1 : (gep (.mem L.db ((L.d : Int) + 3452)) [(s.i : Int)]).run m2 =
        .ok (.mem L.db ((L.d : Int) + 3452 + s.i), m2) :=
      run_gep1 hD2 s.i (by omega) (by omega) (by omega) (by omega)
    have s0 : ∀ b : Bool, (store (Bits.ofBitVec (if b then 1 else 0 : BitVec 8))
        (.mem L.db ((L.d : Int) + 3452 + s.i)) 1).run m2 =
        .ok ((), putBytes m2 L.db (L.d + 3452 + s.i) [boolByte b]) := fun b =>
      run_store8 (k := L.d + 3452 + s.i) hD2 (by omega) (by omega) (by omega)
    have s1 := s0 true
    have s2 := s0 false
    simp only [↓reduceIte, Bool.false_eq_true] at s1 s2
    cases c : v == 1
    · rw [hm3, c, ite_eq_right Bool.false_ne_true]
      show (bb1934 E L.dp L.pp x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
          x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
                x.gLimit x.gBase x.gPerm x.i).run m2 = _
      unfold bb1934
      rw [hx]
      simp only [run_bind, g0, sext_index s.i (by omega), g1, s2, run_pure]
      all_goals rfl
    · rw [hm3, c, ite_eq_left rfl]
      show (bb1930 E L.dp L.pp x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
          x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
                x.gLimit x.gBase x.gPerm x.i).run m2 = _
      unfold bb1930
      rw [hx]
      simp only [run_bind, g0, sext_index s.i (by omega), g1, s1, run_pure]
      all_goals rfl
  have hadd : (step E (Label.g0 (.bb1939 L.dp L.pp x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
      x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
      x.gLimit x.gBase x.gPerm x.i))).run m3 =
      .ok (.jump (Label.g0 (.bb1857 (Bits.ofBitVec (BitVec.ofNat 32 (s.i + 1))) L.dp L.pp x.j x.t x.alphaSize
          x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N
          x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)), m3) := by
    have a0 : (add true false (Bits.ofBitVec (BitVec.ofNat 32 s.i))
        (Bits.ofBitVec (1 : BitVec 32))).run m3 =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 (s.i + 1)), m3) := by
      rw [run_add_nsw (by
        rw [show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl]
        exact sadd_small s.i 1 (by omega) (by omega)), BitVec.ofNat_add]
      rfl
    show (bb1939 E L.dp L.pp x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
        x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
            x.gLimit x.gBase x.gPerm x.i).run m3 = _
    unfold bb1939
    rw [hx]
    simp only [run_bind, a0, run_pure]
    all_goals rfl
  have hsl : (step E (Label.g0 (.bb1857 (Bits.ofBitVec (BitVec.ofNat 32 (s.i + 1))) L.dp L.pp x.j x.t x.alphaSize
      x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N
      x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))).run m3 =
      .ok (.jump (if s.i + 1 < 16 then
        labelBlock L { x with i := Bits.ofBitVec (BitVec.ofNat 32 (s.i + 1)) } .mapping1
        else clearBlock L x (Bits.ofBitVec (BitVec.ofNat 32 0))), m3) := by
    have c : BitVec.slt (BitVec.ofNat 32 (s.i + 1)) 16 = decide (s.i + 1 < 16) := by
      rw [show (16 : BitVec 32) = BitVec.ofNat 32 16 from rfl,
        Fn.BZ2_hbCreateDecodeTables.slt_ofNat32 (s.i + 1) 16 (by omega) (by omega)]
    show (bb1857 E (Bits.ofBitVec (BitVec.ofNat 32 (s.i + 1))) L.dp L.pp x.j x.t x.alphaSize
          x.nGroups
        x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N
        x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm).run m3 = _
    unfold bb1857
    simp only [run_bind, Bits.slt_ofBitVec, c, Bits.run_branch]
    by_cases c2 : s.i + 1 < 16
    · rw [ite_eq_left c2]; simp only [c2, decide_true, ↓reduceIte, run_pure]; all_goals rfl
    · rw [ite_eq_right c2]; simp only [c2, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]; all_goals rfl
  -- up to the test of `i < 16`
  have go : ∀ fuel, (Step.run (step E) (fuel + (k + 4)) (labelBlock L x .mapping1)).run m =
      (Step.run (step E) fuel (if s.i + 1 < 16 then
        labelBlock L { x with i := Bits.ofBitVec (BitVec.ofNat 32 (s.i + 1)) } .mapping1
        else clearBlock L x (Bits.ofBitVec (BitVec.ofNat 32 0)))).run m3 := by
    intro fuel
    rw [show fuel + (k + 4) = fuel + 1 + 1 + 1 + 1 + k by omega, run, ite_eq_left h,
      run_step_succ, hblock]
    have e : ∀ n, (Step.run (step E) (n + 1) (if (v == 1) = true then Label.g0 (.bb1930 L.dp L.pp x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
        x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
        x.gLimit x.gBase x.gPerm x.i) else Label.g0 (.bb1934 L.dp L.pp x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
        x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
        x.gLimit x.gBase x.gPerm x.i))).run m2 =
        (Step.run (step E) n (Label.g0 (.bb1939 L.dp L.pp x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
            x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
            x.gMinlen x.gLimit x.gBase x.gPerm x.i))).run m3 := by
      intro n
      rw [run_step_succ, hstore]
    cases c : v == 1
    all_goals
      simp only [c, Bool.false_eq_true, ↓reduceIte, run_pure, ok_bind] at e ⊢
      rw [e, run_step_succ, hadd]
      simp only [ok_bind]
      rw [run_step_succ, hsl]
  have F3 : Frame (MapW L) m2 m3 := (Frame.refl _ _).put fun j j1 j2 => by
    simp only [List.length_singleton] at j2
    exact ⟨rfl, by omega, by omega⟩
  have hc3 := Core.frame_map hc2 F3
  have hr3 := Reader.frame_map hr2 hc2 F3
  have mapScratch : ∀ {a b : Mem}, Frame (MapW L) a b → Frame (Own L s) a b := fun F =>
    F.mono fun _ _ ⟨c1, c2, c3⟩ => Or.inl ⟨c1, by omega, by omega⟩
  have F03 : Frame (Own L s) m m3 := (own hf'.frame).trans (mapScratch F3)
  have hkeep := hf'.body
  have hdb : ∀ k < s.i + 1, At m3 L.db (L.d + 3452 + k)
      [boolByte (s.inUse16.set! s.i (v == 1))[k]!] := by
    intro k hk
    rw [set_get _ _ _ _ (by omega) (by omega)]
    by_cases e : s.i = k
    · subst e
      rw [ite_eq_left rfl]
      exact at_put (hD2.sub (o' := L.d + 3452 + s.i) (n' := 1) (by omega) (by omega)) (le_refl _)
    · rw [ite_eq_right e]
      have old := (hkeep.map1 rfl).2 k (by
        show k < (gbDrop f 1).i
        omega)
      rw [eu] at old
      have old2 : At m2 L.db (L.d + 3452 + k) [boolByte s.inUse16[k]!] := old
      exact old2.put (Or.inr (Or.inl (by simp only [List.length_singleton]; omega)))
  have hdr : ∀ (o : Nat) (bs : List Byte), At m' L.db (L.d + o) bs → 40 ≤ o ∨ o + bs.length ≤ 32 →
      12 ≤ o → o + bs.length ≤ 3192 → At m3 L.db (L.d + o) bs := by
    intro o bs ha h1 h2 h3
    refine keep_header F3 (F2.at_ ha fun j j1 j2 c => ?_) h3
    have hds := hc2.ds
    unfold Disj at hds
    unfold GbW at c
    rcases c with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ <;> omega
  have hlevel := hdr 40 _ (hf.body.level (by decide)) (Or.inl (le_refl _)) (by omega)
    (by rw [enc32_length]; omega)
  have hcrc := hdr 3176 _ (hf.body.blockCrc (by decide) (by decide)) (Or.inl (by omega)) (by omega)
    (by rw [enc32_length]; omega)
  have hrand := hdr 20 _ (hf.body.randomised (by decide) (by decide))
    (Or.inr (by simp only [List.length_singleton]; omega)) (by omega)
    (by simp only [List.length_singleton]; omega)
  have horig := hdr 56 _ (hf.body.origPtr (by decide) (by decide)) (Or.inl (by omega)) (by omega)
    (by rw [enc32_length]; omega)
  have same : (fill { s with pc := .mapping1 } 1).blockSize100k = s.blockSize100k ∧
      f.storedBlockCRC = s.storedBlockCRC ∧ f.blockRandomised = s.blockRandomised ∧
      f.origPtr = s.origPtr := by
    rw [← hfdef, hf.eq]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have ic := hf'.inv.toInvCommon
  have hpos : (gbDrop f 1).pc = .mapping1 := hf'.pc_eq
  rw [harm, ite_eq_left h]
  simp only [← hv, ei, eu]
  by_cases c16 : s.i + 1 < 16
  · rw [ite_eq_left c16]
    refine ⟨k + 4, by omega,
      labelBlock L { x with i := Bits.ofBitVec (BitVec.ofNat 32 (s.i + 1)) } .mapping1, m3,
      fun fuel => by rw [go, ite_eq_left c16], F03, ?_⟩
    refine ⟨g, { x with i := Bits.ofBitVec (BitVec.ofNat 32 (s.i + 1)) }, rfl, rfl, rfl, rfl, rfl,
      ?_, ?_⟩
    · refine ⟨?_, fun a => absurd a (by decide), fun a => absurd a (by decide), fun h => by cases h⟩
      exact
        { pos_le := ic.pos_le, inEnd_le := ic.inEnd_le, avail := ic.avail, bsLive := ic.bsLive,
          inUse16_size := by simpa [hsz] using ic.inUse16_size,
          level := fun _ => ic.level (by decide), noArrays := fun a => absurd a (by decide),
          arrays := fun _ => ic.arrays (by decide), origPtrRead := fun _ a => absurd a (by decide),
          origPtr := fun _ _ => ic.origPtr (by decide) (by decide),
          map1 := fun _ => ⟨c16, by simp [hsz]⟩, map2 := fun a => absurd a (by decide),
          used := fun a => absurd a (by decide), nGroups := fun a => absurd a (by decide),
          nSelectorsRead := fun a => absurd a (by decide),
          nSelectors := fun a => absurd a (by decide), selectorMtf := fun a => absurd a (by decide),
          selector := fun a => absurd a (by decide), coding := fun a => absurd a (by decide),
          row := fun a => absurd a (by decide), symbols := fun a => absurd a (by decide),
          run := fun a => absurd a (by decide) }
    · refine ⟨hc3.congr rfl rfl rfl rfl rfl,
        ⟨hr3.buff, hr3.live, hr3.availIn, hr3.totalLo, hr3.totalHi, hr3.cursor,
          fun c => let i := hr3.input c; ⟨i.obj, i.bytes, i.d, i.s_, i.work⟩⟩, ?_⟩
      exact
        { allocator := fun a => absurd a (by decide),
          level := fun _ => by
            show At m3 L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 (gbDrop f 1).blockSize100k))
            exact hlevel,
          blockCrc := fun _ _ => hcrc, randomised := fun _ _ => hrand,
          origPtr := fun _ _ => horig, combinedCrc := fun a => absurd a (by decide),
          map1 := fun _ => ⟨rfl, fun k hk => hdb k hk⟩, map2 := fun a => absurd a (by decide),
          seqToUnseq := fun a => absurd a (by decide), nInUse := fun a => absurd a (by decide),
          nGroups := fun a => absurd a (by decide), nSelectors := fun a => absurd a (by decide),
          selectorMtf := fun a => absurd a (by decide), selector := fun a => absurd a (by decide),
          coding := fun a => absurd a (by decide), row := fun a => absurd a (by decide),
          symbols := fun a => absurd a (by decide), run := fun a => absurd a (by decide),
          zvec := fun a => absurd a (by decide) }
  -- the last bit of the coarse map: clear `inUse` and search
  have h16 : s.i + 1 = 16 := by omega
  rw [ite_eq_right c16]
  set a' := s.inUse16.set! s.i (v == 1) with ha'
  have ha'sz : a'.size = 16 := by simp [ha', hsz]
  obtain ⟨m4, F4, hz, crun⟩ := clear_run E L x 256 0 m3 (by omega) (Core.frame_map hc2 F3).dreg
  have F4' : Frame (MapW L) m3 m4 := F4.mono fun _ _ ⟨c1, c2, c3⟩ => ⟨c1, by omega, by omega⟩
  have hc4 := Core.frame_map hc3 F4'
  have hr4 := Reader.frame_map hr3 hc3 F4'
  have h16b : ∀ i < 16, At m4 L.db (L.d + 3452 + i) [boolByte a'[i]!] := by
    intro i hi16
    refine F4.at_ (hdb i (by omega)) fun j j1 j2 c => ?_
    obtain ⟨_, c2, c3⟩ := c
    simp only [List.length_singleton] at j2
    omega
  obtain ⟨c, hc, jv, srun⟩ := search_run E L x a' m4 hc4.dreg h16b 16 0 x.j (by omega)
  have F04 : Frame (Own L s) m m4 := F03.trans (mapScratch F4')
  have go2 : ∀ fuel, (Step.run (step E) (fuel + (c + 513 + (k + 4))) (labelBlock L x .mapping1)).run m =
      (Step.run (step E) fuel
        (if firstSet a' 0 < 16 then
          labelBlock L { x with i := Bits.ofBitVec (BitVec.ofNat 32 (firstSet a' 0)),
                                j := Bits.ofBitVec (BitVec.ofNat 32 0) } .mapping2
        else mapsBlock L x jv (Bits.ofBitVec (BitVec.ofNat 32 16)))).run m4 := by
    intro fuel
    rw [show fuel + (c + 513 + (k + 4)) = fuel + c + (2 * 256 + 1) + (k + 4) by omega, go,
      ite_eq_right c16, crun, srun]
  have hlevel4 := keep_header F4' hlevel (by rw [enc32_length]; omega)
  have hcrc4 := keep_header F4' hcrc (by rw [enc32_length]; omega)
  have hrand4 := keep_header F4' hrand (by simp only [List.length_singleton]; omega)
  have horig4 := keep_header F4' horig (by rw [enc32_length]; omega)
  by_cases cf : firstSet a' 0 < 16
  · rw [ite_eq_left cf]
    refine ⟨c + 513 + (k + 4), by omega,
      labelBlock L { x with i := Bits.ofBitVec (BitVec.ofNat 32 (firstSet a' 0)),
                            j := Bits.ofBitVec (BitVec.ofNat 32 0) } .mapping2, m4,
      fun fuel => by rw [go2, ite_eq_left cf], F04, ?_⟩
    refine ⟨g, { x with i := Bits.ofBitVec (BitVec.ofNat 32 (firstSet a' 0)),
                        j := Bits.ofBitVec (BitVec.ofNat 32 0) }, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · refine ⟨?_, fun a => absurd a (by decide), fun a => absurd a (by decide), fun h => by cases h⟩
      exact
        { pos_le := ic.pos_le, inEnd_le := ic.inEnd_le, avail := ic.avail, bsLive := ic.bsLive,
          inUse16_size := ha'sz,
          level := fun _ => ic.level (by decide), noArrays := fun a => absurd a (by decide),
          arrays := fun _ => ic.arrays (by decide), origPtrRead := fun _ a => absurd a (by decide),
          origPtr := fun _ _ => ic.origPtr (by decide) (by decide),
          map1 := fun a => absurd a (by decide),
          map2 := fun _ => ⟨cf, by show 0 < 16; omega, ha'sz,
            firstSet_spec a' 16 0 (by omega) cf,
            by show Increasing #[]; simp [Increasing], fun k hk => by
              change k < 0 at hk; omega⟩,
          used := fun a => absurd a (by decide), nGroups := fun a => absurd a (by decide),
          nSelectorsRead := fun a => absurd a (by decide),
          nSelectors := fun a => absurd a (by decide), selectorMtf := fun a => absurd a (by decide),
          selector := fun a => absurd a (by decide), coding := fun a => absurd a (by decide),
          row := fun a => absurd a (by decide), symbols := fun a => absurd a (by decide),
          run := fun a => absurd a (by decide) }
    · refine ⟨hc4.congr rfl rfl rfl rfl rfl,
        ⟨hr4.buff, hr4.live, hr4.availIn, hr4.totalLo, hr4.totalHi, hr4.cursor,
          fun c => let i := hr4.input c; ⟨i.obj, i.bytes, i.d, i.s_, i.work⟩⟩, ?_⟩
      exact
        { allocator := fun a => absurd a (by decide),
          level := fun _ => by
            show At m4 L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 (gbDrop f 1).blockSize100k))
            exact hlevel4,
          blockCrc := fun _ _ => hcrc4, randomised := fun _ _ => hrand4,
          origPtr := fun _ _ => horig4, combinedCrc := fun a => absurd a (by decide),
          map1 := fun a => absurd a (by decide),
          map2 := fun _ => ⟨rfl, rfl, h16b, fun k hk => by
            have e : boolByte (Array.contains (#[] : Array UInt8) k.toUInt8) = .val 0 := by
              simp [boolByte]
            show At m4 L.db (L.d + 3196 + k) [boolByte (Array.contains (#[] : Array UInt8) k.toUInt8)]
            rw [e]
            exact hz k (by omega) hk⟩,
          seqToUnseq := fun a => absurd a (by decide), nInUse := fun a => absurd a (by decide),
          nGroups := fun a => absurd a (by decide), nSelectors := fun a => absurd a (by decide),
          selectorMtf := fun a => absurd a (by decide), selector := fun a => absurd a (by decide),
          coding := fun a => absurd a (by decide), row := fun a => absurd a (by decide),
          symbols := fun a => absurd a (by decide), run := fun a => absurd a (by decide),
          zvec := fun a => absurd a (by decide) }
  · -- no `inUse16[i]`: `makeMaps_d` finds nothing
    rw [ite_eq_right cf]
    obtain ⟨o, ho, hlive, hw, hsize⟩ := hc4.dreg
    have hu : ∀ i < 256, o.bytes[L.d + 3196 + i]! = .val 0 := by
      intro i hi
      obtain ⟨o', ho', hs', hb⟩ := hz i (by omega) hi
      rw [ho, Option.some.injEq] at ho'
      subst ho'
      have := hb 0 (by simp)
      rw [getElem!_def]
      simp only [Nat.add_zero] at this
      simp [this]
    have hyps : Fn.makeMaps_d.Hyps m4 L.db L.d o (fun _ => 0) :=
      ⟨ho, hlive, hw, hc4.dalign, by omega, hu⟩
    have call := callees.makeMaps m4 L.db L.d o (fun _ => 0)
      (F04.stackRoom hroom) hyps
    set m5 := putBytes m4 L.db (L.d + 3192) (encode 32 (0 : BitVec 32)) with hm5
    have after_eq : Fn.makeMaps_d.after m4 L.db L.d o (fun _ => 0) = m5 := by
      have e : Fn.makeMaps_d.usedUpTo (fun _ => 0) 256 = [] := by
        simp [Fn.makeMaps_d.usedUpTo]
      refine Array.ext_getElem? fun i => ?_
      rw [hm5, putBytes_get?]
      unfold Fn.makeMaps_d.after
      rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
      by_cases ei : L.db = i
      · subst ei
        have hlt : L.db < m4.size := (Array.getElem?_eq_some_iff.mp ho).1
        simp only [↓reduceIte, hlt, ho, Option.map_some, e]
        have w : writeBytes o.bytes (L.d + 3468) (Fn.makeMaps_d.seqBytes []) = o.bytes := rfl
        simp only [Fn.makeMaps_d.bytesAt, w, List.length_nil]
        rfl
      · rw [ite_eq_right ei]
        cases m4[i]? <;> simp [Ne.symm ei]
    rw [after_eq] at call
    have F5 : Frame (MapW L) m4 m5 := (Frame.refl _ _).put fun j j1 j2 => by
      rw [enc32_length] at j2
      exact ⟨rfl, by omega, by omega⟩
    have hD5 : Reg m5 L.db L.d 64144 := Reg.put hc4.dreg
    have hexit : (step E (mapsBlock L x jv (Bits.ofBitVec (BitVec.ofNat 32 16)))).run m4 =
        .ok (.jump (exitBlock L { x with i := Bits.ofBitVec (BitVec.ofNat 32 16), j := jv }
          (BitVec.ofInt 32 (-4))), m5) := by
      have g0 : (gep L.dp [3192]).run m5 = .ok (.mem L.db ((L.d : Int) + 3192), m5) :=
        run_gep1 hD5 3192 (by omega) (by omega) (by omega) (by omega)
      have l0 : (load 32 (.mem L.db ((L.d : Int) + 3192)) 8).run m5 =
          .ok (Bits.ofBitVec (0 : BitVec 32), m5) := by
        refine run_load32 (k := L.d + 3192) hD5 (by omega) ?_ (by have := hc4.dalign; omega)
        exact at_put (hc4.dreg.sub (o' := L.d + 3192) (n' := 4) (by omega) (by omega))
          (by rw [enc32_length])
      have call' : (E.call "makeMaps_d" [.ptr L.dp]).run m4 = .ok (.void, m5) := call
      show (bb2046 E L.dp L.pp x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
          x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
                x.gLimit x.gBase x.gPerm jv (Bits.ofBitVec (BitVec.ofNat 32 16))).run m4 = _
      unfold bb2046
      simp only [run_bind, call', g0, l0, Bits.eq_ofBitVec, Bits.run_branch]
      all_goals rfl
    refine ⟨c + 513 + (k + 4) + 1, by omega, _, m5, fun fuel => ?_,
      F04.trans (mapScratch F5), { x with i := Bits.ofBitVec (BitVec.ofNat 32 16), j := jv }, rfl,
      (((hf'.failed.frame F3 fun k ⟨_, _, _⟩ => by omega).frame F4'
        fun k ⟨_, _, _⟩ => by omega).frame F5 fun k ⟨_, _, _⟩ => by omega).congr
          rfl rfl rfl rfl⟩
    rw [show fuel + (c + 513 + (k + 4) + 1) = fuel + 1 + (c + 513 + (k + 4)) by omega, go2,
      ite_eq_right cf, run_step_succ, hexit]
    rfl

end Bzip2.Bridge.Fn.BZ2_decompress
