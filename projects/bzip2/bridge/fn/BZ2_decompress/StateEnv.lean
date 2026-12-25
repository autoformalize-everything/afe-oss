import fn.BZ2_decompress.StateArm

/-!
# Applying the environment contracts

`AllocatorFields.loads` and `Allocates.run` give the pointer loads and indirect call for
`BZALLOC`. `Allocates.frame` composes with ordinary stores via `Frame.growing`. In small mode
`Allocates.nextFields` supplies the callback fields again after storing the first result.
`print_header_run` and `print_output_run` run both lifted diagnostic blocks.
-/

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes toInt_ofNat32)

/-- The loads shared by the three allocation sites in `bb749` and `bb786`. -/
theorem AllocatorFields.loads {L m} (h : AllocatorFields L m) (hr : Reg m L.sb L.s 80)
    (ha : L.s % 8 = 0) :
    (gep L.sp [56]).run m = .ok (.mem L.sb ((L.s : Int) + 56), m) ∧
    (loadPtr (.mem L.sb ((L.s : Int) + 56)) 8).run m = .ok (.fn L.allocName, m) ∧
    (gep L.sp [72]).run m = .ok (.mem L.sb ((L.s : Int) + 72), m) ∧
    (loadPtr (.mem L.sb ((L.s : Int) + 72)) 8).run m = .ok (L.context, m) :=
  ⟨run_gep1 hr 56 (by omega) (by omega) (by omega) (by omega),
    run_loadPtr' hr (by omega) h.alloc (by omega),
    run_gep1 hr 72 (by omega) (by omega) (by omega) (by omega),
    run_loadPtr' hr (by omega) h.context (by omega)⟩

/-- Apply the user callback directly or dispatch the default through its proved spec.
The external argument checks use the context from the represented stream. -/
theorem Allocates.run {E L a n m r} (h : Allocates E L a n m r) (hc : Callees E)
    (hf : AllocatorFields L m) (hs : StackRoom E m 0) (hn : n < 2 ^ 31) :
    (callInd E (.fn L.allocName) (allocArgs L n)).run m = .ok (.ptr r.ptr, r.memory) := by
  rw [run_callInd]
  · have call := h.call
    split at call
    · rename_i he
      rw [he]
      have hov : Fn.default_bzalloc.NoOverflow (BitVec.ofNat 32 n) 1 := by
        unfold Fn.default_bzalloc.NoOverflow
        rw [toInt_ofNat32 n hn, show (1 : BitVec 32).toInt = 1 from rfl]
        omega
      obtain ⟨p, m', run, hm⟩ := hc.defaultAlloc L.context (Bits.ofBitVec (BitVec.ofNat 32 n))
        (Bits.ofBitVec (1 : BitVec 32)) m hs rfl rfl hov ⟨_, _, call⟩
      change Fn.default_bzalloc.Malloc E (BitVec.ofNat 32 n) 1 m p m' at hm
      unfold Fn.default_bzalloc.Malloc at hm call
      rw [call] at hm
      cases hm
      exact run
    · exact call
  · intro x hx
    simp only [allocArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hf.usable
    · rfl
    · rfl

theorem Allocates.frame {E L a n m r} (h : Allocates E L a n m r) (W) :
    GrowingFrame W m r.memory := by
  refine ⟨h.same, fun b obj hb => ?_⟩
  exact ⟨obj, (h.keep _ (Array.getElem?_eq_some_iff.mp hb).1).trans hb,
    rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

/-- The second small-mode call uses the same fields even if the first returned null
(`decompress.c:212-216`). -/
theorem Allocates.nextFields {E L a n m r} (h : Allocates E L a n m r)
    (hf : AllocatorFields L m) (hd : Disj L.db L.d 64144 L.sb L.s 80) :
    AllocatorFields L (putBytes r.memory L.db (L.d + 3160) (encodePtr r.ptr)) := by
  apply AllocatorFields.frame _ (frame_put ..)
  · intro k h₁ h₂ hk
    unfold Disj at hd
    unfold Bytes at hk
    rw [encodePtr_length] at hk
    omega
  have keep : ∀ {b o bs}, At m b o bs → At r.memory b o bs := by
    intro b o bs ha
    obtain ⟨obj, hb, ht⟩ := ha
    exact ⟨obj, (h.keep _ (Array.getElem?_eq_some_iff.mp hb).1).trans hb, ht⟩
  refine ⟨keep hf.alloc, keep hf.context, ?_⟩
  have u := hf.usable
  cases e : L.context <;> rw [e] at u
  case mem =>
    obtain ⟨obj, hb, hl⟩ := u
    exact ⟨obj, (h.keep _ (Array.getElem?_eq_some_iff.mp hb).1).trans hb, hl⟩
  all_goals exact u

/-- The label and bit-reader writes and block size conversion leave both callback slots
intact. -/
theorem Rep.beforeAlloc {L g x s m m₁} (h : Rep L g .magic4 x s m)
    (F : Frame (BeforeAlloc L) m m₁) : AllocatorFields L m₁ := by
  have hd := h.core.ds
  refine (h.body.allocator (by decide)).frame F fun k hlo hhi c => ?_
  unfold Disj at hd
  unfold BeforeAlloc Bytes at c
  omega

/-- The fast-mode call in `bb786`, including its logical outcome and frame. -/
theorem ArmEnv.fastAlloc {E L g x s m m₁ level} (h : ArmEnv E .magic4 L g s m)
    (hc : Callees E) (hr : Rep L g .magic4 x s m) (hs : StackRoom E m 0)
    (F : Frame (BeforeAlloc L) m m₁) (mode : s.small = false)
    (read : ReadsLevel s level) (lo : 1 ≤ level) (hi : level ≤ 9)
    (hv : At m₁ L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 level))) :
    let n := 4 * (100000 * level)
    ∃ r, Allocates E L s.alloc n m₁ r ∧
      (callInd E (.fn L.allocName) (allocArgs L n)).run m₁ = .ok (.ptr r.ptr, r.memory) ∧
      GrowingFrame (Own L s) m₁ r.memory := by
  have calls := h.alloc rfl m₁ level F read lo hi hv
  simp only [mode, Bool.false_eq_true, ↓reduceIte] at calls
  obtain ⟨r, ha⟩ := calls
  exact ⟨r, ha, ha.run hc (hr.beforeAlloc F) (F.stackRoom hs) (by omega), ha.frame _⟩

/-- Both calls in `bb749`, with the intervening pointer store in the frame. This holds
for either null result as well as for two successful allocations. -/
theorem ArmEnv.smallAlloc {E L g x s m m₁ level} (h : ArmEnv E .magic4 L g s m)
    (hc : Callees E) (hr : Rep L g .magic4 x s m) (hs : StackRoom E m 0)
    (F : Frame (BeforeAlloc L) m m₁) (mode : s.small = true)
    (read : ReadsLevel s level) (lo : 1 ≤ level) (hi : level ≤ 9)
    (hv : At m₁ L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 level))) :
    let n := 100000 * level
    ∃ r₁ r₂ : Fn.BZ2_bzDecompressInit.Allocation,
      let m₂ := putBytes r₁.memory L.db (L.d + 3160) (encodePtr r₁.ptr)
      Allocates E L s.alloc (2 * n) m₁ r₁ ∧ Allocates E L r₁.after ((1 + n) / 2) m₂ r₂ ∧
      (callInd E (.fn L.allocName) (allocArgs L (2 * n))).run m₁ = .ok (.ptr r₁.ptr, r₁.memory) ∧
      (callInd E (.fn L.allocName) (allocArgs L ((1 + n) / 2))).run m₂ =
        .ok (.ptr r₂.ptr, r₂.memory) ∧ GrowingFrame (Own L s) m₁ r₂.memory := by
  have calls := h.alloc rfl m₁ level F read lo hi hv
  simp only [mode, ↓reduceIte] at calls
  obtain ⟨r₁, r₂, ha, hb⟩ := calls
  have store := (frame_put r₁.memory L.db (L.d + 3160) (encodePtr r₁.ptr)).mono
    (W' := Own L s) (by
      rintro b k ⟨h₁, h₂, h₃⟩
      rw [encodePtr_length] at h₃
      exact Or.inl ⟨h₁, by omega, by omega⟩)
  have hf := hr.beforeAlloc F
  have hs₁ := F.stackRoom hs
  have hs₂ := store.stackRoom (hs₁.of_same ha.same)
  exact ⟨r₁, r₂, ha, hb, ha.run hc hf hs₁ (by omega),
    hb.run hc (ha.nextFields hf hr.core.ds) hs₂ (by omega),
    ((ha.frame _).trans store.growing).trans (hb.frame _)⟩

/-- The reader, counter and table writes cannot disturb the diagnostic globals. -/
theorem PrintGlobals.frame {E W m m'} (h : PrintGlobals E W m) (F : Frame W m m') :
    PrintGlobals E W m' := by
  obtain ⟨b, o, p, obj, hg, ha, hb, hl, hp, hu, hd⟩ := h.stderr
  obtain ⟨obj', hb', hl', _⟩ := F.obj b obj hb
  exact ⟨⟨b, o, p, obj', hg, ha, hb', hl'.trans hl,
    F.at_ hp (by rw [encodePtr_length]; exact hd), F.usable hu, hd⟩,
    F.usable h.header, F.usable h.output⟩

theorem PrintGlobals.load {E W m} (h : PrintGlobals E W m) :
    ∃ p, (loadPtr (E.glob "stderr") 8).run m = .ok (p, m) ∧ Usable m p := by
  obtain ⟨b, o, p, obj, hg, ha, hb, hl, hp, hu, _⟩ := h.stderr
  obtain ⟨obj', hb', hs, hr⟩ := hp.bytes
  rw [hb, Option.some.injEq] at hb'
  subst hb'
  rw [encodePtr_length] at hs hr
  refine ⟨p, ?_, hu⟩
  rw [hg]
  apply run_loadPtr hb hl (by omega) (by omega) (by omega)
  rw [Int.toNat_natCast, hr]
  simp [decodePtr, encodePtr, List.range_succ]

theorem Fprintf.run {E m args} (h : Fprintf E) (ha : ∀ a ∈ args, ArgOk m a) :
    ∃ v : BitVec 32, (callExt E "fprintf" args).run m = .ok (.int 32 v, m) := by
  rw [run_callExt ha]
  exact h _ _ ha

/-- The verbose block header (`decompress.c:238-239`). -/
theorem print_header_run {E W m} {L : Layout} (hc : Callees E) (h : PrintGlobals E W m)
    (x : Locals) (hd : Reg m L.db L.d 64144) (ha : L.d % 8 = 0) {v : BitVec 32}
    (hv : At m L.db (L.d + 48) (encode 32 v)) :
    (step E (.g0 (.bb1248 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
      x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec
      x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))).run m =
    .ok (.jump (.g0 (.bb1253 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
      x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec
      x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)), m) := by
  obtain ⟨p, hp, hu⟩ := h.load
  have hg : (gep L.dp [48]).run m = .ok (.mem L.db ((L.d : Int) + 48), m) :=
    run_gep1 hd 48 (by omega) (by omega) (by omega) (by omega)
  have hl : (load 32 (.mem L.db ((L.d : Int) + 48)) 8).run m =
      .ok (Bits.ofBitVec v, m) := run_load32 hd (by omega) hv (by omega)
  obtain ⟨w, hw⟩ := hc.fprintf.run (m := m)
    (args := [.ptr p, .ptr (E.glob "decompress.c:.str"), .int 32 (Bits.ofBitVec v)]) (by
      intro a hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact hu
      · exact h.header
      · rfl)
  change (bb1248 E L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
    x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec
    x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm).run m = _
  simp only [bb1248, run_bind, hp, hg, hl, hw, Val.asInt, ↓reduceDIte, run_pure]

/-- The diagnostic before building the links (`decompress.c:528`). -/
theorem print_output_run {E W m} (hc : Callees E) (h : PrintGlobals E W m)
    (d : Ptr) (zt : Bits 32) (perm base limit : Ptr)
    (minLen sel zj zvec zn curr N es nbMax nb sym pos group eob ns ng alpha t j : Bits 32) :
    (step E (.g1 (.bb3672 d zt perm base limit minLen sel zj zvec zn curr N es nbMax nb
      sym pos group eob ns ng alpha t j))).run m =
    .ok (.jump (.g1 (.bb3675 d zt perm base limit minLen sel zj zvec zn curr N es nbMax nb
      sym pos group eob ns ng alpha t j)), m) := by
  obtain ⟨p, hp, hu⟩ := h.load
  obtain ⟨w, hw⟩ := hc.fprintf.run (m := m)
    (args := [.ptr p, .ptr (E.glob "decompress.c:.str.1")]) (by
      intro a hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact hu
      · exact h.output)
  change (bb3672 E d zt perm base limit minLen sel zj zvec zn curr N es nbMax nb
    sym pos group eob ns ng alpha t j).run m = _
  simp only [bb3672, run_bind, hp, hw, Val.asInt, ↓reduceDIte, run_pure]

end Bzip2.Bridge.Fn.BZ2_decompress
