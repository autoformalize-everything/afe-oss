import fn.BZ2_decompress.StateArm
import Bzip2.Bridge.Link

/-!
# Applying the environment contracts

`AllocatorFields.loads` and `Allocates.run` give the pointer loads and indirect call for
`BZALLOC`. `Allocates.frame` allows changes to the allocator's own bytes only; it composes with
ordinary stores via `Frame.growing` and `GrowingFrame.mono`. In small mode
`Allocates.nextFields` supplies the callback fields again after storing the first result.
`Placed.apart` separates a new array from the function's regions and the unread input.
`allocates_malloc` and `allocates_arena` show that `malloc` and an arena meet the contract.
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

/-- The allocator leaves the callback slots of the stream alone and `opaque` usable. -/
theorem AllocatorFields.growing {L s m m'} (h : AllocatorFields L m)
    (F : GrowingFrame L.heap m m') (ha : HeapApart L s) : AllocatorFields L m' := by
  refine ⟨F.at_ h.alloc ?_, F.at_ h.context ?_, F.usable h.usable⟩
  all_goals
    intro k h₁ h₂ hk
    rw [encodePtr_length] at h₂
    exact ha.s_ k hk (by omega)

/-- The second small-mode call uses the same fields even if the first returned null
(`decompress.c:212-216`). -/
theorem Allocates.nextFields {E L s a n m r} (h : Allocates E L a n m r)
    (hf : AllocatorFields L m) (ha : HeapApart L s) (hd : Disj L.db L.d 64144 L.sb L.s 80) :
    AllocatorFields L (putBytes r.memory L.db (L.d + 3160) (encodePtr r.ptr)) := by
  refine (hf.growing h.frame ha).frame (frame_put ..) ?_
  intro k h₁ h₂ hk
  unfold Disj at hd
  unfold Bytes at hk
  rw [encodePtr_length] at hk
  omega

/-- A region placed in a later memory is placed for an earlier one. -/
theorem Placed.mono {L m m' b o n} (h : Placed L m' b o n) (hm : m.size ≤ m'.size) :
    Placed L m b o n :=
  h.imp (Nat.le_trans hm) id

/-- A new array is apart from everything the function reads after the allocation. `Core` asks
for the first three parts at the next label and `Input.work` for the last. -/
theorem Placed.apart {L g pc x s m b o n} (h : Placed L m b o n) (hn : 0 < n)
    (ha : HeapApart L s) (hr : Rep L g pc x s m) :
    Disj b o n L.db L.d 64144 ∧ Disj b o n L.sb L.s 80 ∧ Disj b o n L.pb 0 6 ∧
      ∀ k, s.pos ≤ k → k < s.inEnd → ¬ Bytes b o n L.ib (L.io + k) := by
  have old : ∀ {b' o' n'}, Reg m b' o' n' → b' < m.size := fun ⟨_, hb, _⟩ =>
    (Array.getElem?_eq_some_iff.mp hb).1
  have hd := old hr.core.dreg
  have hs := old hr.core.sreg
  have hp := old hr.core.preg
  rcases h with h | h
  · refine ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega), fun k h₁ h₂ hk => ?_⟩
    obtain ⟨obj, hb, _⟩ := (hr.reader.input (by omega)).obj
    have := (Array.getElem?_eq_some_iff.mp hb).1
    have := hk.1
    omega
  · have sep : ∀ {b' o' n'}, 0 < n' → (∀ k, L.heap b' k → ¬ (o' ≤ k ∧ k < o' + n')) →
        Disj b o n b' o' n' := by
      intro b' o' n' hn' hh
      by_contra c
      unfold Disj at c
      have e : b = b' := by omega
      subst e
      exact hh (max o o') (h _ (by omega) (by omega)) (by omega)
    refine ⟨sep (by omega) ha.d, sep (by omega) ha.s_, sep (by omega) fun k hk c =>
      ha.p k hk (by omega), fun k h₁ h₂ hk => ?_⟩
    obtain ⟨e, h₃, h₄⟩ := hk
    exact ha.input k h₁ h₂ (e ▸ h _ h₃ h₄)

/-- The library's allocator over `malloc` meets the contract, for any legal placement and with
no bytes of its own: `L.heap` may be empty. Fresh undefined bytes satisfy the additional
requirement on `ll4`. `L.owns` may say that an array is the base of a `heap` object (`own`). -/
theorem allocates_malloc {E : Env} {L : Layout} {a : Bzip2.Oracle.Stream.Alloc} {n base : Nat}
    {m : Mem} {place : Placement} {other : String → List Val → M Val}
    (hE : ∀ args, E.call "malloc" args = Libc.extAt place other "malloc" args base)
    (hL : L.allocName = "default_bzalloc") (hn : n < 2 ^ 31)
    (ho : Placement.valid base m n (place m n) = a.take.isSome)
    (own : L.owns m.size 0 .heap n (some (place m n))) :
    ∃ r, Allocates E L a n m r ∧ IntStorage r n := by
  have hb : Fn.default_bzalloc.bytes (BitVec.ofNat 32 n) 1 = BitVec.ofNat 64 n := by
    unfold Fn.default_bzalloc.bytes
    rw [toInt_ofNat32 n hn, show (1 : BitVec 32).toInt = 1 from rfl, Int.mul_one]
    exact BitVec.ofInt_natCast ..
  have hz : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]
    omega
  have run : ∀ p m', (Libc.mallocAt place (BitVec.ofNat 64 n) base).run m = .ok (p, m') →
      Fn.default_bzalloc.Malloc E (BitVec.ofNat 32 n) 1 m p m' := by
    intro p m' h
    unfold Fn.default_bzalloc.Malloc
    rw [hb, hE]
    unfold Libc.extAt
    simp only [Val.asInt, ↓reduceDIte, run_bind, run_pure,
      Bits.run_defd (a := Bits.ofBitVec _) _ _ rfl, Bits.ofBitVec_val, h]
  cases e : a.take with
  | none =>
    rw [e] at ho
    refine ⟨⟨m, none, a.afterFailure⟩, ⟨Or.inl hL, ?_, ?_, (Frame.refl _ m).growing,
      (fun d h => by cases h), (fun d h => by cases h)⟩, (fun d h => by cases h)⟩
    · rw [ite_eq_left hL]
      refine run _ _ ?_
      unfold Libc.mallocAt
      simp only [run_bind, run_get, hz, ho]
      rfl
    · unfold Fn.BZ2_bzDecompressInit.Allocation.Matches
      simp only [e, and_self]
  | some a' =>
    rw [e] at ho
    let obj : Obj := { bytes := Array.replicate n .undef, kind := .heap, addr := some (place m n) }
    refine ⟨⟨m.push obj, some ⟨m.size, 0⟩, a'⟩,
      ⟨Or.inl hL, ?_, ?_, ⟨⟨by simp, fun b => ?_⟩, ?_⟩, ?_, ?_⟩, ?_⟩
    · rw [ite_eq_left hL]
      refine run _ _ ?_
      unfold Libc.mallocAt
      simp only [run_bind, run_get, hz, ho]
      rfl
    · unfold Fn.BZ2_bzDecompressInit.Allocation.Matches
      simp [e]
    · unfold Mem.stackSize
      by_cases h : b = m.size
      · subst h
        rw [Array.getElem?_push_size, Array.getElem?_eq_none (le_refl _)]
        rfl
      · rw [Array.getElem?_push, ite_eq_right h]
    · intro b o hb
      have := (Array.getElem?_eq_some_iff.mp hb).1
      exact ⟨o, by rw [Array.getElem?_push, ite_eq_right (by omega), hb], rfl, rfl, rfl, rfl,
        rfl, fun _ _ => rfl⟩
    · intro d h
      cases h
      exact ⟨⟨rfl, obj, Array.getElem?_push_size, rfl, rfl, by simp [obj]⟩,
        Or.inl (le_refl _)⟩
    · intro d h x hx
      cases h
      rw [Array.getElem?_push_size, Option.some.injEq] at hx
      subst hx
      simpa [obj] using own
    · intro d h
      cases h
      intro i hi
      refine ⟨.undef, ⟨obj, Array.getElem?_push_size, by simp [obj, hi], ?_⟩, rfl⟩
      intro k hk
      have : k = 0 := by simp only [List.length_singleton] at hk; omega
      subst k
      simp [obj, hi]

/-- An allocator that carves the block from an object that exists already, and records that in
bytes of its own (`cb`, `co`, `bs`: a counter or a free list, for instance behind `opaque`),
meets the contract as well. -/
theorem allocates_arena {E : Env} {L : Layout} {a a' : Bzip2.Oracle.Stream.Alloc}
    {n b o cb co : Nat} {m : Mem} {bs : List Byte}
    (external : Callback.External L.allocName)
    (run : (E.call L.allocName (allocArgs L n)).run m = .ok (.ptr (.mem b o), putBytes m cb co bs))
    (ho : a.take = some a') (free : Reg m b o n) (align : o % 8 = 0)
    (arena : ∀ k, o ≤ k → k < o + n → L.heap b k)
    (state : ∀ k, co ≤ k → k < co + bs.length → L.heap cb k)
    (own : ∀ obj, m[b]? = some obj → L.owns b o obj.kind obj.bytes.size obj.addr) :
    Allocates E L a n m ⟨putBytes m cb co bs, some ⟨b, o⟩, a'⟩ := by
  refine ⟨Or.inr external, ?_, ?_, ((frame_put m cb co bs).mono ?_).growing, ?_, ?_⟩
  · have hL : L.allocName ≠ "default_bzalloc" := by
      intro eq
      rw [eq] at external
      exact Option.some_ne_none (Fn.default_bzalloc.entry E 0 []) (external E 0 [])
    rw [ite_eq_right hL]
    exact run
  · unfold Fn.BZ2_bzDecompressInit.Allocation.Matches
    simp [ho]
  · rintro _ k ⟨rfl, h₁, h₂⟩
    exact state k h₁ h₂
  · intro d h
    cases h
    exact ⟨⟨align, free.put⟩, Or.inr arena⟩
  · intro d h obj' hb'
    cases h
    obtain ⟨obj, hb, _⟩ := free
    obtain ⟨y, hy, _, _, hk, hz, ha, _⟩ := (frame_put m cb co bs).obj b obj hb
    dsimp only at hb'
    rw [hy, Option.some.injEq] at hb'
    subst hb'
    rw [hk, hz, ha]
    exact own obj hb

/-- For `ll4`, an arena may hand out any integer bytes, including partially defined
ones, when its bookkeeping write is separate from the returned region. -/
theorem intStorage_arena {m b o n cb co} {bs : List Byte} {a : Bzip2.Oracle.Stream.Alloc}
    (free : IntBytes m b o n) (sep : Disj b o n cb co bs.length) :
    IntStorage ⟨putBytes m cb co bs, some ⟨b, o⟩, a⟩ n := by
  intro d h
  cases h
  refine free.frame (frame_put ..).growing fun k lo hi hit => ?_
  unfold Disj at sep
  unfold Bytes at hit
  omega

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
      GrowingFrame (Reach L s) m₁ r.memory := by
  have calls := h.alloc rfl m₁ level F read lo hi hv
  simp only [mode, Bool.false_eq_true, ↓reduceIte] at calls
  obtain ⟨r, ha⟩ := calls
  exact ⟨r, ha, ha.run hc (hr.beforeAlloc F) (F.stackRoom hs) (by omega),
    ha.frame.mono fun _ _ => Or.inr⟩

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
      IntStorage r₂ ((1 + n) / 2) ∧
      (callInd E (.fn L.allocName) (allocArgs L (2 * n))).run m₁ = .ok (.ptr r₁.ptr, r₁.memory) ∧
      (callInd E (.fn L.allocName) (allocArgs L ((1 + n) / 2))).run m₂ =
        .ok (.ptr r₂.ptr, r₂.memory) ∧ GrowingFrame (Reach L s) m₁ r₂.memory ∧
      ∀ d₁ d₂, r₁.target = some d₁ → r₂.target = some d₂ →
        Disj d₂.block d₂.offset ((1 + n) / 2) d₁.block d₁.offset (2 * n) := by
  have calls := h.alloc rfl m₁ level F read lo hi hv
  simp only [mode, ↓reduceIte] at calls
  obtain ⟨r₁, r₂, ha, hb, bytes, hd⟩ := calls
  have store := (frame_put r₁.memory L.db (L.d + 3160) (encodePtr r₁.ptr)).mono
    (W' := Reach L s) (by
      rintro b k ⟨h₁, h₂, h₃⟩
      rw [encodePtr_length] at h₃
      exact Or.inl (Or.inl ⟨h₁, by omega, by omega⟩))
  have hf := hr.beforeAlloc F
  have hs₁ := F.stackRoom hs
  have hs₂ := store.stackRoom (hs₁.of_same ha.frame.same)
  exact ⟨r₁, r₂, ha, hb, bytes, ha.run hc hf hs₁ (by omega),
    hb.run hc (ha.nextFields hf (h.apart rfl) hr.core.ds) hs₂ (by omega),
    ((ha.frame.mono fun _ _ => Or.inr).trans store.growing).trans
      (hb.frame.mono fun _ _ => Or.inr), hd⟩

/-- The reader, counter and table writes cannot disturb the diagnostic globals. -/
theorem PrintGlobals.frame {E W m m'} (h : PrintGlobals E W m) (F : Frame W m m') :
    PrintGlobals E W m' := by
  obtain ⟨b, o, p, obj, hg, ha, hb, hl, hp, hu, hd⟩ := h.stderr
  obtain ⟨obj', hb', hl', _⟩ := F.obj b obj hb
  exact ⟨⟨b, o, p, obj', hg, ha, hb', hl'.trans hl,
    F.at_ hp (by rw [encodePtr_length]; exact hd), F.usable hu, hd⟩,
    F.usable h.header, F.usable h.output⟩

/-- The allocations of `magic4` do not disturb the diagnostic globals either, and the new
arrays stay clear of the `stderr` slot. -/
theorem PrintGlobals.magic4 {E L L' s s' m m'} (h : PrintGlobals E (Reach L s) m)
    (F : GrowingFrame (Reach L s) m m') (w : Workspaces L L' m s') :
    PrintGlobals E (Reach L' s') m' := by
  obtain ⟨b, o, p, obj, hg, ha, hb, hl, hp, hu, hd⟩ := h.stderr
  obtain ⟨obj', hb', hl', _⟩ := F.obj b obj hb
  have old := (Array.getElem?_eq_some_iff.mp hb).1
  obtain ⟨e, wt, w16, w4⟩ := w
  have new : ∀ {b' o' n' k}, Placed L m b' o' n' → Bytes b' o' n' b k → L.heap b k := by
    rintro b' o' n' k hp' ⟨rfl, h₁, h₂⟩
    rcases hp' with c | c
    · omega
    · exact c k h₁ h₂
  refine ⟨⟨b, o, p, obj', hg, ha, hb', hl'.trans hl,
    F.at_ hp (by rw [encodePtr_length]; exact hd), F.usable hu, fun k h₁ h₂ c => ?_⟩,
    F.usable h.header, F.usable h.output⟩
  apply hd k h₁ h₂
  rw [e] at c
  rcases c with (c | c | c | ⟨t, c⟩ | ⟨t, c⟩ | ⟨t, c⟩) | c
  · exact Or.inl (Or.inl c)
  · exact Or.inl (Or.inr (Or.inl c))
  · exact Or.inl (Or.inr (Or.inr (Or.inl c)))
  · exact Or.inr (new (wt t) c)
  · exact Or.inr (new (w16 t) c)
  · exact Or.inr (new (w4 t) c)
  · exact Or.inr c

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
