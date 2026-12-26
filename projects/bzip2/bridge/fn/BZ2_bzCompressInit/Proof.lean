import fn.BZ2_bzCompressInit.Opened

/-!
# Compressor initializer proof

The paths of `Run`, `Workspaces` and `Finish` composed, and matched with the Oracle's `init`: the
status, the state and the allocator's view after four attempts, any of which may fail
(`bzlib.c:148-211`).
-/

namespace Bzip2.Bridge.Fn.BZ2_bzCompressInit

open Bzip2.Bridge
open Bzip2.Oracle.Stream (Alloc Status)
open Bzip2.Oracle.Stream.Compress (State init)
open BZ2_bzDecompressInit (Address Region readPtr write Callbacks StreamPre)
open BZ2_compressBlock (Layout Rep Inv Apart EndFields)

-- The composition below never looks inside the final memory.
attribute [local irreducible] initialized Outcome.freed

theorem code_mem : BitVec.ofInt 32 Status.memError.code = BitVec.ofInt 32 (-3) := rfl

theorem code_ok : BitVec.ofInt 32 Status.ok.code = (0 : BitVec 32) := by decide

/-! ## The ledger and the Oracle's allocator -/

/-- One attempt of the Oracle: whether it succeeds, and its allocator afterwards. -/
def attempt (a : Alloc) : Bool × Alloc :=
  match a.take with
  | some a' => (true, a')
  | none => (false, a.afterFailure)

/-- The Oracle's `init` on accepted parameters. -/
theorem init_accepted {level wf : Nat} (h : ¬ (level < 1 ∨ 9 < level ∨ 250 < wf)) (a : Alloc) :
    init level wf a =
      (let (gotState, a) := attempt a
      if !gotState then (.memError, none, a)
      else
        let (gotArr1, a) := attempt a
        let (gotArr2, a) := attempt a
        let (gotFtab, a) := attempt a
        if gotArr1 && gotArr2 && gotFtab then
          (.ok, some { level, workFactor := if wf == 0 then 30 else wf }, a)
        else
          let a := if gotArr1 then a.give else a
          let a := if gotArr2 then a.give else a
          let a := if gotFtab then a.give else a
          (.memError, none, a.give)) := by
  unfold init
  rw [ite_neg (c := (decide (level < 1) || decide (9 < level) || decide (250 < wf)) = true)
    (by simpa [or_assoc] using h)]
  rfl

theorem init_rejected {level wf : Nat} (h : level < 1 ∨ 9 < level ∨ 250 < wf) (a : Alloc) :
    init level wf a = (.paramError, none, a) := by
  unfold init
  rw [ite_pos (c := (decide (level < 1) || decide (9 < level) || decide (250 < wf)) = true)
    (by simpa [or_assoc] using h)]

theorem attempt_view {l : Ledger} {t : Option Address}
    (h : t.isSome = l.view.take.isSome) : attempt l.view = (t.isSome, (l.next t).view) := by
  obtain ⟨owned, failIn⟩ := l
  rcases failIn with _ | _ | n <;> cases t <;>
    simp_all [attempt, Ledger.view, Ledger.next, Alloc.take, Alloc.afterFailure]

theorem free_view {l : Ledger} {t : Option Address}
    (h : ∀ p, t = some p → owner p ∈ l.owned) :
    (l.free t).view = if t.isSome = true then l.view.give else l.view := by
  cases t with
  | none => rfl
  | some p =>
    simp only [Ledger.free, Ledger.view, Option.elim, Option.isSome_some, ↓reduceIte, Alloc.give,
      List.length_erase_of_mem (h p rfl)]

theorem mem_next {l : Ledger} {t : Option Address} {q : BZ2_bzCompressEnd.Address}
    (h : q ∈ l.owned) : q ∈ (l.next t).owned := by
  cases t with
  | none => exact h
  | some p => exact List.mem_cons_of_mem _ h

theorem mem_free {l : Ledger} {t : Option Address} {q : BZ2_bzCompressEnd.Address}
    (h : q ∈ l.owned) (hn : ∀ p, t = some p → q ≠ owner p) : q ∈ (l.free t).owned := by
  cases t with
  | none => exact h
  | some p => exact (List.mem_erase_of_ne (hn p rfl)).mpr h

section
variable {E : Env} {c : Callbacks} {level wf : BitVec 32} {m : Mem} {s : Address} {o : Outcome}
  {l : Ledger}

/-- The Oracle's answer for these outcomes. -/
theorem oracle_answer (h : badParams level wf = false) (calls : o.Calls E c level m s l) :
    init level.toNat wf.toNat l.view =
      (if o.state.target.isSome = true ∧ o.complete = true then Status.ok else .memError,
        if o.state.target.isSome = true ∧ o.complete = true then some (firstState level wf)
        else none, (o.ledger l).view) := by
  have hr := level_range h
  rw [init_accepted (by omega), attempt_view calls.state.outcome]
  cases hs : o.state.target with
  | none => simp [Outcome.ledger, hs]
  | some d =>
    have w := calls.workspaces d hs
    rw [hs] at w
    have n1 := w.arr1.fresh
    have n2 := w.arr2.fresh
    have n3 := w.ftab.fresh
    simp only [Option.isSome_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      attempt_view w.arr1.outcome, attempt_view w.arr2.outcome, attempt_view w.ftab.outcome,
      true_and]
    by_cases hc : o.complete = true
    · have hc' := hc
      unfold Outcome.complete at hc'
      simp only [hc', hc, ↓reduceIte, Outcome.ledger, hs, Option.isSome_some]
      rfl
    · have hc' := hc
      unfold Outcome.complete at hc'
      simp only [hc', hc, Bool.false_eq_true, ↓reduceIte, Outcome.ledger, hs, Option.isSome_some,
        Prod.mk.injEq, true_and]
      have hd : owner d ∈ (l.next (some d)).owned := List.mem_cons_self ..
      have m1 (p) (e : o.arr1.target = some p) :
          owner p ∈ ((l.next (some d)).next o.arr1.target).owned := by
        rw [e]; exact List.mem_cons_self ..
      have m2 (p) (e : o.arr2.target = some p) :
          owner p ∈ (((l.next (some d)).next o.arr1.target).next o.arr2.target).owned := by
        rw [e]; exact List.mem_cons_self ..
      have m3 (p) (e : o.ftab.target = some p) : owner p ∈
          ((((l.next (some d)).next o.arr1.target).next o.arr2.target).next
            o.ftab.target).owned := by
        rw [e]; exact List.mem_cons_self ..
      have x12 (p q) (e : o.arr2.target = some p) (e' : o.arr1.target = some q) :
          owner p ≠ owner q := fun he => n2 p e (he ▸ m1 q e')
      have x13 (p q) (e : o.ftab.target = some p) (e' : o.arr1.target = some q) :
          owner p ≠ owner q := fun he => n3 p e (he ▸ mem_next (m1 q e'))
      have x23 (p q) (e : o.ftab.target = some p) (e' : o.arr2.target = some q) :
          owner p ≠ owner q := fun he => n3 p e (he ▸ m2 q e')
      have x1 (q) (e' : o.arr1.target = some q) : owner d ≠ owner q :=
        fun he => n1 q e' (he ▸ hd)
      have x2 (q) (e' : o.arr2.target = some q) : owner d ≠ owner q :=
        fun he => n2 q e' (he ▸ mem_next hd)
      have x3 (q) (e' : o.ftab.target = some q) : owner d ≠ owner q :=
        fun he => n3 q e' (he ▸ mem_next (mem_next hd))
      rw [free_view (t := some d), free_view (t := o.ftab.target), free_view (t := o.arr2.target),
        free_view (t := o.arr1.target)]
      · rfl
      · exact fun p e => mem_next (mem_next (m1 p e))
      · exact fun p e => mem_free (mem_next (m2 p e)) fun q e' => x12 p q e e'
      · exact fun p e => mem_free (mem_free (m3 p e) fun q e' => x13 p q e e')
          fun q e' => x23 p q e e'
      · intro p e
        cases Option.some.inj e
        exact mem_free (mem_free (mem_free (mem_next (mem_next (mem_next hd))) x1) x2) x3

/-! ## The runs -/

/-- An invalid parameter, or a null stream, returns `BZ_PARAM_ERROR` before any field is read. -/
theorem BZ2_bzCompressInit_param_error (E : Env)
    (hc : Fn.bz_config_ok.Spec E (E.call "bz_config_ok")) (m : Mem) (hs : StackRoom E m 0)
    (arg : Ptr) (level v wf : BitVec 32) (h : BadParameter m arg level wf) (fuel : Nat) :
    (lifted E (fuel + 20) arg (Bits.ofBitVec level) (Bits.ofBitVec v) (Bits.ofBitVec wf)).run m =
      .ok (Bits.ofBitVec (BitVec.ofInt 32 Status.paramError.code), m) ∧
    (arg ≠ .null → ∀ a, init level.toNat wf.toNat a = (.paramError, none, a)) := by
  refine ⟨?_, fun hn a => init_rejected ((badParams_iff level wf).mp (h.resolve_left hn).2) a⟩
  rw [Nat.add_comm]
  exact ((Ends.jump (config_step E hc hs _ _ _ _)
    (Ends.jump (params_bad E h _) (ends_exit E m _))).mono (by decide) : Ends E 20 _ m _) fuel

theorem mem_none (h : o.state.target = none) (v : BitVec 32) (st : Option State) :
    o.memory s v st = o.state.memory := by
  unfold Outcome.memory
  rw [h]

theorem mem_some {d : Address} (h : o.state.target = some d) (v : BitVec 32) (st : State) :
    o.memory s v (some st) =
      initialized (o.ftab.linked d 40) s d o.arr1.ptr o.arr2.ptr v st := by
  unfold Outcome.memory
  rw [h]

theorem mem_freed {d : Address} (h : o.state.target = some d) (v : BitVec 32) :
    o.memory s v none = o.freed d := by
  unfold Outcome.memory
  rw [h]

/-- What remains after success. -/
theorem opens (glob : String → Ptr) (h : badParams level wf = false)
    (calls : o.Calls E c level m s l) (hn : o.state.target.isSome = true ∧ o.complete = true)
    (v : BitVec 32) : o.Opens glob c s v l (firstState level wf) := by
  obtain ⟨hs, hc⟩ := hn
  obtain ⟨d, hs⟩ := Option.isSome_iff_exists.mp hs
  have hc' := hc
  simp only [Outcome.complete, Bool.and_eq_true] at hc'
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc'
  obtain ⟨p1, h1⟩ := Option.isSome_iff_exists.mp h1
  obtain ⟨p2, h2⟩ := Option.isSome_iff_exists.mp h2
  obtain ⟨p3, h3⟩ := Option.isSome_iff_exists.mp h3
  refine ⟨d, p1, p2, p3, hs, h1, h2, h3, fun t ha ht => ?_⟩
  have w := calls.workspaces d hs
  have e1 : o.arr1.ptr = p1.ptr := by simp only [Allocation.ptr, h1, Option.elim]
  have e2 : o.arr2.ptr = p2.ptr := by simp only [Allocation.ptr, h2, Option.elim]
  have e3 : o.ftab.ptr = p3.ptr := by simp only [Allocation.ptr, h3, Option.elim]
  have hslots := w.slots
  rw [e1, e2, e3] at hslots
  have hne {b : Nat} (hb : b ≠ d.block) : (o.ftab.linked d 40)[b]? = o.ftab.memory[b]? :=
    get?_write_ne (Ne.symm hb) _ _
  have space {p : Address} {n : Nat} (hp : Space o.ftab.memory p n) (hb : p.block ≠ d.block) :
      Space (o.ftab.linked d 40) p n := by
    obtain ⟨x, hx, hr⟩ := hp
    exact ⟨x, (hne hb).trans hx, hr⟩
  have b1 : p1.block ≠ d.block := (ha.other p1.block (by simp [layout, owner])).1
  have b3 : p3.block ≠ d.block := (ha.other p3.block (by simp [layout, owner])).1
  have b4 : t.block ≠ d.block := (ha.other t.block (by simp [layout, owner])).1
  obtain ⟨ot, ht⟩ := ht
  have hrep := rep_initialized (glob := glob) (level := level) (wf := wf) (v := v) w.stream hslots
    (space (w.space1 p1 h1) b1) (space (w.space2 p2 h2) ha.arrays) (space (w.space3 p3 h3) b3) ha
    ⟨ot, { ht with obj := (hne b4).trans ht.obj }⟩
  have hm : o.memory s v (some (firstState level wf)) =
      initialized (o.ftab.linked d 40) s d p1.ptr p2.ptr v (firstState level wf) := by
    rw [mem_some hs, e1, e2]
  have ho : (o.ledger l).owned = owner p3 :: owner p2 :: owner p1 :: owner d :: l.owned := by
    simp only [Outcome.ledger, hs, hc, h1, h2, h3, Option.isSome_some, ↓reduceIte, Ledger.next,
      Option.elim]
  refine ⟨hm ▸ hrep, firstState_inv h, ?_, ho, fun hnd => ?_⟩
  · obtain ⟨os, ob, r⟩ := hrep
    exact hm ▸ r.endFields
  · have f0 := calls.state.fresh d hs
    have f1 := w.arr1.fresh p1 h1
    have f2 := w.arr2.fresh p2 h2
    have f3 := w.ftab.fresh p3 h3
    simp only [Ledger.next, hs, h1, h2, Option.elim] at f1 f2 f3
    rw [ho]
    exact List.nodup_cons.mpr ⟨f3, List.nodup_cons.mpr ⟨f2, List.nodup_cons.mpr
      ⟨f1, List.nodup_cons.mpr ⟨f0, hnd⟩⟩⟩⟩

/-- **The initializer refines the Oracle's `init`.** For accepted parameters it returns within
twenty blocks, with the Oracle's status and allocator, the exact memory on every path, and after
success the open stream that the later calls need. -/
theorem BZ2_bzCompressInit_refines (E : Env)
    (hc : Fn.bz_config_ok.Spec E (E.call "bz_config_ok"))
    (hd : Fn.default_bzalloc.Spec E (E.call "default_bzalloc"))
    (hi : Fn.init_RL.Spec E (E.call "init_RL"))
    (hn : Fn.prepare_new_block.Spec E (E.call "prepare_new_block"))
    (m : Mem) (hs : StackRoom E m 0) (s : Address) (level v wf : BitVec 32) (c : Callbacks)
    (o : Outcome) (l : Ledger) (hp : badParams level wf = false) (h : StreamPre m s c)
    (calls : o.Calls E c level m s l)
    (frees : ∀ d, o.state.target = some d → o.complete = false → o.Frees E c s d) (fuel : Nat) :
    let (status, state, after) := init level.toNat wf.toNat l.view
    (lifted E (fuel + 20) s.ptr (Bits.ofBitVec level) (Bits.ofBitVec v) (Bits.ofBitVec wf)).run m =
      .ok (Bits.ofBitVec (BitVec.ofInt 32 status.code), o.memory s v state) ∧
    (o.ledger l).view = after ∧ ∀ st, state = some st → o.Opens E.glob c s v l st := by
  rw [oracle_answer hp calls]
  dsimp only
  have hl := level_range hp
  have hr0 := room_installed (s := s) (c := c) hs
  have run {n : Nat} {out : Bits 32 × Mem} (hle : n ≤ 14)
      (t : Ends E n (.bb33 s.ptr (Bits.ofBitVec level) (Bits.ofBitVec v)
        (Bits.ofBitVec (chosen wf))) (c.installed m s) out) :
      (lifted E (fuel + 20) s.ptr (Bits.ofBitVec level) (Bits.ofBitVec v)
        (Bits.ofBitVec wf)).run m = .ok out := by
    rw [Nat.add_comm]
    exact ((Ends.jump (config_step E hc hs _ _ _ _) (Ends.jump (params_ok E h.region.usable hp _)
      (alloc_slots E h _ _ wf (free_slots E h _ _ _ t)))).mono (by omega) : Ends E 20 _ m _) fuel
  cases ht : o.state.target with
  | none =>
    have hu : Usable o.state.memory o.state.ptr := by
      simp only [Allocation.ptr, ht, Option.elim]; exact usable_null _
    have b := state_step hd hr0 (stream_installed h) calls.state hu (Bits.ofBitVec level)
      (Bits.ofBitVec v) (Bits.ofBitVec (chosen wf))
    rw [ht] at b
    refine ⟨?_, rfl, fun st e => ?_⟩
    · rw [mem_none ht, ite_neg (by simp), code_mem]
      exact run (by decide) (Ends.jump b (ends_exit E _ _))
    · simp at e
  | some d =>
    have w := calls.workspaces d ht
    have ep : o.state.ptr = d.ptr := by simp only [Allocation.ptr, ht, Option.elim]
    have hu : Usable o.state.memory o.state.ptr := ep ▸ w.region.usable
    have b := state_step hd hr0 (stream_installed h) calls.state hu (Bits.ofBitVec level)
      (Bits.ofBitVec v) (Bits.ofBitVec (chosen wf))
    rw [ep, ht] at b
    have r1 : StackRoom E o.state.memory 0 := hr0.of_same calls.state.same
    have b2 := workspaces_step hd ⟨hl.1, hl.2.1⟩ r1 w (Bits.ofBitVec v) (Bits.ofBitVec (chosen wf))
    simp only [Option.isSome_some, true_and]
    by_cases hcomp : o.complete = true
    · refine ⟨?_, fun st e => ?_⟩
      · rw [ite_pos hcomp, ite_pos hcomp, mem_some ht, code_ok]
        refine run (n := 6) (by decide) (Ends.jump b (Ends.jump b2 (tests_end w _ _ _ ?_)))
        rw [ite_pos hcomp]
        exact Ends.jump (success_step hi hn ⟨hl.1, hl.2.1⟩ (w.room r1) w.stream.region w.separate
          w.slots v wf) (ends_exit E _ _)
      · rw [ite_pos hcomp] at e
        cases Option.some.inj e
        exact opens E.glob hp calls ⟨by rw [ht]; rfl, hcomp⟩ v
    · refine ⟨?_, fun st e => ?_⟩
      · rw [ite_neg hcomp, ite_neg hcomp, mem_freed ht, code_mem]
        refine run (n := 13) (by decide) (Ends.jump b (Ends.jump b2 (tests_end w _ _ _ ?_)))
        rw [ite_neg hcomp]
        exact frees_end w.stream w.slots.region w.slots.arr1 rfl
          (frees d ht (Bool.eq_false_iff.mpr hcomp))
      · rw [ite_neg hcomp] at e
        cases e

/-- With twenty blocks of fuel the lifted entry meets the contract. -/
theorem entry_spec (E : Env)
    (hc : Fn.bz_config_ok.Spec E (E.call "bz_config_ok"))
    (hd : Fn.default_bzalloc.Spec E (E.call "default_bzalloc"))
    (hi : Fn.init_RL.Spec E (E.call "init_RL"))
    (hn : Fn.prepare_new_block.Spec E (E.call "prepare_new_block"))
    (fuel : Nat) (hf : 20 ≤ fuel) : Spec E (entry E fuel) := by
  obtain ⟨extra, rfl⟩ : ∃ extra, fuel = extra + 20 := ⟨fuel - 20, by omega⟩
  constructor
  · intro m arg level v wf hs h
    obtain ⟨hrun, ho⟩ := BZ2_bzCompressInit_param_error E hc m hs arg level v wf h extra
    refine ⟨?_, ho⟩
    simp only [callArgs, entry, run_bind, Val.run_asInt, Val.run_asPtr, run_pure, hrun]
  · intro m s level v wf c o l hs hp h calls frees
    have hrun := BZ2_bzCompressInit_refines E hc hd hi hn m hs s level v wf c o l hp h calls frees
      extra
    cases hq : init level.toNat wf.toNat l.view with
    | mk status pair =>
      obtain ⟨state, after⟩ := pair
      rw [hq] at hrun
      dsimp only at hrun ⊢
      obtain ⟨hrun, he, hopen⟩ := hrun
      refine ⟨?_, he, hopen⟩
      simp only [callArgs, entry, run_bind, Val.run_asInt, Val.run_asPtr, run_pure, hrun]

end

end Bzip2.Bridge.Fn.BZ2_bzCompressInit
