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
theorem oracle_answer (h : badParams level wf = false) (calls : o.Calls E c level m s l)
    (follows : o.Follows l) :
    init level.toNat wf.toNat l.view =
      ((o.answer level wf).1, (o.answer level wf).2, (o.ledger l).view) := by
  unfold Outcome.answer
  have hr := level_range h
  rw [init_accepted (by omega), attempt_view follows.state]
  cases hs : o.state.target with
  | none => simp [Outcome.ledger, hs]
  | some d =>
    have w := calls.workspaces d hs
    have f1 := follows.arr1 (by rw [hs]; rfl)
    have f2 := follows.arr2 (by rw [hs]; rfl)
    have f3 := follows.ftab (by rw [hs]; rfl)
    rw [hs] at w f1 f2 f3
    have n1 := w.arr1.fresh
    have n2 := w.arr2.fresh
    have n3 := w.ftab.fresh
    simp only [Option.isSome_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      attempt_view f1, attempt_view f2, attempt_view f3,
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

theorem answer_ok (h : o.state.target.isSome = true ∧ o.complete = true) :
    o.answer level wf = (.ok, some (firstState level wf)) := by
  unfold Outcome.answer
  exact ite_pos h

theorem answer_fail (h : ¬ (o.state.target.isSome = true ∧ o.complete = true)) :
    o.answer level wf = (.memError, none) := by
  unfold Outcome.answer
  exact ite_neg h

private def push (t : Option Address) (xs : List BZ2_bzCompressEnd.Address) :=
  t.elim xs fun p => owner p :: xs

private def pop (t : Option Address) (xs : List BZ2_bzCompressEnd.Address) :=
  t.elim xs fun p => xs.erase (owner p)

private theorem pop_push (t : Option Address) (xs) : pop t (push t xs) = xs := by
  cases t with
  | none => rfl
  | some p => exact List.erase_cons_head ..

private theorem pop_push_ne {t u : Option Address}
    (h : ∀ p, t = some p → ∀ q, u = some q → owner p ≠ owner q) (xs) :
    pop u (push t xs) = push t (pop u xs) := by
  cases t with
  | none => rfl
  | some p =>
    cases u with
    | none => rfl
    | some q => exact List.erase_cons_tail (by simpa using h p rfl q rfl)

/-- Giving back what the four attempts obtained, in the C's order, restores the ledger. -/
theorem frees_restore (l : Ledger) (d : Address) (t1 t2 t3 : Option Address)
    (h2 : ∀ p, t2 = some p → ∀ q, t1 = some q → owner p ≠ owner q)
    (h31 : ∀ p, t3 = some p → ∀ q, t1 = some q → owner p ≠ owner q)
    (h32 : ∀ p, t3 = some p → ∀ q, t2 = some q → owner p ≠ owner q) :
    ((((((((l.next (some d)).next t1).next t2).next t3).free t1).free t2).free t3).free
      (some d)).owned = l.owned := by
  change pop (some d) (pop t3 (pop t2 (pop t1
    (push t3 (push t2 (push t1 (push (some d) l.owned))))))) = l.owned
  rw [pop_push_ne h31, pop_push_ne h2, pop_push, pop_push_ne h32, pop_push, pop_push, pop_push]

/-- After a failure the ledger is the caller's again: each block obtained was given back. -/
theorem failure_ledger (calls : o.Calls E c level m s l)
    (hn : ¬ (o.state.target.isSome = true ∧ o.complete = true)) :
    (o.ledger l).owned = l.owned := by
  cases hs : o.state.target with
  | none => simp only [Outcome.ledger, hs, Ledger.next, Option.elim, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte]
  | some d =>
    have hc : ¬ o.complete = true := fun h => hn ⟨by rw [hs]; rfl, h⟩
    have w := calls.workspaces d hs
    rw [hs] at w
    have in1 (q) (e : o.arr1.target = some q) :
        owner q ∈ ((l.next (some d)).next o.arr1.target).owned := by
      rw [e]; exact List.mem_cons_self ..
    have in2 (q) (e : o.arr2.target = some q) :
        owner q ∈ (((l.next (some d)).next o.arr1.target).next o.arr2.target).owned := by
      rw [e]; exact List.mem_cons_self ..
    simp only [Outcome.ledger, hs, hc, Option.isSome_some, ↓reduceIte, Bool.false_eq_true]
    exact frees_restore l d _ _ _ (fun p e q e' he => w.arr2.fresh p e (he ▸ in1 q e'))
      (fun p e q e' he => w.ftab.fresh p e (he ▸ mem_next (in1 q e')))
      (fun p e q e' he => w.ftab.fresh p e (he ▸ in2 q e'))

/-- **What the initializer does, for any failures.** For accepted parameters it returns within
twenty blocks: `BZ_OK` with the open stream if the four allocations were made, and otherwise
`BZ_MEM_ERROR` with every block obtained given back. The memory is exact on every path. -/
theorem BZ2_bzCompressInit_returns (E : Env)
    (hc : Fn.bz_config_ok.Spec E (E.call "bz_config_ok"))
    (hd : Fn.default_bzalloc.Spec E (E.call "default_bzalloc"))
    (hi : Fn.init_RL.Spec E (E.call "init_RL"))
    (hn : Fn.prepare_new_block.Spec E (E.call "prepare_new_block"))
    (m : Mem) (hs : StackRoom E m 0) (s : Address) (level v wf : BitVec 32) (c : Callbacks)
    (o : Outcome) (l : Ledger) (hp : badParams level wf = false) (h : StreamPre m s c)
    (calls : o.Calls E c level m s l)
    (frees : ∀ d, o.state.target = some d → o.complete = false → o.Frees E c s d) (fuel : Nat) :
    let (status, state) := o.answer level wf
    (lifted E (fuel + 20) s.ptr (Bits.ofBitVec level) (Bits.ofBitVec v) (Bits.ofBitVec wf)).run m =
      .ok (Bits.ofBitVec (BitVec.ofInt 32 status.code), o.memory s v state) ∧
    (state = none → (o.ledger l).owned = l.owned) ∧
    ∀ st, state = some st → o.Opens E.glob c s v l st := by
  dsimp only
  refine ⟨?_, fun h0 => failure_ledger calls fun hall => ?_, fun st e => ?_⟩
  rotate_left
  · rw [answer_ok hall] at h0
    cases h0
  · by_cases hall : o.state.target.isSome = true ∧ o.complete = true
    · rw [answer_ok hall] at e
      cases Option.some.inj e
      exact opens E.glob hp calls hall v
    · rw [answer_fail hall] at e
      cases e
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
    rw [answer_fail (by rw [ht]; simp), mem_none ht, code_mem]
    exact run (by decide) (Ends.jump b (ends_exit E _ _))
  | some d =>
    have w := calls.workspaces d ht
    have ep : o.state.ptr = d.ptr := by simp only [Allocation.ptr, ht, Option.elim]
    have hu : Usable o.state.memory o.state.ptr := ep ▸ w.region.usable
    have b := state_step hd hr0 (stream_installed h) calls.state hu (Bits.ofBitVec level)
      (Bits.ofBitVec v) (Bits.ofBitVec (chosen wf))
    rw [ep, ht] at b
    have r1 : StackRoom E o.state.memory 0 := hr0.of_same calls.state.same
    have b2 := workspaces_step hd ⟨hl.1, hl.2.1⟩ r1 w (Bits.ofBitVec v) (Bits.ofBitVec (chosen wf))
    by_cases hcomp : o.complete = true
    · rw [answer_ok ⟨by rw [ht]; rfl, hcomp⟩, mem_some ht, code_ok]
      refine run (n := 6) (by decide) (Ends.jump b (Ends.jump b2 (tests_end w _ _ _ ?_)))
      rw [ite_pos hcomp]
      exact Ends.jump (success_step hi hn ⟨hl.1, hl.2.1⟩ (w.room r1) w.stream.region w.separate
        w.slots v wf) (ends_exit E _ _)
    · rw [answer_fail fun h' => hcomp h'.2, mem_freed ht, code_mem]
      refine run (n := 13) (by decide) (Ends.jump b (Ends.jump b2 (tests_end w _ _ _ ?_)))
      rw [ite_neg hcomp]
      exact frees_end w.stream w.slots.region w.slots.arr1 rfl
        (frees d ht (Bool.eq_false_iff.mpr hcomp))

/-- **The initializer refines the Oracle's `init`**, when the attempts fail where the Oracle's
allocator does: its status, its state in the exact memory, and its allocator afterwards. After
success the stream is open for the later calls. -/
theorem BZ2_bzCompressInit_refines (E : Env)
    (hc : Fn.bz_config_ok.Spec E (E.call "bz_config_ok"))
    (hd : Fn.default_bzalloc.Spec E (E.call "default_bzalloc"))
    (hi : Fn.init_RL.Spec E (E.call "init_RL"))
    (hn : Fn.prepare_new_block.Spec E (E.call "prepare_new_block"))
    (m : Mem) (hs : StackRoom E m 0) (s : Address) (level v wf : BitVec 32) (c : Callbacks)
    (o : Outcome) (l : Ledger) (hp : badParams level wf = false) (h : StreamPre m s c)
    (calls : o.Calls E c level m s l)
    (frees : ∀ d, o.state.target = some d → o.complete = false → o.Frees E c s d)
    (follows : o.Follows l) (fuel : Nat) :
    let (status, state, after) := init level.toNat wf.toNat l.view
    (lifted E (fuel + 20) s.ptr (Bits.ofBitVec level) (Bits.ofBitVec v) (Bits.ofBitVec wf)).run m =
      .ok (Bits.ofBitVec (BitVec.ofInt 32 status.code), o.memory s v state) ∧
    (o.ledger l).view = after ∧ ∀ st, state = some st → o.Opens E.glob c s v l st := by
  rw [oracle_answer hp calls follows]
  obtain ⟨h1, -, h3⟩ := BZ2_bzCompressInit_returns E hc hd hi hn m hs s level v wf c o l hp h calls
    frees fuel
  exact ⟨h1, rfl, h3⟩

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
    obtain ⟨hrun, hown, hopen⟩ := BZ2_bzCompressInit_returns E hc hd hi hn m hs s level v wf c o l
      hp h calls frees extra
    refine ⟨?_, hown, hopen, oracle_answer hp calls⟩
    simp only [callArgs, entry, run_bind, Val.run_asInt, Val.run_asPtr, run_pure, hrun]

end

end Bzip2.Bridge.Fn.BZ2_bzCompressInit
