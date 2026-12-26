import fn.mainSort.Spec
import Bzip2.Proofs.Compress.Exact

/-!
# `mainSort` refines the Oracle's `sort?`, and sorts the rotations (`blocksort.c:751-1011`)

* `mainSort_refines`: for `verb < 4`, with `mainQSort3.Spec` as the only assumption about a
  callee, the function returns within `fuelBound` blocks and leaves what `Returned` says, with the
  result of `sort?`: the rotation map in `ptr`, or a negative budget.
* `mainSort_correct`: a rotation map it leaves lists the starts of the rotations in order, so the
  rotations it names are the rows `Bzip2.Spec.Bwt.sortedRotations`.
* `entry_spec`: the lifted `entry` meets `Spec`.

The run is the first half (`mainSort_radix`), the main loop (`main_loop`) and the return. Its length
is bounded by `rank` of the entry label (`Rank.lean`).
-/

namespace Bzip2.Bridge.Fn.mainSort

open Bzip2.Bridge
open Bzip2.Proofs.Compress.MainSort
open Bzip2.Proofs.Compress.MainSort.Sort (MainInv)

/-- Enough fuel for every call. -/
def fuelBound : Nat := 2 ^ 44

theorem rank_entry (A : Args) (w : ByteArray) (verb : BitVec 32) :
    rank (entryLabel A w verb) + 1 ≤ fuelBound := by
  unfold entryLabel fuelBound
  simp only [rank]
  decide

section

variable {E : Env} {m : Mem} {A : Args} {O : Objs} {w : ByteArray} {wf : Nat}

theorem Call.hyps (h : Call E.glob m A O w wf) (hs : StackRoom E m 4688) :
    Hyps E m A O w wf :=
  { h with
    stack := by
      unfold StackRoom at hs ⊢
      unfold frameBytes
      omega }

theorem Call.callee (h : Call E.glob m A O w wf) (hs : StackRoom E m 4688)
    (hq : mainQSort3.Spec E (E.call "mainQSort3")) : Callee E m A :=
  ⟨hq, hs, h.incs⟩

/-- What the return's `killStack` leaves of an object of the caller. -/
theorem killStack_old {n : Nat} {mm : Mem} {k : Nat} (hk : k < n) :
    (killStack n mm)[k]? = mm[k]? := by
  unfold killStack
  rw [Array.getElem?_mapIdx]
  cases mm[k]? with
  | none => rfl
  | some o => rw [Option.map_some, ite_eq_right (by omega)]

/-- An object of the caller in the memory after the return. -/
theorem killed_get? (X : Bytes) (dead : Mem) {k : Nat} (hk : k < m.size) :
    (killStack m.size (mem E m A X ++ dead))[k]? = (mem E m A X)[k]? := by
  rw [killStack_old hk, Array.getElem?_append_left (by rw [mem_size]; omega)]

theorem modified {o : Obj} {k : Nat} {B : Array Byte} (hk : m[k]? = some o) :
    (allocs E m)[k]?.map (fun o => { o with bytes := B }) = some { o with bytes := B } := by
  rw [allocs_old E m (lt_size_of_get? hk), hk, Option.map_some]

/-- The four objects of the caller that the function writes, after the return. -/
theorem killed_written (h : Hyps E m A O w wf) (X : Bytes) (dead : Mem) :
    (killStack m.size (mem E m A X ++ dead))[A.pb]? = some { O.ptr with bytes := X.P } ∧
    (killStack m.size (mem E m A X ++ dead))[A.bb]? = some { O.block with bytes := X.K } ∧
    (killStack m.size (mem E m A X ++ dead))[A.fb]? = some { O.ftab with bytes := X.F } ∧
    (killStack m.size (mem E m A X ++ dead))[A.kb]? = some { O.budget with bytes := X.B } := by
  have l1 := lt_size_of_get? h.ptr_obj
  have l2 := lt_size_of_get? h.block_obj
  have l3 := lt_size_of_get? h.ftab_obj
  have l4 := lt_size_of_get? h.budget_obj
  have e1 := h.pb_ne_bb
  have e2 := h.pb_ne_fb
  have e3 := h.pb_ne_kb
  have e4 := h.bb_ne_fb
  have e5 := h.bb_ne_kb
  have e6 := h.fb_ne_kb
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [killed_get? X dead l1]
    unfold mem
    simp only [upd_getElem?]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left trivial, modified h.ptr_obj]
  · rw [killed_get? X dead l2]
    unfold mem
    simp only [upd_getElem?]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left trivial, ite_eq_right (by omega), modified h.block_obj]
  · rw [killed_get? X dead l3]
    unfold mem
    simp only [upd_getElem?]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left trivial,
      ite_eq_right (by omega), ite_eq_right (by omega), modified h.ftab_obj]
  · rw [killed_get? X dead l4]
    unfold mem
    simp only [upd_getElem?]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left trivial, ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), modified h.budget_obj]

/-- A byte that holds an integer. -/
theorem cell8_get {B : Array Byte} {j v : Nat} (h : Cell 8 B 0 j v) :
    B[j]! = .val (BitVec.ofNat 8 v) := by
  have hr := readBytes_getElem? B (0 + 8 / 8 * j) (8 / 8) 0
  unfold Cell at h
  rw [h] at hr
  have hr' : some (Byte.val (BitVec.ofNat 8 v)) = B[j]? := by simpa [encode] using hr
  rw [getElem!_def, ← hr']

/-- The memory at the return, as the caller finds it. -/
theorem returned (h : Hyps E m A O w wf) {r : Option (Array Nat)} {X : Bytes} {dead : Mem}
    (hd : DeadStack dead) (H : Ends O w A wf r X) :
    Returned E m A O w wf r (killStack m.size (mem E m A X ++ dead)) := by
  obtain ⟨o1, o2, o3, o4⟩ := killed_written h X dead
  have L := H.left
  refine
    { memory := ⟨X, dead, hd, rfl, L⟩
      ptr := ⟨X.P, _, o1, L.p_outside, H.size, L.p, fun q hq => ?_⟩
      block := ⟨X.K, o2, L.block_outside.1, fun k hk => ?_, L.block_outside.2⟩
      ftab := ⟨X.F, _, o3, L.ftab_outside, by simp [ftabWords], L.ftab⟩
      budget := ⟨X.B, _, o4, L.budget_outside, L.budget, H.budget_ge, H.budget_lt, ?_⟩
      other := fun k hk h1 h2 h3 h4 => ?_
      same := ⟨by simp [killStack, mem_size]; omega, fun b => ?_⟩ }
  · rcases H.result with ⟨e, -⟩ | ⟨e, -⟩
    · rw [e] at hq
      exact Option.some.inj hq
    · rw [e] at hq
      cases hq
  · have c1 := L.block.2 k (by simp; omega)
    have c2 := h.block_bytes.2 k (by simpa using hk)
    rw [getElem!_pos _ k (by simp; omega), Array.getElem_ofFn] at c1
    rw [getElem!_pos _ k (by simpa using hk), Array.getElem_ofFn] at c2
    rw [cell8_get c1, cell8_get c2]
    simp only [Nat.mod_eq_of_lt hk]
  · rcases H.result with ⟨e, hb⟩ | ⟨e, hb⟩
    · rw [e]
      exact ⟨fun h => absurd h (by omega), fun h => by cases h⟩
    · exact ⟨fun _ => e, fun _ => hb⟩
  · rw [killed_get? X dead hk]
    unfold mem
    simp only [upd_getElem?]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), allocs_old E m hk]
  · rw [Mem.stackSize_killStack]
    by_cases hb : b < m.size
    · rw [ite_eq_left hb]
      have key : ∀ {o : Obj} {B : Array Byte}, m[b]? = some o → B.size = o.bytes.size →
          (killStack m.size (mem E m A X ++ dead))[b]? = some { o with bytes := B } →
          Mem.stackSize (mem E m A X ++ dead) b = Mem.stackSize m b := by
        intro o B e1 e2 e3
        rw [killStack_old hb] at e3
        unfold Mem.stackSize
        rw [e3, e1]
        simp only [e2]
      by_cases e1 : b = A.pb
      · subst e1; exact key h.ptr_obj L.p_outside.1 o1
      by_cases e2 : b = A.bb
      · subst e2; exact key h.block_obj L.block_outside.1 o2
      by_cases e3 : b = A.fb
      · subst e3; exact key h.ftab_obj L.ftab_outside.1 o3
      by_cases e4 : b = A.kb
      · subst e4; exact key h.budget_obj L.budget_outside.1 o4
      unfold Mem.stackSize
      have := mem_other (E := E) (A := A) X dead (k := b) (o := m[b])
        (Array.getElem?_eq_getElem hb) (by omega) (by omega) (by omega) (by omega)
      unfold MM at this
      rw [this, Array.getElem?_eq_getElem hb]
    · rw [ite_eq_right hb, Mem.stackSize_of_ge (by omega)]

/-- **`mainSort` refines the Oracle's `sort?`.** For `verb < 4`, with `mainQSort3.Spec` as the only
assumption about a callee, a call that meets `Call` returns within `fuelBound` blocks and leaves
what `Returned` says of the Oracle's result: the rotation map, or a budget below 0. -/
theorem mainSort_refines (E : Env) (hq : mainQSort3.Spec E (E.call "mainQSort3"))
    (h : Call E.glob m A O w wf) (hs : StackRoom E m 4688) (verb : BitVec 32)
    (hv : verb.toInt < 4) :
    ∃ k m', k ≤ fuelBound ∧
      Returned E m A O w wf (Bzip2.Oracle.Compress.MainSort.sort? w wf) m' ∧
      ∀ fuel, (lifted E (fuel + k) (.mem A.pb 0) (.mem A.bb 0) (.mem A.bb (A.qo : Int))
        (.mem A.fb 0) (BitVec.ofNat 32 w.size) verb (.mem A.kb 0)).run m = .ok ((), m') := by
  have hy := h.hyps hs
  obtain ⟨mm, hl, R1⟩ := mainSort_radix hy verb hv
  obtain ⟨X, dead, hd, hends, R2⟩ := main_loop hy (h.callee hs hq) verb hv hl
  obtain ⟨k, hr, hk⟩ := R1.trans R2
  refine ⟨k + 1, _, by have := rank_entry A w verb; omega, returned hy hd hends, fun fuel => ?_⟩
  have e := hk (fuel + 1)
  rw [show fuel + 1 + k = fuel + (k + 1) by omega] at e
  unfold entryLabel at e
  unfold lifted
  rw [run_frame_eq, e, run_step_succ]
  rfl

/-- The Oracle's loop from the trip `i` on ends with every bucket done, or with `none`. -/
theorem rest_spec (hn : 10000 ≤ w.size) (hn' : w.size ≤ 900000) :
    ∀ (r i : Nat) (s : Model.MainState), i + r = 256 →
      MainInv w (Model.counts w) (order w) i s →
      MainInv w (Model.counts w) (order w) 256 (rest w i s) ∨ (rest w i s).1 = some none := by
  intro r
  induction r with
  | zero =>
    intro i s hi hI
    obtain rfl : i = 256 := by omega
    rw [rest_end]
    exact Or.inl hI
  | succ r ih =>
    intro i s hi hI
    rcases Sort.main_step Quick.quickSort_spec Step2.step2_spec hn hn'
      (Radix.ext_extend w (by omega)) (Radix.radix_spec w (by omega)).1 (Order.order_spec _)
      (show i < 256 by omega) hI with ⟨s', hb, hI'⟩ | ⟨s', hb, he⟩
    · rw [rest_yield (by omega) hb]
      exact ih (i + 1) s' (by omega) hI'
    · rw [rest_done (by omega) hb]
      exact Or.inr he

/-- `sort?` sorts the rotations for every work factor, if it does not give up
(`Exact.MainSortSorts` is about the work factor 30). -/
theorem sort?_sorts (hn : 10000 ≤ w.size) (hn' : w.size ≤ 900000) {p : Array Nat}
    (h : Bzip2.Oracle.Compress.MainSort.sort? w wf = some p) :
    Bzip2.Proofs.Compress.Exact.SortsRotations w p := by
  rw [sort?_eq_rest w wf (by omega)] at h
  rcases rest_spec hn hn' 256 0 _ rfl (mainInv_initState w (by omega) (order w)
    ((w.size : Int) * (Bzip2.Oracle.Compress.MainSort.budgetPerByte wf : Int))
    (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))) with hI | hx
  · generalize rest w 0 (initState w _) = s at *
    unfold result at h
    rw [hI.exit] at h
    obtain rfl : s.2.2.1 = p := Option.some.inj h
    have hks := hI.keySorted
    refine ⟨hks.2.1, ?_⟩
    rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < w.size := by simpa [hks.1] using hi
    have hj' : j < w.size := by simpa [hks.1] using hj
    show ¬ Bzip2.Spec.Bwt.key _ < Bzip2.Spec.Bwt.key _
    rw [Bzip2.Proofs.Compress.Fallback.Sort.key_rotation,
      Bzip2.Proofs.Compress.Fallback.Sort.key_rotation]
    apply not_lt.2
    have := Sort.sorted_of_mainInv (Radix.radix_spec w (by omega)).1 (Order.order_spec _)
      (by omega) hI (le_of_lt hij) hj'
    simpa [Basic.rot, getElem!_pos s.2.2.1 i (by omega), getElem!_pos s.2.2.1 j (by omega)]
      using this
  · unfold result at h
    rw [hx] at h
    exact absurd h (by simp [Break.runK])

/-- **`mainSort` sorts the rotations of the block**, if its budget lasts: what `mainSort_refines`
says, and if the Oracle's result is a rotation map `p`, so that `ptr` holds `p`, then `p` lists each
start of a rotation once, and the rotations at `p[0], p[1], ...` are the rows of the Spec's sorted
matrix. -/
theorem mainSort_correct (E : Env) (hq : mainQSort3.Spec E (E.call "mainQSort3"))
    (h : Call E.glob m A O w wf) (hs : StackRoom E m 4688) (verb : BitVec 32)
    (hv : verb.toInt < 4) :
    ∃ r : Option (Array Nat), r = Bzip2.Oracle.Compress.MainSort.sort? w wf ∧
      (∃ k m', k ≤ fuelBound ∧ Returned E m A O w wf r m' ∧
        ∀ fuel, (lifted E (fuel + k) (.mem A.pb 0) (.mem A.bb 0) (.mem A.bb (A.qo : Int))
          (.mem A.fb 0) (BitVec.ofNat 32 w.size) verb (.mem A.kb 0)).run m = .ok ((), m')) ∧
      ∀ p, r = some p → p.toList.Perm (List.range w.size) ∧
        p.toList.map (Bzip2.Spec.Bwt.rotation w.data.toList) =
          Bzip2.Spec.Bwt.sortedRotations w.data.toList := by
  refine ⟨_, rfl, mainSort_refines E hq h hs verb hv, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := sort?_sorts h.n_ge h.n_le hp
  refine ⟨h1, (Bzip2.Proofs.Bwt.Rotations.eq_sortedRotations _ _ ?_ h2).symm⟩
  simpa using h1.map (Bzip2.Spec.Bwt.rotation w.data.toList)

/-- **`entry` meets `Spec`**, given `fuelBound` blocks of fuel or more, with `mainQSort3.Spec` as
the only assumption about a callee. -/
theorem entry_spec (E : Env) (hq : mainQSort3.Spec E (E.call "mainQSort3")) (fuel : Nat)
    (hf : fuelBound ≤ fuel) : Spec E (entry E fuel) := by
  have run : ∀ {m A O w wf verb}, StackRoom E m 4688 → verb.toInt < 4 →
      Call E.glob m A O w wf → ∃ m', (entry E fuel (callArgs A w verb)).run m = .ok (.void, m') ∧
        Returned E m A O w wf (Bzip2.Oracle.Compress.MainSort.sort? w wf) m' := by
    intro m A O w wf verb hs hv h
    obtain ⟨k, m', hk, hr, e⟩ := mainSort_refines E hq h hs verb hv
    have e := e (fuel - k)
    rw [show fuel - k + k = fuel by omega] at e
    refine ⟨m', ?_, hr⟩
    simp only [entry, callArgs, Val.asPtr, Val.asInt, ↓reduceDIte, pure_bind, run_bind, e, run_pure]
  rintro args m hs ⟨A, O, w, wf, verb, rfl, hv, h⟩
  obtain ⟨m', e, -⟩ := run hs hv h
  refine ⟨_, _, e, fun A' O' w' wf' verb' hargs hv' h' => ?_⟩
  obtain ⟨m'', e', hr⟩ := run hs hv' h'
  rw [← hargs, e] at e'
  simp only [Except.ok.injEq, Prod.mk.injEq] at e'
  exact ⟨rfl, e'.2 ▸ hr⟩

end

end Bzip2.Bridge.Fn.mainSort
