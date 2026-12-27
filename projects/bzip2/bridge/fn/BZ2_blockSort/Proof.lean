import fn.BZ2_blockSort.Fallback
import fn.BZ2_blockSort.Oracle

/-!
# `BZ2_blockSort` refines `ExactBwt.bwt` (`blocksort.c:1031-1089`)

`reach_search` joins the three paths: below 10000 bytes through `fallbackSort`, and from there on
through `mainSort`, followed by `fallbackSort` if the budget is spent. Each leads to the search
with the Oracle's order `orderW wf w` in `ptr`. `blockSort_run` adds the search. Its 0 is in the
row of the Oracle's pointer, so the assertion of `blocksort.c:1088` holds and
`BZ2_bz__AssertH__fail` is never called.

* `BZ2_blockSort_refines`: the call returns and leaves what `Post` says.
* `BZ2_blockSort_correct`: chained with the proofs that the Oracle's sorts sort and that its
  transform is the Spec's.
* `BZ2_blockSort_safe`: no undefined behaviour, and it returns.
-/

namespace Bzip2.Bridge.Fn.BZ2_blockSort

open Bzip2.Bridge
open Bzip2.Oracle.Compress
open Bzip2.Proofs.StreamInvariance.Sort (orderW sortsRotations_orderW)
open Bzip2.Spec.Bwt (rotation sortedRotations IsOrigPtr)
open mainSort (Words Cell Outside)

/-- Blocks enough for every call: three for each step of the search, and a few more. -/
def fuelBound : Nat := 3 * 900000 + 20

section
variable {E : Env} {m : Mem} {sb pb bb fb : Nat} {s op ob oh : Obj} {w : ByteArray} {wf : Nat}
  {verb : BitVec 32}

/-- **All three paths lead to the search**, with the Oracle's order in `ptr`. -/
theorem reach_search (h : Pre E.glob m sb pb bb fb s op ob oh w wf verb)
    (hs : StackRoom E m 4704) (hmain : mainSort.Spec E (E.call "mainSort"))
    (hfb : fallbackSort.Spec E (E.call "fallbackSort")) :
    ∃ k ≤ 5, ∃ M, Held m sb pb bb fb s op ob oh w M ∧ Holds pb op (orderW wf w) M ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (.bb (.mem sb 0))).run m =
        (Step.run (step E) fuel (.bb71 (.mem sb 0) (.mem pb 0))).run M := by
  have hfs := h.h_size
  have hn := h.n_le
  by_cases hc : w.size < 10000
  · have ho : orderW wf w = FallbackSort.sort w := by unfold orderW; rw [ite_eq_left hc]
    have H := held_push h (Array.replicate 4 .undef)
    have hroom : StackRoom E (m.push (budObj E m (Array.replicate 4 .undef))) 2912 := by
      unfold StackRoom at *
      rw [Mem.stackUse_push_stack _ _ rfl rfl]
      show Mem.stackUse m + Mem.reserve (Array.replicate 4 Byte.undef).size + 2912 ≤ E.stack
      rw [Array.size_replicate, show Mem.reserve 4 = 16 from rfl]
      omega
    obtain ⟨M', H', hp, r1, -⟩ := run_fallback h hfb H hroom (fun o ho x h1 h2 => by
      rw [push_old h.h_obj] at ho
      obtain rfl := Option.some.inj ho
      exact h.h_clean hc x h1 h2)
    refine ⟨2, by omega, M', H', ho ▸ hp, fun fuel => ?_⟩
    rw [show fuel + 2 = fuel + 1 + 1 by omega, run_entry h hs, ite_eq_left hc, r1]
  · have hge : 10000 ≤ w.size := by omega
    obtain ⟨m3, hret, r1⟩ := run_main h hge hs hmain
    obtain ⟨H, hbits⟩ := held_main h hret
    have r2 := fun fuel => run_budget (E := E) (sb := sb) (verb := verb) hret fuel
    rcases hr : MainSort.sort? w wf with _ | p
    · have ho : orderW wf w = FallbackSort.sort w := by
        unfold orderW; rw [ite_eq_right hc, hr]
      have hroom : StackRoom E m3 2912 := by
        have := (atCall_room (w := w) (wf := wf) hs).of_same hret.same
        unfold StackRoom at *; omega
      obtain ⟨M', H', hp, -, r4⟩ := run_fallback h hfb H hroom (fun o ho x _ h2 =>
        hbits o ho x (by omega))
      have hv : BitVec.sle (2 : BitVec 32) verb = false := by
        have := h.quiet.lt_two hge hr
        rw [BitVec.sle, show (2 : BitVec 32).toInt = 2 from rfl]; simpa using this
      have r3 : ∀ fuel, (Step.run (step E) (fuel + 1) (.bb60 (.mem sb 0) (.mem pb 0) (.mem fb 0)
          (BitVec.ofNat 32 w.size) verb)).run m3 =
          (Step.run (step E) fuel (.bb65 (.mem sb 0) (.mem pb 0) (.mem fb 0)
            (BitVec.ofNat 32 w.size) verb)).run m3 := fun fuel => by
        rw [run_step_succ]
        simp only [step, bb60, run_bind, bits_simp, Bits.run_branch, hv, Bool.false_eq_true,
          ↓reduceIte, run_pure]
      refine ⟨5, by omega, M', H', ho ▸ hp, fun fuel => ?_⟩
      rw [show fuel + 5 = fuel + 1 + 1 + 1 + 1 + 1 by omega, run_entry h hs, ite_eq_right hc, r1,
        r2, ite_eq_left hr, r3, r4]
    · have ho : orderW wf w = p := by unfold orderW; rw [ite_eq_right hc, hr]
      obtain ⟨P, q, p1, -, -, p4, p5⟩ := hret.ptr
      obtain rfl : q = p := p5 p hr
      refine ⟨3, by omega, m3, H, ⟨P, p1, ho ▸ p4⟩, fun fuel => ?_⟩
      rw [show fuel + 3 = fuel + 1 + 1 + 1 by omega, run_entry h hs, ite_eq_right hc, r1,
        r2, ite_eq_right (by rw [hr]; simp)]

/-- **The run of `BZ2_blockSort`**: it returns within `fuelBound` blocks and leaves what `Post`
says, with the Oracle's order in `ptr`. -/
theorem blockSort_run (h : Pre E.glob m sb pb bb fb s op ob oh w wf verb)
    (hs : StackRoom E m 4704) (hmain : mainSort.Spec E (E.call "mainSort"))
    (hfb : fallbackSort.Spec E (E.call "fallbackSort")) :
    ∃ k ≤ fuelBound, ∃ m', Post m sb pb bb fb s op ob oh w wf m' ∧
      Holds pb op (orderW wf w) m' ∧
      ∀ fuel, (lifted E (fuel + k) (.mem sb 0)).run m = .ok ((), m') := by
  have hn := h.n_pos
  have hn' := h.n_le
  have hps := h.p_size
  have hsz := h.s_size
  have hlts := fallbackSimpleSort.lt_size_of_get? h.s_obj
  have hltp := fallbackSimpleSort.lt_size_of_get? h.p_obj
  have hltb := fallbackSimpleSort.lt_size_of_get? h.b_obj
  have hltf := fallbackSimpleSort.lt_size_of_get? h.h_obj
  obtain ⟨k0, hk0, M, H, ⟨P, p1, p4⟩, hrun⟩ := reach_search h hs hmain hfb
  have hsort := sortsRotations_orderW wf w hn hn'
  obtain ⟨t, t1, t2, t3, t4⟩ := zero_row hn hsort
  have ht := row_eq_oracle hn hn' t1
  have hcol := fun i hi => last_column (wf := wf) hsort i hi
  generalize orderW wf w = q at *
  have hq : q.size = w.size := by simpa using hsort.1.length_eq
  obtain ⟨P2, v1, v2⟩ := H.ptr
  obtain rfl : P = P2 := congrArg Obj.bytes (Option.some.inj (p1.symm.trans v1))
  obtain ⟨K, k1, k2, k3⟩ := H.block
  obtain ⟨F, f1, f2, f3⟩ := H.ftab
  have hrd : ∀ j (hj : j < q.size), decode 32 (readBytes P (4 * j) 4) =
      some (BitVec.ofNat 32 q[j]) := by
    intro j hj
    have hc := p4.2 j hj
    unfold Cell at hc
    rw [show 0 + 32 / 8 * j = 4 * j by omega, getElem!_pos q j hj] at hc
    rw [show 32 / 8 = 4 from rfl] at hc
    rw [hc]; exact fallbackSimpleSort.decode_encode32 _
  have hlt : ∀ j (hj : j < q.size), q[j] < w.size := fun j hj =>
    List.mem_range.1 (hsort.1.mem_iff.1 (Array.mem_toList_iff.2 (Array.getElem_mem hj)))
  obtain ⟨S', hS, hsearch⟩ := run_search (E := E) (sb := sb) (pb := pb) (M := M) (S := s)
    (o := { op with bytes := P }) (n := w.size) (t := t) H.st h.s_live h.s_writable (by omega)
    h.f_nblock p1 h.p_live (by show 4 * w.size ≤ P.size; omega) h.sb_ne_pb
    (by omega) (by omega)
    (by have := hrd t t2; rw [t3] at this; exact this)
    (fun j hj => ⟨_, hrd j (by omega), fun hc => by
      have h1 := congrArg BitVec.toNat hc
      have h2 := hlt j (by omega)
      have h3 := t4 j hj
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
      exact h3 h1⟩)
  have hltM := fallbackSimpleSort.lt_size_of_get? H.st
  have hg := fun k (hk : k < m.size) =>
    (fallbackSort.killStack_get? m.size (M.set! sb { s with bytes := S' }) k hk).trans
      (fallbackSort.get?_set! (M := M) (b := sb) { s with bytes := S' } k hltM)
  have hSs : S'.size = s.bytes.size := by
    rw [hS, mainSort.writeBytes_size, mainSort.writeBytes_size]
  have hsize := H.size
  have hptr : (killStack m.size (M.set! sb { s with bytes := S' }))[pb]? =
      some { op with bytes := P } := by
    rw [hg pb hltp, ite_eq_right (Ne.symm h.sb_ne_pb)]; exact p1
  refine ⟨3 * t + 6 + k0, by unfold fuelBound; omega,
    killStack m.size (M.set! sb { s with bytes := S' }), ?_, ⟨P, hptr, p4⟩, ?_⟩
  · refine ⟨⟨P, q, hptr, v2, p4, hsort.1, fun i hi => ?_, ?_⟩,
      ⟨S', ?_, ⟨hSs, ?_⟩, by omega, ?_⟩, ⟨K, ?_, k2, k3⟩, ⟨F, ?_, f2, f3⟩, ?_, ⟨?_, fun k => ?_⟩,
      fallbackSort.killStack_dead _ _ fun b o hb e => ?_⟩
    · obtain ⟨hp, hc⟩ := hcol i hi
      rw [Array.getElem?_toList] at hc
      rw [hc, getElem!_pos q i hp, Bzip2.Proofs.Bwt.Forward.get!_eq_getElem_toList]
    · rw [ht, Array.getElem?_eq_getElem t2, t3]
    · rw [hg sb hlts, ite_eq_left rfl]
    · intro k hk
      rw [hS, mainSort.writeBytes_get!_outside _ _ _ _ (by simp [encode]; omega),
        mainSort.writeBytes_get!_outside _ _ _ _ (by simp [encode]; omega)]
    · rw [ht, hS, show (4 : Nat) = (encode 32 (BitVec.ofNat 32 t)).length from by simp [encode],
        mainSort.readBytes_writeBytes_same _ _ _
          (by rw [mainSort.writeBytes_size]; simp [encode]; omega)]
      exact fallbackSimpleSort.decode_encode32 _
    · rw [hg bb hltb, ite_eq_right (Ne.symm h.sb_ne_bb)]; exact k1
    · rw [hg fb hltf, ite_eq_right (Ne.symm h.sb_ne_fb)]; exact f1
    · intro k hk e1 e2 e3 e4
      rw [hg k hk, ite_eq_right e1]; exact H.other k hk e1 e2 e3 e4
    · simp [killStack]; omega
    · rw [Mem.stackSize_killStack]
      by_cases hk : k < m.size
      · rw [ite_eq_left hk, ← H.stack k hk]
        unfold Mem.stackSize
        rw [fallbackSort.get?_set! _ _ hltM]
        by_cases e : k = sb
        · subst e; simp [H.st, hSs]
        · rw [ite_eq_right e]
      · rw [ite_eq_right hk, Mem.stackSize_of_ge (by omega)]
    · -- only `s` was stored to, and what the calls made is on the stack or dead
      rw [fallbackSort.get?_set! _ _ hltM, ite_eq_right (by omega)] at e
      exact H.dead b o hb e
  · intro fuel
    apply run_frame
    rw [show fuel + (3 * t + 6 + k0) = fuel + (3 * t + 6) + k0 by omega, hrun]
    exact hsearch fuel

end

/-- **`BZ2_blockSort` refines the Oracle's `ExactBwt.bwt`** (`blocksort.c:1031-1089`), with
`wf = s->workFactor`, for a block `w` of 1 to 900000 bytes and a `verbosity` for which nothing is
printed. The function returns, without undefined behaviour or a failed assertion, and leaves what
`Post` says: `block[(ptr[i] + nblock - 1) % nblock]` is the Oracle's last column at `i`, and
`s->origPtr` its pointer. About the callees it assumes `mainSort.Spec` and `fallbackSort.Spec`. -/
theorem BZ2_blockSort_refines (E : Env) (hmain : mainSort.Spec E (E.call "mainSort"))
    (hfb : fallbackSort.Spec E (E.call "fallbackSort")) (m : Mem) (hs : StackRoom E m 4704)
    (sb pb bb fb : Nat) (s op ob oh : Obj) (w : ByteArray) (wf : Nat) (verb : BitVec 32)
    (h : Pre E.glob m sb pb bb fb s op ob oh w wf verb) :
    ∃ k ≤ fuelBound, ∃ m', Post m sb pb bb fb s op ob oh w wf m' ∧
      ∀ fuel, (lifted E (fuel + k) (.mem sb 0)).run m = .ok ((), m') := by
  obtain ⟨k, hk, m', hp, -, hrun⟩ := blockSort_run h hs hmain hfb
  exact ⟨k, hk, m', hp, hrun⟩

/-- **End to end**: under the same preconditions, the rotations that `ptr` names are the Spec's
sorted rotations of the block, the bytes before them are the Spec's transform `Spec.Bwt.bwt`, and
`s->origPtr`, the Oracle's pointer, is a valid `origPtr` for it. -/
theorem BZ2_blockSort_correct (E : Env) (hmain : mainSort.Spec E (E.call "mainSort"))
    (hfb : fallbackSort.Spec E (E.call "fallbackSort")) (m : Mem) (hs : StackRoom E m 4704)
    (sb pb bb fb : Nat) (s op ob oh : Obj) (w : ByteArray) (wf : Nat) (verb : BitVec 32)
    (h : Pre E.glob m sb pb bb fb s op ob oh w wf verb) :
    ∃ k ≤ fuelBound, ∃ m', Post m sb pb bb fb s op ob oh w wf m' ∧
      (∀ fuel, (lifted E (fuel + k) (.mem sb 0)).run m = .ok ((), m')) ∧
      (∃ (P : Array Byte) (p : Array Nat), m'[pb]? = some { op with bytes := P } ∧
        Words 32 P 0 p ∧
        p.toList.map (rotation w.data.toList) = sortedRotations w.data.toList ∧
        p.toList.map (fun v => w.get! ((v + w.size - 1) % w.size)) =
          Bzip2.Spec.Bwt.bwt w.data.toList) ∧
      ∃ (S : Array Byte) (t : Nat), m'[sb]? = some { s with bytes := S } ∧
        decode 32 (readBytes S 48 4) = some (BitVec.ofNat 32 t) ∧ t = (ExactBwt.bwt w wf).2 ∧
        IsOrigPtr w.data.toList t := by
  obtain ⟨k, hk, m', hp, ⟨P, p1, p2⟩, hrun⟩ := blockSort_run h hs hmain hfb
  have hsort := sortsRotations_orderW wf w h.n_pos h.n_le
  obtain ⟨S, s1, -, -, s2⟩ := hp.origPtr
  refine ⟨k, hk, m', hp, hrun, ⟨P, _, p1, p2, (sorted_eq hsort).symm, ?_⟩, S, _, s1, s2, rfl,
    Bzip2.Proofs.StreamInvariance.Sort.pointsAtBlockW wf w h.n_pos h.n_le⟩
  rw [Bzip2.Spec.Bwt.bwt, sorted_eq hsort, List.map_map]
  apply List.map_congr_left
  intro v hv
  have hv' : v < w.data.toList.length := by simpa using hsort.1.mem_iff.1 hv
  rw [Function.comp, rotation_last _ _ hv', Bzip2.Proofs.Bwt.Forward.get!_eq_getElem_toList]
  simp only [Array.getElem_toList, Array.length_toList, ByteArray.size_data]
  rfl

/-- **`BZ2_blockSort` has no undefined behaviour and returns**, under the same preconditions. -/
theorem BZ2_blockSort_safe (E : Env) (hmain : mainSort.Spec E (E.call "mainSort"))
    (hfb : fallbackSort.Spec E (E.call "fallbackSort")) (m : Mem) (hs : StackRoom E m 4704)
    (sb pb bb fb : Nat) (s op ob oh : Obj) (w : ByteArray) (wf : Nat) (verb : BitVec 32)
    (h : Pre E.glob m sb pb bb fb s op ob oh w wf verb) :
    ∃ k, ∀ fuel, ∃ r m', (lifted E (fuel + k) (.mem sb 0)).run m = .ok (r, m') := by
  obtain ⟨k, -, m', -, hrun⟩ :=
    BZ2_blockSort_refines E hmain hfb m hs sb pb bb fb s op ob oh w wf verb h
  exact ⟨k, fun fuel => ⟨(), m', hrun fuel⟩⟩

end Bzip2.Bridge.Fn.BZ2_blockSort
