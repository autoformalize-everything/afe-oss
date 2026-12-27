import fn.BZ2_blockSort.MainPath

/-!
# The two calls of `fallbackSort` (`blocksort.c:1044-1045`, `:1075-1080`)

Both pass `(s->arr1, s->arr2, ftab, nblock, verb)`: for a block below 10000 bytes, and after a main
sort that spent its budget. `run_fallback` covers both: from a memory `Held` describes, the call
meets the preconditions of `fallbackSort.Spec` and leaves the Oracle's `FallbackSort.sort w` in
`ptr`, which is `arr1`.
-/

namespace Bzip2.Bridge.Fn.BZ2_blockSort

open Bzip2.Bridge
open Bzip2.Oracle.Compress
open mainSort (Words Cell)

section
variable {E : Env} {m : Mem} {sb pb bb fb : Nat} {s op ob oh : Obj} {w : ByteArray} {wf : Nat}
  {verb : BitVec 32}

/-- The memory after the entry block. -/
theorem held_push (h : Pre E.glob m sb pb bb fb s op ob oh w wf verb) (B : Array Byte) :
    Held m sb pb bb fb s op ob oh w (m.push (budObj E m B)) := by
  have old : ∀ k < m.size, (m.push (budObj E m B))[k]? = m[k]? := fun k hk => by
    rw [Array.getElem?_push_lt hk, Array.getElem?_eq_getElem hk]
  refine ⟨by simp, push_old h.s_obj, ⟨_, push_old h.p_obj, rfl⟩,
    ⟨_, push_old h.b_obj, rfl, fun _ _ => rfl⟩, ⟨_, push_old h.h_obj, rfl, fun _ hx => hx⟩,
    fun k hk _ _ _ _ => old k hk, fun k hk => ?_, fun b o hb e => .inl ?_⟩
  · unfold Mem.stackSize
    rw [old k hk]
  · rw [Array.getElem?_push] at e
    split at e
    · obtain rfl := Option.some.inj e; rfl
    · rw [Array.getElem?_eq_none (by omega)] at e
      cases e

/-- **The call of `fallbackSort`**, from either of its two blocks. -/
theorem run_fallback (h : Pre E.glob m sb pb bb fb s op ob oh w wf verb)
    (hfb : fallbackSort.Spec E (E.call "fallbackSort")) {M : Mem}
    (H : Held m sb pb bb fb s op ob oh w M) (hroom : StackRoom E M 2912)
    (hin : ∀ o, M[fb]? = some o → ∀ x, 4 * (2 + w.size / 32) ≤ x →
      x < 4 * ((w.size + 63) / 32 + 1) → (o.bytes[x]!).bits ≠ none) :
    ∃ M', Held m sb pb bb fb s op ob oh w M' ∧ Holds pb op (FallbackSort.sort w) M' ∧
      (∀ fuel, (Step.run (step E) (fuel + 1) (.bb16 (.mem sb 0) (.mem pb 0) (.mem fb 0)
          (BitVec.ofNat 32 w.size) verb)).run M =
        (Step.run (step E) fuel (.bb71 (.mem sb 0) (.mem pb 0))).run M') ∧
      ∀ fuel, (Step.run (step E) (fuel + 1) (.bb65 (.mem sb 0) (.mem pb 0) (.mem fb 0)
          (BitVec.ofNat 32 w.size) verb)).run M =
        (Step.run (step E) fuel (.bb71 (.mem sb 0) (.mem pb 0))).run M' := by
  obtain ⟨P, p1, p2⟩ := H.ptr
  obtain ⟨K, k1, k2, k3⟩ := H.block
  obtain ⟨F, f1, f2, f3⟩ := H.ftab
  have hsz := H.size
  have hn := h.n_le
  have hps := h.p_size
  have hbs := h.b_size
  have hfs := h.h_size
  have hss := h.s_size
  have hlts := fallbackSimpleSort.lt_size_of_get? h.s_obj
  have hbytes := mainSort.words8_byte h.b_bytes
  have A : fallbackSort.Args M pb bb fb { op with bytes := P } { ob with bytes := K }
      { oh with bytes := F } w.size :=
    { f_obj := p1
      f_live := h.p_live
      f_writable := h.p_writable
      f_size := by show 4 * w.size ≤ P.size; omega
      e_obj := k1
      e_live := h.b_live
      e_writable := h.b_writable
      e_size := by show 4 * w.size ≤ K.size; omega
      h_obj := f1
      h_live := h.h_live
      h_writable := h.h_writable
      h_size := by show _ ≤ F.size; omega
      ne_ef := h.pb_ne_bb.symm
      ne_hf := h.pb_ne_fb.symm
      ne_he := h.bb_ne_fb.symm
      N_lt := by omega }
  have W : fallbackSort.Block { ob with bytes := K } w.size w :=
    ⟨rfl, fun j hj => (k3 j hj).trans (hbytes j hj)⟩
  have I : fallbackSort.Input { ob with bytes := K } { oh with bytes := F } w.size :=
    ⟨fun j hj => ⟨(w.get! j).toBitVec, by
      rw [fallbackSort.readBytes_one (by show j < K.size; omega), W.2 j hj]⟩, hin _ f1⟩
  obtain ⟨M', L, hw, hrun⟩ := hfb M pb bb fb _ _ _ w.size verb hroom A I h.quiet.lt_four
  obtain ⟨⟨P', w1, w2⟩, K', e1, e2⟩ := hw w W
  obtain ⟨P2, v1, v2, -⟩ := L.fmap
  obtain ⟨K2, u1, u2, -⟩ := L.eclass
  obtain ⟨F', g1, g2, g3⟩ := L.bhtab
  obtain rfl : P' = P2 := congrArg Obj.bytes (Option.some.inj (w1.symm.trans v1))
  obtain rfl : K' = K2 := congrArg Obj.bytes (Option.some.inj (e1.symm.trans u1))
  have hsort : (FallbackSort.sort w).size = w.size := by
    have := (Bzip2.Proofs.Compress.Fallback.Sort.fallbackSortSorts w h.n_pos).1.length_eq
    simpa using this
  have v2' : P'.size = P.size := v2
  have g2' : F'.size = F.size := g2
  have u2' : K'.size = K.size := u2
  refine ⟨M', ⟨by have := L.same.1; omega, ?_, ⟨P', w1, by omega⟩,
    ⟨K', e1, by omega, fun k hk => (e2 k hk).trans (hbytes k hk).symm⟩,
    ⟨F', g1, by omega, fun x hx => g3 x (f3 x hx)⟩, fun k hk e1 e2 e3 e4 => ?_, fun k hk => ?_,
    fun b o hb e => ?_⟩, ⟨P', w1, by omega, fun j hj => ?_⟩, ?_⟩
  · rw [L.other sb (by omega) h.sb_ne_pb h.sb_ne_bb h.sb_ne_fb]; exact H.st
  · rw [L.other k (by omega) e2 e3 e4]; exact H.other k hk e1 e2 e3 e4
  · rw [L.same.2 k]; exact H.stack k hk
  · -- an object `fallbackSort` found is as it was, and one it made is dead
    by_cases hbM : b < M.size
    · have := fallbackSimpleSort.lt_size_of_get? h.p_obj
      have := fallbackSimpleSort.lt_size_of_get? h.b_obj
      have := fallbackSimpleSort.lt_size_of_get? h.h_obj
      rw [L.other b hbM (by omega) (by omega) (by omega)] at e
      exact H.dead b o hb e
    · exact .inr (L.dead b o (by omega) e)
  · unfold Cell
    rw [show 0 + 32 / 8 * j = 4 * j by omega]
    exact w2 j (by omega)
  · have g (o : Int) (h0 : 0 ≤ o) (h1 : o ≤ 660) := run_gep (o := 0) (ds := [o]) H.st h.s_live
      (by simp [inbounds]; omega)
    have e24 := run_loadPtr (o := 24) (align := 8) (p := .mem pb 0) H.st h.s_live (by omega)
      (by omega) (by omega)
      (by rw [show (24 : Int).toNat = 24 from rfl, h.f_arr1]
          exact BZ2_bz__AssertH__fail.decodePtr_encodePtr _)
    have e32 := run_loadPtr (o := 32) (align := 8) (p := .mem bb 0) H.st h.s_live (by omega)
      (by omega) (by omega)
      (by rw [show (32 : Int).toNat = 32 from rfl, h.f_arr2]
          exact BZ2_bz__AssertH__fail.decodePtr_encodePtr _)
    constructor <;> intro fuel <;> rw [run_step_succ] <;>
      simp only [step, bb16, bb65, run_bind, g 24 (by omega) (by omega),
        g 32 (by omega) (by omega), List.sum_cons, List.sum_nil, add_zero, zero_add, e24, e32,
        hrun, run_pure]

end

end Bzip2.Bridge.Fn.BZ2_blockSort
