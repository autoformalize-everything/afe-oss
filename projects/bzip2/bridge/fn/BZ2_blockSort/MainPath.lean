import fn.BZ2_blockSort.State

/-!
# `BZ2_blockSort` up to the return of `mainSort`, and its search (`blocksort.c:1033-1088`)

* `run_entry`: the entry block, up to the branch on `nblock < 10000` (`blocksort.c:1033-1044`).
* `run_main`: for a block of 10000 bytes or more, the budget, `quadrant` and the call of `mainSort`
  (`blocksort.c:1052-1068`), which meets the preconditions of `mainSort.Spec` (`atCall_call`).
* `held_main`: what the call leaves, in the terms of `Held`.
* `run_budget`: the test of the budget (`blocksort.c:1075`), for both outcomes.
* `run_search`: the search and the final assertion (`blocksort.c:1083-1088`), from any memory with a
  0 in `ptr`.
-/

namespace Bzip2.Bridge.Fn.BZ2_blockSort

open Bzip2.Bridge
open Bzip2.Oracle.Compress
open mainSort (Words Cell Outside Args Objs toInt_ofNat32 slt_ofNat32)
open private gaps from Bzip2.Oracle.Compress.MainSort

/-- Where `quadrant` starts: `i = nblock + 34`, made even (`blocksort.c:1052-1054`). -/
def quadOff (n : Nat) : Nat := if (n + 34) % 2 = 1 then n + 34 + 1 else n + 34

theorem quadOff_facts (n : Nat) :
    n + 34 ≤ quadOff n ∧ quadOff n ≤ n + 35 ∧ quadOff n % 2 = 0 := by
  unfold quadOff; split <;> omega

/-- `budgetInit` (`blocksort.c:1063-1065`). -/
def budgetInit (w : ByteArray) (wf : Nat) : Nat := w.size * MainSort.budgetPerByte wf

theorem budgetPerByte_le (wf : Nat) : MainSort.budgetPerByte wf ≤ 33 := by
  unfold MainSort.budgetPerByte; omega

theorem run_add_ofNat32 (a b : Nat) (M : Mem) (h : a + b < 2 ^ 31) :
    (add true false (Bits.ofBitVec (BitVec.ofNat 32 a)) (Bits.ofBitVec (BitVec.ofNat 32 b))).run M =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (a + b)), M) := by
  rw [run_add_nsw, BitVec.ofNat_add]
  rw [BitVec.saddOverflow, toInt_ofNat32 a (by omega), toInt_ofNat32 b (by omega)]
  simp; omega

theorem sext_ofNat32 (j : Nat) (hj : j < 2 ^ 31) :
    ((BitVec.ofNat 32 j).signExtend 64).toInt = (j : Int) := by
  rw [BitVec.toInt_signExtend_of_le (by omega), toInt_ofNat32 j hj]

/-- `i & 1`, compared with 0. -/
theorem odd_test (n : Nat) :
    (BitVec.ofNat 32 n &&& 1 != 0) = decide (n % 2 = 1) := by
  have h : (BitVec.ofNat 32 n &&& (1 : BitVec 32)).toNat = n % 2 := by
    rw [BitVec.toNat_and]
    show BitVec.toNat (BitVec.ofNat 32 n) &&& 1 = _
    rw [Nat.and_one_is_mod, BitVec.toNat_ofNat]; omega
  rcases Nat.mod_two_eq_zero_or_one n with e | e
  · have : BitVec.ofNat 32 n &&& (1 : BitVec 32) = 0 := BitVec.eq_of_toNat_eq (by rw [h, e]; rfl)
    rw [this, e]; rfl
  · have : BitVec.ofNat 32 n &&& (1 : BitVec 32) ≠ 0 := by
      intro hc; rw [hc, e] at h; exact absurd h (by decide)
    simpa [e] using this

/-- `wfact` clamped to `1 .. 100` (`blocksort.c:1063-1064`). -/
theorem clamp (wf : Nat) (h : wf < 2 ^ 31) :
    (if BitVec.slt (100 : BitVec 32) (if BitVec.slt (BitVec.ofNat 32 wf) (1 : BitVec 32) then 1
        else BitVec.ofNat 32 wf) then (100 : BitVec 32)
      else (if BitVec.slt (BitVec.ofNat 32 wf) (1 : BitVec 32) then 1 else BitVec.ofNat 32 wf)) =
      BitVec.ofNat 32 (min (max wf 1) 100) := by
  have e1 : BitVec.slt (BitVec.ofNat 32 wf) (1 : BitVec 32) = decide (wf < 1) :=
    slt_ofNat32 wf 1 h (by omega)
  rw [e1]
  by_cases h1 : wf < 1
  · obtain rfl : wf = 0 := by omega
    decide
  · have e2 : BitVec.slt (100 : BitVec 32) (BitVec.ofNat 32 wf) = decide (100 < wf) :=
      slt_ofNat32 100 wf (by omega) h
    simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, e2, decide_eq_true_eq]
    split
    · rw [show min (max wf 1) 100 = 100 by omega]; rfl
    · rw [show min (max wf 1) 100 = wf by omega]

theorem run_sdiv3 (c : Nat) (M : Mem) (hc : c < 100) :
    (sdiv (Bits.ofBitVec (BitVec.ofNat 32 c)) (Bits.ofBitVec (3 : BitVec 32))).run M =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (c / 3)), M) := by
  rw [run_sdiv (by decide) (by rintro ⟨-, h⟩; exact absurd h (by decide))]
  congr 3
  have : ∀ c < 100, (BitVec.ofNat 32 c).sdiv 3 = BitVec.ofNat 32 (c / 3) := by decide
  exact this c hc

section
variable {E : Env} {m : Mem} {sb pb bb fb : Nat} {s op ob oh : Obj} {w : ByteArray} {wf : Nat}
  {verb : BitVec 32}

/-- The local `budget` (`blocksort.c:1040`) holding the bytes `B`. -/
def budObj (E : Env) (m : Mem) (B : Array Byte) : Obj :=
  { bytes := B, kind := .stack, addr := some (E.stackPlace m 4) }

/-- The bytes of `budget` at the call of `mainSort`. -/
def budBytes (w : ByteArray) (wf : Nat) : Array Byte :=
  writeBytes (Array.replicate 4 .undef) 0 (encode 32 (BitVec.ofNat 32 (budgetInit w wf)))

/-- The memory at the call of `mainSort` (`blocksort.c:1068`). -/
def atCall (E : Env) (m : Mem) (w : ByteArray) (wf : Nat) : Mem :=
  m.push (budObj E m (budBytes w wf))

/-- The arguments of `mainSort`. -/
def callA (m : Mem) (pb bb fb : Nat) (w : ByteArray) : Args :=
  { pb := pb, bb := bb, qo := quadOff w.size, fb := fb, kb := m.size }

def callO (E : Env) (m : Mem) (op ob oh : Obj) (w : ByteArray) (wf : Nat) : Objs :=
  { ptr := op, block := ob, ftab := oh, budget := budObj E m (budBytes w wf) }

theorem push_old {o : Obj} {k : Nat} {x : Obj} (h : m[k]? = some x) :
    (m.push o)[k]? = some x := by
  have hk := fallbackSimpleSort.lt_size_of_get? h
  rw [Array.getElem?_push_lt hk, ← h, Array.getElem?_eq_getElem hk]

theorem atCall_call (h : Pre E.glob m sb pb bb fb s op ob oh w wf verb) (hn : 10000 ≤ w.size) :
    mainSort.Call E.glob (atCall E m w wf) (callA m pb bb fb w) (callO E m op ob oh w wf) w wf := by
  have hp := fallbackSimpleSort.lt_size_of_get? h.p_obj
  have hb := fallbackSimpleSort.lt_size_of_get? h.b_obj
  have hf := fallbackSimpleSort.lt_size_of_get? h.h_obj
  obtain ⟨q1, q2, q3⟩ := quadOff_facts w.size
  have hbs := h.b_size
  obtain ⟨kg, obg, g1, g2, g3, g4, g5, g6, g7, g8⟩ := h.incs
  have hg := fallbackSimpleSort.lt_size_of_get? g2
  exact
    { n_ge := hn
      n_le := h.n_le
      ptr_obj := push_old h.p_obj
      ptr_live := h.p_live
      ptr_writable := h.p_writable
      ptr_size := h.p_size
      block_obj := push_old h.b_obj
      block_live := h.b_live
      block_writable := h.b_writable
      block_bytes := h.b_bytes
      quad_after := q1
      quad_align := q3
      quad_size := by show quadOff w.size + 2 * (w.size + 34) ≤ ob.bytes.size; omega
      ftab_obj := push_old h.h_obj
      ftab_live := h.h_live
      ftab_writable := h.h_writable
      ftab_size := h.h_size
      budget_obj := by show (m.push _)[m.size]? = _; rw [Array.getElem?_push_size]; rfl
      budget_live := rfl
      budget_writable := rfl
      budget_size := by
        show 4 ≤ (budBytes w wf).size
        rw [budBytes, mainSort.writeBytes_size]; simp
      budget_bytes := by
        show readBytes (budBytes w wf) 0 4 = _
        exact mainSort.readBytes_writeBytes_same _ 0 _ (by simp [encode])
      pb_ne_bb := h.pb_ne_bb
      pb_ne_fb := h.pb_ne_fb
      pb_ne_kb := by show pb ≠ m.size; omega
      bb_ne_fb := h.bb_ne_fb
      bb_ne_kb := by show bb ≠ m.size; omega
      fb_ne_kb := by show fb ≠ m.size; omega
      incs := ⟨kg, obg, g1, push_old g2, g3, g4, g5, g6, g7, g8, by show m.size ≠ kg; omega⟩ }

theorem atCall_room (hs : StackRoom E m 4704) : StackRoom E (atCall E m w wf) 4688 := by
  unfold StackRoom at *
  have hsz : (budObj E m (budBytes w wf)).bytes.size = 4 := by
    show (budBytes w wf).size = 4
    rw [budBytes, mainSort.writeBytes_size]; simp
  rw [atCall, Mem.stackUse_push_stack _ _ rfl rfl, hsz, show Mem.reserve 4 = 16 from rfl]
  omega

/-- The entry block, with the branch on `nblock < 10000` (`blocksort.c:1033-1044`). -/
theorem run_entry (h : Pre E.glob m sb pb bb fb s op ob oh w wf verb)
    (hs : StackRoom E m 4704) (fuel : Nat) :
    (Step.run (step E) (fuel + 1) (.bb (.mem sb 0))).run m =
      (Step.run (step E) fuel (if w.size < 10000 then
          .bb16 (.mem sb 0) (.mem pb 0) (.mem fb 0) (BitVec.ofNat 32 w.size) verb
        else .bb21 (.mem sb 0) (.mem m.size 0) (.mem pb 0) (.mem bb 0) (.mem fb 0)
          (BitVec.ofNat 32 w.size) verb (BitVec.ofNat 32 wf))).run
        (m.push (budObj E m (Array.replicate 4 .undef))) := by
  have hz := h.s_size
  have hn' := h.n_le
  have hroom : Mem.stackUse m + Mem.reserve 4 ≤ E.stack := by
    unfold StackRoom at hs; rw [show Mem.reserve 4 = 16 from rfl]; omega
  have hso : (m.push (budObj E m (Array.replicate 4 .undef)))[sb]? = some s := push_old h.s_obj
  rw [run_step_succ]
  have hal : (alloca E 4).run m =
      .ok (.mem m.size 0, m.push (budObj E m (Array.replicate 4 .undef))) := run_alloca E 4 m hroom
  simp only [step, BZ2_blockSort.bb, run_bind, hal]
  have g (o : Int) (h0 : 0 ≤ o) (h1 : o ≤ 660) := run_gep (o := 0) (ds := [o]) hso h.s_live
    (by simp [inbounds]; omega)
  have lp (o : Nat) (p : Ptr) (h1 : o + 8 ≤ 660) (h2 : (o : Int) % 8 = 0)
      (hr : readBytes s.bytes o 8 = encodePtr p) :=
    run_loadPtr (o := (o : Int)) (align := 8) hso h.s_live (by omega) (by omega) h2
      (by rw [Int.toNat_natCast, hr]; exact BZ2_bz__AssertH__fail.decodePtr_encodePtr p)
  have l8 (o : Nat) (v : BitVec 32) (a : Nat) (h1 : o + 4 ≤ 660) (h2 : (o : Int) % a = 0)
      (hr : decode 32 (readBytes s.bytes o 4) = some v) :=
    run_load (w := 32) (o := (o : Int)) (align := a) hso h.s_live (by omega) (by omega) h2
      (by rw [Int.toNat_natCast]; exact hr)
  have hlt : BitVec.slt (BitVec.ofNat 32 w.size) (10000 : BitVec 32) = decide (w.size < 10000) :=
    slt_ofNat32 w.size 10000 (by omega) (by omega)
  have e56 := lp 56 _ (by omega) (by omega) h.f_ptr
  have e64 := lp 64 _ (by omega) (by omega) h.f_block
  have e40 := lp 40 _ (by omega) (by omega) h.f_ftab
  have e108 := l8 108 _ 4 (by omega) (by omega) h.f_nblock
  have e656 := l8 656 _ 8 (by omega) (by omega) h.f_verb
  have e88 := l8 88 _ 8 (by omega) (by omega) h.f_wf
  norm_cast at e56 e64 e40 e108 e656 e88
  simp only [g 56 (by omega) (by omega), g 64 (by omega) (by omega), g 40 (by omega) (by omega),
    g 108 (by omega) (by omega), g 656 (by omega) (by omega), g 88 (by omega) (by omega),
    List.sum_cons, List.sum_nil, add_zero, zero_add, e56, e64, e40, e108, e656, e88,
    bits_simp, Bits.run_branch, hlt]
  by_cases hc : w.size < 10000
  · simp only [hc, decide_true, ↓reduceIte, run_pure]
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]

/-- `mainSort`'s call, with the budget and `quadrant` worked out (`blocksort.c:1052-1068`), and the
test `verb >= 3` (`blocksort.c:1069`). -/
theorem run_main (h : Pre E.glob m sb pb bb fb s op ob oh w wf verb) (hn : 10000 ≤ w.size)
    (hs : StackRoom E m 4704) (hmain : mainSort.Spec E (E.call "mainSort")) :
    ∃ m3, mainSort.Returned E (atCall E m w wf) (callA m pb bb fb w) (callO E m op ob oh w wf) w wf
        (MainSort.sort? w wf) m3 ∧
      ∀ fuel, (Step.run (step E) (fuel + 1) (.bb21 (.mem sb 0) (.mem m.size 0) (.mem pb 0)
          (.mem bb 0) (.mem fb 0) (BitVec.ofNat 32 w.size) verb (BitVec.ofNat 32 wf))).run
          (m.push (budObj E m (Array.replicate 4 .undef))) =
        (Step.run (step E) fuel (.bb57 (.mem sb 0) (.mem m.size 0) (.mem pb 0) (.mem fb 0)
          (BitVec.ofNat 32 w.size) verb)).run m3 := by
  have hn' := h.n_le
  have hbs := h.b_size
  have hv := h.quiet.lt_three hn
  obtain ⟨q1, q2, q3⟩ := quadOff_facts w.size
  have hC := atCall_call h hn
  obtain ⟨r, m3, hrun, hpost⟩ := hmain (mainSort.callArgs (callA m pb bb fb w) w verb) _
    (atCall_room hs) ⟨_, _, w, wf, verb, rfl, by omega, hC⟩
  obtain ⟨rfl, hret⟩ := hpost _ _ w wf verb rfl (by omega) hC
  refine ⟨m3, hret, fun fuel => ?_⟩
  have hbo : (m.push (budObj E m (Array.replicate 4 .undef)))[bb]? = some ob := push_old h.b_obj
  have hko : (m.push (budObj E m (Array.replicate 4 .undef)))[m.size]? =
      some (budObj E m (Array.replicate 4 .undef)) := by
    rw [Array.getElem?_push_size]
  have hst := run_store (v := BitVec.ofNat 32 (budgetInit w wf)) (o := 0) (align := 4) hko rfl rfl
    (by omega)
    (by show (0 : Int) + (32 / 8 : Nat) ≤ ((Array.replicate 4 Byte.undef).size : Int); simp)
    (by omega)
  have hset : (m.push (budObj E m (Array.replicate 4 .undef))).set! m.size
      { budObj E m (Array.replicate 4 .undef) with
        bytes := writeBytes (budObj E m (Array.replicate 4 .undef)).bytes (0 : Int).toNat
          (encode 32 (BitVec.ofNat 32 (budgetInit w wf))) } = atCall E m w wf := by
    apply Array.ext_getElem?
    intro i
    rw [fallbackSort.get?_set! _ _ (by simp), atCall, Array.getElem?_push, Array.getElem?_push]
    by_cases hi : i = m.size
    · subst hi; simp [budObj, budBytes]
    · simp [hi]
  rw [hset] at hst
  have hb := budgetPerByte_le wf
  have hbud : w.size * MainSort.budgetPerByte wf < 2 ^ 31 := by
    have := Nat.mul_le_mul hn' hb; omega
  have hsel : (if decide ((w.size + 34) % 2 = 1) = true then BitVec.ofNat 32 (w.size + 34 + 1)
      else BitVec.ofNat 32 (w.size + 34)) = BitVec.ofNat 32 (quadOff w.size) := by
    unfold quadOff
    by_cases e : (w.size + 34) % 2 = 1 <;> simp [e]
  have hgep := run_gep (o := 0) (ds := [(quadOff w.size : Int)]) hbo h.b_live
    (by simp [inbounds]; omega)
  have h3 : BitVec.sle (3 : BitVec 32) verb = false := by
    rw [BitVec.sle, show (3 : BitVec 32).toInt = 3 from rfl]; simpa using hv
  rw [run_step_succ]
  simp only [step, bb21, run_bind]
  rw [show (34 : BitVec 32) = BitVec.ofNat 32 34 from rfl,
    run_add_ofNat32 _ _ _ (by omega)]
  simp only [bits_simp]
  rw [show (Bits.ofBitVec (1 : BitVec 32)) = Bits.ofBitVec (BitVec.ofNat 32 1) from rfl,
    run_add_ofNat32 _ _ _ (by omega)]
  simp only [show BitVec.ofNat 32 1 = (1 : BitVec 32) from rfl, odd_test, Bits.run_select, hsel,
    bits_simp, Bits.run_index, sext_ofNat32 _ (show quadOff w.size < 2 ^ 31 by omega), hgep,
    List.sum_cons, List.sum_nil, add_zero, zero_add, clamp wf h.wf_lt]
  rw [show (Bits.ofBitVec (1 : BitVec 32)) = Bits.ofBitVec (BitVec.ofNat 32 1) from rfl,
    fallbackSort.run_sub_ofNat32 _ _ _ (by omega) (by omega)]
  simp only [run_sdiv3 (min (max wf 1) 100 - 1) _ (by omega)]
  rw [fallbackSort.run_mul_ofNat32 w.size ((min (max wf 1) 100 - 1) / 3) _ (by omega) (by omega)
    hbud]
  have hrun' := hrun
  simp only [mainSort.callArgs, callA] at hrun'
  simp only [show w.size * ((min (max wf 1) 100 - 1) / 3) = budgetInit w wf from rfl, hst, hrun',
    h3, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]

/-- **The search and the final assertion** (`blocksort.c:1083-1088`), from any memory in which
`s->nblock` is `n` and `ptr[t]` is the first zero word, `t < n`. -/
theorem run_search {M : Mem} {S o : Obj} {n t : Nat} (hso : M[sb]? = some S)
    (hsl : S.live = true) (hsw : S.writable = true) (hsz : 112 ≤ S.bytes.size)
    (hnb : decode 32 (readBytes S.bytes 108 4) = some (BitVec.ofNat 32 n))
    (hpo : M[pb]? = some o) (hpl : o.live = true) (hps : 4 * n ≤ o.bytes.size) (hne : sb ≠ pb)
    (hnt : t < n) (hn : n < 2 ^ 31)
    (hz : decode 32 (readBytes o.bytes (4 * t) 4) = some (0 : BitVec 32))
    (hbefore : ∀ j < t, ∃ v : BitVec 32,
      decode 32 (readBytes o.bytes (4 * j) 4) = some v ∧ v ≠ 0) :
    ∃ S', S' = writeBytes (writeBytes S.bytes 48 (encode 32 (BitVec.ofInt 32 (-1)))) 48
        (encode 32 (BitVec.ofNat 32 t)) ∧
      ∀ fuel, (Step.run (step E) (fuel + (3 * t + 6)) (.bb71 (.mem sb 0) (.mem pb 0))).run M =
        .ok ((), M.set! sb { S with bytes := S' }) := by
  refine ⟨_, rfl, fun fuel => ?_⟩
  have hlt := fallbackSimpleSort.lt_size_of_get? hso
  let B1 := writeBytes S.bytes 48 (encode 32 (BitVec.ofInt 32 (-1)))
  let M1 := M.set! sb { S with bytes := B1 }
  have hB1 : B1.size = S.bytes.size := mainSort.writeBytes_size _ _ _
  have h1 : M1[sb]? = some { S with bytes := B1 } := by
    rw [fallbackSort.get?_set! _ _ hlt, ite_eq_left rfl]
  have h1p : M1[pb]? = some o := by
    rw [fallbackSort.get?_set! _ _ hlt, ite_eq_right (Ne.symm hne)]; exact hpo
  have st1 := run_store (v := BitVec.ofInt 32 (-1)) (o := 48) (align := 8) hso hsl hsw (by omega)
    (by omega) (by omega)
  have st2 := run_store (v := BitVec.ofNat 32 t) (o := 48) (align := 8) h1 hsl hsw (by omega)
    (by show (48 : Int) + (32 / 8 : Nat) ≤ B1.size; omega) (by omega)
  have g1 := run_gep (o := 0) (ds := [48]) hso hsl (by simp [inbounds]; omega)
  have g2 := run_gep (o := 0) (ds := [48]) h1 hsl
    (by show inbounds B1.size 0 [48] = true; simp [inbounds]; omega)
  rw [show fuel + (3 * t + 6) = (fuel + 3 + (3 * t + 2)) + 1 by omega, run_step_succ]
  simp only [step, bb71, run_bind, g1, List.sum_cons, List.sum_nil, add_zero, zero_add, st1,
    run_pure]
  have hs := search_reaches_zero E M1 sb pb n t { S with bytes := B1 } o h1 hsl
    (by show 112 ≤ B1.size; omega)
    (by
      show decode 32 (readBytes B1 108 4) = _
      rw [mainSort.readBytes_writeBytes_disjoint _ _ _ _ _ (by simp [encode])]
      exact hnb)
    h1p hpl hps hnt hn hz hbefore t 0 (by omega) (fuel + 3)
  refine Eq.trans hs ?_
  rw [run_step_succ]
  simp only [step, bb82, run_bind, g2, List.sum_cons, List.sum_nil, add_zero, zero_add, st2,
    run_pure]
  have hM : M1.set! sb { ({ S with bytes := B1 } : Obj) with
        bytes := writeBytes B1 (48 : Int).toNat (encode 32 (BitVec.ofNat 32 t)) } =
      M.set! sb { S with bytes := writeBytes B1 48 (encode 32 (BitVec.ofNat 32 t)) } := by
    apply Array.ext_getElem?
    intro i
    rw [fallbackSort.get?_set! _ _ (by simpa [M1] using hlt), fallbackSort.get?_set! _ _ hlt,
      fallbackSort.get?_set! _ _ hlt]
    split <;> rfl
  refine Eq.trans (congrArg _ hM) ?_
  have hB2 : (writeBytes B1 48 (encode 32 (BitVec.ofNat 32 t))).size = S.bytes.size := by
    rw [mainSort.writeBytes_size]; exact hB1
  have hd : decode 32 (readBytes (writeBytes B1 48 (encode 32 (BitVec.ofNat 32 t))) 48 4) =
      some (BitVec.ofNat 32 t) := by
    have hrw := mainSort.readBytes_writeBytes_same B1 48 (encode 32 (BitVec.ofNat 32 t))
      (by simp [encode]; omega)
    rw [show (encode 32 (BitVec.ofNat 32 t)).length = 4 by simp [encode]] at hrw
    rw [hrw]; exact fallbackSimpleSort.decode_encode32 _
  have hne' : BitVec.ofNat 32 t ≠ BitVec.ofInt 32 (-1) := by
    intro hc
    have := congrArg BitVec.toInt hc
    rw [toInt_ofNat32 t (by omega), show (BitVec.ofInt 32 (-1)).toInt = -1 from rfl] at this
    omega
  change _ = Except.ok ((), M.set! sb { S with
    bytes := writeBytes B1 48 (encode 32 (BitVec.ofNat 32 t)) })
  generalize writeBytes B1 48 (encode 32 (BitVec.ofNat 32 t)) = B2 at hB2 hd ⊢
  exact search_tail_returns E _ sb { S with bytes := B2 } (BitVec.ofNat 32 t)
    ((fallbackSort.get?_set! _ _ hlt).trans (ite_eq_left rfl)) hsl
    (by show 52 ≤ B2.size; omega) hd hne' fuel

/-- A store to an object's bytes leaves every object's kind. -/
theorem upd_kind (M : Mem) (i b : Nat) (B : Array Byte) :
    (mainSort.upd M i B)[b]?.map Obj.kind = M[b]?.map Obj.kind := by
  rw [mainSort.upd_getElem?]
  split
  · cases M[b]? <;> rfl
  · rfl

/-- Every object that `mainSort` added to the memory is dead when it returns: its four local arrays
die with its frame, and those of `mainQSort3` are dead already. -/
theorem returned_dead {E : Env} {m m' : Mem} {A : mainSort.Args} {O : mainSort.Objs}
    {r : Option (Array Nat)} (hret : mainSort.Returned E m A O w wf r m') :
    ∀ (b : Nat) (o : Obj), m.size ≤ b → m'[b]? = some o → o.live = false := by
  obtain ⟨X, dead, hdead, rfl, -⟩ := hret.memory
  refine fallbackSort.killStack_dead _ _ fun b o hb e => ?_
  rw [Array.getElem?_append] at e
  split at e
  · have kind : (mainSort.mem E m A X)[b]?.map Obj.kind = (mainSort.allocs E m)[b]?.map Obj.kind :=
      by simp only [mainSort.mem, upd_kind]
    rw [e] at kind
    obtain ⟨o', e', hk⟩ := Option.map_eq_some_iff.1 kind.symm
    refine .inl (hk.symm.trans ?_)
    simp only [mainSort.allocs, Array.getElem?_push, Array.size_push] at e'
    repeat' split at e'
    all_goals first
      | (obtain rfl := Option.some.inj e'; rfl)
      | (rw [Array.getElem?_eq_none hb] at e'; cases e')
  · exact .inr (hdead o (Array.mem_of_getElem? e)).2

/-- What the call of `mainSort` leaves, whatever its outcome. -/
theorem held_main (h : Pre E.glob m sb pb bb fb s op ob oh w wf verb) {r : Option (Array Nat)}
    {m3 : Mem} (hret : mainSort.Returned E (atCall E m w wf) (callA m pb bb fb w)
      (callO E m op ob oh w wf) w wf r m3) :
    Held m sb pb bb fb s op ob oh w m3 ∧
      ∀ o, m3[fb]? = some o → ∀ x < 4 * 65537, (o.bytes[x]!).bits ≠ none := by
  have hlts := fallbackSimpleSort.lt_size_of_get? h.s_obj
  have hsz' : (atCall E m w wf).size = m.size + 1 := by simp [atCall]
  have hsize := hret.same.1
  have old : ∀ k < m.size, (atCall E m w wf)[k]? = m[k]? := fun k hk => by
    rw [atCall, Array.getElem?_push_lt hk, Array.getElem?_eq_getElem hk]
  have hoth : ∀ k < m.size, k ≠ pb → k ≠ bb → k ≠ fb → m3[k]? = m[k]? := by
    intro k hk e1 e2 e3
    rw [hret.other k (by omega) e1 e2 e3 (by show k ≠ m.size; omega), old k hk]
  obtain ⟨P, q, p1, p2, -⟩ := hret.ptr
  obtain ⟨K, k1, k2, k3, -⟩ := hret.block
  obtain ⟨F, t, f1, f2, f3, f4⟩ := hret.ftab
  have hF : ∀ x < 4 * 65537, (F[x]!).bits ≠ none := fun x hx => by
    obtain ⟨b, hb⟩ := mainSort.words32_byte f4 (x := x) (by omega)
    rw [hb]; exact fun e => by cases e
  refine ⟨⟨by omega, ?_, ⟨P, p1, p2.1⟩, ⟨K, k1, k2, k3⟩, ⟨F, f1, f2.1, fun x hx => ?_⟩,
    fun k hk _ e1 e2 e3 => hoth k hk e1 e2 e3, fun k hk => ?_, fun b o hb e => ?_⟩, fun o ho => ?_⟩
  · rw [hoth sb hlts h.sb_ne_pb h.sb_ne_bb h.sb_ne_fb]; exact h.s_obj
  · by_cases e : x < 4 * 65537
    · exact hF x e
    · rw [f2.2 x (by omega)]; exact hx
  · rw [hret.same.2 k]
    unfold Mem.stackSize
    rw [old k hk]
  · -- `budget`, the object `m.size`, is on the stack; what `mainSort` added is dead
    by_cases hbs : b = m.size
    · obtain ⟨B, -, b1, -⟩ := hret.budget
      subst hbs
      obtain rfl := Option.some.inj (e.symm.trans b1)
      exact .inl rfl
    · exact .inr (returned_dead hret b o (by omega) e)
  · have e : o = { oh with bytes := F } := Option.some.inj (ho.symm.trans f1)
    subst e; exact hF

/-- The test `budget < 0` (`blocksort.c:1075`): the Oracle's `sort?` gave up or not. -/
theorem run_budget {r : Option (Array Nat)} {m3 : Mem}
    (hret : mainSort.Returned E (atCall E m w wf) (callA m pb bb fb w)
      (callO E m op ob oh w wf) w wf r m3) (fuel : Nat) :
    (Step.run (step E) (fuel + 1) (.bb57 (.mem sb 0) (.mem m.size 0) (.mem pb 0)
        (.mem fb 0) (BitVec.ofNat 32 w.size) verb)).run m3 =
      (Step.run (step E) fuel (if r = none then
          .bb60 (.mem sb 0) (.mem pb 0) (.mem fb 0) (BitVec.ofNat 32 w.size) verb
        else .bb71 (.mem sb 0) (.mem pb 0))).run m3 := by
  obtain ⟨B, b, b1, b2, b3, b4, b5, b6⟩ := hret.budget
  have hBs : B.size = 4 := by
    rw [b2.1]; show (budBytes w wf).size = 4
    rw [budBytes, mainSort.writeBytes_size]; simp
  have hl : (load 32 (.mem m.size 0) 4).run m3 = .ok (Bits.ofBitVec (BitVec.ofInt 32 b), m3) :=
    run_load (w := 32) (v := BitVec.ofInt 32 b) (o := 0) (align := 4) b1 rfl (by omega)
      (by show (0 : Int) + (32 / 8 : Nat) ≤ (B.size : Int); omega) (by omega)
      (by show decode 32 (readBytes B 0 4) = _
          rw [b3]; exact fallbackSimpleSort.decode_encode32 _)
  have hc : BitVec.slt (BitVec.ofInt 32 b) (0 : BitVec 32) = decide (r = none) := by
    rw [BitVec.slt, fallbackSimpleSort.toInt_ofInt32 b b4 b5]
    exact decide_eq_decide.2 b6
  rw [run_step_succ]
  simp only [step, bb57, run_bind, hl, bits_simp, Bits.run_branch, hc]
  by_cases hr : r = none
  · simp only [hr, decide_true, ↓reduceIte, run_pure]
  · simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]

end

end Bzip2.Bridge.Fn.BZ2_blockSort
