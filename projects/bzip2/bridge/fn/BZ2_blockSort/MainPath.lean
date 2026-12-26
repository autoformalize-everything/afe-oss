import fn.BZ2_blockSort.Search
import fn.mainSort.Proof
import fn.fallbackSort.Setup
import fn.fallbackSort.Loop
import fn.BZ2_bz__AssertH__fail.Proof

/-!
# `BZ2_blockSort` when the main sort finishes (`blocksort.c:1046-1088`)

For a block of 10000 bytes or more on which the Oracle's `sort? w wf` returns an order `p`,
`mainSort` does not give up, `fallbackSort` is not called, and the function returns with
`s->ptr` holding `p` and `s->origPtr` the row of rotation 0 in it (`main_path`). `mainSort.Spec` is
the only assumption about a callee.

The other two paths, a block below 10000 bytes and a spent budget, go through `fallbackSort`, whose
`Spec` is too weak for the search (`Gap.lean`).
-/

namespace Bzip2.Bridge.Fn.BZ2_blockSort

open Bzip2.Bridge
open Bzip2.Oracle.Compress
open mainSort (Words Cell Outside Args Objs toInt_ofNat32 slt_ofNat32)
open private gaps from Bzip2.Oracle.Compress.MainSort

/-- What the call `BZ2_blockSort (s)` finds on the path of the main sort. `s` is the start of the
object `sb`; `s->ptr`, `s->block` and `s->ftab` are the starts of `pb`, `bb` and `fb`
(`bzlib.c:177-179`, `:198-201`). -/
structure MainPre (glob : String → Ptr) (m : Mem) (sb pb bb fb : Nat) (s op ob oh : Obj)
    (w : ByteArray) (wf : Nat) (verb : BitVec 32) : Prop where
  s_obj : m[sb]? = some s
  s_live : s.live = true
  s_writable : s.writable = true
  s_size : 660 ≤ s.bytes.size
  f_ftab : readBytes s.bytes 40 8 = encodePtr (.mem fb 0)
  f_ptr : readBytes s.bytes 56 8 = encodePtr (.mem pb 0)
  f_block : readBytes s.bytes 64 8 = encodePtr (.mem bb 0)
  f_wf : decode 32 (readBytes s.bytes 88 4) = some (BitVec.ofNat 32 wf)
  f_nblock : decode 32 (readBytes s.bytes 108 4) = some (BitVec.ofNat 32 w.size)
  f_verb : decode 32 (readBytes s.bytes 656 4) = some verb
  wf_lt : wf < 2 ^ 31
  /-- The progress output of `blocksort.c:1069-1074` is skipped. -/
  verb_lt : verb.toInt < 3
  n_ge : 10000 ≤ w.size
  n_le : w.size ≤ 900000
  p_obj : m[pb]? = some op
  p_live : op.live = true
  p_writable : op.writable = true
  p_size : 4 * w.size ≤ op.bytes.size
  b_obj : m[bb]? = some ob
  b_live : ob.live = true
  b_writable : ob.writable = true
  /-- `arr2` has `nblockMAX + 34` words or more (`bzlib.c:178`). -/
  b_size : 4 * (w.size + 34) ≤ ob.bytes.size
  b_bytes : Words 8 ob.bytes 0 (Array.ofFn (n := w.size) fun i => (w.get! i.1).toNat)
  h_obj : m[fb]? = some oh
  h_live : oh.live = true
  h_writable : oh.writable = true
  h_size : 4 * 65537 ≤ oh.bytes.size
  sb_ne_pb : sb ≠ pb
  sb_ne_bb : sb ≠ bb
  sb_ne_fb : sb ≠ fb
  pb_ne_bb : pb ≠ bb
  pb_ne_fb : pb ≠ fb
  bb_ne_fb : bb ≠ fb
  /-- The table `incs` (`blocksort.c:480-482`), as `mainSort.Call` has it. -/
  incs : ∃ (kg : Nat) (obg : Obj), glob "blocksort.c:incs" = .mem kg 0 ∧ m[kg]? = some obg ∧
    obg.live = true ∧ 56 ≤ obg.bytes.size ∧
    (∀ k < 14, readBytes obg.bytes (4 * k) 4 = encode 32 (BitVec.ofNat 32 gaps[k]!)) ∧
    pb ≠ kg ∧ bb ≠ kg ∧ fb ≠ kg

/-- What the call leaves of `m`, for the order `p` of the rotations. -/
structure MainPost (m : Mem) (sb pb bb fb : Nat) (s op ob : Obj) (w : ByteArray)
    (p : Array Nat) (m' : Mem) : Prop where
  /-- `ptr[0 .. nblock-1]` is `p`, and no other byte of `arr1` has changed. -/
  ptr : ∃ P, m'[pb]? = some { op with bytes := P } ∧ Outside P op.bytes 0 (4 * w.size) ∧
    p.size = w.size ∧ Words 32 P 0 p
  /-- `s->origPtr` is the first row that holds 0, and the rest of `s` is as it was. -/
  origPtr : ∃ S t, m'[sb]? = some { s with bytes := S } ∧ Outside S s.bytes 48 52 ∧
    p.findIdx? (· == 0) = some t ∧ t < w.size ∧
    decode 32 (readBytes S 48 4) = some (BitVec.ofNat 32 t)
  /-- The block is as it was. -/
  block : ∃ K, m'[bb]? = some { ob with bytes := K } ∧ K.size = ob.bytes.size ∧
    ∀ k < w.size, K[k]! = ob.bytes[k]!
  /-- Every other object of the caller is as it was, `ftab`'s apart. -/
  other : ∀ k < m.size, k ≠ sb → k ≠ pb → k ≠ bb → k ≠ fb → m'[k]? = m[k]?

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

theorem atCall_call (h : MainPre E.glob m sb pb bb fb s op ob oh w wf verb) :
    mainSort.Call E.glob (atCall E m w wf) (callA m pb bb fb w) (callO E m op ob oh w wf) w wf := by
  have hp := fallbackSimpleSort.lt_size_of_get? h.p_obj
  have hb := fallbackSimpleSort.lt_size_of_get? h.b_obj
  have hf := fallbackSimpleSort.lt_size_of_get? h.h_obj
  obtain ⟨q1, q2, q3⟩ := quadOff_facts w.size
  have hn := h.n_ge
  have hbs := h.b_size
  obtain ⟨kg, obg, g1, g2, g3, g4, g5, g6, g7, g8⟩ := h.incs
  have hg := fallbackSimpleSort.lt_size_of_get? g2
  exact
    { n_ge := h.n_ge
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

/-- The entry block, up to the test `nblock < 10000` (`blocksort.c:1033-1044`). -/
theorem run_entry (h : MainPre E.glob m sb pb bb fb s op ob oh w wf verb)
    (hs : StackRoom E m 4704) (fuel : Nat) :
    (Step.run (step E) (fuel + 1) (.bb (.mem sb 0))).run m =
      (Step.run (step E) fuel (.bb21 (.mem sb 0) (.mem m.size 0) (.mem pb 0) (.mem bb 0)
        (.mem fb 0) (BitVec.ofNat 32 w.size) verb (BitVec.ofNat 32 wf))).run
        (m.push (budObj E m (Array.replicate 4 .undef))) := by
  have hz := h.s_size
  have hn := h.n_ge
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
  have hlt : BitVec.slt (BitVec.ofNat 32 w.size) (10000 : BitVec 32) = false := by
    have := slt_ofNat32 w.size 10000 (by omega) (by omega)
    rw [show (10000 : BitVec 32) = BitVec.ofNat 32 10000 from rfl, this]
    simp; omega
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
    bits_simp, Bits.run_branch, hlt, Bool.false_eq_true, ↓reduceIte, run_pure]

/-- `mainSort`'s call, with the budget and `quadrant` worked out (`blocksort.c:1052-1068`), and the
test `verb >= 3` (`blocksort.c:1069`). -/
theorem run_main (h : MainPre E.glob m sb pb bb fb s op ob oh w wf verb)
    (hs : StackRoom E m 4704) (hmain : mainSort.Spec E (E.call "mainSort")) :
    ∃ m3, mainSort.Returned E (atCall E m w wf) (callA m pb bb fb w) (callO E m op ob oh w wf) w wf
        (MainSort.sort? w wf) m3 ∧
      ∀ fuel, (Step.run (step E) (fuel + 1) (.bb21 (.mem sb 0) (.mem m.size 0) (.mem pb 0)
          (.mem bb 0) (.mem fb 0) (BitVec.ofNat 32 w.size) verb (BitVec.ofNat 32 wf))).run
          (m.push (budObj E m (Array.replicate 4 .undef))) =
        (Step.run (step E) fuel (.bb57 (.mem sb 0) (.mem m.size 0) (.mem pb 0) (.mem fb 0)
          (BitVec.ofNat 32 w.size) verb)).run m3 := by
  have hn := h.n_ge
  have hn' := h.n_le
  have hbs := h.b_size
  have hv := h.verb_lt
  obtain ⟨q1, q2, q3⟩ := quadOff_facts w.size
  have hC := atCall_call h
  obtain ⟨r, m3, hrun, hpost⟩ := hmain (mainSort.callArgs (callA m pb bb fb w) w verb) _
    (atCall_room hs) ⟨_, _, w, wf, verb, rfl, by omega, hC⟩
  obtain ⟨rfl, hret⟩ := hpost _ _ w wf verb rfl (by omega) hC
  refine ⟨m3, hret, fun fuel => ?_⟩
  have hbo : (m.push (budObj E m (Array.replicate 4 .undef)))[bb]? = some ob := push_old h.b_obj
  have hko : (m.push (budObj E m (Array.replicate 4 .undef)))[m.size]? =
      some (budObj E m (Array.replicate 4 .undef)) := by
    rw [Array.getElem?_push_size]
  have hst := run_store (v := BitVec.ofNat 32 (budgetInit w wf)) (o := 0) (align := 4) hko rfl rfl
    (by omega) (by show (0 : Int) + (32 / 8 : Nat) ≤ ((Array.replicate 4 Byte.undef).size : Int); simp) (by omega)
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

/-- An order of the rotations holds 0 in some row. -/
theorem zero_row {p : Array Nat} (hw : 0 < w.size)
    (hp : Bzip2.Proofs.Compress.Exact.SortsRotations w p) :
    ∃ t, p.findIdx? (· == 0) = some t ∧ ∃ h : t < p.size, p[t] = 0 ∧
      ∀ j (hj : j < t), p[j]'(by omega) ≠ 0 := by
  have h0 : 0 ∈ p := by
    rw [← Array.mem_toList_iff, hp.1.mem_iff]; exact List.mem_range.2 hw
  rcases hf : p.findIdx? (· == 0) with _ | t
  · rw [Array.findIdx?_eq_none_iff] at hf
    exact absurd (hf 0 h0) (by simp)
  · obtain ⟨h, h1, h2⟩ := Array.findIdx?_eq_some_iff_getElem.1 hf
    exact ⟨t, rfl, h, by simpa using h1, fun j hj => by simpa using h2 j hj⟩

/-- **`BZ2_blockSort` when the main sort finishes**: for `verbosity < 3` and a block of 10000 bytes
or more on which the Oracle's `sort? w wf` returns the order `p`, the function returns, without
undefined behaviour or a failed assertion, and leaves what `MainPost` says: `p` in `ptr` and the
first row of 0 in `s->origPtr`. `mainSort.Spec` is the only assumption about a callee. -/
theorem main_path (h : MainPre E.glob m sb pb bb fb s op ob oh w wf verb)
    (hs : StackRoom E m 4704) (hmain : mainSort.Spec E (E.call "mainSort")) {p : Array Nat}
    (hp : MainSort.sort? w wf = some p) :
    ∃ k m', MainPost m sb pb bb fb s op ob w p m' ∧
      ∀ fuel, (lifted E (fuel + k) (.mem sb 0)).run m = .ok ((), m') := by
  have hn := h.n_ge
  have hn' := h.n_le
  have hps := h.p_size
  have hsz := h.s_size
  have hlts := fallbackSimpleSort.lt_size_of_get? h.s_obj
  have hltp := fallbackSimpleSort.lt_size_of_get? h.p_obj
  have hltb := fallbackSimpleSort.lt_size_of_get? h.b_obj
  obtain ⟨m3, hret, hrun⟩ := run_main h hs hmain
  obtain ⟨P, q, p1, p2, p3, p4, p5⟩ := hret.ptr
  obtain rfl : q = p := p5 p hp
  obtain ⟨B, b, b1, b2, b3, b4, b5, b6⟩ := hret.budget
  obtain ⟨K, k1, k2, k3, -⟩ := hret.block
  have hsz' : (atCall E m w wf).size = m.size + 1 := by simp [atCall]
  have hoth : ∀ k < m.size, k ≠ pb → k ≠ bb → k ≠ fb → m3[k]? = m[k]? := by
    intro k hk e1 e2 e3
    rw [hret.other k (by omega) e1 e2 e3 (by show k ≠ m.size; omega), atCall,
      Array.getElem?_push_lt hk, Array.getElem?_eq_getElem hk]
  have hso : m3[sb]? = some s := by
    rw [hoth sb hlts h.sb_ne_pb h.sb_ne_bb h.sb_ne_fb]; exact h.s_obj
  obtain ⟨t, t1, t2, t3, t4⟩ := zero_row (by omega) (mainSort.sort?_sorts hn hn' hp)
  have hb0 : ¬ b < 0 := by rw [b6, hp]; simp
  have hrd : ∀ j (hj : j < q.size), decode 32 (readBytes P (4 * j) 4) =
      some (BitVec.ofNat 32 q[j]) := by
    intro j hj
    have hc := p4.2 j hj
    unfold Cell at hc
    rw [show 0 + 32 / 8 * j = 4 * j by omega, getElem!_pos q j hj] at hc
    rw [show 32 / 8 = 4 from rfl] at hc
    rw [hc]; exact fallbackSimpleSort.decode_encode32 _
  have hlt : ∀ j (hj : j < q.size), q[j] < w.size := fun j hj => by
    have := (mainSort.sort?_sorts hn hn' hp).1.mem_iff.1
      (Array.mem_toList_iff.2 (Array.getElem_mem hj))
    exact List.mem_range.1 this
  obtain ⟨S', hS, hsearch⟩ := run_search (E := E) (sb := sb) (pb := pb) (M := m3) (S := s)
    (o := { op with bytes := P }) (n := w.size) (t := t) hso h.s_live h.s_writable (by omega)
    h.f_nblock p1 h.p_live (by show 4 * w.size ≤ P.size; rw [p2.1]; exact hps) h.sb_ne_pb
    (by omega) (by omega)
    (by have := hrd t t2; rw [t3] at this; exact this)
    (fun j hj => ⟨_, hrd j (by omega), fun hc => by
      have h1 := congrArg BitVec.toNat hc
      have h2 := hlt j (by omega)
      have h3 := t4 j hj
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
      exact h3 h1⟩)
  have h57 : ∀ fuel, (Step.run (step E) (fuel + 1) (.bb57 (.mem sb 0) (.mem m.size 0) (.mem pb 0)
      (.mem fb 0) (BitVec.ofNat 32 w.size) verb)).run m3 =
      (Step.run (step E) fuel (.bb71 (.mem sb 0) (.mem pb 0))).run m3 := by
    intro fuel
    have hBs : B.size = 4 := by
      rw [b2.1]; show (budBytes w wf).size = 4
      rw [budBytes, mainSort.writeBytes_size]; simp
    have hl := run_load (w := 32) (v := BitVec.ofInt 32 b) (o := 0) (align := 4) b1 rfl (by omega)
      (by show (0 : Int) + (32 / 8 : Nat) ≤ (B.size : Int); omega) (by omega)
      (by show decode 32 (readBytes B 0 4) = _
          rw [b3]; exact fallbackSimpleSort.decode_encode32 _)
    have hc : BitVec.slt (BitVec.ofInt 32 b) (0 : BitVec 32) = false := by
      rw [BitVec.slt, fallbackSimpleSort.toInt_ofInt32 b b4 b5]
      simpa using hb0
    have hl' : (load 32 (.mem m.size 0) 4).run m3 = .ok (Bits.ofBitVec (BitVec.ofInt 32 b), m3) :=
      hl
    rw [run_step_succ]
    simp only [step, bb57, run_bind, hl', bits_simp, Bits.run_branch, hc, Bool.false_eq_true,
      ↓reduceIte, run_pure]
  have hg := fun k (hk : k < m.size) =>
    (fallbackSort.killStack_get? m.size (m3.set! sb { s with bytes := S' }) k hk).trans
      (fallbackSort.get?_set! (M := m3) (b := sb) { s with bytes := S' } k
        (fallbackSimpleSort.lt_size_of_get? hso))
  refine ⟨3 * t + 6 + 1 + 1 + 1, killStack m.size (m3.set! sb { s with bytes := S' }), ?_, ?_⟩
  · refine ⟨⟨P, ?_, p2, p3, p4⟩, ⟨S', t, ?_, ⟨?_, ?_⟩, t1, by omega, ?_⟩, ⟨K, ?_, k2, k3⟩, ?_⟩
    · rw [hg pb hltp, ite_eq_right (Ne.symm h.sb_ne_pb)]; exact p1
    · rw [hg sb hlts, ite_eq_left rfl]
    · rw [hS, mainSort.writeBytes_size, mainSort.writeBytes_size]
    · intro k hk
      rw [hS, mainSort.writeBytes_get!_outside _ _ _ _ (by simp [encode]; omega),
        mainSort.writeBytes_get!_outside _ _ _ _ (by simp [encode]; omega)]
    · rw [hS, show (4 : Nat) = (encode 32 (BitVec.ofNat 32 t)).length from by simp [encode],
        mainSort.readBytes_writeBytes_same _ _ _
          (by rw [mainSort.writeBytes_size]; simp [encode]; omega)]
      exact fallbackSimpleSort.decode_encode32 _
    · rw [hg bb hltb, ite_eq_right (Ne.symm h.sb_ne_bb)]; exact k1
    · intro k hk e1 e2 e3 e4
      rw [hg k hk, ite_eq_right e1]; exact hoth k hk e2 e3 e4
  · intro fuel
    apply run_frame
    rw [show fuel + (3 * t + 6 + 1 + 1 + 1) = fuel + (3 * t + 6) + 1 + 1 + 1 by omega,
      run_entry h hs, hrun, h57]
    exact hsearch fuel

end

end Bzip2.Bridge.Fn.BZ2_blockSort
