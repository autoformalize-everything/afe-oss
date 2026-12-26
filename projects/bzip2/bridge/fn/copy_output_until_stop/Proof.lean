import fn.copy_output_until_stop.Layout

/-!
# `copy_output_until_stop` is safe, terminates, and copies exactly what it should

`copy_output_until_stop_safe`: under `Hyps`, the lifted `copy_output_until_stop`
(`bzlib.c:333-356`) returns, without undefined behaviour, whether it copied a byte, and leaves
the memory `after`: with `n = min (numZ - state_out_pos) avail_out`, the next `n` bytes of
`zbits` are at `next_out`, `state_out_pos` and `next_out` are `n` further, `avail_out` is `n`
less and the 64-bit `total_out` `n` more. `5 * n + 4` blocks of fuel are enough.

* `head_stop`, `head_go`: the two tests at the loop's head (`bzlib.c:341`, `bzlib.c:344`).
* `body`: one pass over `bzlib.c:346-352`, from `cur` at `vals i` to `cur` at `vals (i + 1)`.
* `loop`: the passes left, by induction.
-/

namespace Bzip2.Bridge.Fn.copy_output_until_stop

open Bzip2.Bridge

/-! ## 32-bit facts -/

theorem ofNat32_beq_zero (a : Nat) (ha : a < 2 ^ 32) :
    (BitVec.ofNat 32 a == (0 : BitVec 32)) = decide (a = 0) := by
  by_cases e : a = 0
  · subst e; rfl
  · have : BitVec.ofNat 32 a ≠ 0 := by
      intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at this
      exact e this
    rw [beq_eq_false_iff_ne.mpr this, decide_eq_false e]

theorem toInt_ofNat32' (a : Nat) (h : a < 2 ^ 31) : (BitVec.ofNat 32 a).toInt = a := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  split <;> omega

theorem sle_ofNat32' (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    BitVec.sle (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (a ≤ b) := by
  rw [BitVec.sle, toInt_ofNat32' a ha, toInt_ofNat32' b hb]
  simp

theorem toInt_signExtend_ofNat32 (a : Nat) (h : a < 2 ^ 31) :
    ((BitVec.ofNat 32 a).signExtend 64).toInt = a := by
  rw [BitVec.toInt_signExtend_of_le (by omega), toInt_ofNat32' a h]

theorem ofNat_succ32 (a : Nat) : BitVec.ofNat 32 a + 1 = BitVec.ofNat 32 (a + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

theorem ofNat_pred32 (a : Nat) (h : 1 ≤ a) :
    BitVec.ofNat 32 a + BitVec.ofInt 32 (-1) = BitVec.ofNat 32 (a - 1) := by
  obtain ⟨u, rfl⟩ : ∃ u, a = u + 1 := ⟨a - 1, by omega⟩
  rw [Nat.add_sub_cancel, ← ofNat_succ32 u]
  have : (1 : BitVec 32) + BitVec.ofInt 32 (-1) = 0 := by decide
  rw [BitVec.add_assoc, this]
  simp

/-- `state_out_pos++` does not overflow: it is below `numZ`. -/
theorem no_overflow (a : Nat) (h : a + 1 < 2 ^ 31) :
    BitVec.saddOverflow (BitVec.ofNat 32 a) 1 = false := by
  rw [BitVec.saddOverflow, toInt_ofNat32' a (by omega), show (1 : BitVec 32).toInt = 1 by decide]
  simp
  omega

theorem run_add_wrap (a b : BitVec 32) (m : Mem) :
    (add false false (Bits.ofBitVec a) (Bits.ofBitVec b)).run m =
      .ok (Bits.ofBitVec (a + b), m) := by
  simp [add, Bits.ofBitVec, StateT.run, pure, StateT.pure, Except.pure]

/-! ## The loop's head -/

section
variable {m : Mem} {sb so zb zo A P Z : Nat} {os oz : Obj}

/-- A field's address. -/
theorem gep_field {m : Mem} {b o d : Nat} {obj : Obj} (h : m[b]? = some obj)
    (hl : obj.live = true) (hs : o + d ≤ obj.bytes.size) :
    (gep (.mem b (o : Int)) [(d : Int)]).run m = .ok (.mem b ((o + d : Nat) : Int), m) := by
  rw [run_gep h hl (by simp [inbounds]; omega)]
  simp

theorem gep_nil {m : Mem} {b o : Nat} {obj : Obj} (h : m[b]? = some obj)
    (hl : obj.live = true) (hs : o ≤ obj.bytes.size) :
    (gep (.mem b (o : Int)) []).run m = .ok (.mem b (o : Int), m) := by
  rw [run_gep h hl (by simp [inbounds]; omega)]
  simp

theorem load_field {m : Mem} {b o al : Nat} {obj : Obj} {v : BitVec 32} (h : m[b]? = some obj)
    (hl : obj.live = true) (hs : o + 4 ≤ obj.bytes.size) (ha : o % al = 0)
    (hv : readBytes obj.bytes o 4 = encode 32 v) :
    (load 32 (.mem b (o : Int)) al).run m = .ok (Bits.ofBitVec v, m) :=
  run_load h hl (by omega) (by norm_num; omega) (by exact_mod_cast ha)
    (by rw [Int.toNat_natCast]; norm_num; rw [hv]; exact decode_encode32 v)

theorem loadPtr_field {m : Mem} {b o al : Nat} {obj : Obj} {p : Ptr} (h : m[b]? = some obj)
    (hl : obj.live = true) (hs : o + 8 ≤ obj.bytes.size) (ha : o % al = 0)
    (hv : readBytes obj.bytes o 8 = encodePtr p) :
    (loadPtr (.mem b (o : Int)) al).run m = .ok (p, m) :=
  run_loadPtr h hl (by omega) (by omega) (by exact_mod_cast ha)
    (by rw [Int.toNat_natCast, hv]; exact decodePtr_encodePtr p)

/-- The test of `bzlib.c:341`. -/
theorem run_bb1 (E : Env) (h : Head m sb so os zb zo oz A P Z) (x : Bits 8) :
    (bb1 E x (.mem sb (so : Int))).run m =
      .ok (.jump (if A = 0 then .bb56 x else .bb7 (.mem sb (so : Int)) x), m) := by
  have := h.s_size
  have := h.z_size
  have := h.s_align
  have := h.z_align
  have g0 := gep_nil h.s_obj h.s_live (o := so) (by omega)
  have l0 := loadPtr_field (al := 8) h.s_obj h.s_live (by omega) (by omega) h.strm
  have g1 := gep_field h.z_obj h.z_live (o := zo) (d := 32) (by omega)
  have l1 := load_field (al := 8) h.z_obj h.z_live (by omega) (by omega) h.avail
  simp only [Nat.cast_ofNat] at g1
  simp only [bb1, run_bind, g0, l0, g1, l1, bits_simp, Bits.run_branch,
    ofNat32_beq_zero A h.avail_lt]
  by_cases hA : A = 0 <;> simp [hA] <;> rfl

/-- The test of `bzlib.c:344`. -/
theorem run_bb7 (E : Env) (h : Head m sb so os zb zo oz A P Z) (x : Bits 8) :
    (bb7 E (.mem sb (so : Int)) x).run m =
      .ok (.jump (if Z ≤ P then .bb56 x else .bb14 (.mem sb (so : Int))), m) := by
  have := h.s_size
  have := h.s_align
  have g0 := gep_field h.s_obj h.s_live (o := so) (d := 120) (by omega)
  have l0 := load_field (al := 8) h.s_obj h.s_live (by omega) (by omega) h.pos
  have g1 := gep_field h.s_obj h.s_live (o := so) (d := 116) (by omega)
  have l1 := load_field (al := 4) h.s_obj h.s_live (by omega) (by omega) h.numZ
  simp only [Nat.cast_ofNat] at g0 g1
  simp only [bb7, run_bind, g0, l0, g1, l1, bits_simp, Bits.run_branch,
    sle_ofNat32' Z P h.numZ_lt h.pos_lt]
  by_cases hZ : Z ≤ P <;> simp [hZ] <;> rfl

/-- Out of the loop: no room or no bytes left. -/
theorem head_stop (E : Env) (h : Head m sb so os zb zo oz A P Z) (hn : A = 0 ∨ Z ≤ P)
    (x : Bits 8) (fuel : Nat) (hf : 3 ≤ fuel) :
    (Step.run (step E) fuel (.bb1 x (.mem sb (so : Int)))).run m = .ok (x, m) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 + 1 + 1 := ⟨fuel - 3, by omega⟩
  rw [run_step_succ]
  simp only [step, run_bb1 E h]
  by_cases hA : A = 0
  · simp only [hA, ite_true]
    rw [run_step_succ]
    simp only [step, bb56, run_pure]
  · simp only [hA, ite_false]
    rw [run_step_succ]
    simp only [step, run_bb7 E h, ite_pos (hn.resolve_left hA)]
    rw [run_step_succ]
    simp only [step, bb56, run_pure]

/-- Into the loop's body. -/
theorem head_go (E : Env) (h : Head m sb so os zb zo oz A P Z) (hA : A ≠ 0) (hZ : P < Z)
    (x : Bits 8) (fuel : Nat) :
    (Step.run (step E) (fuel + 1 + 1) (.bb1 x (.mem sb (so : Int)))).run m =
      (Step.run (step E) fuel (.bb14 (.mem sb (so : Int)))).run m := by
  rw [run_step_succ]
  simp only [step, run_bb1 E h, hA, ite_false]
  rw [run_step_succ]
  simp only [step, run_bb7 E h, ite_neg (Nat.not_le.mpr hZ)]

end

/-! ## The loop's body -/

section
variable {m : Mem} {L : Lay} {A P Z T n : Nat}

/-- The fields of the values `v`, and the fields that stay, in `cur`. -/
theorem cur_reads (h : Head m L.sb L.so L.os L.zb L.zo L.oz A P Z) (c : Copying m L P T n)
    (v : Vals) (hk : v.k ≤ n) :
    readBytes (curBytes L P v L.sb L.os.bytes) L.so 8 = encodePtr (.mem L.zb L.zo) ∧
    readBytes (curBytes L P v L.sb L.os.bytes) (L.so + 80) 8 = encodePtr (.mem L.cb L.co) ∧
    readBytes (curBytes L P v L.sb L.os.bytes) (L.so + 116) 4 = encode 32 (BitVec.ofNat 32 Z) ∧
    readBytes (curBytes L P v L.sb L.os.bytes) (L.so + 120) 4 = encode 32 v.pos ∧
    readBytes (curBytes L P v L.zb L.oz.bytes) (L.zo + 24) 8 = encodePtr v.next ∧
    readBytes (curBytes L P v L.zb L.oz.bytes) (L.zo + 32) 4 = encode 32 v.avail ∧
    readBytes (curBytes L P v L.zb L.oz.bytes) (L.zo + 36) 4 = encode 32 v.lo ∧
    readBytes (curBytes L P v L.zb L.oz.bytes) (L.zo + 40) 4 = encode 32 v.hi := by
  have hs := h.s_size
  have hz := h.z_size
  have a1 := c.s_z
  have a2 := c.o_s
  have a3 := c.o_z
  unfold Apart at a1 a2 a3
  refine ⟨read_same (by omega) h.strm ?_, read_same (by omega) c.zbits ?_,
    read_same (by omega) h.numZ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p x h1 h2; unfold byteAt; split_ifs <;> first | (exfalso; omega) | rfl
  · intro p x h1 h2; unfold byteAt; split_ifs <;> first | (exfalso; omega) | rfl
  · intro p x h1 h2; unfold byteAt; split_ifs <;> first | (exfalso; omega) | rfl
  all_goals
    first
    | rw [show (4 : Nat) = (encode 32 v.pos).length by simp]
      refine read_new (w := encode 32 v.pos) (by simp; omega) ?_
      simp only [encode32_length]
      intro p x h1 h2; unfold byteAt; split_ifs <;> first | (exfalso; omega) | rfl
    | rw [show (8 : Nat) = (encodePtr v.next).length by simp]
      refine read_new (w := encodePtr v.next) (by simp; omega) ?_
      simp only [encodePtr_length]
      intro p x h1 h2; unfold byteAt; split_ifs <;> first | (exfalso; omega) | rfl
    | rw [show (4 : Nat) = (encode 32 v.avail).length by simp]
      refine read_new (w := encode 32 v.avail) (by simp; omega) ?_
      simp only [encode32_length]
      intro p x h1 h2; unfold byteAt; split_ifs <;> first | (exfalso; omega) | rfl
    | rw [show (4 : Nat) = (encode 32 v.lo).length by simp]
      refine read_new (w := encode 32 v.lo) (by simp; omega) ?_
      simp only [encode32_length]
      intro p x h1 h2; unfold byteAt; split_ifs <;> first | (exfalso; omega) | rfl
    | rw [show (4 : Nat) = (encode 32 v.hi).length by simp]
      refine read_new (w := encode 32 v.hi) (by simp; omega) ?_
      simp only [encode32_length]
      intro p x h1 h2; unfold byteAt; split_ifs <;> first | (exfalso; omega) | rfl

/-- The loop's head in `cur`. -/
theorem cur_head (h : Head m L.sb L.so L.os L.zb L.zo L.oz A P Z) (c : Copying m L P T n)
    (hn : n = min (Z - P) A) (i : Nat) (hi : i ≤ n) (hZ : P ≤ Z) :
    Head (cur m L P (vals L A P T i)) L.sb L.so
      { L.os with bytes := curBytes L P (vals L A P T i) L.sb L.os.bytes } L.zb L.zo
      { L.oz with bytes := curBytes L P (vals L A P T i) L.zb L.oz.bytes } (A - i) (P + i) Z := by
  obtain ⟨r1, -, r3, r4, -, r6, -, -⟩ := cur_reads h c (vals L A P T i) hi
  have := h.avail_lt
  have := h.numZ_lt
  exact {
    s_obj := cur_obj h.s_obj
    s_live := h.s_live
    s_size := by simpa using h.s_size
    s_align := h.s_align
    z_obj := cur_obj h.z_obj
    z_live := h.z_live
    z_size := by simpa using h.z_size
    z_align := h.z_align
    strm := r1
    avail := r6
    pos := r4
    numZ := r3
    avail_lt := by omega
    pos_lt := by omega
    numZ_lt := by omega }

/-- `cur` at the start is the memory the call finds. -/
theorem cur_zero (h : Head m L.sb L.so L.os L.zb L.zo L.oz A P Z) (c : Copying m L P T n) :
    cur m L P (vals L A P T 0) = m := by
  have hs := h.s_size
  have hz := h.z_size
  apply Array.ext
  · simp [cur]
  · intro b h1 h2
    simp only [cur, Array.getElem_mapIdx]
    have : curBytes L P (vals L A P T 0) b m[b].bytes = m[b].bytes := by
      apply Array.ext
      · simp
      · intro p p1 p2
        rw [← getElem!_pos _ p p1, ← getElem!_pos _ p p2, curBytes_get _ _ _ p2]
        have key : ∀ (o : Obj) (b' d k : Nat) (w : List Byte), m[b']? = some o →
            d + k ≤ o.bytes.size → readBytes o.bytes d k = w → b = b' → d ≤ p → p < d + k →
            w[p - d]! = m[b].bytes[p]! := by
          intro o b' d k w ho hd hr e e1 e2
          subst e
          have : m[b] = o := by simpa [h2] using ho
          rw [this, ← get!_of_readBytes hd hr (p - d) (by omega), show d + (p - d) = p by omega]
        have v1 : (vals L A P T 0).k = 0 := rfl
        have v2 : (vals L A P T 0).pos = BitVec.ofNat 32 P := by simp [vals]
        have v3 : (vals L A P T 0).next = .mem L.ob (L.oo : Int) := by simp [vals]
        have v4 : (vals L A P T 0).avail = BitVec.ofNat 32 A := by simp [vals]
        have v5 : (vals L A P T 0).lo = BitVec.ofNat 32 T := by simp [vals]
        have v6 : (vals L A P T 0).hi = BitVec.ofNat 32 (T / 2 ^ 32) := by
          simp only [vals, Nat.add_zero]
        generalize vals L A P T 0 = v at v1 v2 v3 v4 v5 v6 ⊢
        unfold byteAt
        have e1 : ¬ (b = L.ob ∧ L.oo ≤ p ∧ p < L.oo + v.k) := by omega
        rw [ite_neg e1]
        by_cases e2 : b = L.sb ∧ L.so + 120 ≤ p ∧ p < L.so + 124
        · rw [ite_pos e2, v2]
          exact key _ _ _ _ _ h.s_obj (by omega) h.pos e2.1 e2.2.1 (by omega)
        rw [ite_neg e2]
        by_cases e3 : b = L.zb ∧ L.zo + 24 ≤ p ∧ p < L.zo + 32
        · rw [ite_pos e3, v3]
          exact key _ _ _ _ _ h.z_obj (by omega) c.next e3.1 e3.2.1 (by omega)
        rw [ite_neg e3]
        by_cases e4 : b = L.zb ∧ L.zo + 32 ≤ p ∧ p < L.zo + 36
        · rw [ite_pos e4, v4]
          exact key _ _ _ _ _ h.z_obj (by omega) h.avail e4.1 e4.2.1 (by omega)
        rw [ite_neg e4]
        by_cases e5 : b = L.zb ∧ L.zo + 36 ≤ p ∧ p < L.zo + 40
        · rw [ite_pos e5, v5]
          exact key _ _ _ _ _ h.z_obj (by omega) c.lo e5.1 e5.2.1 (by omega)
        rw [ite_neg e5]
        by_cases e6 : b = L.zb ∧ L.zo + 40 ≤ p ∧ p < L.zo + 44
        · rw [ite_pos e6, v6]
          exact key _ _ _ _ _ h.z_obj (by omega) c.hi e6.1 e6.2.1 (by omega)
        rw [ite_neg e6]
    rw [this]

/-- The stores of the body, each as a change of the values. -/
theorem cur_stores (h : Head m L.sb L.so L.os L.zb L.zo L.oz A P Z) (c : Copying m L P T n)
    (v : Vals) (hk : v.k ≤ n) :
    (∀ w : BitVec 32, (store (Bits.ofBitVec w) (.mem L.sb ((L.so + 120 : Nat) : Int)) 8).run
        (cur m L P v) = .ok ((), cur m L P { v with pos := w })) ∧
    (∀ w : BitVec 32, (store (Bits.ofBitVec w) (.mem L.zb ((L.zo + 32 : Nat) : Int)) 8).run
        (cur m L P v) = .ok ((), cur m L P { v with avail := w })) ∧
    (∀ w : Ptr, (storePtr w (.mem L.zb ((L.zo + 24 : Nat) : Int)) 8).run
        (cur m L P v) = .ok ((), cur m L P { v with next := w })) ∧
    (∀ w : BitVec 32, (store (Bits.ofBitVec w) (.mem L.zb ((L.zo + 36 : Nat) : Int)) 4).run
        (cur m L P v) = .ok ((), cur m L P { v with lo := w })) ∧
    (∀ w : BitVec 32, (store (Bits.ofBitVec w) (.mem L.zb ((L.zo + 40 : Nat) : Int)) 8).run
        (cur m L P v) = .ok ((), cur m L P { v with hi := w })) := by
  have hs := h.s_size
  have hz := h.z_size
  have hsa := h.s_align
  have hza := h.z_align
  have a1 := c.s_z
  have a2 := c.o_s
  have a3 := c.o_z
  unfold Apart at a1 a2 a3
  unfold store storePtr
  simp only [bytes_ofBitVec]
  refine ⟨fun w => store_cur h.s_obj h.s_live c.s_wr (by simp; omega) (by omega) ?_,
    fun w => store_cur h.z_obj h.z_live c.z_wr (by simp; omega) (by omega) ?_,
    fun w => store_cur h.z_obj h.z_live c.z_wr (by simp; omega) (by omega) ?_,
    fun w => store_cur h.z_obj h.z_live c.z_wr (by simp; omega) (by omega) ?_,
    fun w => store_cur h.z_obj h.z_live c.z_wr (by simp; omega) (by omega) ?_⟩
  all_goals
    intro b' p x
    simp only [encode32_length, encodePtr_length]
    unfold byteAt
    simp only
    split_ifs <;> first | (exfalso; omega) | rfl

/-- The copy of one byte (`bzlib.c:347`): the byte of `zbits` is the one the call found, and
storing it at `next_out` makes the copied bytes one more. -/
theorem cur_copy (c : Copying m L P T n)
    (v : Vals) (hk : v.k < n) :
    (loadByte (.mem L.cb ((L.co + (P + v.k) : Nat) : Int)) 1).run (cur m L P v) =
      .ok (L.oc.bytes[L.co + P + v.k]!, cur m L P v) ∧
    (storeByte L.oc.bytes[L.co + P + v.k]! (.mem L.ob ((L.oo + v.k : Nat) : Int)) 1).run
      (cur m L P v) = .ok ((), cur m L P { v with k := v.k + 1 }) := by
  have hc := c.c_size
  have ho := c.o_size
  have a2 := c.o_s
  have a3 := c.o_z
  have a4 := c.c_s
  have a5 := c.c_z
  have a6 := c.c_o
  unfold Apart at a2 a3 a4 a5 a6
  constructor
  · rw [run_loadByte_raw (run_access (cur_obj c.c_obj) c.c_live (by omega)
      (by simp only [curBytes_size]; norm_cast; omega) (by simp))]
    simp only [Int.toNat_natCast]
    rw [curBytes_get _ _ _ (by omega), show L.co + (P + v.k) = L.co + P + v.k by omega]
    have : ∀ x, byteAt L P v L.cb (L.co + P + v.k) x = x := by
      intro x; unfold byteAt; split_ifs <;> first | (exfalso; omega) | rfl
    rw [this]
  · rw [run_storeByte]
    refine store_cur c.o_obj c.o_live c.o_wr (by simp; omega) (by simp [Nat.mod_one]) ?_
    intro b' p x
    simp only [List.length_singleton]
    by_cases e : b' = L.ob ∧ L.oo + v.k ≤ p ∧ p < L.oo + v.k + 1
    · obtain rfl : p = L.oo + v.k := by omega
      unfold byteAt
      simp only
      rw [ite_pos (by omega), ite_pos e]
      simp
    · rw [ite_neg e]
      unfold byteAt
      simp only
      split_ifs <;> first | (exfalso; omega) | rfl

/-- One pass over the body (`bzlib.c:346-352`), with or without the carry. -/
theorem body (E : Env) (h : Head m L.sb L.so L.os L.zb L.zo L.oz A P Z) (c : Copying m L P T n)
    (hn : n = min (Z - P) A) (i : Nat) (hi : i < n) (fuel : Nat) (hf : 3 ≤ fuel) :
    ∃ f, fuel ≤ f + 3 ∧ f ≤ fuel ∧
      (Step.run (step E) fuel (.bb14 (.mem L.sb (L.so : Int)))).run (cur m L P (vals L A P T i)) =
        (Step.run (step E) f (.bb1 (Bits.ofBitVec (1 : BitVec 8)) (.mem L.sb (L.so : Int)))).run
          (cur m L P (vals L A P T (i + 1))) := by
  have hs := h.s_size
  have hz := h.z_size
  have hsa := h.s_align
  have hza := h.z_align
  have hZ := h.numZ_lt
  have hA := h.avail_lt
  have hc := c.c_size
  have ho := c.o_size
  -- addresses, in any `cur`
  have gs : ∀ v, (gep (.mem L.sb (L.so : Int)) []).run (cur m L P v) =
      .ok (.mem L.sb (L.so : Int), cur m L P v) := fun v =>
    gep_nil (cur_obj h.s_obj) h.s_live (by simp; omega)
  have gz1 : ∀ v, (gep (.mem L.sb (L.so : Int)) [80]).run (cur m L P v) =
      .ok (.mem L.sb ((L.so + 80 : Nat) : Int), cur m L P v) := fun v =>
    gep_field (d := 80) (cur_obj h.s_obj) h.s_live (by simp; omega)
  have gp : ∀ v, (gep (.mem L.sb (L.so : Int)) [120]).run (cur m L P v) =
      .ok (.mem L.sb ((L.so + 120 : Nat) : Int), cur m L P v) := fun v =>
    gep_field (d := 120) (cur_obj h.s_obj) h.s_live (by simp; omega)
  have gn : ∀ v, (gep (.mem L.zb (L.zo : Int)) [24]).run (cur m L P v) =
      .ok (.mem L.zb ((L.zo + 24 : Nat) : Int), cur m L P v) := fun v =>
    gep_field (d := 24) (cur_obj h.z_obj) h.z_live (by simp; omega)
  have ga : ∀ v, (gep (.mem L.zb (L.zo : Int)) [32]).run (cur m L P v) =
      .ok (.mem L.zb ((L.zo + 32 : Nat) : Int), cur m L P v) := fun v =>
    gep_field (d := 32) (cur_obj h.z_obj) h.z_live (by simp; omega)
  have gl : ∀ v, (gep (.mem L.zb (L.zo : Int)) [36]).run (cur m L P v) =
      .ok (.mem L.zb ((L.zo + 36 : Nat) : Int), cur m L P v) := fun v =>
    gep_field (d := 36) (cur_obj h.z_obj) h.z_live (by simp; omega)
  have gh : ∀ v, (gep (.mem L.zb (L.zo : Int)) [40]).run (cur m L P v) =
      .ok (.mem L.zb ((L.zo + 40 : Nat) : Int), cur m L P v) := fun v =>
    gep_field (d := 40) (cur_obj h.z_obj) h.z_live (by simp; omega)
  have gc : ∀ v, (gep (.mem L.cb (L.co : Int)) [((P + i : Nat) : Int)]).run (cur m L P v) =
      .ok (.mem L.cb ((L.co + (P + i) : Nat) : Int), cur m L P v) := fun v =>
    gep_field (cur_obj c.c_obj) c.c_live (by simp; omega)
  have go : ∀ v, (gep (.mem L.ob ((L.oo + i : Nat) : Int)) [1]).run (cur m L P v) =
      .ok (.mem L.ob ((L.oo + i + 1 : Nat) : Int), cur m L P v) := fun v =>
    gep_field (d := 1) (cur_obj c.o_obj) c.o_live (by simp; omega)
  -- loads, in any `cur`
  have ls : ∀ v : Vals, v.k ≤ n → (loadPtr (.mem L.sb (L.so : Int)) 8).run (cur m L P v) =
      .ok (.mem L.zb (L.zo : Int), cur m L P v) := fun v hk =>
    loadPtr_field (cur_obj h.s_obj) h.s_live (by simp; omega) (by omega) (cur_reads h c v hk).1
  have lz : ∀ v : Vals, v.k ≤ n →
      (loadPtr (.mem L.sb ((L.so + 80 : Nat) : Int)) 8).run (cur m L P v) =
      .ok (.mem L.cb (L.co : Int), cur m L P v) := fun v hk =>
    loadPtr_field (cur_obj h.s_obj) h.s_live (by simp; omega) (by omega) (cur_reads h c v hk).2.1
  have lp : ∀ v : Vals, v.k ≤ n →
      (load 32 (.mem L.sb ((L.so + 120 : Nat) : Int)) 8).run (cur m L P v) =
      .ok (Bits.ofBitVec v.pos, cur m L P v) := fun v hk =>
    load_field (cur_obj h.s_obj) h.s_live (by simp; omega) (by omega)
      (cur_reads h c v hk).2.2.2.1
  have ln : ∀ v : Vals, v.k ≤ n →
      (loadPtr (.mem L.zb ((L.zo + 24 : Nat) : Int)) 8).run (cur m L P v) =
      .ok (v.next, cur m L P v) := fun v hk =>
    loadPtr_field (cur_obj h.z_obj) h.z_live (by simp; omega) (by omega)
      (cur_reads h c v hk).2.2.2.2.1
  have la : ∀ v : Vals, v.k ≤ n →
      (load 32 (.mem L.zb ((L.zo + 32 : Nat) : Int)) 8).run (cur m L P v) =
      .ok (Bits.ofBitVec v.avail, cur m L P v) := fun v hk =>
    load_field (cur_obj h.z_obj) h.z_live (by simp; omega) (by omega)
      (cur_reads h c v hk).2.2.2.2.2.1
  have ll : ∀ v : Vals, v.k ≤ n →
      (load 32 (.mem L.zb ((L.zo + 36 : Nat) : Int)) 4).run (cur m L P v) =
      .ok (Bits.ofBitVec v.lo, cur m L P v) := fun v hk =>
    load_field (cur_obj h.z_obj) h.z_live (by simp; omega) (by omega)
      (cur_reads h c v hk).2.2.2.2.2.2.1
  have lh : ∀ v : Vals, v.k ≤ n →
      (load 32 (.mem L.zb ((L.zo + 40 : Nat) : Int)) 8).run (cur m L P v) =
      .ok (Bits.ofBitVec v.hi, cur m L P v) := fun v hk =>
    load_field (cur_obj h.z_obj) h.z_live (by simp; omega) (by omega)
      (cur_reads h c v hk).2.2.2.2.2.2.2
  -- stores, in any `cur`
  have sp := fun (v : Vals) hk => (cur_stores h c v hk).1
  have sa := fun (v : Vals) hk => (cur_stores h c v hk).2.1
  have sn := fun (v : Vals) hk => (cur_stores h c v hk).2.2.1
  have sl := fun (v : Vals) hk => (cur_stores h c v hk).2.2.2.1
  have sh := fun (v : Vals) hk => (cur_stores h c v hk).2.2.2.2
  obtain ⟨cl, cs⟩ := cur_copy c (vals L A P T i) hi
  have hk1 : i + 1 ≤ n := hi
  -- the block, up to the test for the carry
  have b14 : (bb14 E (.mem L.sb (L.so : Int))).run (cur m L P (vals L A P T i)) =
      .ok (.jump (if (T + i + 1) % 2 ^ 32 = 0 then .bb49 (.mem L.sb (L.so : Int))
          else .bb55 (.mem L.sb (L.so : Int))),
        cur m L P { vals L A P T (i + 1) with hi := (vals L A P T i).hi }) := by
    have e1 := toInt_signExtend_ofNat32 (P + i) (by omega)
    have e2 := no_overflow (P + i) (by omega)
    have e3 := ofNat_pred32 (A - i) (by omega)
    have e4 : (BitVec.ofNat 32 (T + i + 1) == (0 : BitVec 32)) =
        decide ((T + i + 1) % 2 ^ 32 = 0) := by
      rw [← ofNat32_beq_zero _ (Nat.mod_lt _ (by norm_num)), show BitVec.ofNat 32
        ((T + i + 1) % 2 ^ 32) = BitVec.ofNat 32 (T + i + 1) from
          BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat, Nat.mod_mod])]
    have hi0 : i ≤ n := by omega
    simp only [vals] at cl cs ⊢
    simp only [bb14, run_bind, gs, gz1, gp, gn, ga, gl, gc, go, ls, lz, lp, ln, la, ll, hi0, hk1,
      cl, cs, bits_simp, Bits.run_index, e1, run_add_nsw, e2, run_add_wrap, e3, e4,
      sp, sa, sn, sl, Bits.run_branch, ofNat_succ32, Bool.false_eq_true, not_false_eq_true]
    have f1 : P + i + 1 = P + (i + 1) := by omega
    have f2 : L.oo + i + 1 = L.oo + (i + 1) := by omega
    have f3 : A - i - 1 = A - (i + 1) := by omega
    have f4 : T + i + 1 = T + (i + 1) := by omega
    simp only [f1, f2, f3, f4]
    by_cases hT : (T + (i + 1)) % 2 ^ 32 = 0 <;>
      simp only [hT, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;> rfl
  have hstep : ∀ v : Vals, v.k ≤ n → (bb49 E (.mem L.sb (L.so : Int))).run (cur m L P v) =
      .ok (.jump (.bb55 (.mem L.sb (L.so : Int))), cur m L P { v with hi := v.hi + 1 }) := by
    intro v hk
    simp only [bb49, run_bind, gs, ls, gh, lh, hk, run_add_wrap, sh, run_pure]
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 + 1 + 1 := ⟨fuel - 3, by omega⟩
  by_cases hT : (T + i + 1) % 2 ^ 32 = 0
  · refine ⟨f, by omega, by omega, ?_⟩
    rw [run_step_succ]
    simp only [step, b14, hT, ite_true]
    rw [run_step_succ]
    simp only [step, hstep { vals L A P T (i + 1) with hi := (vals L A P T i).hi } hk1]
    rw [run_step_succ]
    simp only [step, bb55, run_pure]
    have : (vals L A P T i).hi + 1 = (vals L A P T (i + 1)).hi := by
      simp only [vals, ofNat_succ32]
      congr 1
      omega
    rw [this]
  · refine ⟨f + 1, by omega, by omega, ?_⟩
    rw [run_step_succ]
    simp only [step, b14, hT, ite_false]
    rw [run_step_succ]
    simp only [step, bb55, run_pure]
    have : (vals L A P T i).hi = (vals L A P T (i + 1)).hi := by
      simp only [vals]
      congr 1
      omega
    rw [this]

/-- The passes left, from `i` copied bytes to `n`. -/
theorem loop (E : Env) (h : Head m L.sb L.so L.os L.zb L.zo L.oz A P Z) (c : Copying m L P T n)
    (hn : n = min (Z - P) A) (d : Nat) : ∀ i, i + d = n → ∀ (x : Bits 8) (fuel : Nat),
      5 * d + 3 ≤ fuel →
      (Step.run (step E) fuel (.bb1 x (.mem L.sb (L.so : Int)))).run
          (cur m L P (vals L A P T i)) =
        .ok (if d = 0 then x else Bits.ofBitVec (1 : BitVec 8), cur m L P (vals L A P T n)) := by
  induction d with
  | zero =>
    intro i hi x fuel hf
    obtain rfl : i = n := by omega
    by_cases hZ : P ≤ Z
    · rw [head_stop E (cur_head h c hn i le_rfl hZ) (by omega) x fuel (by omega), ite_pos rfl]
    · have h0 : i = 0 := by omega
      subst h0
      rw [cur_zero h c, head_stop E h (by omega) x fuel (by omega), ite_pos rfl]
  | succ d ih =>
    intro i hi x fuel hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 + 1 := ⟨fuel - 2, by omega⟩
    rw [head_go E (cur_head h c hn i (by omega) (by omega)) (by omega) (by omega)]
    obtain ⟨g, hg, -, e⟩ := body E h c hn i (by omega) f (by omega)
    rw [e, ih (i + 1) (by omega) _ g (by omega)]
    simp

end

/-! ## The function -/

/-- How many bytes a call copies: `min (numZ - state_out_pos) avail_out`. -/
def count (A P Z : Nat) : Nat := min (Z - P) A

/-- What the call assumes of the memory: the loop's head can read its fields, and, only if a
byte is to be copied, `Copying`. `zbits`, `next_out` and `total_out` may hold anything when
nothing is copied. -/
structure Hyps (m : Mem) (L : Lay) (A P Z T : Nat) : Prop where
  head : Head m L.sb L.so L.os L.zb L.zo L.oz A P Z
  copying : 0 < count A P Z → Copying m L P T (count A P Z)

/-- The memory a call leaves: `m` itself if nothing is copied, and otherwise `m` with the bytes
copied and the fields moved on by `count A P Z` (`byteAt`, `vals`). -/
def after (m : Mem) (L : Lay) (A P Z T : Nat) : Mem :=
  if count A P Z = 0 then m else cur m L P (vals L A P T (count A P Z))

/-- **`copy_output_until_stop` is safe and terminates**, and does exactly this: it returns the
byte 1 if it copied anything and 0 if not, and leaves `after`. -/
theorem copy_output_until_stop_safe (E : Env) (m : Mem) (L : Lay) (A P Z T : Nat)
    (_hs : StackRoom E m 0) (h : Hyps m L A P Z T) (fuel : Nat)
    (hf : 5 * count A P Z + 4 ≤ fuel) :
    (lifted E fuel (.mem L.sb (L.so : Int))).run m =
      .ok ((if count A P Z = 0 then (0 : BitVec 8) else (1 : BitVec 8)), after m L A P Z T) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  unfold lifted after
  rw [run_step_succ]
  simp only [step, bb, run_pure]
  by_cases h0 : count A P Z = 0
  · rw [head_stop E h.head (by unfold count at h0; omega) _ f (by omega), ite_pos h0, ite_pos h0]
  · have c := h.copying (by omega)
    have e := loop E h.head c rfl (count A P Z) 0 (by omega) (Bits.ofBitVec (0 : BitVec 8)) f
      (by omega)
    rw [cur_zero h.head c] at e
    simp only [e, h0, ite_false]

end Bzip2.Bridge.Fn.copy_output_until_stop
