import fn.BZ2_bzReadOpen.Blocks

/-!
# `BZ2_bzReadOpen`: the new `bzFile`, and the copy of `unused` (`bzlib.c:1117-1130`)

`Opened hb f k u m`: object `hb` is the new `bzFile` with the fields of `bzlib.c:1117-1124` stored
and the first `k` bytes of `u` in `buf`. `goes_fields` stores the fields and `goes_copy` is the
loop.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzReadOpen

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_decompress (At Reg Bytes Disj Frame GrowingFrame frame_put at_put
  run_gep1 run_gep0 run_load32 run_storeBytes' run_storePtr' enc32_length encodePtr_length
  putList putList_at Apart)
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes toInt_ofNat32)

/-- A `bzFile` that `malloc` returned: a live heap object of its size. -/
def FileObject (hb : Nat) (m : Mem) : Prop :=
  ∃ o, m[hb]? = some o ∧ o.live = true ∧ o.writable = true ∧ o.kind = .heap ∧ o.bytes.size = 5104

theorem FileObject.reg {hb : Nat} {m : Mem} (h : FileObject hb m) : Reg m hb 0 5104 :=
  let ⟨o, ho, hl, hw, _, hs⟩ := h
  ⟨o, ho, hl, hw, by omega⟩

theorem FileObject.frame {hb : Nat} {m m' : Mem} {W : Nat → Nat → Prop} (h : FileObject hb m)
    (G : GrowingFrame W m m') : FileObject hb m' := by
  obtain ⟨o, ho, hl, hw, hk, hs⟩ := h
  obtain ⟨o', h2, l2, w2, k2, s2, _⟩ := G.obj hb o ho
  exact ⟨o', h2, l2.trans hl, w2.trans hw, k2.trans hk, s2.trans hs⟩

theorem encode8_zero : encode 8 (0 : BitVec 8) = [.val 0] := by
  simp [encode, List.range_succ]

theorem encode8_one : encode 8 (1 : BitVec 8) = [.val 1] := by
  simp [encode, List.range_succ]

/-- The new `bzFile`, with the first `k` bytes of `u` copied. -/
structure Opened (hb : Nat) (f : Ptr) (k : Nat) (u : ByteArray) (m : Mem) : Prop where
  object : FileObject hb m
  handle : At m hb 0 (encodePtr f)
  bufN : At m hb 5008 (encode 32 (BitVec.ofNat 32 k))
  writing : At m hb 5012 [.val 0]
  bzalloc : At m hb 5072 (encodePtr .null)
  bzfree : At m hb 5080 (encodePtr .null)
  opaque_ : At m hb 5088 (encodePtr .null)
  lastErr : At m hb 5096 (encode 32 (0 : BitVec 32))
  bytes : ∀ j < k, At m hb (8 + j) [.val (u.get! j).toBitVec]

/-- The stores of `bzlib.c:1117-1124` into the `bzFile`, in order. -/
def fieldWrites (hb : Nat) (f : Ptr) : List (Nat × Nat × List Byte) :=
  [(hb, 5096, encode 32 (0 : BitVec 32)), (hb, 5100, encode 8 (0 : BitVec 8)),
    (hb, 0, encodePtr f), (hb, 5008, encode 32 (0 : BitVec 32)),
    (hb, 5012, encode 8 (0 : BitVec 8)), (hb, 5072, encodePtr .null), (hb, 5080, encodePtr .null),
    (hb, 5088, encodePtr .null)]

theorem fieldWrites_frame (m : Mem) (hb : Nat) (f : Ptr) :
    Frame (fun b _ => b = hb) m (putList (fieldWrites hb f) m) := by
  refine putList_frame _ m fun p hp k _ _ => ?_
  simp only [fieldWrites, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem opened_fields {m : Mem} {hb : Nat} (h : FileObject hb m) (f : Ptr) (u : ByteArray) :
    Opened hb f 0 u (putList (fieldWrites hb f) m) := by
  have hin : ∀ p ∈ fieldWrites hb f,
      ∃ o n, Reg m p.1 o n ∧ o ≤ p.2.1 ∧ p.2.1 + p.2.2.length ≤ o + n := by
    intro p hp
    simp only [fieldWrites, List.mem_cons, List.not_mem_nil, or_false] at hp
    refine ⟨0, 5104, ?_⟩
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨h.reg, Nat.zero_le _, by simp only [encodePtr_length, encode_length]; omega⟩
  have hap : (fieldWrites hb f).Pairwise Apart := by
    simp only [fieldWrites, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Apart, Disj, encodePtr_length, encode_length,
      List.Pairwise.nil, and_true, false_implies, implies_true]
    omega
  have at_ : ∀ o bs, (hb, o, bs) ∈ fieldWrites hb f → At (putList (fieldWrites hb f) m) hb o bs :=
    fun o bs c => putList_at _ hin hap (hb, o, bs) c
  exact
    { object := h.frame (fieldWrites_frame m hb f).growing
      handle := at_ _ _ (by simp [fieldWrites])
      bufN := at_ _ _ (by simp [fieldWrites])
      writing := by
        rw [← encode8_zero]
        exact at_ _ _ (by simp [fieldWrites])
      bzalloc := at_ _ _ (by simp [fieldWrites])
      bzfree := at_ _ _ (by simp [fieldWrites])
      opaque_ := at_ _ _ (by simp [fieldWrites])
      lastErr := at_ _ _ (by simp [fieldWrites])
      bytes := fun j hj => absurd hj (Nat.not_lt_zero j) }

/-- A `getelementptr` from the start of the `bzFile` to a field. -/
theorem run_field {m : Mem} {hb : Nat} (h : Reg m hb 0 5104) (d : Nat) (hd : d ≤ 5104) :
    (gep (.mem hb 0) [(d : Int)]).run m = .ok (.mem hb (d : Int), m) := by
  have := run_gep1 h (z := 0) (d : Int) (by omega) (by omega) (by omega) (by omega)
  rwa [Int.zero_add] at this

/-- `bzf->strm.field`: two steps. -/
theorem run_field2 {m : Mem} {hb : Nat} (h : Reg m hb 0 5104) (d d' : Nat) (hd : d + d' ≤ 5104) :
    (gep (.mem hb (d : Int)) [(d' : Int)]).run m = .ok (.mem hb ((d + d' : Nat) : Int), m) := by
  have := run_gep1 h (z := (d : Int)) (d' : Int) (by omega) (by omega) (by omega) (by omega)
  rwa [← Int.natCast_add] at this

/-- **The fields of the new `bzFile`** (`bzlib.c:1117-1124`), after `BZ_SETERR(BZ_OK)`. -/
theorem goes_fields {E : Env} {e : Option (Nat × Nat)} {n hb : Nat} {m : Mem} (h : ErrOk e n m)
    (ho : FileObject hb m) (file : Ptr) (v s : Bits 32) (u : Ptr) (nu : Bits 32) :
    Goes E 5 (.bb64 (errPtr e) file v s u nu (.mem hb 0)) m
      (.bb82 u nu (errPtr e) v s (.mem hb 0))
      (putList (fieldWrites hb file) (setErr m e 0)) := by
  refine Goes.trans (n := 2) (n' := 3) (goes_setErr h 0
    (t := .bb66 (errPtr e) file v s u nu (.mem hb 0))
    (l' := .bb67 (errPtr e) file v s u nu (.mem hb 0)) rfl rfl) ?_
  have r0 := (ho.frame (setErr_frame m e 0).growing).reg
  have ho' := ho.frame (setErr_frame m e 0).growing
  generalize setErr m e 0 = m0 at *
  obtain ⟨o, hx, hl, -⟩ := ho'
  refine Goes.trans (n := 1) (n' := 2) (m' := m0)
    (l' := .bb69 (errPtr e) file v s u nu (.mem hb 0)) (Goes.one ?_) ?_
  · simp only [step, bb67, run_bind, run_ne_null E (usable_mem hx hl), mem_ne, Bits.run_branch,
      ↓reduceIte, run_pure]
  have r1 : Reg (putBytes m0 hb 5096 (encode 32 (0 : BitVec 32))) hb 0 5104 := r0.put
  refine Goes.trans (n := 1) (n' := 1) (m' := putBytes m0 hb 5096 (encode 32 (0 : BitVec 32)))
    (l' := .bb71 (errPtr e) file v s u nu (.mem hb 0)) (Goes.one ?_) (Goes.one ?_)
  · have g := run_field r0 5096 (by omega)
    norm_num at g
    have w := run_store' r0 (0 : BitVec 32) (a := 8) (k := 5096) (z := 5096) (by norm_num)
      (by omega) (by omega) (by omega)
    simp only [step, bb69, run_bind, g, w, run_pure]
  · generalize hm1 : putBytes m0 hb 5096 (encode 32 (0 : BitVec 32)) = m1 at *
    let m2 := putBytes m1 hb 5100 (encode 8 (0 : BitVec 8))
    let m3 := putBytes m2 hb 0 (encodePtr file)
    let m4 := putBytes m3 hb 5008 (encode 32 (0 : BitVec 32))
    let m5 := putBytes m4 hb 5012 (encode 8 (0 : BitVec 8))
    let m6 := putBytes m5 hb 5072 (encodePtr .null)
    let m7 := putBytes m6 hb 5080 (encodePtr .null)
    let m8 := putBytes m7 hb 5088 (encodePtr .null)
    have r2 : Reg m2 hb 0 5104 := r1.put
    have r3 : Reg m3 hb 0 5104 := r2.put
    have r4 : Reg m4 hb 0 5104 := r3.put
    have r5 : Reg m5 hb 0 5104 := r4.put
    have r6 : Reg m6 hb 0 5104 := r5.put
    have r7 : Reg m7 hb 0 5104 := r6.put
    have g1 := run_field r1 5100 (by omega)
    have w1 : _ = Except.ok ((), m2) := run_store' r1 (0 : BitVec 8) (a := 4) (k := 5100)
      (z := 5100) (by norm_num) (by omega) (by omega) (by omega)
    have g2 := run_gep0 r2 (z := 0) (by omega) (by omega)
    have w2 : _ = Except.ok ((), m3) := run_storePtr' r2 (p := file) (k := 0) (z := 0)
      (by norm_num) (by omega) (by omega) (by omega)
    have g3 := run_field r3 5008 (by omega)
    have w3 : _ = Except.ok ((), m4) := run_store' r3 (0 : BitVec 32) (a := 8) (k := 5008)
      (z := 5008) (by norm_num) (by omega) (by omega) (by omega)
    have g4 := run_field r4 5012 (by omega)
    have w4 : _ = Except.ok ((), m5) := run_store' r4 (0 : BitVec 8) (a := 4) (k := 5012)
      (z := 5012) (by norm_num) (by omega) (by omega) (by omega)
    have g5 := run_field r5 5016 (by omega)
    have g5' := run_field2 r5 5016 56 (by omega)
    have w5 : _ = Except.ok ((), m6) := run_storePtr' r5 (p := .null) (k := 5072) (z := 5072)
      (by norm_num) (by omega) (by omega) (by omega)
    have g6 := run_field r6 5016 (by omega)
    have g6' := run_field2 r6 5016 64 (by omega)
    have w6 : _ = Except.ok ((), m7) := run_storePtr' r6 (p := .null) (k := 5080) (z := 5080)
      (by norm_num) (by omega) (by omega) (by omega)
    have g7 := run_field r7 5016 (by omega)
    have g7' := run_field2 r7 5016 72 (by omega)
    have w7 : _ = Except.ok ((), m8) := run_storePtr' r7 (p := .null) (k := 5088) (z := 5088)
      (by norm_num) (by omega) (by omega) (by omega)
    norm_num at g1 g2 g3 g4 g5 g5' g6 g6' g7 g7'
    have last : putList (fieldWrites hb file) m0 = m8 := by
      simp only [fieldWrites, putList, List.foldl_cons, List.foldl_nil, hm1]
      rfl
    rw [last]
    simp only [step, bb71, run_bind, g1, w1, g2, w2, g3, w3, g4, w4, g5, g5', w5, g6, g6', w6,
      g7, g7', w7, run_pure, Bits.phi]

/-! ## The copy -/

/-- The loop ends when nothing is left, whatever `unused` is. -/
theorem goes_copied {E : Env} (m : Mem) (p : Ptr) (arg : Ptr) (v s : Bits 32) (q : Ptr) :
    Goes E 1 (.bb82 p (0 : BitVec 32) arg v s q) m (.bb96 arg v s q) m := by
  refine Goes.one ?_
  simp only [step, bb82, run_bind, bits_simp, show BitVec.slt (0 : BitVec 32) 0 = false from rfl,
    Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]

/-- `bzf->bufN++`. -/
theorem run_incr {k : Nat} (hk : k < 5000) (m : Mem) :
    (add true false (Bits.ofBitVec (BitVec.ofNat 32 k)) (Bits.ofBitVec (1 : BitVec 32))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (k + 1)), m) := by
  have no : ¬ BitVec.saddOverflow (BitVec.ofNat 32 k) (1 : BitVec 32) = true := by
    have h1 : (1 : BitVec 32).toInt = 1 := by decide
    unfold BitVec.saddOverflow
    rw [toInt_ofNat32 k (by omega), h1]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  rw [run_add_nsw no, BitVec.ofNat_add]
  rfl

/-- `nUnused--`. -/
theorem run_decr {j : Nat} (hj : j < 5000) (m : Mem) :
    (add true false (Bits.ofBitVec (BitVec.ofNat 32 (j + 1)))
      (Bits.ofBitVec (BitVec.ofInt 32 (-1)))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 j), m) := by
  have no : ¬ BitVec.saddOverflow (BitVec.ofNat 32 (j + 1)) (BitVec.ofInt 32 (-1)) = true := by
    have h1 : (BitVec.ofInt 32 (-1)).toInt = -1 := by decide
    unfold BitVec.saddOverflow
    rw [toInt_ofNat32 (j + 1) (by omega), h1]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  have e : BitVec.ofNat 32 (j + 1) + BitVec.ofInt 32 (-1) = BitVec.ofNat 32 j := by
    have h1 : (BitVec.ofInt 32 (-1)).toNat = 4294967295 := by decide
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1]
    omega
  rw [run_add_nsw no, e]

/-- `bzf->bufN` as an index. -/
theorem run_bufN {k : Nat} (hk : k < 5000) (m : Mem) :
    (Bits.index ((Bits.ofBitVec (BitVec.ofNat 32 k)).signExtend 64)).run m =
      .ok ((k : Int), m) := by
  simp only [bits_simp]
  rw [Bits.run_index, BitVec.toInt_signExtend_of_le (by omega), toInt_ofNat32 _ (by omega)]

/-- `nUnused > 0`. -/
theorem slt_succ {j : Nat} (hj : j < 5000) :
    BitVec.slt (0 : BitVec 32) (BitVec.ofNat 32 (j + 1)) = true := by
  have h0 : (0 : BitVec 32).toInt = 0 := by decide
  rw [BitVec.slt_iff_toInt_lt, toInt_ofNat32 _ (by omega), h0]
  omega

/-- The byte at `unused`. -/
theorem run_source {m : Mem} {ub o : Nat} {c : Byte} (live : ∃ x, m[ub]? = some x ∧ x.live = true)
    (src : At m ub o [c]) : (loadByte (.mem ub (o : Int)) 1).run m = .ok (c, m) := by
  obtain ⟨x, hx, hl⟩ := live
  obtain ⟨x', hx', hs, he⟩ := src
  rw [hx, Option.some.injEq] at hx'
  subst hx'
  rw [List.length_singleton] at hs
  have ha := run_access (o := (o : Int)) (align := 1) (n := 1) hx hl (by omega) (by omega)
    (by omega)
  rw [Int.toNat_natCast] at ha
  have h0 := he 0 (by simp)
  rw [Nat.add_zero, List.getElem?_cons_zero] at h0
  rw [run_loadByte_raw ha, getElem!_def, h0]

/-- `unused + 1`. -/
theorem run_next {m : Mem} {ub o : Nat} {c : Byte} (live : ∃ x, m[ub]? = some x ∧ x.live = true)
    (src : At m ub o [c]) :
    (gep (.mem ub (o : Int)) [1]).run m = .ok (.mem ub ((o + 1 : Nat) : Int), m) := by
  obtain ⟨x, hx, hl⟩ := live
  obtain ⟨x', hx', hs, -⟩ := src
  rw [hx, Option.some.injEq] at hx'
  subst hx'
  rw [List.length_singleton] at hs
  rw [run_gep hx hl (by
    simp only [inbounds, decide_eq_true_eq]
    omega), List.sum_cons, List.sum_nil, Int.add_zero, Int.natCast_add]
  rfl

/-- One byte (`bzlib.c:1127-1129`). -/
theorem goes_byte {E : Env} {m : Mem} {hb ub uo k j : Nat} {f : Ptr} {u : ByteArray}
    (arg : Ptr) (v s : Bits 32) (ne : ub ≠ hb) (h : Opened hb f k u m)
    (hk : k + (j + 1) ≤ 5000)
    (live : ∃ x, m[ub]? = some x ∧ x.live = true)
    (src : At m ub (uo + k) [.val (u.get! k).toBitVec]) :
    ∃ m', Goes E 2 (.bb82 (.mem ub ((uo + k : Nat) : Int)) (BitVec.ofNat 32 (j + 1)) arg v s
        (.mem hb 0)) m
      (.bb82 (.mem ub ((uo + (k + 1) : Nat) : Int)) (BitVec.ofNat 32 j) arg v s (.mem hb 0)) m' ∧
      Opened hb f (k + 1) u m' ∧ Frame (fun b _ => b = hb) m m' := by
  have r := h.object.reg
  let c : Byte := .val (u.get! k).toBitVec
  let m1 := putBytes m hb (8 + k) [c]
  let m2 := putBytes m1 hb 5008 (encode 32 (BitVec.ofNat 32 (k + 1)))
  have r1 : Reg m1 hb 0 5104 := r.put
  have F1 : Frame (fun b _ => b = hb) m m1 := (frame_put m hb (8 + k) [c]).mono fun _ _ w => w.1
  have F2 : Frame (fun b _ => b = hb) m1 m2 := (frame_put m1 hb 5008 _).mono fun _ _ w => w.1
  refine ⟨m2, ?_, ?_, F1.trans F2⟩
  · refine Goes.trans (n := 1) (n' := 1) (m' := m)
      (l' := .bb84 arg v s (.mem hb 0) (.mem ub ((uo + k : Nat) : Int)) (BitVec.ofNat 32 (j + 1)))
      (Goes.one ?_) (Goes.one ?_)
    · simp only [step, bb82, run_bind, bits_simp, slt_succ (show j < 5000 by omega),
        Bits.run_branch, ↓reduceIte, run_pure]
    · have l0 := run_source live src
      have g8 := run_field r 8 (by omega)
      have g5 := run_field r 5008 (by omega)
      have l1 := run_load32 r (z := ((5008 : Nat) : Int)) (k := 5008) (a := 8) rfl h.bufN
        (by omega)
      have ix := run_bufN (show k < 5000 by omega) m
      have g8' := run_field2 r 8 k (by omega)
      have w1 : (storeByte c (.mem hb ((8 + k : Nat) : Int)) 1).run m = .ok ((), m1) := by
        rw [run_storeByte]
        exact run_storeBytes' r rfl (Nat.zero_le _) (by rw [List.length_singleton]; omega)
          (Nat.mod_one _)
      have g5' := run_field r1 5008 (by omega)
      have l2 := run_load32 r1 (z := ((5008 : Nat) : Int)) (k := 5008) (a := 8) rfl
        (h.bufN.put (b' := hb) (o' := 8 + k) (bs' := [c]) (by
          unfold Disj
          rw [enc32_length, List.length_singleton]
          omega)) (by omega)
      have ad := run_incr (show k < 5000 by omega) m1
      have w2 : _ = Except.ok ((), m2) := run_store' r1 (BitVec.ofNat 32 (k + 1)) (a := 8)
        (k := 5008) (z := ((5008 : Nat) : Int)) rfl (by omega) (by omega) (by omega)
      have live2 : ∃ x, m2[ub]? = some x ∧ x.live = true := by
        obtain ⟨x, hx, hl⟩ := live
        obtain ⟨y, hy, ly, _⟩ := (F1.trans F2).obj ub x hx
        exact ⟨y, hy, ly.trans hl⟩
      have gu := run_next live2 ((F1.trans F2).at_ src fun _ _ _ w => ne w)
      have dc := run_decr (show j < 5000 by omega) m2
      show (bb84 E arg v s (.mem hb 0) (.mem ub ((uo + k : Nat) : Int))
          (BitVec.ofNat 32 (j + 1))).run m = .ok (.jump (.bb82 (.mem ub ((uo + k + 1 : Nat) : Int))
            (BitVec.ofNat 32 j) arg v s (.mem hb 0)), m2)
      clear_value m1 m2
      unfold bb84
      rw [run_bind, l0]; dsimp only
      rw [run_bind, show (8 : Int) = ((8 : Nat) : Int) from rfl, g8]; dsimp only
      rw [run_bind, show (5008 : Int) = ((5008 : Nat) : Int) from rfl, g5]; dsimp only
      rw [run_bind, l1]; dsimp only
      rw [run_bind, ix]; dsimp only
      rw [run_bind, g8']; dsimp only
      rw [run_bind, w1]; dsimp only
      rw [run_bind, g5']; dsimp only
      rw [run_bind, l2]; dsimp only
      rw [run_bind, ad]; dsimp only
      rw [run_bind, w2]; dsimp only
      rw [run_bind, gu]; dsimp only
      rw [run_bind, dc]; dsimp only
      rw [run_pure]
      rfl
  · have keep : ∀ {o bs}, At m hb o bs → (o + bs.length ≤ 8 + k ∨ 8 + k + 1 ≤ o) →
        (o + bs.length ≤ 5008 ∨ 5012 ≤ o) → At m2 hb o bs := by
      intro o bs ha h1 h2
      refine (ha.put (b' := hb) (o' := 8 + k) (bs' := [c]) ?_).put (b' := hb) (o' := 5008) ?_
      · unfold Disj
        simp only [List.length_singleton]
        omega
      · unfold Disj
        rw [enc32_length]
        omega
    have l8 := encodePtr_length
    exact
      { object := h.object.frame (F1.trans F2).growing
        handle := keep h.handle (by rw [l8]; omega) (by rw [l8]; omega)
        bufN := at_put (r1.sub (o' := 5008) (n' := 4) (by omega) (by omega)) (by rw [enc32_length])
        writing := keep h.writing (by omega) (by omega)
        bzalloc := keep h.bzalloc (by omega) (by omega)
        bzfree := keep h.bzfree (by omega) (by omega)
        opaque_ := keep h.opaque_ (by omega) (by omega)
        lastErr := keep h.lastErr (by omega) (by omega)
        bytes := fun i hi => by
          rcases Nat.lt_or_ge i k with c' | c'
          · exact keep (h.bytes i c') (by simp only [List.length_singleton]; omega)
              (by simp only [List.length_singleton]; omega)
          · obtain rfl : i = k := by omega
            exact (at_put (n := 1) (r.sub (by omega) (by omega)) (by simp)).put (by
              unfold Disj
              simp only [List.length_singleton]
              omega) }

/-- **The loop** (`bzlib.c:1126-1130`): `j` bytes are left, from byte `k`. -/
theorem goes_copy {E : Env} {hb ub uo : Nat} {f : Ptr} {u : ByteArray} (arg : Ptr) (v s : Bits 32)
    (ne : ub ≠ hb) : ∀ (j k : Nat) (m : Mem), k + j ≤ 5000 → Opened hb f k u m →
    (∃ x, m[ub]? = some x ∧ x.live = true) →
    (∀ i, k ≤ i → i < k + j → At m ub (uo + i) [.val (u.get! i).toBitVec]) →
    ∃ m', Goes E (2 * j + 1) (.bb82 (.mem ub ((uo + k : Nat) : Int)) (BitVec.ofNat 32 j) arg v s
        (.mem hb 0)) m (.bb96 arg v s (.mem hb 0)) m' ∧
      Opened hb f (k + j) u m' ∧ Frame (fun b _ => b = hb) m m' := by
  intro j
  induction j with
  | zero => exact fun k m _ h _ _ => ⟨m, goes_copied m _ arg v s _, h, Frame.refl _ m⟩
  | succ j ih =>
    intro k m hk h live src
    obtain ⟨m1, g1, h1, F1⟩ := goes_byte arg v s ne h hk live (src k (Nat.le_refl _) (by omega))
    obtain ⟨x, hx, hl⟩ := live
    obtain ⟨x', hx', hl', _⟩ := F1.obj ub x hx
    obtain ⟨m2, g2, h2, F2⟩ := ih (k + 1) m1 (by omega) h1 ⟨x', hx', hl'.trans hl⟩
      fun i i1 i2 => F1.at_ (src i (by omega) (by omega)) fun _ _ _ w => ne w
    refine ⟨m2, (g1.trans g2).mono (by omega), ?_, F1.trans F2⟩
    rw [show k + (j + 1) = k + 1 + j by omega]
    exact h2

end Bzip2.Bridge.Fn.BZ2_bzReadOpen
