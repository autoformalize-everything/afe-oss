import fn.BZ2_bzReadOpen.Copy
import fn.BZ2_bzBuffToBuffDecompress.InitialHandle

/-!
# `BZ2_bzReadOpen`: the call of `BZ2_bzDecompressInit`, and what follows (`bzlib.c:1133-1141`)

The initializer is used through its `Spec` alone. Its precondition is met by the new `bzFile`
(`Opened.streamPre`: the three null pointers of `bzlib.c:1123-1125`) and by `malloc`
(`init_alloc`, from `Attempt`).

* `goes_init_fails`: the allocation of the `DState` fails. `*bzerror` is `BZ_MEM_ERROR`, the
  `bzFile` is freed and the function returns null.
* `goes_init_ok`: it succeeds. `Built` says what the memory then holds: the handle that is
  returned.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzReadOpen

open Bzip2.Bridge
open Bzip2.Oracle.Stream (Alloc)
open Bzip2.Bridge.Fn.BZ2_decompress (At Reg Bytes Disj Frame GrowingFrame frame_put at_put
  run_gep0 run_load32 run_storePtr' enc32_length encodePtr_length Layout Ghost AllocatorFields
  write_eq_putBytes)
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)
open Bzip2.Bridge.Fn.BZ2_bzDecompressInit (Address Region StreamPre Allocation Callbacks modeBits
  badVerbosity initialState resultMemory)
open Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress (callbacks write_frame Later block maxBlock)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (HeapObject)

/-- The stream meets `BZ2_bzDecompressInit`'s precondition. -/
theorem Opened.streamPre {hb k : Nat} {f : Ptr} {u : ByteArray} {m : Mem}
    (h : Opened hb f k u m) : StreamPre m (strm hb) callbacks := by
  obtain ⟨o, ho, hl, hw, _, hs⟩ := h.object
  exact
    { region := ⟨show 5016 % 8 = 0 by decide, o, ho, hl, hw, by
        rw [hs]; exact Nat.le_of_ble_eq_true rfl⟩
      alloc := readPtr_of_at h.bzalloc
      free := readPtr_of_at h.bzfree
      context := readPtr_of_at h.opaque_
      contextUsable := usable_null m }

/-- `BZ2_bzDecompressInit`'s choice of callbacks changes only the two slots. -/
theorem installed_frame (m : Mem) (hb : Nat) :
    Frame (Bytes hb 5072 16) m (callbacks.installed m (strm hb)) := by
  have w : ∀ (m : Mem) (i : Nat) (bs : List Byte), (i = 56 ∨ i = 64) → bs.length = 8 →
      Frame (Bytes hb 5072 16) m (BZ2_bzDecompressInit.write m (strm hb) i bs) := by
    intro m i bs hi hl
    rw [write_eq_putBytes]
    refine (frame_put m _ _ bs).mono fun b k c => ?_
    obtain ⟨c0, c1, c2⟩ := c
    have c1 : 5016 + i ≤ k := c1
    have c2 : k < 5016 + i + bs.length := c2
    exact ⟨c0, by omega, by omega⟩
  exact (w m 56 _ (Or.inl rfl) (encodePtr_length _)).trans (w _ 64 _ (Or.inr rfl)
    (encodePtr_length _))

theorem installed_bzfree {m : Mem} {hb : Nat} (h : Reg m hb 0 5104) :
    At (callbacks.installed m (strm hb)) hb 5080 (encodePtr (.fn "default_bzfree")) := by
  show At (BZ2_bzDecompressInit.write (BZ2_bzDecompressInit.write m (strm hb) 56
    (encodePtr (.fn "default_bzalloc"))) (strm hb) 64 (encodePtr (.fn "default_bzfree"))) hb 5080 _
  rw [write_eq_putBytes _ _ 64]
  have r := ((write_frame m (strm hb) 56 (encodePtr (.fn "default_bzalloc"))).reg h).sub
    (o' := 5080) (n' := 8) (by omega) (by omega)
  exact at_put r (by rw [encodePtr_length])

/-! ## The allocation of the `DState` -/

/-- **What `BZ2_bzDecompressInit` asks of the allocator** (`bzlib.c:508`), from one `malloc`. -/
theorem init_alloc {E : Env} {hb k : Nat} {f : Ptr} {u : ByteArray} {m : Mem} {a : Alloc}
    (h : Opened hb f k u m) (one : Attempt E (callbacks.installed m (strm hb)) 64144 a) :
    ∃ r : Allocation, r.Call E callbacks (strm hb) m ∧ r.Room (strm hb) ∧ r.Matches a ∧
      ((a.take = none ∧ r.target = none ∧ r.memory = callbacks.installed m (strm hb)) ∨
        ∃ x a', a.take = some a' ∧ r.target = some ⟨m.size, 0⟩ ∧
          r.memory = (callbacks.installed m (strm hb)).push (block 64144 x)) := by
  have sz : (callbacks.installed m (strm hb)).size = m.size := (installed_frame m hb).size
  have hs := h.streamPre.region
  have call : ∀ r : Allocation,
      (E.call "malloc" [.int 64 (Bits.ofBitVec (BitVec.ofNat 64 64144))]).run
        (callbacks.installed m (strm hb)) = .ok (.ptr r.ptr, r.memory) →
      r.Call E callbacks (strm hb) m := by
    intro r e
    refine ⟨Or.inl rfl, ?_⟩
    rw [ite_eq_left (show callbacks.allocName = "default_bzalloc" from rfl)]
    unfold default_bzalloc.Malloc
    have b : default_bzalloc.bytes 64144 1 = BitVec.ofNat 64 64144 := by decide
    rw [b]
    exact e
  unfold Attempt at one
  cases t : a.take with
  | none =>
    rw [t] at one
    refine ⟨⟨callbacks.installed m (strm hb), none, a.afterFailure⟩, call _ one, ?_, ?_,
      Or.inl ⟨rfl, rfl, rfl⟩⟩
    · intro d hd
      cases hd
    · unfold Allocation.Matches
      rw [t]
      exact ⟨rfl, rfl⟩
  | some a' =>
    rw [t] at one
    obtain ⟨x, e⟩ := one
    rw [sz] at e
    refine ⟨⟨(callbacks.installed m (strm hb)).push (block 64144 x), some ⟨m.size, 0⟩, a'⟩,
      call _ e, ?_, ?_, Or.inr ⟨x, a', rfl, rfl, rfl⟩⟩
    · rintro d hd
      cases hd
      obtain ⟨al, o, ho, hl, hw, hz⟩ := hs
      have lt := (Array.getElem?_eq_some_iff.mp ho).1
      obtain ⟨o', ho', l', w', _, z', _⟩ := (installed_frame m hb).obj _ o ho
      refine ⟨⟨al, o', ?_, l'.trans hl, w'.trans hw, by omega⟩,
        ⟨rfl, block 64144 x, ?_, rfl, rfl, by simp [block]⟩, Or.inl (Nat.ne_of_lt lt)⟩
      · rw [Array.getElem?_push, ite_eq_right (by rw [sz]; exact Nat.ne_of_lt lt), ho']
      · rw [Array.getElem?_push, ite_eq_left (by rw [sz])]
    · unfold Allocation.Matches
      rw [t]
      exact ⟨rfl, rfl⟩

/-! ## The failure -/

/-- `BZ_SETERR(ret); free(bzf); return NULL` (`bzlib.c:1134-1135`). -/
theorem goes_failed {E : Env} {e : Option (Nat × Nat)} {n hb : Nat} {m : Mem} (h : ErrOk e n m)
    (ho : FileObject hb m) (r : BitVec 32)
    (free : ∀ (m : Mem) b obj, m[b]? = some obj → obj.kind = .heap → obj.live = true →
      (E.call "free" [.ptr (.mem b 0)]).run m = .ok (.void, m.set! b { obj with live := false })) :
    ∃ m1 x, Frame (fun b k => errBytes e b k ∨ b = hb) m m1 ∧ m1[hb]? = some x ∧ x.kind = .heap ∧
      (∀ b o, e = some (b, o) → b ≠ hb → At m1 b o (encode 32 r)) ∧
      Goes E 5 (.bb100 (errPtr e) (.mem hb 0) r) m (.bb120 .null)
        (m1.set! hb { x with live := false }) := by
  have F0 := setErr_frame m e r
  have ho0 := ho.frame F0.growing
  have at0 := setErr_at h r
  have g := goes_setErr (E := E) h r (l := .bb100 (errPtr e) (.mem hb 0) r)
    (t := .bb102 (errPtr e) (.mem hb 0) r) (l' := .bb103 (.mem hb 0) r) rfl rfl
  generalize setErr m e r = m0 at *
  have r0 := ho0.reg
  let m1 := putBytes m0 hb 5096 (encode 32 r)
  have F1 := frame_put m0 hb 5096 (encode 32 r)
  obtain ⟨x, hx, hl, -, hk, -⟩ := ho0.frame F1.growing
  obtain ⟨x0, hx0, hl0, -⟩ := ho0
  refine ⟨m1, x, (F0.mono fun _ _ => Or.inl).trans (F1.mono fun _ _ w => Or.inr w.1), hx, hk,
    fun b o he ne => (at0 b o he).put (Or.inl ne), ?_⟩
  refine g.trans (n' := 3) (Goes.trans (n := 1) (n' := 2) (m' := m0) (l' := .bb105 (.mem hb 0) r)
    (Goes.one ?_) (Goes.trans (n := 1) (n' := 1) (m' := m1) (l' := .bb107 (.mem hb 0))
      (Goes.one ?_) (Goes.one ?_)))
  · simp only [step, bb103, run_bind, run_ne_null E (usable_mem hx0 hl0), mem_ne, Bits.run_branch,
      ↓reduceIte, run_pure]
  · have w : _ = Except.ok ((), m1) := run_store' r0 r (a := 8) (k := 5096)
      (z := ((5096 : Nat) : Int)) rfl (by omega) (by omega) (by omega)
    show (bb105 E (.mem hb 0) r).run m0 = _
    unfold bb105
    rw [run_bind, show (5096 : Int) = ((5096 : Nat) : Int) from rfl,
      run_field r0 5096 (by omega)]; dsimp only
    rw [run_bind, w]
    rfl
  · have fr := free m1 hb x hx hk hl
    have ok : ∀ v ∈ [Val.ptr (.mem hb 0)], ArgOk m1 v := by
      intro v hv
      rw [List.mem_singleton] at hv
      subst hv
      exact (usable_mem (o := 0) hx hl)
    show (bb107 E (.mem hb 0)).run m1 = _
    unfold bb107
    dsimp only
    rw [run_bind, run_callExt ok, fr]
    rfl

/-! ## The success -/

/-- The layout of a new handle: the `DState` is object `db`, and there are no block arrays. -/
def layout (hb db : Nat) : Layout :=
  { db := db, d := 0, sb := hb, s := 5016, ib := hb, io := 8, inputStart := 0,
    initialNext := encodePtr (.mem hb 8), pb := 0, tb := 0, t := 0, lb := 0, l := 0,
    allocName := "default_bzalloc", context := .null, heap := fun _ _ => False,
    owns := fun _ o k _ _ => o = 0 ∧ k = .heap }

theorem layout_place (hb db : Nat) : Place hb (layout hb db) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => id, fun _ _ _ _ _ => id, fun _ _ _ => ⟨rfl, rfl⟩⟩

/-- What the memory holds beside the Oracle's state. -/
def ghost (v : BitVec 32) : Ghost :=
  { currBlockNo := 0, verbosity := v, combinedCRC := 0, totalIn := 0 }

/-- The handle that is returned, but for the file: `n` bytes of `u` are unread. -/
structure Built (hb db : Nat) (f : Ptr) (v : BitVec 32) (small : Bool) (n : Nat) (u : ByteArray)
    (m : Mem) : Prop where
  object : FileObject hb m
  handle : At m hb 0 (encodePtr f)
  bufN : At m hb 5008 (encode 32 (BitVec.ofNat 32 n))
  writing : At m hb 5012 [.val 0]
  nextIn : At m hb 5016 (encodePtr (.mem hb 8))
  availIn : At m hb 5024 (encode 32 (BitVec.ofNat 32 n))
  bzfree : At m hb 5080 (encodePtr (.fn "default_bzfree"))
  opaque_ : At m hb 5088 (encodePtr .null)
  lastErr : At m hb 5096 (encode 32 (0 : BitVec 32))
  initialised : At m hb 5100 [.val 1]
  bytes : ∀ j < n, At m hb (8 + j) [.val (u.get! j).toBitVec]
  state : HeapObject m db 0 64144
  stream : BZ2_bzDecompress.Handle (layout hb db) (ghost v) (initialState small) m

/-- What the initializer stored for a new stream is still there: `bzalloc`, and each of its other
stores into the stream and the `DState` (`initWrites`). -/
def Wrote (hb db : Nat) (v : BitVec 32) (small : Bool) (m : Mem) : Prop :=
  At m hb 5072 (encodePtr (.fn "default_bzalloc")) ∧
    ∀ p ∈ BZ2_decompress.initWrites (strm hb) ⟨db, 0⟩ v small, At m p.1 p.2.1 p.2.2

/-- What the last block writes (`bzlib.c:1137-1140`). -/
def Last (hb : Nat) : Nat → Nat → Prop := fun b k => Bytes hb 5016 12 b k ∨ Bytes hb 5100 1 b k

/-- It writes nothing that `BZ2_bzDecompress` keeps between calls. -/
theorem last_free {hb db : Nat} {small : Bool} (ne : db ≠ hb) (b k : Nat) (w : Last hb b k) :
    ¬ BZ2_bzDecompress.Kept (layout hb db) (initialState small).parser b k := by
  have no : ∀ c : Bool, ((initialState small).parser.hasTt = true → c = true) ∧
      ((initialState small).parser.hasLl16 = true → c = true) ∧
      ((initialState small).parser.hasLl4 = true → c = true) := fun c =>
    ⟨fun h => (Bool.false_ne_true h).elim, fun h => (Bool.false_ne_true h).elim,
      fun h => (Bool.false_ne_true h).elim⟩
  obtain ⟨n1, n2, n3⟩ := no false
  have hb0 : b = hb := by rcases w with w | w <;> exact w.1
  have r : (5016 ≤ k ∧ k < 5028) ∨ k = 5100 := by
    rcases w with ⟨-, w1, w2⟩ | ⟨-, w1, w2⟩ <;> omega
  rintro ((⟨c, -⟩ | ⟨-, c1, c2⟩ | ⟨c, -⟩ | ⟨c, -⟩ | ⟨c, -⟩) | ⟨-, c1, c2⟩ | ⟨-, c1, c2⟩)
  · exact ne (c.symm.trans hb0)
  · have c1 : 5016 + 56 ≤ k := c1
    have c2 : k < 5016 + 56 + 24 := c2
    omega
  · exact Bool.false_ne_true (n1 c)
  · exact Bool.false_ne_true (n2 c)
  · exact Bool.false_ne_true (n3 c)
  · have c1 : 5016 + 12 ≤ k := c1
    have c2 : k < 5016 + 12 + 8 := c2
    omega
  · have c1 : 5016 + 36 ≤ k := c1
    have c2 : k < 5016 + 36 + 20 := c2
    omega

/-- **The last block** (`bzlib.c:1137-1141`), on a stream that the initializer has filled in. -/
theorem goes_last {E : Env} {hb db n : Nat} {f : Ptr} {u : ByteArray} {v : BitVec 32}
    {small : Bool} {m : Mem} (ho : FileObject hb m) (ne : db ≠ hb) (hn : n ≤ 5000)
    (handle : At m hb 0 (encodePtr f)) (bufN : At m hb 5008 (encode 32 (BitVec.ofNat 32 n)))
    (writing : At m hb 5012 [.val 0]) (bzfree : At m hb 5080 (encodePtr (.fn "default_bzfree")))
    (opaque_ : At m hb 5088 (encodePtr .null))
    (lastErr : At m hb 5096 (encode 32 (0 : BitVec 32)))
    (bytes : ∀ j < n, At m hb (8 + j) [.val (u.get! j).toBitVec])
    (state : HeapObject m db 0 64144)
    (stream : BZ2_bzDecompress.Handle (layout hb db) (ghost v) (initialState small) m) :
    ∃ m', Goes E 1 (.bb109 (.mem hb 0)) m (.bb120 (.mem hb 0)) m' ∧
      Built hb db f v small n u m' ∧ Frame (Last hb) m m' := by
  have r0 := ho.reg
  let m1 := putBytes m hb 5024 (encode 32 (BitVec.ofNat 32 n))
  let m2 := putBytes m1 hb 5016 (encodePtr (.mem hb 8))
  let m3 := putBytes m2 hb 5100 (encode 8 (1 : BitVec 8))
  have r1 : Reg m1 hb 0 5104 := r0.put
  have r2 : Reg m2 hb 0 5104 := r1.put
  have l8 := encodePtr_length
  have F1 : Frame (Last hb) m m1 := (frame_put m hb 5024 _).mono fun b k c => by
    obtain ⟨c0, c1, c2⟩ := c
    rw [enc32_length] at c2
    exact Or.inl ⟨c0, by omega, by omega⟩
  have F2 : Frame (Last hb) m1 m2 := (frame_put m1 hb 5016 _).mono fun b k c => by
    obtain ⟨c0, c1, c2⟩ := c
    rw [l8] at c2
    exact Or.inl ⟨c0, by omega, by omega⟩
  have F3 : Frame (Last hb) m2 m3 := (frame_put m2 hb 5100 _).mono fun b k c => by
    obtain ⟨c0, c1, c2⟩ := c
    rw [encode_length] at c2
    exact Or.inr ⟨c0, by omega, by omega⟩
  have F := (F1.trans F2).trans F3
  have keep : ∀ {o bs}, At m hb o bs → (o + bs.length ≤ 5016 ∨ 5028 ≤ o) →
      (o + bs.length ≤ 5100 ∨ 5101 ≤ o) → At m3 hb o bs := fun ha h1 h2 =>
    F.at_ ha fun k k1 k2 w => by
      rcases w with ⟨-, w1, w2⟩ | ⟨-, w1, w2⟩ <;> omega
  refine ⟨m3, Goes.one ?_, ?_, F⟩
  · have ld := run_load32 r0 (z := ((5008 : Nat) : Int)) (k := 5008) (a := 8) rfl bufN (by omega)
    have w1 : _ = Except.ok ((), m1) := run_store' r0 (BitVec.ofNat 32 n) (a := 8) (k := 5024)
      (z := ((5024 : Nat) : Int)) rfl (by omega) (by omega) (by omega)
    have w2 : _ = Except.ok ((), m2) := run_storePtr' r1 (p := .mem hb 8) (k := 5016)
      (z := ((5016 : Nat) : Int)) rfl (by omega) (by omega) (by omega)
    have w3 : _ = Except.ok ((), m3) := run_store' r2 (1 : BitVec 8) (a := 4) (k := 5100)
      (z := ((5100 : Nat) : Int)) rfl (by omega) (by omega) (by omega)
    show (bb109 E (.mem hb 0)).run m = .ok (.jump (.bb120 (.mem hb 0)), m3)
    have g1 := run_field r0 5008 (by omega)
    have g2 := run_field r0 5016 (by omega)
    have g3 := run_field2 r0 5016 8 (by omega)
    have g4 := run_field r1 8 (by omega)
    have g5 := run_gep0 r1 (z := ((8 : Nat) : Int)) (by omega) (by omega)
    have g6 := run_field r1 5016 (by omega)
    have g7 := run_gep0 r1 (z := ((5016 : Nat) : Int)) (by omega) (by omega)
    have g8 := run_field r2 5100 (by omega)
    clear_value m1 m2 m3
    unfold bb109
    rw [run_bind, show (5008 : Int) = ((5008 : Nat) : Int) from rfl, g1]; dsimp only
    rw [run_bind, ld]; dsimp only
    rw [run_bind, show (5016 : Int) = ((5016 : Nat) : Int) from rfl, g2]; dsimp only
    rw [run_bind, show (8 : Int) = ((8 : Nat) : Int) from rfl, g3]; dsimp only
    rw [run_bind, w1]; dsimp only
    rw [run_bind, g4]; dsimp only
    rw [run_bind, g5]; dsimp only
    rw [run_bind, g6]; dsimp only
    rw [run_bind, g7]; dsimp only
    rw [run_bind, show ((8 : Nat) : Int) = 8 from rfl, w2]; dsimp only
    rw [run_bind, show (5100 : Int) = ((5100 : Nat) : Int) from rfl, g8]; dsimp only
    rw [run_bind, w3]
    rfl
  · have a2 : At m2 hb 5016 (encodePtr (.mem hb 8)) :=
      at_put (r1.sub (o' := 5016) (n' := 8) (by omega) (by omega)) (by rw [l8])
    have a1 : At m1 hb 5024 (encode 32 (BitVec.ofNat 32 n)) :=
      at_put (r0.sub (o' := 5024) (n' := 4) (by omega) (by omega)) (by rw [enc32_length])
    have d : ∀ {o n o' n' : Nat}, o + n ≤ o' ∨ o' + n' ≤ o → Disj hb o n hb o' n' := fun h =>
      Or.inr h
    exact
      { object := ho.frame F.growing
        handle := keep handle (by rw [l8]; omega) (by rw [l8]; omega)
        bufN := keep bufN (by rw [enc32_length]; omega) (by rw [enc32_length]; omega)
        writing := keep writing (by rw [List.length_singleton]; omega)
          (by rw [List.length_singleton]; omega)
        nextIn := a2.put (d (by rw [l8]; omega))
        availIn := (a1.put (d (by rw [l8]; omega))).put (d (by rw [enc32_length]; omega))
        bzfree := keep bzfree (by omega) (by rw [l8]; omega)
        opaque_ := keep opaque_ (by omega) (by rw [l8]; omega)
        lastErr := keep lastErr (by omega) (by rw [enc32_length]; omega)
        initialised := by
          rw [← encode8_one]
          exact at_put (n := 1) (r2.sub (by omega) (by omega)) (by rw [encode_length])
        bytes := fun j hj => keep (bytes j hj) (by rw [List.length_singleton]; omega)
          (by rw [List.length_singleton]; omega)
        state := HeapObject.frame state F.growing
        stream := stream.frame F.growing (last_free ne) }

/-- Each of the initializer's stores is there after all of them. -/
theorem init_written {m : Mem} {s d : Address} (hs : Region m s 80) (hd : Region m d 64144)
    (hsd : s.block ≠ d.block ∨ s.offset + 80 ≤ d.offset ∨ d.offset + 64144 ≤ s.offset)
    (v : BitVec 32) (small : Bool) :
    ∀ p ∈ BZ2_decompress.initWrites s d v small,
      At (BZ2_decompress.putList (BZ2_decompress.initWrites s d v small) m) p.1 p.2.1 p.2.2 := by
  have rs : Reg m s.block s.offset 80 := hs.2
  have rd : Reg m d.block d.offset 64144 := hd.2
  refine BZ2_decompress.putList_at _ ?_ ?_
  · intro p hp
    simp only [BZ2_decompress.initWrites, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    all_goals
      first
        | exact ⟨_, _, rd, by dsimp only; omega,
            by dsimp only; simp only [encodePtr_length, encode_length]; omega⟩
        | exact ⟨_, _, rs, by dsimp only; omega,
            by dsimp only; simp only [encodePtr_length, encode_length]; omega⟩
  · simp only [BZ2_decompress.initWrites, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, BZ2_decompress.Apart, Disj, encodePtr_length,
      encode_length, List.Pairwise.nil, and_true, false_implies, implies_true]
    omega

/-! ## The call -/

/-- The block of the call (`bzlib.c:1133-1134`), for whatever the initializer returns. -/
theorem goes_call {E : Env} {hb : Nat} {m m' : Mem} (h : Reg m hb 0 5104) (arg : Ptr)
    (v s r : BitVec 32)
    (call : (E.call "BZ2_bzDecompressInit" [.ptr (strm hb).ptr, .int 32 (Bits.ofBitVec v),
      .int 32 (Bits.ofBitVec s)]).run m = .ok (.int 32 (Bits.ofBitVec r), m')) :
    Goes E 1 (.bb96 arg v s (.mem hb 0)) m
      (if r != 0 then .bb100 arg (.mem hb 0) r else .bb109 (.mem hb 0)) m' := by
  have g := run_field h 5016 (by omega)
  have ne : Bits.ne (Bits.ofBitVec r) (Bits.ofBitVec (0 : BitVec 32)) = Bits.ofBool (r != 0) := by
    simp only [bits_simp]
  refine Goes.one ?_
  show (bb96 E arg v s (.mem hb 0)).run m = _
  unfold bb96
  rw [run_bind, show (5016 : Int) = ((5016 : Nat) : Int) from rfl, g]; dsimp only
  rw [run_bind, run_bind, show Ptr.mem hb ((5016 : Nat) : Int) = (strm hb).ptr from rfl, call]
  cases c : (r != 0) <;>
    simp only [Val.asInt, ↓reduceDIte, run_pure, run_bind, ne, c, Bits.run_branch,
      Bool.false_eq_true, ↓reduceIte]

/-- **The initializer runs out of memory** (`bzlib.c:508`, `bzlib.c:1134-1135`). -/
theorem goes_init_fails {E : Env}
    (spec : BZ2_bzDecompressInit.Spec E (E.call "BZ2_bzDecompressInit"))
    {e : Option (Nat × Nat)} {n hb k : Nat} {f : Ptr} {u : ByteArray} {m : Mem}
    (he : ErrOk e n m) (h : Opened hb f k u m) (room : StackRoom E m 0) {v : BitVec 32}
    (hv : badVerbosity v = false) (small : Bool) {a : Alloc} (none_ : a.take = none)
    (one : Attempt E (callbacks.installed m (strm hb)) 64144 a)
    (free : ∀ (m : Mem) b obj, m[b]? = some obj → obj.kind = .heap → obj.live = true →
      (E.call "free" [.ptr (.mem b 0)]).run m = .ok (.void, m.set! b { obj with live := false })) :
    ∃ m1 x, Frame (fun b k => errBytes e b k ∨ b = hb) m m1 ∧ m1[hb]? = some x ∧ x.kind = .heap ∧
      (∀ b o, e = some (b, o) → b ≠ hb → At m1 b o (encode 32 (BitVec.ofInt 32 (-3)))) ∧
      Goes E 6 (.bb96 (errPtr e) v (modeBits 32 small) (.mem hb 0)) m (.bb120 .null)
        (m1.set! hb { x with live := false }) := by
  obtain ⟨r, hc, hr, hm, c⟩ := init_alloc h one
  obtain ⟨-, target, memory⟩ := c.resolve_right (by rintro ⟨_, _, t, _⟩; rw [none_] at t; cases t)
  have call := (spec.2 m (strm hb) v small callbacks r a room hv h.streamPre hc hr hm)
  simp only [Bzip2.Oracle.Stream.Decompress.init, none_] at call
  have call := call.1
  have mem : resultMemory r (strm hb) v none = callbacks.installed m (strm hb) := by
    unfold resultMemory
    rw [target]
    exact memory
  rw [mem] at call
  have F := installed_frame m hb
  have g := goes_call h.object.reg (errPtr e) v (modeBits 32 small) (BitVec.ofInt 32 (-3)) call
  rw [show (BitVec.ofInt 32 (-3) != 0) = true by decide, ite_eq_left rfl] at g
  obtain ⟨m1, x, F1, hx, hk, at_, g1⟩ := goes_failed (he.frame F.growing)
    (h.object.frame F.growing) (BitVec.ofInt 32 (-3)) free
  exact ⟨m1, x, (F.mono fun _ _ w => Or.inr w.1).trans F1, hx, hk, at_,
    (g.trans g1).mono (by omega)⟩

/-- **The initializer succeeds**, and the function returns the handle (`bzlib.c:1133-1141`). -/
theorem goes_init_ok {E : Env}
    (spec : BZ2_bzDecompressInit.Spec E (E.call "BZ2_bzDecompressInit"))
    {hb k : Nat} {f : Ptr} {u : ByteArray} {m : Mem} (arg : Ptr) (h : Opened hb f k u m)
    (hk : k ≤ 5000) (room : StackRoom E m 0) {v : BitVec 32} (hv : badVerbosity v = false)
    (small : Bool) {a a' : Alloc} (some_ : a.take = some a')
    (one : Attempt E (callbacks.installed m (strm hb)) 64144 a) :
    ∃ m', Goes E 2 (.bb96 arg v (modeBits 32 small) (.mem hb 0)) m (.bb120 (.mem hb 0)) m' ∧
      Built hb m.size f v small k u m' ∧ Wrote hb m.size v small m' ∧ m'.size = m.size + 1 ∧
      GrowingFrame (fun b _ => b = hb ∨ m.size ≤ b) m m' := by
  obtain ⟨r, hc, hr, hm, c⟩ := init_alloc h one
  obtain ⟨x, _, -, target, memory⟩ := c.resolve_left (by rintro ⟨t, _⟩; rw [some_] at t; cases t)
  have call := (spec.2 m (strm hb) v small callbacks r a room hv h.streamPre hc hr hm)
  simp only [Bzip2.Oracle.Stream.Decompress.init, some_] at call
  have call := call.1
  change _ = Except.ok (_, resultMemory r (strm hb) v (some (initialState small))) at call
  let d : Address := ⟨m.size, 0⟩
  have mem : resultMemory r (strm hb) v (some (initialState small)) =
      BZ2_bzDecompressInit.initialized r.memory (strm hb) d v (initialState small) := by
    unfold resultMemory
    rw [target]
  rw [mem] at call
  have lt : hb < m.size := BZ2_bzDecompress.lt_of_reg h.object.reg
  obtain ⟨regS, regD, -⟩ := hr d target
  have F0 := installed_frame m hb
  have sz : (callbacks.installed m (strm hb)).size = m.size := F0.size
  have G0 : ∀ W, GrowingFrame W (callbacks.installed m (strm hb)) r.memory := fun W => by
    rw [memory]
    exact growing_push _ _ _ (by simp [block])
  have G1 := G0 (Bytes hb 5072 16)
  have F2 := initialized_writes r.memory (strm hb) d v small
  -- the bytes of the `bzFile` outside the stream's first 56 and the two callback slots
  have G : GrowingFrame (fun b k => b = m.size ∨ Bytes hb 5016 72 b k) m
      (BZ2_bzDecompressInit.initialized r.memory (strm hb) d v (initialState small)) := by
    refine ((F0.growing.trans G1).mono fun b k w => ?_).trans (F2.growing.mono fun b k w => ?_)
    · obtain ⟨c0, c1, c2⟩ := w
      exact Or.inr ⟨c0, by omega, by omega⟩
    · rcases w with w | ⟨c0, c1, c2⟩
      · exact Or.inl w.1
      · have c1 : 5016 ≤ k := c1
        have c2 : k < 5016 + 56 := c2
        exact Or.inr ⟨c0, by omega, by omega⟩
  have keep : ∀ {o bs}, At m hb o bs → (o + bs.length ≤ 5016 ∨ 5088 ≤ o) →
      At (BZ2_bzDecompressInit.initialized r.memory (strm hb) d v (initialState small)) hb o bs :=
    fun ha h1 => G.at_ ha fun i i1 i2 w => by
      rcases w with w | ⟨-, w1, w2⟩ <;> omega
  have free : At (BZ2_bzDecompressInit.initialized r.memory (strm hb) d v (initialState small)) hb
      5080 (encodePtr (.fn "default_bzfree")) := by
    refine F2.at_ ((G0 fun _ _ => False).at_ (installed_bzfree h.object.reg) fun _ _ _ => id)
      fun i i1 i2 w => ?_
    rcases w with ⟨c0, -⟩ | ⟨-, c1, c2⟩
    · exact (Nat.ne_of_lt lt) c0
    · have c2 : i < 5016 + 56 := c2
      omega
  have fields : AllocatorFields (layout hb m.size) r.memory := by
    refine BZ2_decompress.allocatorFields_installed (c := callbacks) (m := m) h.streamPre rfl rfl
      (fun i _ => ?_) (usable_null _)
    rw [memory]
    show ((callbacks.installed m (strm hb)).push (block 64144 x))[hb]?.bind _ =
      (callbacks.installed m (strm hb))[hb]?.bind _
    rw [Array.getElem?_push, ite_eq_right (by omega)]
  have stream := BZ2_bzDecompress.handle_initialized r.memory (strm hb) d v small regS regD
    (Or.inl (Nat.ne_of_lt lt)) (layout hb m.size) rfl rfl rfl rfl rfl fields (fun _ => False.elim)
    (fun _ => False.elim)
  have state : HeapObject (BZ2_bzDecompressInit.initialized r.memory (strm hb) d v
      (initialState small)) m.size 0 64144 := by
    refine HeapObject.frame ⟨rfl, block 64144 x, ?_, rfl, rfl, rfl, by simp [block]⟩ F2.growing
    rw [memory, Array.getElem?_push, ite_eq_left sz.symm]
  have l8 := encodePtr_length
  have g := goes_call h.object.reg arg v (modeBits 32 small) 0 call
  rw [show ((0 : BitVec 32) != 0) = false from rfl, ite_eq_right Bool.false_ne_true] at g
  obtain ⟨m', g', built, F3⟩ := goes_last (E := E) (h.object.frame G) (Nat.ne_of_gt lt) hk
    (keep h.handle (by rw [l8]; omega)) (keep h.bufN (by rw [enc32_length]; omega))
    (keep h.writing (by rw [List.length_singleton]; omega)) free (keep h.opaque_ (by omega))
    (keep h.lastErr (by omega))
    (fun j hj => keep (h.bytes j hj) (by rw [List.length_singleton]; omega)) state stream
  have wrote : Wrote hb m.size v small m' := by
    refine ⟨F3.at_ (F2.at_ fields.alloc fun i i1 i2 w => ?_) fun i i1 i2 w => ?_,
      fun p hp => ?_⟩
    · have i1 : 5016 + 56 ≤ i := i1
      rcases w with ⟨c0, -⟩ | ⟨-, c1, c2⟩
      · exact (Nat.ne_of_lt lt) c0
      · have c2 : i < 5016 + 56 := c2
        omega
    · have i1 : 5016 + 56 ≤ i := i1
      rw [l8] at i2
      have i2 : i < 5016 + 56 + 8 := i2
      rcases w with ⟨-, c1, c2⟩ | ⟨-, c1, c2⟩ <;> omega
    · have a := init_written regS regD (Or.inl (Nat.ne_of_lt lt)) v small p hp
      rw [← BZ2_decompress.initialized_eq] at a
      refine F3.at_ a fun i i1 i2 w => ?_
      have hb0 : p.1 = hb := by rcases w with w | w <;> exact w.1
      have r : (5016 ≤ i ∧ i < 5028) ∨ i = 5100 := by
        rcases w with ⟨-, w1, w2⟩ | ⟨-, w1, w2⟩ <;> omega
      simp only [BZ2_decompress.initWrites, List.mem_cons, List.not_mem_nil, or_false, strm,
        d] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl
      all_goals
        dsimp only at i1 i2 hb0
        simp only [encodePtr_length, encode_length] at i2
        omega
  refine ⟨m', g.trans g', built, wrote, ?_, (G.mono fun b k w => ?_).trans
    (F3.growing.mono fun b k w => ?_)⟩
  · rw [F3.size, F2.size, memory, Array.size_push, sz]
  · rcases w with w | w
    · exact Or.inr (by omega)
    · exact Or.inl w.1
  · rcases w with w | w
    · exact Or.inl w.1
    · exact Or.inl w.1

end Bzip2.Bridge.Fn.BZ2_bzReadOpen
