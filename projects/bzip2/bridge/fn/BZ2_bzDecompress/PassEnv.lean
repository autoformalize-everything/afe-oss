import fn.BZ2_bzDecompress.Between

/-!
# `BZ2_bzDecompress`: what one pass of the loop takes from its caller

`Handle L g s m` (`Between.lean`) is the decompressor's memory. A pass of the loop
(`bzlib.c:817-853`) also reads what belongs to the caller, stated here:

* `Source L p t m`: the input window of the call, `next_in` and `avail_in` at `p.inp[p.pos,
  p.inEnd)`, and `total_in = t + p.pos`;
* `Sink L p nextOut ob oo A m`: the output window, `next_out = nextOut` and `avail_out = A`, and
  the buffer of `A` bytes at byte `oo` of object `ob` when `A > 0`;
* `Tables32`: the two constant tables, `BZ2_crc32Table` and `BZ2_rNums`.

`Outside L p m b k` says that a byte of `m` is none of the decompressor's: outside the `DState`,
the stream's 80 bytes, the block arrays that exist and the allocator's bytes. All of the above is
`Outside`. `PassWrites` are the bytes a pass may change, and each of the three predicates is
carried over a `GrowingFrame` of them (`Source.carry`, `Sink.carry`, `Tables32.carry`), so that
the next pass can be run.

`Made`: the objects that a pass leaves are the caller's and the block arrays of the new state.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzDecompress

open Bzip2.Bridge
open Bzip2.Oracle
open Bzip2.Bridge.Fn.BZ2_decompress (Layout Ghost PState At Reg Frame GrowingFrame Preserves Bytes
  Disj cap Cursor Input WorkBytes enc32_length encodePtr_length)

/-- The block arrays that exist. -/
def Arrays (L : Layout) (p : PState) : Nat → Nat → Prop := fun b k =>
  (p.hasTt = true ∧ Bytes L.tb L.t (4 * cap p) b k) ∨
  (p.hasLl16 = true ∧ Bytes L.tb L.t (2 * cap p) b k) ∨
  (p.hasLl4 = true ∧ Bytes L.lb L.l ((1 + cap p) / 2) b k)

/-- A byte of an object of `m` that is none of the decompressor's. -/
structure Outside (L : Layout) (p : PState) (m : Mem) (b k : Nat) : Prop where
  old : b < m.size
  d : ¬ Bytes L.db L.d 64144 b k
  s : ¬ Bytes L.sb L.s 80 b k
  arrays : ¬ Arrays L p b k
  heap : ¬ L.heap b k

/-- The bytes a pass may change: the `DState`, the stream's first 44 bytes (`bz_stream` up to
`total_out_hi32`, `bzlib.h:58-67`), the block arrays, the allocator's bytes and the `A` bytes of
the output buffer. -/
def PassWrites (L : Layout) (p : PState) (ob oo A : Nat) : Nat → Nat → Prop := fun b k =>
  Bytes L.db L.d 64144 b k ∨ Bytes L.sb L.s 44 b k ∨ Arrays L p b k ∨ L.heap b k ∨
    Bytes ob oo A b k

theorem Outside.not_writes {L p m b k ob oo A} (h : Outside L p m b k)
    (buf : ¬ Bytes ob oo A b k) : ¬ PassWrites L p ob oo A b k := by
  rintro (c | c | c | c | c)
  · exact h.d c
  · exact h.s ⟨c.1, c.2.1, by have := c.2.2; omega⟩
  · exact h.arrays c
  · exact h.heap c
  · exact buf c

/-! ## Frames over old objects -/

/-- Only the bytes of the objects there are matter to a frame. -/
theorem Preserves.mono_old {W W' : Nat → Nat → Prop} {m m' : Mem} (h : Preserves W m m')
    (hw : ∀ b k, b < m.size → W b k → W' b k) : Preserves W' m m' := by
  intro b obj hb
  have old : b < m.size := by
    rcases Nat.lt_or_ge b m.size with c | c
    · exact c
    · rw [Array.getElem?_eq_none c] at hb
      cases hb
  obtain ⟨y, hy, l, w, kd, sz, ad, bytes⟩ := h b obj hb
  exact ⟨y, hy, l, w, kd, sz, ad, fun k n => bytes k fun c => n (hw b k old c)⟩

theorem GrowingFrame.mono_old {W W' : Nat → Nat → Prop} {m m' : Mem} (h : GrowingFrame W m m')
    (hw : ∀ b k, b < m.size → W b k → W' b k) : GrowingFrame W' m m' :=
  ⟨h.same, Preserves.mono_old h.obj hw⟩

/-- A frame keeps the bytes it does not write, `At` form. -/
theorem Preserves.at_ {W : Nat → Nat → Prop} {m m' : Mem} {b o : Nat} {bs : List Byte}
    (P : Preserves W m m') (h : At m b o bs) (free : ∀ k, o ≤ k → k < o + bs.length → ¬ W b k) :
    At m' b o bs :=
  at_preserves P h free

/-- An object of `m` stays, with its metadata. -/
theorem Preserves.object {W : Nat → Nat → Prop} {m m' : Mem} {b : Nat} {obj : Obj}
    (P : Preserves W m m') (h : m[b]? = some obj) :
    ∃ obj', m'[b]? = some obj' ∧ obj'.live = obj.live ∧ obj'.writable = obj.writable ∧
      obj'.bytes.size = obj.bytes.size := by
  obtain ⟨y, hy, l, w, _, sz, _, _⟩ := P b obj h
  exact ⟨y, hy, l, w, sz⟩

/-! ## The layout after a pass -/

/-- What a pass does to the layout: it may set the `pos` object and the arrays' places, and every
byte of an old object in an array of the new state was one of the old state's or the
allocator's. The arrays' `Shape` (`BZ2_decompress/State.lean`) passes on. -/
structure Moved (L L' : Layout) (p p' : PState) (m : Mem) : Prop where
  layout : L' = { L with pb := L'.pb, tb := L'.tb, t := L'.t, lb := L'.lb, l := L'.l }
  arrays : ∀ b k, b < m.size → Arrays L' p' b k → Arrays L p b k ∨ L.heap b k
  shape : BZ2_decompress.Shape p → BZ2_decompress.Shape p'

namespace Moved

variable {L L' : Layout} {p p' : PState} {m : Mem}

theorem db (h : Moved L L' p p' m) : L'.db = L.db := by rw [h.layout]
theorem d (h : Moved L L' p p' m) : L'.d = L.d := by rw [h.layout]
theorem sb (h : Moved L L' p p' m) : L'.sb = L.sb := by rw [h.layout]
theorem s (h : Moved L L' p p' m) : L'.s = L.s := by rw [h.layout]
theorem ib (h : Moved L L' p p' m) : L'.ib = L.ib := by rw [h.layout]
theorem io (h : Moved L L' p p' m) : L'.io = L.io := by rw [h.layout]
theorem heap (h : Moved L L' p p' m) : L'.heap = L.heap := by rw [h.layout]
theorem inputStart (h : Moved L L' p p' m) : L'.inputStart = L.inputStart := by rw [h.layout]
theorem initialNext (h : Moved L L' p p' m) : L'.initialNext = L.initialNext := by rw [h.layout]
theorem owns (h : Moved L L' p p' m) : L'.owns = L.owns := by rw [h.layout]
theorem allocName (h : Moved L L' p p' m) : L'.allocName = L.allocName := by rw [h.layout]
theorem context (h : Moved L L' p p' m) : L'.context = L.context :=
  congrArg (·.context) h.layout

/-- The same layout and arrays. -/
theorem refl (L : Layout) (p p' : PState) (m : Mem)
    (tt : p'.hasTt = p.hasTt) (ll16 : p'.hasLl16 = p.hasLl16) (ll4 : p'.hasLl4 = p.hasLl4)
    (bs : p'.blockSize100k = p.blockSize100k) : Moved L L p p' m := by
  refine ⟨rfl, fun b k _ h => Or.inl ?_, fun h => ⟨by rw [tt, ll16, ll4, bs]; exact h.level,
    by rw [tt, ll16, ll4]; exact h.one⟩⟩
  have c : cap p' = cap p := by unfold cap; rw [bs]
  unfold Arrays at h ⊢
  rwa [tt, ll16, ll4, c] at h

/-- A byte that was outside the decompressor stays outside it. -/
theorem outside {m' : Mem} (h : Moved L L' p p' m) (size : m.size ≤ m'.size) {b k : Nat}
    (o : Outside L p m b k) : Outside L' p' m' b k := by
  refine ⟨Nat.lt_of_lt_of_le o.old size, ?_, ?_, fun c => ?_, ?_⟩
  · rw [h.db, h.d]; exact o.d
  · rw [h.sb, h.s]; exact o.s
  · rcases h.arrays b k o.old c with c | c
    · exact o.arrays c
    · exact o.heap c
  · rw [h.heap]; exact o.heap

/-- And the writes of the next pass are among this pass's, on the objects of `m`. -/
theorem writes (h : Moved L L' p p' m) {ob oo A oo' A' : Nat} (lo : oo ≤ oo')
    (hi : oo' + A' ≤ oo + A) :
    ∀ b k, b < m.size → PassWrites L' p' ob oo' A' b k → PassWrites L p ob oo A b k := by
  intro b k old c
  unfold PassWrites at c ⊢
  rw [h.db, h.d, h.sb, h.s, h.heap] at c
  rcases c with c | c | c | c | c
  · exact Or.inl c
  · exact Or.inr (Or.inl c)
  · rcases h.arrays b k old c with c | c
    · exact Or.inr (Or.inr (Or.inl c))
    · exact Or.inr (Or.inr (Or.inr (Or.inl c)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl c)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    unfold Bytes at c ⊢
    omega

end Moved

/-! ## The input window -/

/-- **The input window of a call** (`bzlib.h:58-62`): the bytes `p.inp[p.pos, p.inEnd)` that are
left, at byte `L.io + p.pos` of object `L.ib`, `next_in` and `avail_in` at them, and `total_in`
at `t + p.pos`. -/
structure Source (L : Layout) (p : PState) (t : BitVec 64) (m : Mem) : Prop where
  pos_le : p.pos ≤ p.inEnd
  end_le : p.inEnd ≤ p.inp.size
  small : p.inEnd - p.pos < 2 ^ 32
  availIn : At m L.sb (L.s + 8) (encode 32 (BitVec.ofNat 32 (p.inEnd - p.pos)))
  totalLo : At m L.sb (L.s + 12) (encode 32 ((t + BitVec.ofNat 64 p.pos).extractLsb' 0 32))
  totalHi : At m L.sb (L.s + 16) (encode 32 ((t + BitVec.ofNat 64 p.pos).extractLsb' 32 32))
  cursor : Cursor L p.pos p.inEnd m
  obj : p.pos < p.inEnd → ∃ o, m[L.ib]? = some o ∧ o.live = true ∧ L.io + p.inEnd ≤ o.bytes.size
  bytes : ∀ k, p.pos ≤ k → k < p.inEnd → At m L.ib (L.io + k) [.val (p.inp.get! k).toBitVec]
  outside : ∀ k, p.pos ≤ k → k < p.inEnd → Outside L p m L.ib (L.io + k)

/-- Ranges that share no byte, from a byte-by-byte statement. -/
theorem disj_of_not_bytes {b o n b' o' n' : Nat} (h0 : 0 < n) (h1 : 0 < n')
    (h : ∀ k, o ≤ k → k < o + n → ¬ Bytes b' o' n' b k) : Disj b o n b' o' n' := by
  unfold Disj
  by_cases e : b = b'
  · subst e
    by_contra c
    have c1 : o' < o + n := by omega
    have c2 : o < o' + n' := by omega
    exact h (max o o') (le_max_left _ _) (by omega) ⟨rfl, le_max_right _ _, by omega⟩
  · exact Or.inl e

/-- The input, as `BZ2_decompress` needs it, with `pos` at any object past the input. -/
theorem Source.input {L p t m} (h : Source L p t m) {pb : Nat} (hpb : m.size ≤ pb)
    (lt : p.pos < p.inEnd) : Input { L with pb := pb } p m := by
  have o := h.outside
  refine ⟨h.obj lt, h.bytes, ?_, ?_, fun k k1 k2 c => ?_⟩
  · show Disj L.ib (L.io + p.pos) (p.inEnd - p.pos) L.db L.d 64144
    refine disj_of_not_bytes (by omega) (by omega) fun k k1 k2 => ?_
    have := (o (k - L.io) (by omega) (by omega)).d
    rwa [show L.io + (k - L.io) = k by omega] at this
  · show Disj L.ib (L.io + p.pos) (p.inEnd - p.pos) L.sb L.s 80
    refine disj_of_not_bytes (by omega) (by omega) fun k k1 k2 => ?_
    have := (o (k - L.io) (by omega) (by omega)).s
    rwa [show L.io + (k - L.io) = k by omega] at this
  · have out := o k k1 k2
    rcases c with c | c
    · have old := out.old
      have e : L.ib = pb := c.1
      omega
    · exact out.arrays c

/-- The window over a frame that keeps the stream's input fields and every byte outside the
decompressor in the window. -/
theorem Source.carry {L L' : Layout} {p : PState} {t : BitVec 64} {m m' : Mem}
    {W : Nat → Nat → Prop} (h : Source L p t m) (moved : Moved L L' p p m)
    (F : GrowingFrame W m m')
    (stream : ∀ k, L.s ≤ k → k < L.s + 20 → ¬ W L.sb k)
    (window : ∀ k, p.pos ≤ k → k < p.inEnd → ¬ W L.ib (L.io + k)) : Source L' p t m' := by
  have keep : ∀ o bs, At m L.sb o bs → L.s ≤ o → o + bs.length ≤ L.s + 20 → At m' L.sb o bs :=
    fun o bs ha h0 h1 => Preserves.at_ F.obj ha fun k k1 k2 => stream k (by omega) (by omega)
  have keep4 : ∀ o (v : BitVec 32), At m L.sb o (encode 32 v) → L.s ≤ o → o + 4 ≤ L.s + 20 →
      At m' L.sb o (encode 32 v) := fun o v ha h0 h1 =>
    keep o _ ha h0 (by rw [enc32_length]; exact h1)
  refine
    { pos_le := h.pos_le
      end_le := h.end_le
      small := h.small
      availIn := by rw [moved.sb, moved.s]; exact keep4 _ _ h.availIn (by omega) (by omega)
      totalLo := by rw [moved.sb, moved.s]; exact keep4 _ _ h.totalLo (by omega) (by omega)
      totalHi := by rw [moved.sb, moved.s]; exact keep4 _ _ h.totalHi (by omega) (by omega)
      cursor := ?_
      obj := fun lt => ?_
      bytes := fun k k1 k2 => ?_
      outside := fun k k1 k2 => ?_ }
  · have c := h.cursor
    have e : L'.nextBytes p.pos = L.nextBytes p.pos := by
      unfold Layout.nextBytes
      rw [moved.inputStart, moved.initialNext, moved.ib, moved.io]
    refine ⟨by rw [moved.inputStart]; exact c.start, by rw [e]; exact c.len, ?_, fun lt => ?_⟩
    · rw [moved.sb, moved.s, e]
      exact keep _ _ c.slot (by omega) (by rw [c.len]; omega)
    · rw [e, moved.ib, moved.io]
      exact c.ready lt
  · obtain ⟨o, ho, live, size⟩ := h.obj lt
    obtain ⟨o', ho', l, _, sz⟩ := Preserves.object F.obj ho
    rw [moved.ib, moved.io]
    exact ⟨o', ho', l.trans live, by rw [sz]; exact size⟩
  · rw [moved.ib, moved.io]
    refine Preserves.at_ F.obj (h.bytes k k1 k2) fun j j1 j2 => ?_
    rw [List.length_singleton] at j2
    rw [show j = L.io + k by omega]
    exact window k k1 k2
  · rw [moved.ib, moved.io]
    exact moved.outside F.same.1 (h.outside k k1 k2)

/-! ## The constant tables -/

/-- A table of `n` 32-bit words at `ptr`, in a live object that is neither the `DState`'s, the
stream's nor (when there is room for output) the buffer's, and whose bytes are `Outside`. -/
structure Table32 (L : Layout) (p : PState) (ob A : Nat) (m : Mem) (ptr : Ptr) (n : Nat)
    (entry : Nat → BitVec 32) (b o : Nat) : Prop where
  at_ptr : ptr = .mem b (o : Nat)
  obj : ∃ x, m[b]? = some x ∧ x.live = true ∧ o + 4 * n ≤ x.bytes.size ∧
    ∀ i < n, readBytes x.bytes (o + 4 * i) 4 = encode 32 (entry i)
  align : o % 4 = 0
  state : b ≠ L.db
  stream : b ≠ L.sb
  out : 0 < A → b ≠ ob
  outside : ∀ k, o ≤ k → k < o + 4 * n → Outside L p m b k

/-- `BZ2_crc32Table` and `BZ2_rNums` hold the Oracle's tables (`crctable.c`, `randtable.c`). -/
structure Tables32 (glob : String → Ptr) (L : Layout) (p : PState) (ob A : Nat) (m : Mem) :
    Prop where
  crc : ∃ b o, Table32 L p ob A m (glob "BZ2_crc32Table") 256
    (fun i => (Crc.table[i]!).toBitVec) b o
  rnums : ∃ b o, Table32 L p ob A m (glob "BZ2_rNums") 512
    (fun i => BitVec.ofNat 32 Bzip2.Oracle.Decompress.Block.Rand.rNums[i]!) b o

theorem readBytes_congr {a a' : Array Byte} {o n : Nat} (size : a'.size = a.size)
    (h : ∀ k, o ≤ k → k < o + n → a'[k]? = a[k]?) : readBytes a' o n = readBytes a o n := by
  unfold readBytes
  congr 1
  refine Array.ext_getElem? fun i => ?_
  simp only [Array.getElem?_extract, size]
  split
  · exact h _ (by omega) (by omega)
  · rfl

theorem Table32.carry {L L' : Layout} {p p' : PState} {ob A A' : Nat} {m m' : Mem} {ptr n entry b o}
    {W : Nat → Nat → Prop} (h : Table32 L p ob A m ptr n entry b o) (moved : Moved L L' p p' m)
    (F : GrowingFrame W m m') (free : ∀ k, Outside L p m b k → o ≤ k → k < o + 4 * n → ¬ W b k)
    (room : 0 < A' → 0 < A) : Table32 L' p' ob A' m' ptr n entry b o := by
  obtain ⟨x, hx, live, size, ent⟩ := h.obj
  obtain ⟨y, hy, l, _, _, sz, _, bytes⟩ := F.obj b x hx
  refine
    { at_ptr := h.at_ptr
      obj := ⟨y, hy, l.trans live, by rw [sz]; exact size, fun i hi => ?_⟩
      align := h.align
      state := by rw [moved.db]; exact h.state
      stream := by rw [moved.sb]; exact h.stream
      out := fun c => h.out (room c)
      outside := fun k k1 k2 => moved.outside F.same.1 (h.outside k k1 k2) }
  rw [← ent i hi]
  exact readBytes_congr sz fun k k1 k2 =>
    bytes k (free k (h.outside k (by omega) (by omega)) (by omega) (by omega))

/-- The tables over a frame that writes no `Outside` byte of them. -/
theorem Tables32.carry {glob : String → Ptr} {L L' : Layout} {p p' : PState} {ob A A' : Nat}
    {m m' : Mem} {W : Nat → Nat → Prop} (h : Tables32 glob L p ob A m)
    (moved : Moved L L' p p' m) (F : GrowingFrame W m m')
    (free : ∀ b k, Outside L p m b k → (0 < A → b ≠ ob) → ¬ W b k) (room : 0 < A' → 0 < A) :
    Tables32 glob L' p' ob A' m' := by
  obtain ⟨b, o, c⟩ := h.crc
  obtain ⟨b', o', r⟩ := h.rnums
  exact ⟨⟨b, o, c.carry moved F (fun k out _ _ => free b k out c.out) room⟩,
    ⟨b', o', r.carry moved F (fun k out _ _ => free b' k out r.out) room⟩⟩

/-! ## The output window -/

/-- **The output window of a call** (`bzlib.h:64-65`): `next_out` and `avail_out`, and when there
is room, the live, writable buffer of `A` bytes, none of them the decompressor's. -/
structure Sink (L : Layout) (p : PState) (nextOut : Ptr) (ob oo A : Nat) (m : Mem) : Prop where
  next : At m L.sb (L.s + 24) (encodePtr nextOut)
  avail : At m L.sb (L.s + 32) (encode 32 (BitVec.ofNat 32 A))
  A32 : A < 2 ^ 32
  buffer : 0 < A → nextOut = .mem ob (oo : Nat) ∧
    ∃ x, m[ob]? = some x ∧ x.live = true ∧ x.writable = true ∧ oo + A ≤ x.bytes.size
  outside : ∀ k, oo ≤ k → k < oo + A → Outside L p m ob k
  stream : Disj ob oo A L.sb L.s 80

/-- The window and the tables are what the output functions need (`OutWindow`). -/
theorem Sink.window {glob : String → Ptr} {L p nextOut ob oo A m} (h : Sink L p nextOut ob oo A m)
    (tables : Tables32 glob L p ob A m) (rnd : Bool) :
    ∃ W : OutWindow glob L p rnd A m, W.nextOut = nextOut ∧ W.ob = ob ∧ W.oo = oo := by
  obtain ⟨cb, co, c⟩ := tables.crc
  obtain ⟨rb, ro, r⟩ := tables.rnums
  obtain ⟨ocrc, hc, cl, cs, ce⟩ := c.obj
  obtain ⟨orn, hr, rl, rs, re⟩ := r.obj
  have kept : ∀ k, oo ≤ k → k < oo + A → ¬ Kept L p ob k := by
    intro k k1 k2 held
    have o := h.outside k k1 k2
    rcases held with (c | ⟨e, c1, c2⟩ | ⟨f, c⟩ | ⟨f, c⟩ | ⟨f, c⟩) | c | c
    · exact o.d c
    · exact o.s ⟨e, by omega, by omega⟩
    · exact o.arrays (Or.inl ⟨f, c⟩)
    · exact o.arrays (Or.inr (Or.inl ⟨f, c⟩))
    · exact o.arrays (Or.inr (Or.inr ⟨f, c⟩))
    · exact o.s ⟨c.1, by have := c.2.1; omega, by have := c.2.2; omega⟩
    · exact o.s ⟨c.1, by have := c.2.1; omega, by have := c.2.2; omega⟩
  let ob' : Obj := if hA : 0 < A then (h.buffer hA).2.choose else ocrc
  refine ⟨{
    nextOut := nextOut, ob := ob, oo := oo, obuf := ob', cb := cb, co := co, ocrc := ocrc,
    rb := rb, ro := ro, orn := orn, next := h.next, avail := h.avail, A32 := h.A32,
    buffer := fun hA => ?_, outKept := kept, outStream := h.stream, crc_glob := c.at_ptr,
    crc_obj := hc, crc_live := cl, crc_align := c.align, crc_size := cs, crc_entries := ce,
    crc_state := c.state, crc_stream := c.stream, crc_out := c.out,
    rnums := fun _ => ⟨r.at_ptr, hr, rl, r.align, rs, re, r.state, r.stream, r.out⟩ },
    rfl, rfl, rfl⟩
  obtain ⟨e, x⟩ := h.buffer hA
  have spec := x.choose_spec
  have : ob' = x.choose := by simp only [ob', hA, ↓reduceDIte]
  rw [this]
  exact ⟨e, spec⟩

/-- The window over a frame that keeps `next_out` and `avail_out`. -/
theorem Sink.carry {L L' : Layout} {p p' : PState} {nextOut : Ptr} {ob oo A : Nat} {m m' : Mem}
    {W : Nat → Nat → Prop} (h : Sink L p nextOut ob oo A m) (moved : Moved L L' p p' m)
    (F : GrowingFrame W m m') (stream : ∀ k, L.s + 24 ≤ k → k < L.s + 36 → ¬ W L.sb k) :
    Sink L' p' nextOut ob oo A m' := by
  refine
    { next := ?_, avail := ?_, A32 := h.A32, buffer := fun hA => ?_,
      outside := fun k k1 k2 => moved.outside F.same.1 (h.outside k k1 k2),
      stream := by rw [moved.sb, moved.s]; exact h.stream }
  · rw [moved.sb, moved.s]
    refine Preserves.at_ F.obj h.next fun k k1 k2 => ?_
    rw [encodePtr_length] at k2
    exact stream k (by omega) (by omega)
  · rw [moved.sb, moved.s]
    refine Preserves.at_ F.obj h.avail fun k k1 k2 => ?_
    rw [enc32_length] at k2
    exact stream k (by omega) (by omega)
  · obtain ⟨e, x, hx, live, wr, size⟩ := h.buffer hA
    obtain ⟨y, hy, l, w, sz⟩ := Preserves.object F.obj hx
    exact ⟨e, y, hy, l.trans live, w.trans wr, by rw [sz]; exact size⟩

/-! ## The objects a run makes -/

open Bzip2.Bridge.Fn.BZ2_decompress (Supplied NewObjects ArrayObj posObj idx kept kept_fields)

/-- The object `b` of `m` is live. -/
def Alive (m : Mem) (b : Nat) : Prop := ∃ o, m[b]? = some o ∧ o.live = true

/-- **The objects made between `m` and `m'`**, by a run from the parser state `p` to `p'`.

* `made`: a new object that is live in `m'` was live in `m₁`, which comes from `m`, with one stack
  object more (the parser's `pos`, at the address `E.stackPlace m 6` that `alloca` gives it, dead
  since), by stores and by calls of the caller's allocator
  (`Supplied`). These returned at most two blocks, and the object of each is that of a block array
  of `p'`, which `BZ2_bzDecompressEnd` frees. So a new object that stays is an array of `p'` or
  is something that the allocator itself made beside the blocks that it returned.
* `late`: a run from a label after the level byte (`decompress.c:206`) leaves no new object, and
  the arrays there were are still arrays of `p'`.
* `header`: if `p'` has no array, the allocator returned no block (`m₁`, as in `made`), and every
  new object, a dead one too, was in `m₁`, at the address and of the size it has in `m'`. One that
  is live is not `pos`, and was live in `m₁`. So a run that stays in the stream's header leaves the
  dead `pos` and what the allocator itself made: this says where the dead objects are. -/
structure Made (E : Env) (L L' : Layout) (p p' : PState) (m m' : Mem) : Prop where
  made : ∃ bs m₁, Supplied E { L with pb := m.size } (m.push (posObj (E.stackPlace m 6))) bs m₁ ∧
    bs.length ≤ 2 ∧ (∀ b ∈ bs, ArrayObj L' p' b) ∧
    ∀ b, m.size ≤ b → Alive m' b → m.size < b ∧ Alive m₁ b
  late : 4 ≤ idx p.pc → (∀ b, m.size ≤ b → ¬ Alive m' b) ∧
    ∀ b, ArrayObj L p b → ArrayObj L' p' b
  header : (∀ b, ¬ ArrayObj L' p' b) → ∃ m₁,
    Supplied E { L with pb := m.size } (m.push (posObj (E.stackPlace m 6))) [] m₁ ∧
    ∀ b o, m.size ≤ b → m'[b]? = some o → (o.live = true → m.size < b) ∧
      ∃ o₁, m₁[b]? = some o₁ ∧ o₁.addr = o.addr ∧ o₁.bytes.size = o.bytes.size ∧
        (o.live = true → o₁.live = true)

namespace Made

variable {E : Env} {L L' L1 L2 : Layout} {p p' p1 p2 : PState} {m m' m1 m2 : Mem}

/-- With the level read there is a block array (`decompress.c:211-220`). -/
theorem _root_.Bzip2.Bridge.Fn.BZ2_bzDecompress.has_array
    {pc : Bzip2.Oracle.Stream.Decompress.Machine.Pc}
    (h : BZ2_decompress.InvCommon pc p) (late : 4 ≤ idx pc) : ∃ b, ArrayObj L p b := by
  obtain ⟨tt, ll16, -⟩ := h.arrays late
  refine ⟨L.tb, Or.inl ⟨rfl, ?_⟩⟩
  rw [tt, ll16]
  cases p.small <;> simp

/-- A run that leaves no new live object, and none at all if it ends without an array. -/
theorem none (new : ∀ b, m.size ≤ b → ¬ Alive m' b)
    (keep : 4 ≤ idx p.pc → ∀ b, ArrayObj L p b → ArrayObj L' p' b)
    (same : (∀ b, ¬ ArrayObj L' p' b) → m'.size = m.size) : Made E L L' p p' m m' :=
  ⟨⟨[], _, .start, by simp, by simp, fun b h a => absurd a (new b h)⟩,
    fun c => ⟨new, keep c⟩, fun c => ⟨_, .start, fun b o h ho => by
      rw [Array.getElem?_eq_none (by have := same c; omega)] at ho
      cases ho⟩⟩

/-- A run that only stores. -/
theorem of_size (size : m'.size = m.size)
    (keep : ∀ b, ArrayObj L p b → ArrayObj L' p' b) : Made E L L' p p' m m' :=
  none (fun b h ⟨o, ho, _⟩ => by
    rw [Array.getElem?_eq_none (by omega)] at ho
    cases ho) (fun _ => keep) fun _ => size

/-- What is live after a frame and old was live before it. -/
theorem old_alive {W : Nat → Nat → Prop} (F : Preserves W m m') {b : Nat} (old : b < m.size)
    (a : Alive m' b) : Alive m b := by
  obtain ⟨o, ho, hl⟩ := a
  obtain ⟨y, hy, l, _⟩ := F b m[b] (Array.getElem?_eq_getElem old)
  rw [ho, Option.some.injEq] at hy
  subst hy
  exact ⟨m[b], Array.getElem?_eq_getElem old, l.symm.trans hl⟩

/-- A run, and then one from a later label, where there is an array. -/
theorem trans {W : Nat → Nat → Prop} (h : Made E L L1 p p1 m m1) (k : Made E L1 L2 p1 p2 m1 m2)
    (F : GrowingFrame W m1 m2) (go : 4 ≤ idx p1.pc) (has : ∃ b, ArrayObj L1 p1 b) :
    Made E L L2 p p2 m m2 := by
  obtain ⟨new, keep⟩ := k.late go
  have back : ∀ b, Alive m2 b → Alive m1 b := fun b a => by
    rcases Nat.lt_or_ge b m1.size with c | c
    · exact old_alive F.obj c a
    · exact absurd a (new b c)
  obtain ⟨bs, m₁, sup, two, arr, sub⟩ := h.made
  exact ⟨⟨bs, m₁, sup, two, fun b hb => keep b (arr b hb), fun b hb a => sub b hb (back b a)⟩,
    fun c => ⟨fun b hb a => (h.late c).1 b hb (back b a), fun b x => keep b ((h.late c).2 b x)⟩,
    fun c => absurd (keep _ has.choose_spec) (c _)⟩

/-- The parser's call: `m3` is its memory before its `pos` dies. -/
theorem of_call {addr : Nat} {m3 : Mem} (same : Mem.Same (m.push (posObj addr)) m3)
    (new : NewObjects E p.pc { L with pb := m.size } L' (m.push (posObj (E.stackPlace m 6))) p' m3)
    (keep : 4 ≤ idx p.pc → L' = { L with pb := m.size } ∧ kept p' = kept p)
    (has : 4 ≤ idx p.pc → ∃ b, ArrayObj L p b) :
    Made E L L' p p' m (killStack m.size m3) := by
  have sub : ∀ b, m.size ≤ b → Alive (killStack m.size m3) b → m.size < b ∧ Alive m3 b := by
    rintro b hb ⟨o, ho, hl⟩
    simp only [Bzip2.Bridge.killStack, Array.getElem?_mapIdx, Option.map_eq_some_iff] at ho
    obtain ⟨x, hx, rfl⟩ := ho
    split at hl
    · cases hl
    · rename_i c
      refine ⟨Nat.lt_of_le_of_ne hb fun e => c ?_, x, hx, hl⟩
      subst e
      have s := same.2 m.size
      unfold Mem.stackSize at s
      rw [hx, Array.getElem?_push_size] at s
      simp only [posObj, and_self, ↓reduceIte] at s
      split at s
      · rename_i k
        exact ⟨le_refl _, k.2⟩
      · cases s
  rcases Nat.lt_or_ge (idx p.pc) 4 with c | c
  · obtain ⟨bs, sup, two, arr⟩ := new.early (by omega)
    refine ⟨⟨bs, m3, sup, two, arr, sub⟩, fun c' => absurd c' (by omega), fun c' => ?_⟩
    obtain rfl : bs = [] := List.eq_nil_iff_forall_not_mem.mpr fun b hb => c' b (arr b hb)
    refine ⟨m3, sup, fun b o hb ho => ⟨fun hl => (sub b hb ⟨o, ho, hl⟩).1, ?_⟩⟩
    have alive : o.live = true → Alive m3 b := fun hl => (sub b hb ⟨o, ho, hl⟩).2
    simp only [Bzip2.Bridge.killStack, Array.getElem?_mapIdx, Option.map_eq_some_iff] at ho
    obtain ⟨x, hx, rfl⟩ := ho
    refine ⟨x, hx, by split <;> rfl, by split <;> rfl, fun hl => ?_⟩
    obtain ⟨y, hy, l⟩ := alive hl
    rw [hx, Option.some.injEq] at hy
    exact hy ▸ l
  · have F := new.late c
    obtain ⟨e, hk⟩ := keep c
    obtain ⟨_, e1, e2, e3, _⟩ := kept_fields hk
    have arrays : ∀ b, ArrayObj L p b → ArrayObj L' p' b := fun b h => by
      unfold ArrayObj at h ⊢
      rw [e1, e2, e3, e]
      exact h
    refine none (fun b hb a => ?_) (fun _ => arrays) fun c' =>
      absurd (arrays _ (has c).choose_spec) (c' _)
    obtain ⟨lt, o, ho, _⟩ := sub b hb a
    have s := F.size
    rw [Array.size_push] at s
    rw [Array.getElem?_eq_none (by omega)] at ho
    cases ho

end Made

end Bzip2.Bridge.Fn.BZ2_bzDecompress
