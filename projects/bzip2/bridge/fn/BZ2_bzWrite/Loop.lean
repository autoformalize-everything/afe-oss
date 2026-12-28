import fn.BZ2_bzWrite.Blocks

/-!
# `BZ2_bzWrite`: the loop (`bzlib.c:987-1004`)

`Head` is what memory holds at the head of the loop, and again after each call in a pass: the handle
with the compressor, the file and the input that the Oracle's `writeLoop` has there, and `next_in`
at the rest of the caller's bytes.

* `compress_call`: `BZ2_bzCompress` on it, through its `Spec`.
* `Head.call`: `ferror` and `fwrite` on it. `fwrite_call` gives `fwrite` the bytes that the
  compressor has just put in `buf`.
* `loop`: all passes, by induction on the measure of `OracleLoop.lean`.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzWrite

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib)
open Bzip2.Oracle.Stdio (File Code Handle Writer writeLoop maxUnused)
open Bzip2.Oracle.Stream (Alloc)
open Bzip2.Proofs.Stdio.Potential (potRun)
open Bzip2.Proofs.StreamInvariance.Roundtrip.Step (callOf step_eq)
open BZ2_bzCompressInit (field get?_write_same get?_write_ne field_write_other field_write_same
  field_write_int field_write_ptr encodePtr_length)
open BZ2_bzDecompressInit (Address Region write)
open BZ2_compressBlock (Layout Rep Grown)
open BZ2_bzWriteOpen (WriteRep Framed Fields IntAt errPtr errRegion setErr blocks objects)

/-- The handle in the loop. -/
def mid (h : Handle) (w : Writer) (rest : ByteArray) (F : File) : Handle :=
  { file := F, strm := .compress w, unused := rest, lastErr := .ok }

/-- **At the head of the loop**: `rest` is still to be taken, from byte `io` of the caller's
object. -/
structure Head (E : Env) (Lb : Lib) (a : Args) (L : Layout) (h : Handle) (w : Writer)
    (rest : ByteArray) (F : File) (io : Nat) (m : Mem) : Prop where
  rep : WriteRep E Lb L a.f (mid h w rest F) w m
  able : Able E L w m
  src : Src Lb m ⟨a.src.block, io⟩ rest
  ptr : field m ⟨L.stream.block, 0⟩ 5016 8 = some (encodePtr (.mem a.src.block (io : Int)))
  apart : a.src.block ∉ blocks L
  small : rest.size < 2 ^ 31

variable {E : Env} {Lb : Lib} {a : Args} {L : Layout} {h : Handle} {w : Writer}
  {rest : ByteArray} {F : File} {io : Nat} {m m' : Mem}

/-! ## The windows -/

/-- A store to `next_out` or `avail_out` leaves the fields of `Fields`. -/
theorem fields_window {n u : Nat} {f : Ptr} {c : Code} (G : Fields m n f u c) {i : Nat}
    {bs : List Byte} (hi : 5028 ≤ i ∧ i + bs.length ≤ 5096) :
    Fields (write m ⟨n, 0⟩ i bs) n f u c := by
  have k (j s : Nat) (h : j + s ≤ 5028 ∨ 5096 ≤ j ∧ j + s ≤ 5104) :=
    field_write_other (b := ⟨n, 0⟩) (j := i) (bs := bs) G.region
      (i := j) (k := s) (by omega) (by simp only; omega)
  exact {
    region := G.region.after_write _ _ _
    handle := (k 0 8 (by omega)).trans G.handle
    bufN := (k 5008 4 (by omega)).trans G.bufN
    writing := (k 5012 1 (by omega)).trans G.writing
    availIn := (k 5024 4 (by omega)).trans G.availIn
    lastErr := (k 5096 4 (by omega)).trans G.lastErr
    initialisedOk := (k 5100 1 (by omega)).trans G.initialisedOk }

theorem len5000 : (encode 32 (5000 : BitVec 32)).length = 4 := bsW.encode32_length _

/-- The handle once the output window is set. -/
theorem rep_armed {f : Ptr} (hc : Framed Lb) (r : WriteRep E Lb L f h w m) :
    WriteRep E Lb L f h w (armed L.stream.block m) := by
  have r1 := rep_store (h' := h) hc r rfl rfl (i := 5048) (bs := encode 32 (5000 : BitVec 32))
    (.inr (.inl (by rw [len5000]; omega))) (by rw [len5000]; omega)
    (fields_window r.fields (by rw [len5000]; omega))
  exact rep_store (h' := h) hc r1 rfl rfl
    (.inr (.inl (by rw [encodePtr_length]; omega))) (by rw [encodePtr_length]; omega)
    (fields_window r1.fields (by rw [encodePtr_length]; omega))

theorem able_armed (h : Able E L w m) (hd : (objects L).Nodup) :
    Able E L w (armed L.stream.block m) := (h.store hd _ _).store hd _ _

/-- A store to the `bzFile`, for the caller. -/
theorem handle_step {f : Ptr} (hc : Framed Lb) (r : WriteRep E Lb L f h w m) {i : Nat}
    {bs : List Byte} (hi : i + bs.length ≤ 5104) :
    Lb.Step (fun b _ => b ∈ blocks L) m (write m ⟨L.stream.block, 0⟩ i bs) ∧
      ∀ d g G, Lb.Holds d g G m → Lb.Holds d g G (write m ⟨L.stream.block, 0⟩ i bs) := by
  obtain ⟨-, x, hx, -, -, hsz⟩ := r.fields.region
  have st := store_step (W := fun b _ => b ∈ blocks L) hc (rep_ready hc r)
    (a := ⟨L.stream.block, 0⟩) (i := i) (bs := bs)
    (fun o ho => by rw [hx] at ho; cases ho; simp only at hsz ⊢; omega)
    (fun _ _ _ => stream_mem L) (fun b j hb => r.apart _ (block_object hb) j)
  exact ⟨st.1, st.2.2⟩

/-- Two steps that change only the handle. -/
theorem step_trans {W : Stdio.Region} {m₁ m₂ : Mem} (h : Lb.Step W m m₁) (h' : Lb.Step W m₁ m₂) :
    Lb.Step W m m₂ := (h.trans h').mono fun _ _ hw => hw.elim id id

theorem armed_step {f : Ptr} (hc : Framed Lb) (r : WriteRep E Lb L f h w m) :
    Lb.Step (fun b _ => b ∈ blocks L) m (armed L.stream.block m) ∧
      ∀ d g G, Lb.Holds d g G m → Lb.Holds d g G (armed L.stream.block m) := by
  have r1 := rep_store (h' := h) hc r rfl rfl (i := 5048) (bs := encode 32 (5000 : BitVec 32))
    (.inr (.inl (by rw [len5000]; omega))) (by rw [len5000]; omega)
    (fields_window r.fields (by rw [len5000]; omega))
  have s1 := handle_step hc r (i := 5048) (bs := encode 32 (5000 : BitVec 32))
    (by rw [len5000]; omega)
  have s2 := handle_step hc r1 (i := 5040) (bs := encodePtr (.mem L.stream.block 8))
    (by rw [encodePtr_length]; omega)
  exact ⟨step_trans s1.1 s2.1, fun d g G hg => s2.2 _ _ _ (s1.2 _ _ _ hg)⟩

/-- A field, as the bytes of the object. -/
theorem field_bytes {n i k : Nat} {o : Obj} {bs : List Byte} (ho : m[n]? = some o)
    (hf : field m ⟨n, 0⟩ i k = some bs) : readBytes o.bytes i k = bs := by
  simpa only [field, ho, Option.map_some, Option.some.injEq, Nat.zero_add] using hf

/-- `next_in` once the output window is set. -/
theorem rep_armed_ptr (H : Head E Lb a L h w rest F io m) :
    field (armed L.stream.block m) ⟨L.stream.block, 0⟩ 5016 8 =
      some (encodePtr (.mem a.src.block (io : Int))) := by
  have R := H.rep.fields.region
  unfold armed
  rw [field_write_other (R.after_write _ _ _) (by omega) (by simp only; omega),
    field_write_other R (by omega) (by simp only; omega)]
  exact H.ptr

theorem field_of {n i k : Nat} {o : Obj} (ho : m[n]? = some o) :
    field m ⟨n, 0⟩ i k = some (readBytes o.bytes i k) := by
  simp only [field, ho, Option.map_some, Nat.zero_add]

/-! ## The call of `BZ2_bzCompress` -/

/-- Where the two windows are. -/
def buffers (a : Args) (L : Layout) (io : Nat) : handle_compress.Buffers :=
  ⟨⟨a.src.block, io⟩, ⟨L.stream.block, 8⟩⟩

theorem not_own {b : Nat} (h : b ∉ blocks L) : ¬ handle_compress.Own L b := by
  unfold handle_compress.Own
  simp only [blocks, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  tauto

/-- **`Spec`'s precondition holds at the call** (`bzlib.c:990`). -/
theorem hyps (hc : Framed Lb) (H : Head E Lb a L h w rest F io m) (al : Alloc)
    (fits : ∀ m', Grown (armed L.stream.block m) m' → E.stackPlace m' 256 + 256 < 2 ^ 64)
    (number : (next w rest al).state.blockNo < 2 ^ 31) :
    BZ2_bzCompress.Hyps E L (buffers a L io) w.state 0 rest maxUnused
      (armed L.stream.block m) := by
  have r := rep_armed hc H.rep
  have ab := able_armed H.able H.rep.distinct
  have R := H.rep.fields.region
  have R1 := R.after_write ⟨L.stream.block, 0⟩ 5048 (encode 32 (5000 : BitVec 32))
  have hoff : L.stream.offset = 5016 := H.rep.offset
  have hd := r.distinct
  simp only [objects, blocks, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hd
  have sr := H.src.step (armed_step hc H.rep).1 (fun _ _ _ => H.apart)
  obtain ⟨-, x, hx, hl, hw, hz⟩ := id r.fields.region
  simp only at hz
  have fo : field (armed L.stream.block m) ⟨L.stream.block, 0⟩ 5048 4 =
      some (encode 32 (5000 : BitVec 32)) := by
    unfold armed
    rw [field_write_other R1 (by omega) (by simp only [encodePtr_length]; omega)]
    exact field_write_int R (by omega) _
  have fp : field (armed L.stream.block m) ⟨L.stream.block, 0⟩ 5040 8 =
      some (encodePtr (.mem L.stream.block 8)) := field_write_ptr R1 (by omega) _
  have fi := rep_armed_ptr H
  have ne : a.src.block ≠ L.stream.block := fun e => H.apart (e ▸ stream_mem L)
  refine ⟨⟨r.rep, r.inv, ab.runs.room, ?_⟩, ?_, ?_⟩
  · have hb := r.bases
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hb
    obtain ⟨kg, obg, h1, h2, h3, h4, h5, h6⟩ := ab.incs
    exact {
      state0 := hb.1
      arr1_0 := hb.2.1
      arr2_0 := hb.2.2.1
      ftab_0 := hb.2.2.2
      quiet := ab.quiet
      clean := ab.clean
      incs := ⟨kg, obg, h1, h2, h3, h4, h5, not_own h6, fun e => h6 (e ▸ stream_mem L)⟩
      fits := fits }
  · refine {
      in_lt := by have := H.small; omega
      out_lt := by unfold maxUnused; omega
      fields := ⟨x, hx, ?_, ?_, fun _ => ?_, fun _ => ?_⟩
      inp := fun h0 => sr.bytes h0
      in_own := fun _ => not_own H.apart
      in_stream := fun _ e => absurd e ne
      out := fun _ => ⟨x, hx, hl, hw, by simp only [buffers, maxUnused]; omega⟩
      out_own := fun _ => ?_
      out_stream := fun _ _ => .inl (by simp only [buffers, maxUnused, hoff]; omega)
      out_table := fun _ => ⟨Ne.symm hd.1.1, fun g d hg e => ?_⟩
      apart := fun _ _ e => absurd e ne }
    · rw [hoff]; exact field_bytes hx r.fields.availIn
    · rw [hoff]; exact field_bytes hx fo
    · rw [hoff]; exact field_bytes hx fi
    · rw [hoff]; exact field_bytes hx fp
    · unfold handle_compress.Own
      simp only [buffers]
      tauto
    · obtain ⟨kg, obg, h1, -, -, -, -, h6⟩ := ab.incs
      rw [h1] at hg
      cases hg
      exact h6 (e ▸ stream_mem L)
  · exact number

/-- The rest of the source after `n` bytes. -/
theorem Src.drop {s : Address} {c : ByteArray} (h : Src Lb m s c) (n : Nat) (hn : n ≤ c.size) :
    Src Lb m ⟨s.block, s.offset + n⟩ (c.extract n c.size) := by
  have hz : (c.extract n c.size).size = c.size - n := by rw [ByteArray.size_extract, Nat.min_self]
  refine ⟨fun h0 => ?_, fun i h1 h2 => ?_⟩
  · rw [hz] at h0
    obtain ⟨o, ho, hl, hs, hb⟩ := h.bytes (by omega)
    refine ⟨o, ho, hl, by simp only [hz]; omega, fun j hj => ?_⟩
    rw [hz] at hj
    have := hb (n + j) (by omega)
    simp only [Nat.add_assoc]
    rw [this]
    congr 2
    rw [getElem!_pos c _ (by omega), getElem!_pos (c.extract n c.size) _ (by omega)]
    exact (ByteArray.getElem_extract _).symm
  · simp only [hz] at h1 h2
    exact h.apart i (by omega) (by omega)

/-- What a pass has after the call of `BZ2_bzCompress`. -/
structure Called (E : Env) (Lb : Lib) (a : Args) (L : Layout) (h : Handle) (w : Writer)
    (rest : ByteArray) (F : File) (io : Nat) (al : Alloc) (m m' : Mem) : Prop where
  head : Head E Lb a (L.moved (pass w.state rest al).1.consumed
    (pass w.state rest al).1.produced.size) h (next w rest al) (left w rest al) F
    (io + (pass w.state rest al).1.consumed) m'
  size : (pass w.state rest al).1.produced.size ≤ 5000
  /-- `avail_out`, ... -/
  room : field m' ⟨L.stream.block, 0⟩ 5048 4 =
    some (encode 32 (BitVec.ofNat 32 (5000 - (pass w.state rest al).1.produced.size)))
  /-- ... and the bytes put out. -/
  out : ∀ o, m'[L.stream.block]? = some o → ∀ i < (pass w.state rest al).1.produced.size,
    o.bytes[8 + i]! = .val ((pass w.state rest al).1.produced.data.toList[i]!).toBitVec
  step : Lb.Step (fun b _ => b ∈ blocks L) m m'
  holds : ∀ d g G, Lb.Holds d g G m → Lb.Holds d g G m'

/-- **The call of `BZ2_bzCompress`** (`bzlib.c:988-990`). -/
theorem compress_call (hc : Framed Lb) (hz : BZ2_bzCompress.Spec E (E.call "BZ2_bzCompress"))
    (hs : StackRoom E m 5312) (H : Head E Lb a L h w rest F io m) (al : Alloc)
    (fits : ∀ m', Grown (armed L.stream.block m) m' → E.stackPlace m' 256 + 256 < 2 ^ 64)
    (number : (next w rest al).state.blockNo < 2 ^ 31) :
    ∃ m', (E.call "BZ2_bzCompress" [.ptr (.mem L.stream.block 5016),
        .int 32 (0 : BitVec 32)]).run (armed L.stream.block m) =
        .ok (.int 32 (Bits.ofBitVec (BitVec.ofInt 32 (pass w.state rest al).1.status.code)), m') ∧
      Called E Lb a L h w rest F io al m m' := by
  have r := rep_armed hc H.rep
  have ab := able_armed H.able H.rep.distinct
  obtain ⟨s1, hold1⟩ := armed_step hc H.rep
  have hoff : L.stream.offset = 5016 := H.rep.offset
  have hd := r.distinct
  simp only [objects, blocks, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hd
  have hh := hyps hc H al fits number
  obtain ⟨R, hR, m', call, leaves⟩ := hz.2 L (buffers a L io) w.state 0 rest maxUnused al
    (armed L.stream.block m) (hs.of_same s1.stack) hh
  have hR' : R = pass w.state rest al := hR
  subst hR'
  have M := leaves.post.moved
  have hp : L.stream.ptr = .mem L.stream.block 5016 := by
    unfold BZ2_bzCompressEnd.Address.ptr
    rw [hoff]
    rfl
  unfold BZ2_bzCompress.callArgs at call
  rw [hp] at call
  refine ⟨m', call, ?_⟩
  have used := M.used_le
  have outle : (pass w.state rest al).1.produced.size ≤ 5000 := M.out_le
  dsimp only at used
  obtain ⟨-, x, hx, hl, hw, hsz⟩ := id r.fields.region
  simp only at hsz
  obtain ⟨y, hy, yz⟩ := M.shape _ _ hx
  obtain ⟨f1, f2, f3, f4⟩ := M.fields _ _ hx hy
  dsimp only at f1 f2 f3 f4 yz
  rw [hoff] at f1 f2 f3 f4
  have nown : ¬ handle_compress.Own L L.stream.block := by
    rintro (e | e | e | e)
    exacts [hd.2.1.1 e, hd.2.1.2.1 e, hd.2.1.2.2.1 e, hd.2.1.2.2.2 e]
  -- the fields of the `bzFile` outside the stream and the buffer
  have keep (i k : Nat) (h1 : i + k ≤ 8 ∨ 5008 ≤ i ∧ i + k ≤ 5016 ∨ 5096 ≤ i ∧ i + k ≤ 5104)  :
      field m' ⟨L.stream.block, 0⟩ i k =
        field (armed L.stream.block m) ⟨L.stream.block, 0⟩ i k := by
    simp only [field, hy, hx, Option.map_some, Option.some.injEq, Nat.zero_add]
    refine bsW.readBytes_congr _ _ _ _ (by rw [yz]; omega) (by omega) fun j hj => ?_
    refine M.other _ _ _ nown hx hy _ ?_ ?_
    · rw [hoff]; omega
    · simp only [buffers]; omega
  -- every other object
  have same (b : Nat) (o : Obj) (hb : b ∉ blocks L)
      (ho : (armed L.stream.block m)[b]? = some o) : m'[b]? = some o := by
    obtain ⟨z, hz, zz⟩ := M.shape _ _ ho
    have hbs : b ≠ L.stream.block := fun e => hb (e ▸ stream_mem L)
    have : z = o.bytes := by
      refine Array.ext (by omega) fun i h1 h2 => ?_
      have := M.other _ _ _ (not_own hb) ho hz i (fun e => hbs e.1) (fun e => hbs e.1)
      simpa only [getElem!_pos, h1, h2] using this
    rw [hz, this]
  have st := own_step (W := fun b _ => b ∈ blocks L) hc (rep_ready hc r) (m' := m') M.same.1
    (fun b i o ho => by
      by_cases hb : b ∈ blocks L
      · obtain ⟨z, hz, zz⟩ := M.shape _ _ ho
        exact ⟨_, hz, ⟨zz, rfl, rfl, rfl, rfl⟩, fun hn => absurd hb hn⟩
      · exact ⟨o, same b o hb ho, .refl o, fun _ => rfl⟩)
    (fun b i hb => r.apart _ (block_object hb) i) M.same
  have sc := (H.src.step s1 (fun _ _ _ => H.apart)).step st.1 (fun _ _ _ => H.apart)
  have tin := total_moved r.inLo r.inHi (pass w.state rest al).1.consumed
  have tout := total_moved r.outLo r.outHi (pass w.state rest al).1.produced.size
  refine {
    size := outle
    room := ?room
    out := fun o ho i hi => M.written o ho i hi
    step := step_trans s1 st.1
    holds := fun d g G hg => st.2.2 _ _ _ (hold1 _ _ _ hg)
    head := {
      apart := H.apart
      small := by rw [left_size]; have := H.small; omega
      src := sc.drop _ used
      ptr := ?ptr
      able := ?able
      rep := {
        strm := rfl
        fields := {
          region := ⟨rfl, _, hy, hl, hw, by simp only [yz]; omega⟩
          handle := (keep 0 8 (by omega)).trans r.fields.handle
          bufN := (keep 5008 4 (by omega)).trans r.fields.bufN
          writing := (keep 5012 1 (by omega)).trans r.fields.writing
          availIn := ?avail
          lastErr := (keep 5096 4 (by omega)).trans r.fields.lastErr
          initialisedOk := (keep 5100 1 (by omega)).trans r.fields.initialisedOk }
        offset := r.offset
        rep := leaves.post.ready.rep
        inv := leaves.post.ready.inv
        inLo := tin.1
        inHi := tin.2
        outLo := tout.1
        outHi := tout.2
        free := r.free
        opaquePtr := r.opaquePtr
        file := st.2.2 _ _ _ r.file
        isOpen := r.isOpen
        heap := ?heap
        bases := r.bases
        distinct := r.distinct
        apart := fun b hb i => by rw [st.2.1]; exact r.apart b hb i } } }
  case room =>
    rw [field_of hy]
    exact congrArg some f2
  case ptr =>
    show field m' ⟨L.stream.block, 0⟩ 5016 8 = _
    rw [field_of hy]
    refine congrArg some ?_
    have old := field_bytes hx (rep_armed_ptr H)
    refine f3.trans ?_
    rw [old]
    unfold handle_compress.movedPtr
    split
    · rename_i h0; rw [h0]; rfl
    · rfl
  case able =>
    have g := leaves.post.ready.setting
    exact {
      quiet := ab.quiet
      runs := ab.runs.after rest al
      clean := g.clean
      incs := by
        obtain ⟨kg, obg, h1, h2, h3, h4, h5, h6⟩ := ab.incs
        exact ⟨kg, obg, h1, same kg obg h6 h2, h3, h4, h5, h6⟩ }
  case avail =>
    show field m' ⟨L.stream.block, 0⟩ 5024 4 =
      some (encode 32 (BitVec.ofNat 32 (left w rest al).size))
    rw [field_of hy, left_size]
    exact congrArg some f1
  case heap =>
    intro b hb
    obtain ⟨o, ho, hk, hl⟩ := r.heap b hb
    obtain ⟨z, hz, -⟩ := M.shape _ _ ho
    exact ⟨_, hz, hk, hl⟩

end Bzip2.Bridge.Fn.BZ2_bzWrite
