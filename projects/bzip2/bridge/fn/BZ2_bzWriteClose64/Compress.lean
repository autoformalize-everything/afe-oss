import fn.BZ2_bzWriteClose64.Success

/-! # One compressor call at bzlib.c:1050-1052

The output window is the same as in BZ2_bzWrite/Loop.lean. Here the input
window is empty. Even an uninitialized next_in is allowed, as after WriteOpen.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzWriteClose64

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib)
open Bzip2.Oracle.Stdio (File Code Handle Writer maxUnused)
open Bzip2.Oracle.Stream (Alloc Status)
open Bzip2.Oracle.Stream.Compress (State)
open Bzip2.Proofs.Stdio.Write (step_finish)
open Bzip2.Proofs.Stdio.Potential (potFin)
open BZ2_bzCompressInit (field field_write_other field_write_int field_write_ptr encodePtr_length)
open BZ2_compressBlock (Layout Grown)
open BZ2_bzWriteOpen (WriteRep Framed blocks objects)
open BZ2_bzWrite (Runs Able armed rep_armed able_armed armed_step stream_mem block_object
  not_own field_bytes field_of total_moved own_step rep_ready step_trans)

def mid (w : Writer) (F : File) : Handle := { file := F, strm := .compress w }

abbrev pass (s : State) (a : Alloc) :=
  Bzip2.Oracle.Stream.Compress.step s .finish .empty maxUnused a

def next (w : Writer) (a : Alloc) : Writer :=
  { state := (pass w.state a).2.1
    totalIn := w.totalIn + (pass w.state a).1.consumed
    totalOut := w.totalOut + (pass w.state a).1.produced.size }

variable {E : Env} {Lb : Lib} {L : Layout} {w : Writer} {F : File} {f : Ptr} {m m' : Mem}

/-- On BZ_FINISH_OK the next pass has another valid history and the potential
drops by a full output buffer. An idle compressor refuses the call. -/
theorem progress (r : Runs w.state) (al : Alloc)
    (hs : (pass w.state al).1.status = .finishOk) :
    Runs (next w al).state ∧ potFin (next w al).state + maxUnused ≤ potFin w.state := by
  by_cases hm : w.state.mode = .idle
  · simp only [pass, Bzip2.Oracle.Stream.Compress.step, hm] at hs
    contradiction
  obtain ⟨wf, lv, P, O, c⟩ := r.history hm
  rcases step_finish c al with ⟨he, -⟩ | ⟨-, cl, size, fall⟩
  · rw [show (Bzip2.Oracle.Stream.Compress.step w.state .finish .empty maxUnused al).1.status =
        .finishOk from hs] at he
    contradiction
  · rw [size] at fall
    refine ⟨⟨fun _ => ⟨wf, lv, P, _, cl⟩, ?_⟩, fall⟩
    obtain ⟨_, _, inv⟩ := cl.sinv
    unfold next pass
    simp only [inv.level]
    exact cl.notFull

structure Head (E : Env) (Lb : Lib) (L : Layout) (f : Ptr) (w : Writer) (F : File) (m : Mem) :
    Prop where
  rep : WriteRep E Lb L f (mid w F) w m
  able : Able E L w m

def buffers (L : Layout) : handle_compress.Buffers := ⟨⟨0, 0⟩, ⟨L.stream.block, 8⟩⟩

theorem hyps (hc : Framed Lb) (H : Head E Lb L f w F m) (al : Alloc)
    (fits : ∀ m', Grown (armed L.stream.block m) m' → E.stackPlace m' 256 + 256 < 2 ^ 64)
    (number : (next w al).state.blockNo < 2 ^ 31) :
    BZ2_bzCompress.Hyps E L (buffers L) w.state 2 .empty maxUnused
      (armed L.stream.block m) := by
  have r := rep_armed hc H.rep
  have ab := able_armed H.able H.rep.distinct
  have R := H.rep.fields.region
  have R1 := R.after_write ⟨L.stream.block, 0⟩ 5048 (encode 32 (5000 : BitVec 32))
  have hoff : L.stream.offset = 5016 := H.rep.offset
  have hd := r.distinct
  simp only [objects, blocks, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hd
  obtain ⟨-, x, hx, hl, hw, hz⟩ := id r.fields.region
  simp only at hz
  have fo : field (armed L.stream.block m) ⟨L.stream.block, 0⟩ 5048 4 =
      some (encode 32 (5000 : BitVec 32)) := by
    unfold armed
    rw [field_write_other R1 (by omega) (by simp only [encodePtr_length]; omega)]
    exact field_write_int R (by omega) _
  have fp : field (armed L.stream.block m) ⟨L.stream.block, 0⟩ 5040 8 =
      some (encodePtr (.mem L.stream.block 8)) := field_write_ptr R1 (by omega) _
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
      in_lt := by decide
      out_lt := by unfold maxUnused; omega
      fields := ⟨x, hx, ?_, ?_, fun h => absurd h (by decide), fun _ => ?_⟩
      inp := fun h => absurd h (by decide)
      in_own := fun h => absurd h (by decide)
      in_stream := fun h => absurd h (by decide)
      out := fun _ => ⟨x, hx, hl, hw, by simp only [buffers, maxUnused]; omega⟩
      out_own := fun _ => ?_
      out_stream := fun _ _ => .inl (by simp only [buffers, maxUnused, hoff]; omega)
      out_table := fun _ => ⟨Ne.symm hd.1.1, fun g d hg e => ?_⟩
      apart := fun h => absurd h (by decide) }
    · rw [hoff]; exact field_bytes hx r.fields.availIn
    · rw [hoff]; exact field_bytes hx fo
    · rw [hoff]; exact field_bytes hx fp
    · unfold handle_compress.Own
      simp only [buffers]
      tauto
    · obtain ⟨kg, obg, h1, -, -, -, -, h6⟩ := ab.incs
      rw [h1] at hg
      cases hg
      exact h6 (e ▸ stream_mem L)
  · exact number

/-- What a pass has after the call of `BZ2_bzCompress`. -/
structure Called (E : Env) (Lb : Lib) (L : Layout) (f : Ptr) (w : Writer) (F : File)
    (al : Alloc) (m m' : Mem) : Prop where
  rep : WriteRep E Lb (L.moved (pass w.state al).1.consumed (pass w.state al).1.produced.size)
    f (mid (next w al) F) (next w al) m'
  able : (pass w.state al).1.status = .finishOk →
    Able E (L.moved (pass w.state al).1.consumed (pass w.state al).1.produced.size) (next w al) m'
  size : (pass w.state al).1.produced.size ≤ 5000
  /-- `avail_out`, ... -/
  room : field m' ⟨L.stream.block, 0⟩ 5048 4 =
    some (encode 32 (BitVec.ofNat 32 (5000 - (pass w.state al).1.produced.size)))
  /-- ... and the bytes put out. -/
  out : ∀ o, m'[L.stream.block]? = some o → ∀ i < (pass w.state al).1.produced.size,
    o.bytes[8 + i]! = .val ((pass w.state al).1.produced.data.toList[i]!).toBitVec
  step : Lb.Step (fun b _ => b ∈ blocks L) m m'
  holds : ∀ d g G, Lb.Holds d g G m → Lb.Holds d g G m'

/-- **The call of `BZ2_bzCompress`** (`bzlib.c:1050-1052`). -/
theorem compress_call (hc : Framed Lb) (hz : BZ2_bzCompress.Spec E (E.call "BZ2_bzCompress"))
    (hs : StackRoom E m 5312) (H : Head E Lb L f w F m) (al : Alloc)
    (fits : ∀ m', Grown (armed L.stream.block m) m' → E.stackPlace m' 256 + 256 < 2 ^ 64)
    (number : (next w al).state.blockNo < 2 ^ 31) :
    ∃ m', (E.call "BZ2_bzCompress" [.ptr (.mem L.stream.block 5016),
        .int 32 (2 : BitVec 32)]).run (armed L.stream.block m) =
        .ok (.int 32 (Bits.ofBitVec (BitVec.ofInt 32 (pass w.state al).1.status.code)), m') ∧
      Called E Lb L f w F al m m' := by
  have r := rep_armed hc H.rep
  have ab := able_armed H.able H.rep.distinct
  obtain ⟨s1, hold1⟩ := armed_step hc H.rep
  have hoff : L.stream.offset = 5016 := H.rep.offset
  have hd := r.distinct
  simp only [objects, blocks, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hd
  have hh := hyps hc H al fits number
  obtain ⟨R, hR, m', call, leaves⟩ := hz.2 L (buffers L) w.state 2 .empty maxUnused al
    (armed L.stream.block m) (hs.of_same s1.stack) hh
  have hR' : R = pass w.state al := hR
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
  have outle : (pass w.state al).1.produced.size ≤ 5000 := M.out_le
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
  have tin := total_moved r.inLo r.inHi (pass w.state al).1.consumed
  have tout := total_moved r.outLo r.outHi (pass w.state al).1.produced.size
  refine {
    size := outle
    room := ?room
    out := fun o ho i hi => M.written o ho i hi
    step := step_trans s1 st.1
    holds := fun d g G hg => st.2.2 _ _ _ (hold1 _ _ _ hg)
    able := fun hs => ?able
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
        apart := fun b hb i => by rw [st.2.1]; exact r.apart b hb i } }
  case room =>
    rw [field_of hy]
    exact congrArg some f2
  case able =>
    have g := leaves.post.ready.setting
    exact {
      quiet := ab.quiet
      runs := (progress ab.runs al hs).1
      clean := g.clean
      incs := by
        obtain ⟨kg, obg, h1, h2, h3, h4, h5, h6⟩ := ab.incs
        exact ⟨kg, obg, h1, same kg obg h6 h2, h3, h4, h5, h6⟩ }
  case avail =>
    show field m' ⟨L.stream.block, 0⟩ 5024 4 =
      some (encode 32 (BitVec.ofNat 32 ByteArray.empty.size))
    rw [field_of hy]
    simp only [ByteArray.size_empty, Nat.zero_sub] at f1 ⊢
    exact congrArg some f1
  case heap =>
    intro b hb
    obtain ⟨o, ho, hk, hl⟩ := r.heap b hb
    obtain ⟨z, hz, -⟩ := M.shape _ _ ho
    exact ⟨_, hz, hk, hl⟩

end Bzip2.Bridge.Fn.BZ2_bzWriteClose64
