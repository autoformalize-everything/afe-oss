import fn.BZ2_bzBuffToBuffDecompress.Compose

/-!
# What a caller may assume of `BZ2_bzBuffToBuffDecompress`

`BZ2_bzBuffToBuffDecompress (dest, destLen, source, sourceLen, small, verbosity)`
(`bzlib.c:1302-1351`) is Init, one call of `BZ2_bzDecompress` and End, the Oracle's
`Stream.Decompress.run small source [(sourceLen, *destLen)]`.

* `BZ2_bzBuffToBuffDecompress_refines` (L3): from the API's preconditions (`Pre`), with the three
  library callees and `default_bzfree` through their own `Spec`s, the lifted function returns
  within eight of its own blocks, with what `Post` says of the Oracle's answer. On every return
  the live objects are the caller's: every allocation is freed (`Post.clean`).
* `BZ2_bzBuffToBuffDecompress_decodes` (L4): when it returns `BZ_OK`, the bytes at `dest`, with
  their number in `*destLen`, are what `Spec.Format.readStream` gives for the first stream of
  `source`. What follows that stream in `source` is ignored, and nothing is said of it.
* `Spec`, `entry_spec`: the same for `E.call`, with the parameter errors.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress

open Bzip2 Bzip2.Bridge
open Bzip2.Oracle Bzip2.Oracle.Stream
open Bzip2.Proofs.Huffman.Bits (bits)
open Bzip2.Bridge.Fn.BZ2_decompress (At Reg Bytes Preserves encodePtr_length enc32_length)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (endLayout OState bytesOf allocated)
open Bzip2.Bridge.Fn.BZ2_bzDecompressInit (Address initialState)
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)

/-- The library callees, each through its own `Spec`. -/
structure Callees (E : Env) : Prop where
  init : BZ2_bzDecompressInit.Spec E (E.call "BZ2_bzDecompressInit")
  decompress : BZ2_bzDecompress.Spec E (E.call "BZ2_bzDecompress")
  close : BZ2_bzDecompressEnd.Spec E (E.call "BZ2_bzDecompressEnd")
  free : default_bzfree.Spec E (E.call "default_bzfree")

/-- A step reports the allocator it leaves. -/
theorem call_allocs (small : Bool) (input : ByteArray) (room : Nat) :
    (call small input room).1.allocs = (call small input room).2.2.live := by
  unfold call Decompress.stepAt
  rfl

/-- **End frees every allocation**, when the live ones are the `DState` and the workspaces. -/
theorem close_live {s : OState} {a : Alloc} (h : a.live = 1 + allocated s.parser) :
    (Decompress.close s a).live = 0 := by
  unfold allocated at h
  unfold Decompress.close
  cases h1 : s.parser.hasTt <;> cases h2 : s.parser.hasLl16 <;> cases h3 : s.parser.hasLl4 <;>
    simp_all [Alloc.give]

/-- `*destLen -= strm.avail_out` (`bzlib.c:1335`). -/
theorem sub_avail {room : BitVec 32} {n : Nat} (h : n ≤ room.toNat) :
    room - BitVec.ofNat 32 (room.toNat - n) = BitVec.ofNat 32 n := by
  have := room.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- **`BZ2_bzBuffToBuffDecompress` refines the Oracle's run**: Init, one call, End. -/
theorem BZ2_bzBuffToBuffDecompress_refines (E : Env) (callees : Callees E) (m : Mem) (a : Args)
    (hs : StackRoom E m 112) (pre : Pre E m a) :
    ∃ (st : Answer) (rv : BitVec 32) (m' : Mem),
      Decompress.run a.small a.input [(a.input.size, a.room.toNat)] =
        [{ status := .ok, allocs := 1 }, st, { status := .ok, allocs := 0 }] ∧
      (∀ fuel, (lifted E (fuel + 8) a.dest (.mem a.lb a.lo) a.source (Bits.ofBitVec a.sourceLen)
        (Bits.ofBitVec (BZ2_bzDecompressInit.modeBits 32 a.small))
        (Bits.ofBitVec a.verbosity)).run m = .ok (Bits.ofBitVec rv, m')) ∧
      Post m a st rv m' := by
  have hverb : BZ2_bzDecompressInit.badVerbosity a.verbosity = false := by
    rcases pre.verbosity with e | e <;> rw [e] <;> decide
  have hlb : a.lb < m.size := BZ2_bzDecompress.lt_of_reg pre.destLen
  obtain ⟨y, hy, hylive, hywr, hysize⟩ := pre.destLen
  have hyval : decode 32 (readBytes y.bytes (a.lo : Int).toNat 4) = some a.room := by
    rw [Int.toNat_natCast, BZ2_decompress.at_read' pre.destLen_value hy (enc32_length _)]
    exact unRLE_obuf_to_output_FAST.decode_encode32 _
  -- Init
  obtain ⟨x, hc, hr, hm, hx⟩ := init_allocation pre.heap (later_at_init E m)
    (size_at_init E m) ⟨m.size, 0⟩ (stack_stream_pre E m).region (a := {}) rfl
  have run1 := fun fuel => init_after_prefix E m a.dest (.mem a.lb a.lo) a.source
    (Bits.ofBitVec a.sourceLen) a.small a.verbosity hs pre.dest_usable (usable_mem hy hylive)
    pre.source_usable pre.dest_nonnull (fun c => by cases c) pre.source_nonnull hverb callees.init
    {} rfl (stateAllocation E m x) hc hr hm fuel
  -- the call
  have R := callMem_reached E m hs x hx a.verbosity a.small a.dest a.source a.sourceLen a.room
  obtain ⟨t, cp⟩ := callPre pre hs x hr hx
  obtain ⟨r, m1, hcall, reads⟩ := callees.decompress.2 [.ptr (layout m.size a).sp] _ R.room
    ⟨_, _, _, _, rfl, cp⟩
  obtain ⟨rb, L', g', rfl, post⟩ := reads _ _ _ _ ⟨rfl, cp⟩
  rw [theCall_step pre.source_size] at post
  obtain ⟨A, out⟩ := after_call pre R
    (callMem_slots E m x a.verbosity a.small a.dest a.source a.sourceLen a.room) cp post
  have run2 := fun fuel => decompress_block E (initMem E m x a.verbosity a.small) ⟨m.size, 0⟩
    a.dest (.mem a.lb a.lo) a.source a.sourceLen a.room
    (initMem_region E m x a.verbosity a.small hr)
    (initialized_readLen_caller E m a.lb x a.lo y {} a.verbosity
      (some (initialState a.small)) a.dest a.source a.sourceLen a.room hlb hy hylive
      (by omega) (by omega) (by have := pre.destLen_aligned; omega) hyval)
    (BitVec.ofInt 32 (call a.small a.input a.room.toNat).1.status.code) m1
    (by rw [post.status] at hcall; exact hcall) fuel
  -- the function, once the blocks after the call are run
  have whole : ∀ (rv : BitVec 32) (mf : Mem),
      (∀ fuel, (Step.run (step E) (fuel + 3)
        (if BitVec.ofInt 32 (call a.small a.input a.room.toNat).1.status.code == (0 : BitVec 32)
          then .bb45 (.mem m.size 0)
          else if BitVec.ofInt 32 (call a.small a.input a.room.toNat).1.status.code ==
            (4 : BitVec 32) then .bb39 (.mem a.lb a.lo) (.mem m.size 0)
          else .bb53 (.mem m.size 0) (Bits.ofBitVec (BitVec.ofInt 32
            (call a.small a.input a.room.toNat).1.status.code)))).run m1 =
              .ok (Bits.ofBitVec rv, mf)) →
      ∀ fuel, (lifted E (fuel + 8) a.dest (.mem a.lb a.lo) a.source (Bits.ofBitVec a.sourceLen)
        (Bits.ofBitVec (BZ2_bzDecompressInit.modeBits 32 a.small))
        (Bits.ofBitVec a.verbosity)).run m = .ok (Bits.ofBitVec rv, killStack m.size mf) := by
    intro rv mf h fuel
    unfold lifted
    refine run_frame _ _ _ _ ?_
    exact (run1 (fuel + 4)).trans ((run2 (fuel + 3)).trans (h fuel))
  -- what the call reported
  have fits := post.output.room
  have fits : (call a.small a.input a.room.toNat).1.produced.size ≤ a.room.toNat := fits
  have live : (call a.small a.input a.room.toNat).2.2.live =
      1 + allocated (call a.small a.input a.room.toNat).2.1.parser := by
    have h := post.allocs
    have h1 : allocated (initialState a.small).parser = 0 := rfl
    have h2 : (theCall a t).alloc.live = 1 := rfl
    omega
  have avail : At m1 m.size 32 (encode 32 (BitVec.ofNat 32 (a.room.toNat -
      (call a.small a.input a.room.toNat).1.produced.size))) := by
    have h := post.output.avail
    have e : (layout m.size a).s + 32 = 32 := Nat.zero_add _
    rw [e] at h
    exact h
  have bytes : (call a.small a.input a.room.toNat).1.produced.size ≠ 0 →
      At m1 a.ob a.oo (bytesOf (call a.small a.input a.room.toNat).1.produced) := by
    intro ne
    have h := post.output.bytes ne
    have e : (theCall a t).ob = a.ob := outBlock_eq (by omega)
    rw [e] at h
    exact h
  generalize hst : call a.small a.input a.room.toNat = res at *
  have oracle : Decompress.run a.small a.input [(a.input.size, a.room.toNat)] =
      [{ status := .ok, allocs := 1 }, res.1, { status := .ok, allocs := 0 }] := by
    rw [run_eq, hst, close_live live]
  have allocs : res.1.allocs = res.2.2.live := by rw [← hst]; exact call_allocs _ _ _
  have old_at : ∀ {mm mf : Mem} {b o bs}, (∀ b, b < m.size → mf[b]? = mm[b]?) → b < m.size →
      At mm b o bs → At mf b o bs := by
    rintro mm mf b o bs h hb ⟨z, hz, r⟩
    exact ⟨z, (h b hb).trans hz, r⟩
  have arg : ∀ p, (endLayout L' p).arg = .mem m.size 0 := by
    intro p
    show Ptr.mem L'.sb (L'.s : Int) = _
    rw [A.sb, A.s_]
    rfl
  have hob : ∀ {bs : List Byte} {mm : Mem}, res.1.produced.size ≠ 0 → a.ob < m.size := fun ne =>
    BZ2_bzDecompress.lt_of_reg (pre.dest (by omega)).2
  -- the stream object, for the read of `avail_out`
  obtain ⟨so, hso, soLive, -, soSize⟩ := A.handle.closeable.sreg
  have streamBlock : ∀ p, (endLayout L' p).stream.block = m.size := fun _ => A.sb
  have streamOffset : ∀ p, (endLayout L' p).stream.offset = 0 := fun _ => A.s_
  rw [A.sb] at hso
  rw [A.s_] at soSize
  have value : decode 32 (readBytes so.bytes 32 4) =
      some (BitVec.ofNat 32 (a.room.toNat - res.1.produced.size)) := by
    rw [BZ2_decompress.at_read' avail hso (enc32_length _)]
    exact unRLE_obuf_to_output_FAST.decode_encode32 _
  have count : ((targets (endLayout L' res.2.1.parser)).map (·.block)).length =
      res.1.allocs := by
    rw [List.length_map, targets_length, allocs, live]
  by_cases hend : res.1.status = .streamEnd
  · -- `BZ_STREAM_END`: `*destLen` is stored first
    have A2 := A.store (lo := a.lo) out hlb (BitVec.ofNat 32 res.1.produced.size)
    obtain ⟨cpre, tear, nodup, blocks⟩ := closing pre.heap callees.free A2.handle A2.distinct
      A2.base A2.state A2.room A2.free A2.context
    obtain ⟨old, frame, stack, freed, clean⟩ := ending A2 blocks
    have readLen : (load 32 (.mem a.lb a.lo) 4).run m1 = .ok (Bits.ofBitVec a.room, m1) := by
      have F := A.caller
      have reg : Reg m1 a.lb a.lo 4 := by
        obtain ⟨z, hz, l, w, _, s, _⟩ := F _ _ hy
        exact ⟨z, hz, l.trans hylive, w.trans hywr, by omega⟩
      refine BZ2_decompress.run_load32 reg rfl ?_ pre.destLen_aligned
      refine BZ2_bzDecompress.Preserves.at_ F pre.destLen_value fun k k1 k2 => ?_
      rw [enc32_length] at k2
      exact pre.destLen_apart _ _ ⟨rfl, k1, k2⟩
    have reg1 : Reg m1 a.lb a.lo 4 := by
      obtain ⟨z, hz, l, w, _, s, _⟩ := A.caller _ _ hy
      exact ⟨z, hz, l.trans hylive, w.trans hywr, by omega⟩
    have writeLen : (store (Bits.ofBitVec (a.room -
        BitVec.ofNat 32 (a.room.toNat - res.1.produced.size))) (.mem a.lb a.lo) 4).run m1 =
        .ok ((), putBytes m1 a.lb a.lo (encode 32 (BitVec.ofNat 32 res.1.produced.size))) := by
      rw [sub_avail fits]
      exact BZ2_decompress.run_store32 reg1 rfl (le_refl _) (le_refl _) pre.destLen_aligned
    have final := whole 0 _ fun fuel => by
      have c4 : (BitVec.ofInt 32 res.1.status.code == (4 : BitVec 32)) = true := by
        rw [hend]; decide
      have c0 : (BitVec.ofInt 32 res.1.status.code == (0 : BitVec 32)) = false := by
        rw [hend]; decide
      rw [c0, c4]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h := stream_end_suffix E callees.close (endLayout L' res.2.1.parser)
        (allocator E ⟨L'.sb, L'.s⟩) (owned L' res.2.1.parser m1) (.mem a.lb a.lo) so
        (BitVec.ofNat 32 (a.room.toNat - res.1.produced.size)) a.room
        (putBytes m1 a.lb a.lo (encode 32 (BitVec.ofNat 32 res.1.produced.size)))
        (by rw [streamBlock]; exact hso) soLive (by rw [streamOffset]; omega)
        (by rw [streamOffset]) (by rw [streamOffset]; exact value) readLen writeLen A2.room cpre
        tear (fuel + 1)
      rw [arg] at h
      exact h
    refine ⟨res.1, 0, finalMem E m L' res.2.1.parser _, oracle, final, ?_, fits, fun ne => ?_,
      fun _ => ?_, fun c => absurd hend c, ?_, stack, ⟨_, count, nodup, freed⟩, clean⟩
    · unfold returned
      rw [hend]
    · refine old_at old (hob (bs := []) (mm := m1) ne) ?_
      refine (BZ2_decompress.frame_put m1 a.lb a.lo _).at_ (bytes ne) fun k k1 k2 c => ?_
      rw [enc32_length] at c
      rw [BZ2_bzDecompress.bytesOf_length] at k2
      exact pre.destLen_apart _ _ c ⟨rfl, k1, by omega⟩
    · exact old_at old hlb
        (BZ2_decompress.at_put (n := 4) reg1 (by rw [enc32_length]))
    · intro b o hb
      obtain ⟨z, hz, l, w, k, s, ad, e⟩ := frame b o hb
      exact ⟨z, hz, l, w, k, s, ad, fun i hi => e i fun c =>
        hi (c.elim Or.inl fun c => Or.inr ⟨hend, c⟩)⟩
  · -- the other two branches: nothing of the caller's is stored after the call
    obtain ⟨cpre, tear, nodup, blocks⟩ := closing pre.heap callees.free A.handle A.distinct
      A.base A.state A.room A.free A.context
    obtain ⟨old, frame, stack, freed, clean⟩ := ending A blocks
    have c4 : (BitVec.ofInt 32 res.1.status.code == (4 : BitVec 32)) = false := by
      rw [beq_eq_false_iff_ne]
      exact fun c => hend ((status_code_streamEnd _).mp c)
    have post_ : ∀ rv, rv = returned res.1 a.room.toNat →
        Post m a res.1 rv (finalMem E m L' res.2.1.parser m1) := fun rv h =>
      { value := h, fits := fits
        bytes := fun ne => old_at old (hob (bs := []) (mm := m1) ne) (bytes ne)
        length := fun c => absurd c hend
        length_kept := fun _ => old_at old hlb
          (BZ2_bzDecompress.Preserves.at_ A.caller pre.destLen_value fun k k1 k2 => by
            rw [enc32_length] at k2
            exact pre.destLen_apart _ _ ⟨rfl, k1, k2⟩)
        frame := fun b o hb => by
          obtain ⟨z, hz, l, w, k, s, ad, e⟩ := frame b o hb
          exact ⟨z, hz, l, w, k, s, ad, fun i hi => e i fun c => hi (Or.inl c)⟩
        stack := stack
        freed := ⟨_, count, nodup, freed⟩
        clean := clean }
    by_cases hok : res.1.status = .ok
    · -- `BZ_OK`: the input ended, or the room did
      have c0 : (BitVec.ofInt 32 res.1.status.code == (0 : BitVec 32)) = true := by
        rw [hok]; decide
      by_cases lt : res.1.produced.size < a.room.toNat
      · refine ⟨res.1, _, _, oracle, whole (BitVec.ofInt 32 (-7)) _ fun fuel => ?_, post_ _ ?_⟩
        · rw [c0]
          simp only [↓reduceIte]
          have h := eof_after_ok E callees.close (endLayout L' res.2.1.parser)
            (allocator E ⟨L'.sb, L'.s⟩) (owned L' res.2.1.parser m1) so
            (BitVec.ofNat 32 (a.room.toNat - res.1.produced.size))
            (by rw [streamBlock]; exact hso) soLive (by rw [streamOffset]; omega)
            (by rw [streamOffset]) (by rw [streamOffset]; exact value)
            (fun c => by
              have c := congrArg BitVec.toNat c
              rw [BitVec.toNat_ofNat] at c
              have z : (0 : BitVec 32).toNat = 0 := rfl
              have := a.room.isLt
              omega)
            A.room cpre tear fuel
          rw [arg] at h
          exact h
        · unfold returned
          rw [hok]
          exact (ite_eq_left lt).symm
      · refine ⟨res.1, _, _, oracle, whole (BitVec.ofInt 32 (-8)) _ fun fuel => ?_, post_ _ ?_⟩
        · rw [c0]
          simp only [↓reduceIte]
          have h := full_after_ok E callees.close (endLayout L' res.2.1.parser)
            (allocator E ⟨L'.sb, L'.s⟩) (owned L' res.2.1.parser m1) so
            (by rw [streamBlock]; exact hso) soLive (by rw [streamOffset]; omega)
            (by rw [streamOffset])
            (by
              rw [streamOffset]
              have z : a.room.toNat - res.1.produced.size = 0 := by omega
              rw [z] at value
              exact value)
            A.room cpre tear fuel
          rw [arg] at h
          exact h
        · unfold returned
          rw [hok]
          exact (ite_eq_right lt).symm
    · -- an error
      have c0 : (BitVec.ofInt 32 res.1.status.code == (0 : BitVec 32)) = false := by
        rw [beq_eq_false_iff_ne]
        exact fun c => hok ((status_code_ok _).mp c)
      refine ⟨res.1, _, _, oracle, whole (BitVec.ofInt 32 res.1.status.code) _ fun fuel => ?_,
        post_ _ ?_⟩
      · rw [c0, c4]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have h := error_suffix E callees.close (endLayout L' res.2.1.parser)
          (allocator E ⟨L'.sb, L'.s⟩) (owned L' res.2.1.parser m1) A.room cpre tear
          (BitVec.ofInt 32 res.1.status.code) (fuel + 1)
        rw [arg] at h
        exact h
      · unfold returned
        cases h : res.1.status <;> first | rfl | exact absurd h hend | exact absurd h hok

/-! ## Down to the format -/

/-- `BZ_OK` is returned only for `BZ_STREAM_END` (`bzlib.c:1334-1337`). -/
theorem returned_zero {st : Answer} {room : Nat} (h : returned st room = 0) :
    st.status = .streamEnd := by
  unfold returned at h
  by_contra ne
  cases e : st.status <;> rw [e] at h <;> first
    | exact ne e
    | (dsimp only at h; split at h <;> exact absurd h (by decide))
    | (dsimp only at h; exact absurd h (by decide))

/-- **On `BZ_OK` the output is the format's** (L4): the function returns, and if it returns `BZ_OK`,
`source` starts with a stream that `Spec.Format.readStream` decodes to `out`, which is at `dest`,
with its length in `*destLen`. `rest` is what follows the stream, which the function ignores. -/
theorem BZ2_bzBuffToBuffDecompress_decodes (E : Env) (callees : Callees E) (m : Mem) (a : Args)
    (hs : StackRoom E m 112) (pre : Pre E m a) :
    ∃ (st : Answer) (rv : BitVec 32) (m' : Mem),
      Decompress.run a.small a.input [(a.input.size, a.room.toNat)] =
        [{ status := .ok, allocs := 1 }, st, { status := .ok, allocs := 0 }] ∧
      (∀ fuel, (lifted E (fuel + 8) a.dest (.mem a.lb a.lo) a.source (Bits.ofBitVec a.sourceLen)
        (Bits.ofBitVec (BZ2_bzDecompressInit.modeBits 32 a.small))
        (Bits.ofBitVec a.verbosity)).run m = .ok (Bits.ofBitVec rv, m')) ∧
      Post m a st rv m' ∧
      (rv = 0 → ∃ level out rest,
        Spec.Format.readStream .upstream (Spec.Format.bits a.input.data.toList) =
          .ok ((level, out), rest) ∧
        out.length ≤ a.room.toNat ∧
        At m' a.lb a.lo (encode 32 (BitVec.ofNat 32 out.length)) ∧
        (out ≠ [] → At m' a.ob a.oo (out.map fun x => .val x.toBitVec))) := by
  obtain ⟨st, rv, m', o, run, post⟩ := BZ2_bzBuffToBuffDecompress_refines E callees m a hs pre
  refine ⟨st, rv, m', o, run, post, fun zero => ?_⟩
  have fin := returned_zero (post.value.symm.trans zero)
  rw [run_eq] at o
  have e : (call a.small a.input a.room.toNat).1 = st := by
    simp only [List.cons.injEq] at o
    exact o.2.1
  obtain ⟨level, rest, read⟩ := readStream_of_streamEnd a.small a.input a.room.toNat
    (by rw [e]; exact fin)
  rw [e] at read
  have len : st.produced.data.toList.length = st.produced.size := Array.length_toList
  refine ⟨level, _, rest, read, by rw [len]; exact post.fits, by rw [len]; exact post.length fin,
    fun ne => post.bytes fun z => ne ?_⟩
  rw [← len] at z
  exact List.eq_nil_of_length_eq_zero z

/-! ## The contract for callers -/

/-- What a caller may assume of `E.call "BZ2_bzBuffToBuffDecompress"`: the parameter errors, and
every call with valid parameters. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  (∀ (m : Mem) (dest destLen source : Ptr) (sourceLen : Bits 32) (small verbosity : BitVec 32),
    StackRoom E m 112 → Usable m dest → Usable m destLen → Usable m source →
    BadParameter dest destLen source small verbosity →
    (call [.ptr dest, .ptr destLen, .ptr source, .int 32 sourceLen, .int 32 (Bits.ofBitVec small),
      .int 32 (Bits.ofBitVec verbosity)]).run m =
      .ok (.int 32 (Bits.ofBitVec (BitVec.ofInt 32 (-2))),
        m.push { stream E m with live := false })) ∧
  (∀ (m : Mem) (a : Args), StackRoom E m 112 → Pre E m a →
    ∃ (st : Answer) (rv : BitVec 32) (m' : Mem),
      Decompress.run a.small a.input [(a.input.size, a.room.toNat)] =
        [{ status := .ok, allocs := 1 }, st, { status := .ok, allocs := 0 }] ∧
      (call a.vals).run m = .ok (.int 32 (Bits.ofBitVec rv), m') ∧ Post m a st rv m')

/-- **`entry` meets `Spec`**, with at least eight blocks of fuel, given the callees' `Spec`s. -/
theorem entry_spec (E : Env) (callees : Callees E) (fuel : Nat) (hfuel : 8 ≤ fuel) :
    Spec E (entry E fuel) := by
  refine ⟨fun m dest destLen source sourceLen small verbosity hs ud ul us bad => ?_,
    fun m a hs pre => ?_⟩
  · have e := BZ2_bzBuffToBuffDecompress_param_error E m dest destLen source sourceLen small
      verbosity hs ud ul us bad (fuel - 4)
    rw [show fuel - 4 + 4 = fuel by omega] at e
    simp only [entry, Val.asPtr, Val.asInt, ↓reduceDIte, pure_bind, run_bind, e, run_pure]
  · obtain ⟨st, rv, m', o, run, post⟩ := BZ2_bzBuffToBuffDecompress_refines E callees m a hs pre
    refine ⟨st, rv, m', o, ?_, post⟩
    have e := run (fuel - 8)
    rw [show fuel - 8 + 8 = fuel by omega] at e
    simp only [entry, Args.vals, Val.asPtr, Val.asInt, ↓reduceDIte, pure_bind, run_bind, e,
      run_pure]

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress
