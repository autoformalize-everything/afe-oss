import fn.BZ2_bzWrite.Loop

/-!
# `BZ2_bzWrite`: all passes of the loop

`Head.call` and `fwrite_call` are the rest of a pass (`bzlib.c:994-1000`), and `loop` is the
induction on the passes left.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzWrite

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib)
open Bzip2.Oracle.Stdio (File Code Handle Writer writeLoop maxUnused)
open Bzip2.Oracle.Stream (Alloc Status)
open Bzip2.Proofs.Stdio.Potential (potRun)
open BZ2_bzCompressInit (field)
open BZ2_bzDecompressInit (Address Region write)
open BZ2_compressBlock (Layout Grown)
open BZ2_bzWriteOpen (WriteRep Framed IntAt errPtr setErr blocks objects)

variable {E : Env} {Lb : Lib} {a : Args} {L : Layout} {h : Handle} {w : Writer}
  {rest : ByteArray} {F : File} {io : Nat} {m m' : Mem}

/-! ## `fwrite` -/

/-- A call of the C library leaves the head of the loop, with the file it makes of `F`. -/
theorem Head.call (hc : Callees E Lb) (H : Head E Lb a L h w rest F io m)
    (s : Lb.Step .none m m') {F' : File} (hF : Lb.Holds .write a.f F' m')
    (ho : F'.closed = false) : Head E Lb a L h w rest F' io m' where
  rep := rep_call H.rep s hF ho
  able := able_call hc H.rep H.able s
  src := H.src.step s fun _ _ _ => id
  ptr := by
    have e := object_call s (fun _ _ => id) (H.rep.apart _ (block_object (stream_mem L)))
      (H.rep.present _ (block_object (stream_mem L)))
    unfold field
    rw [e]
    exact H.ptr
  apart := H.apart
  small := H.small

theorem fwrite_closed (F : File) (b : ByteArray) : (F.fwrite b).2.closed = F.closed := by
  unfold File.fwrite
  split
  · rfl
  · split <;> rfl

theorem fwrite_le (F : File) (b : ByteArray) : (F.fwrite b).1 ≤ b.size := by
  unfold File.fwrite
  split
  · exact Nat.zero_le _
  · split
    · exact le_rfl
    · exact le_rfl
    · simp only [ByteArray.size_extract]; omega

/-- **`fwrite` is given the bytes that `BZ2_bzCompress` has put in `buf`, all of them defined**
(`bzlib.c:995-997`). -/
theorem fwrite_call (hc : Callees E Lb) (H : Head E Lb a L h w rest F io m) {out : ByteArray}
    (hz : out.size ≤ 5000)
    (hb : ∀ o, m[L.stream.block]? = some o → ∀ i < out.size,
      o.bytes[8 + i]! = .val (out.data.toList[i]!).toBitVec) :
    ∃ m', (callExt E "fwrite" [.ptr (.mem L.stream.block 8), .int 64 (1 : BitVec 64),
        .int 64 (BitVec.ofNat 64 out.size), .ptr a.f]).run m =
        .ok (.int 64 (BitVec.ofNat 64 (F.fwrite out).1), m') ∧
      Head E Lb a L h w rest (F.fwrite out).2 io m' ∧ Lb.Step .none m m' ∧
        Lb.Others a.f m m' := by
  obtain ⟨-, x, hx, hl, -, hs⟩ := H.rep.fields.region
  simp only at hs
  have hn : (BitVec.ofNat 64 out.size).toNat = out.size := by
    simp only [BitVec.toNat_ofNat]; omega
  have open' : F.closed = false := H.rep.isOpen
  obtain ⟨m', call, holds, st, others⟩ := hc.fwrite a.f F L.stream.block 8 x
    (BitVec.ofNat 64 out.size) out m H.rep.file open'
    ⟨hx, hl, by rw [hn]; omega, fun i _ _ => H.rep.apart _ (block_object (stream_mem L)) i⟩
    hn.symm (fun i hi => by
      rw [Stdio.length_bytesOf] at hi
      have := hb x hx i hi
      rw [getElem!_pos x.bytes _ (by omega)] at this
      rw [Array.getElem?_eq_getElem (by omega), this]
      have hi' : i < out.data.toList.length := by simpa using hi
      simp only [Option.bind_some, Byte.bits, Stdio.bytesOf,
        List.getElem_map, getElem!_pos out.data.toList i hi'])
  exact ⟨m', call, H.call hc st holds ((fwrite_closed F out).trans open'), st, others⟩

/-! ## The loop -/

/-- What the loop leaves before its `BZ_SETERR`, for the Oracle's result. -/
structure Done (E : Env) (Lb : Lib) (a : Args) (L : Layout) (h : Handle)
    (R : Code × Writer × ByteArray × File) (m m' : Mem) : Prop where
  head : ∃ n k io, Head E Lb a (L.moved n k) h R.2.1 R.2.2.1 R.2.2.2 io m'
  step : Lb.Step (fun b _ => b ∈ blocks L) m m'
  others : Lb.Others a.f m m'

theorem status_value (st : Status) : BitVec.ofInt 32 st.code = 1 ↔ st = .runOk := by
  cases st <;> simp only [reduceCtorEq, iff_false, iff_true] <;> decide

theorem encode_ne_zero {u : Nat} (h0 : u ≠ 0) (hu : u < 2 ^ 32) :
    encode 32 (BitVec.ofNat 32 u) ≠ encode 32 (0 : BitVec 32) := by
  intro e
  have := congrArg (decode 32) e
  rw [unRLE_obuf_to_output_SMALL.decode_encode32, unRLE_obuf_to_output_SMALL.decode_encode32,
    Option.some.injEq] at this
  have := congrArg BitVec.toNat this
  simp only [BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat] at this
  omega

/-- The handle's own steps, and then a call of the C library. -/
theorem step_call {W : Stdio.Region} {m₁ m₂ : Mem} (s : Lb.Step W m m₁)
    (s' : Lb.Step .none m₁ m₂) : Lb.Step W m m₂ :=
  (s.trans s').mono fun _ _ hw => hw.elim id fun h => h.elim

/-- A pass that goes on (`bzlib.c:1002`), from `m` to the next head of the loop. -/
structure Goes_on (E : Env) (Lb : Lib) (a : Args) (L : Layout) (h : Handle) (w : Writer)
    (rest : ByteArray) (F : File) (io : Nat) (al : Alloc) (m0 m m' : Mem) (F' : File) : Prop where
  goes : Goes E 5 (.bb64 (errPtr a.err) (.mem a.hb 0)) m (.bb64 (errPtr a.err) (.mem a.hb 0)) m'
  oracle : ∀ N, writeLoop (N + 1) w rest F al = writeLoop N (next w rest al) (left w rest al) F' al
  head : Head E Lb a (L.moved (pass w.state rest al).1.consumed
    (pass w.state rest al).1.produced.size) h (next w rest al) (left w rest al) F'
    (io + (pass w.state rest al).1.consumed) m'
  noError : F'.ferror = false
  more : 0 < (left w rest al).size
  reached : Reached E a m0 (armed a.hb m')
  running : w.state.mode = .running
  measure : potRun (next w rest al).state (left w rest al).size + maxUnused ≤
    potRun w.state rest.size
  step : Lb.Step (fun b _ => b ∈ blocks L) m m'
  others : Lb.Others a.f m m'

/-- **One pass** (`bzlib.c:987-1003`): the function returns what the Oracle's loop answers, or
the pass goes on. -/
theorem one_pass (hc : Callees E Lb) (hz : BZ2_bzCompress.Spec E (E.call "BZ2_bzCompress"))
    {m0 : Mem} (al : Alloc)
    (fits : ∀ m1, Reached E a m0 m1 → ∀ m', Grown m1 m' → E.stackPlace m' 256 + 256 < 2 ^ 64)
    (hL : L.stream.block = a.hb) (hs : StackRoom E m 5312) (he : ErrOk Lb a.err m)
    (H : Head E Lb a L h w rest F io m) (hF : F.ferror = false) (h0 : 0 < rest.size)
    (hR : Reached E a m0 (armed a.hb m)) (hN : (next w rest al).state.blockNo < 2 ^ 31) :
    (∃ m' R, (∀ N, writeLoop (N + 1) w rest F al = R) ∧ Done E Lb a L h R m m' ∧
        Goes E 9 (.bb64 (errPtr a.err) (.mem a.hb 0)) m .bb128
          (setBoth a.err a.hb (BitVec.ofInt 32 R.1.value) m')) ∨
      ∃ m' F', Goes_on E Lb a L h w rest F io al m0 m m' F' := by
  rw [← hL] at hR ⊢
  obtain ⟨m1, call, C⟩ := compress_call hc.toFramed hz hs H al (fits _ hR) hN
  have R1 := C.head.rep.fields.region
  have he1 := he.step C.step
  have oth1 : Lb.Others a.f m m1 := fun d g G _ hg => C.holds d g G hg
  have g1 := goes_compress H.rep.fields.region (errPtr a.err) call
  by_cases hst : (pass w.state rest al).1.status = .runOk
  swap
  · -- the compressor refuses
    left
    rw [ite_eq_right (fun e => hst ((status_value _).mp e))] at g1
    refine ⟨m1, _, fun N => writeLoop_status hst, ⟨⟨_, _, _, C.head⟩, C.step, oth1⟩, ?_⟩
    exact (g1.trans (goes_exit he1.intAt R1 _
      (t := .bb76 (errPtr a.err) (.mem L.stream.block 0) _)
      (l1 := .bb77 (.mem L.stream.block 0) _) (t1 := .bb79 (.mem L.stream.block 0) _)
      (l2 := .bb128) rfl rfl rfl rfl)).mono (by omega)
  rw [ite_eq_left ((status_value _).mpr hst)] at g1
  have hm : w.state.mode = .running := by
    by_contra hm
    rw [(pass_refused H.able.runs hm rest al).1] at hst
    cases hst
  obtain ⟨-, -, pot, full⟩ := H.able.runs.measure hm h0 al
  have g2 := goes_full (E := E) R1 (errPtr a.err) C.size C.room
  have small : (left w rest al).size < 2 ^ 32 := by have := C.head.small; omega
  -- the test of `avail_in`, once all is written
  have finish {m' : Mem} {F' : File} {N : Nat} (H' : Head E Lb a (L.moved
        (pass w.state rest al).1.consumed (pass w.state rest al).1.produced.size) h
        (next w rest al) (left w rest al) F' (io + (pass w.state rest al).1.consumed) m')
      (st : Lb.Step (fun b _ => b ∈ blocks L) m m') (oth : Lb.Others a.f m m')
      (hF' : F'.ferror = false) (hn : N ≤ 4)
      (g : Goes E N (.bb64 (errPtr a.err) (.mem L.stream.block 0)) m
        (.bb114 (errPtr a.err) (.mem L.stream.block 0)) m')
      (o : ∀ N, writeLoop (N + 1) w rest F al = if (left w rest al).size = 0 then
        (.ok, next w rest al, left w rest al, F') else
          writeLoop N (next w rest al) (left w rest al) F' al)
      (wr : Wrote E a.f L.stream.block m1 m') :
      (∃ m' R, (∀ N, writeLoop (N + 1) w rest F al = R) ∧ Done E Lb a L h R m m' ∧
        Goes E 9 (.bb64 (errPtr a.err) (.mem L.stream.block 0)) m .bb128
          (setBoth a.err L.stream.block (BitVec.ofInt 32 R.1.value) m')) ∨
      ∃ m' F', Goes_on E Lb a L h w rest F io al m0 m m' F' := by
    have g3 := goes_avail (E := E) H'.rep.fields.region (errPtr a.err) small H'.rep.fields.availIn
    by_cases hl : (left w rest al).size = 0
    · left
      rw [ite_eq_left hl] at g3
      refine ⟨m', _, fun N => (o N).trans (ite_eq_left hl), ⟨⟨_, _, _, H'⟩, st, oth⟩, ?_⟩
      exact ((g.trans g3).trans (goes_exit (he.step st).intAt H'.rep.fields.region _
        (t := .bb121 (errPtr a.err) (.mem L.stream.block 0))
        (l1 := .bb122 (.mem L.stream.block 0)) (t1 := .bb124 (.mem L.stream.block 0))
        (l2 := .bb128) rfl rfl rfl rfl)).mono (by omega)
    · right
      rw [ite_eq_right hl] at g3
      refine ⟨m', F', {
        goes := by rw [← hL]; exact (g.trans g3).mono (by omega)
        oracle := fun N => (o N).trans (ite_eq_right hl)
        head := H'
        noError := hF'
        more := Nat.pos_of_ne_zero hl
        reached := ?_
        running := hm
        measure := by rw [← full.resolve_left hl]; exact pot
        step := st
        others := oth }⟩
      rw [← hL]
      rw [hL] at hR call wr ⊢
      refine .next hR (by rw [call, hst]; rfl) wr ?_
      have := H'.rep.fields.availIn
      change field m' ⟨L.stream.block, 0⟩ 5024 4 = _ at this
      rw [hL] at this
      rw [this]
      exact fun e => encode_ne_zero hl small (Option.some.inj e)
  by_cases hk : (pass w.state rest al).1.produced.size = 0
  · -- nothing to write
    rw [ite_eq_left hk] at g2
    refine finish C.head C.step oth1 hF (by omega) (g1.trans g2) (fun N => ?_) (.nothing ?_)
    · have e := fwrite_empty F hk
      rw [writeLoop_written hst (by rw [e, hk]) (by rw [e]; exact hF), e]
    · have := C.room
      rw [hk] at this
      exact this
  rw [ite_eq_right hk] at g2
  obtain ⟨m2, call2, H2, st2, oth2⟩ := fwrite_call hc C.head C.size C.out
  have R2 := H2.rep.fields.region
  have he2 := he1.step st2
  have g3 := goes_fwrite (E := E) R1 C.head.rep.fields.handle (errPtr a.err) C.size
    ((fwrite_le _ _).trans C.size) C.room call2
  have s2 := step_call C.step st2
  have o2 := oth1.trans oth2
  by_cases hw : (F.fwrite (pass w.state rest al).1.produced).1 =
      (pass w.state rest al).1.produced.size
  swap
  · -- a short count
    left
    rw [ite_eq_right hw] at g3
    refine ⟨m2, _, fun N => writeLoop_error hst (.inl hw), ⟨⟨_, _, _, H2⟩, s2, o2⟩, ?_⟩
    exact (((g1.trans g2).trans g3).trans (goes_exit he2.intAt R2 _
      (t := .bb107 (errPtr a.err) (.mem L.stream.block 0))
      (l1 := .bb108 (.mem L.stream.block 0)) (t1 := .bb110 (.mem L.stream.block 0))
      (l2 := .bb128) rfl rfl rfl rfl)).mono (by omega)
  rw [ite_eq_left hw] at g3
  obtain ⟨v, m3, call3, iff, hold3, st3, oth3⟩ := hc.ferror .write a.f _ m2 H2.rep.file
    H2.rep.isOpen
  have H3 := H2.call hc st3 hold3 H2.rep.isOpen
  have g4 := goes_ferror' (E := E) R2 H2.rep.fields.handle call3 (errPtr a.err)
  have s3 := step_call s2 st3
  have o3 := o2.trans oth3
  by_cases hv : v = 0
  · rw [ite_eq_left hv] at g4
    have hf : (F.fwrite (pass w.state rest al).1.produced).2.ferror = false :=
      Bool.eq_false_iff.mpr fun e => iff.mpr e hv
    refine finish H3 s3 o3 hf (by omega) (((g1.trans g2).trans g3).trans g4)
      (fun N => writeLoop_written hst hw hf)
      (.bytes (Nat.pos_of_ne_zero hk) C.size C.room (by rw [hw] at call2; exact call2)
        (by rw [hv] at call3; exact call3))
  · -- the error indicator
    left
    rw [ite_eq_right hv] at g4
    refine ⟨m3, _, fun N => writeLoop_error hst (.inr (iff.mp hv)), ⟨⟨_, _, _, H3⟩, s3, o3⟩, ?_⟩
    exact ((((g1.trans g2).trans g3).trans g4).trans (goes_exit (he2.step st3).intAt
      H3.rep.fields.region _
      (t := .bb107 (errPtr a.err) (.mem L.stream.block 0))
      (l1 := .bb108 (.mem L.stream.block 0)) (t1 := .bb110 (.mem L.stream.block 0))
      (l2 := .bb128) rfl rfl rfl rfl)).mono (by omega)

/-- **The loop** (`bzlib.c:987-1004`): with the measure below `n + 1` full buffers, it ends within
`n + 1` passes, in the state that the Oracle's `writeLoop` answers for any `x` more of them. -/
theorem loop (hc : Callees E Lb) (hz : BZ2_bzCompress.Spec E (E.call "BZ2_bzCompress"))
    {m0 : Mem} (al : Alloc) (x : Nat)
    (fits : ∀ m1, Reached E a m0 m1 → ∀ m', Grown m1 m' → E.stackPlace m' 256 + 256 < 2 ^ 64) :
    ∀ (n : Nat) (L : Layout) (w : Writer) (rest : ByteArray) (F : File) (io : Nat) (m : Mem),
      L.stream.block = a.hb → StackRoom E m 5312 → ErrOk Lb a.err m →
      Head E Lb a L h w rest F io m → F.ferror = false → 0 < rest.size →
      Reached E a m0 (armed a.hb m) →
      (w.state.mode = .running → potRun w.state rest.size < (n + 1) * maxUnused) →
      (writeLoop (n + 1 + x) w rest F al).2.1.state.blockNo < 2 ^ 31 →
      ∃ m', Done E Lb a L h (writeLoop (n + 1 + x) w rest F al) m m' ∧
        Goes E (5 * n + 9) (.bb64 (errPtr a.err) (.mem a.hb 0)) m .bb128
          (setBoth a.err a.hb
            (BitVec.ofInt 32 (writeLoop (n + 1 + x) w rest F al).1.value) m') := by
  intro n
  induction n with
  | zero =>
    intro L w rest F io m hL hs he H hF h0 hR hp hN
    rw [show 0 + 1 + x = x + 1 by omega] at hN ⊢
    rcases one_pass hc hz al fits hL hs he H hF h0 hR
        ((next_le H.able.runs x rest F al).trans_lt hN) with ⟨m', R, o, d, g⟩ | ⟨m', F', G⟩
    · rw [o]
      exact ⟨m', d, g.mono (by omega)⟩
    · have := G.measure
      have := hp G.running
      omega
  | succ n ih =>
    intro L w rest F io m hL hs he H hF h0 hR hp hN
    rw [show n + 1 + 1 + x = n + 1 + x + 1 by omega] at hN ⊢
    rcases one_pass hc hz al fits hL hs he H hF h0 hR
        ((next_le H.able.runs _ rest F al).trans_lt hN) with ⟨m', R, o, d, g⟩ | ⟨m', F', G⟩
    · rw [o]
      exact ⟨m', d, g.mono (by omega)⟩
    · rw [G.oracle] at hN ⊢
      obtain ⟨m2, d, g⟩ := ih (L.moved _ _) _ _ _ _ m' hL (hs.of_same G.step.stack)
        (he.step G.step) G.head
        G.noError G.more G.reached (fun _ => by
          have := G.measure
          have := hp G.running
          have e : (n + 1 + 1) * maxUnused = (n + 1) * maxUnused + maxUnused := by
            rw [Nat.add_mul, Nat.one_mul]
          omega) hN
      obtain ⟨n', k', io', d'⟩ := d.head
      rw [moved_moved] at d'
      exact ⟨m2, ⟨⟨_, _, _, d'⟩, step_trans G.step d.step, G.others.trans d.others⟩,
        (G.goes.trans g).mono (by omega)⟩

end Bzip2.Bridge.Fn.BZ2_bzWrite
