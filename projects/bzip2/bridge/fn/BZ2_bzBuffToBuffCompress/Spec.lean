import fn.BZ2_bzBuffToBuffCompress.Post

/-! The buffer compressor calls the stream compressor once, with BZ_FINISH
(bzlib.c:1282-1297). The caller sees only the produced prefix and, on
success, its length. -/

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress

open Bzip2.Bridge
open BZ2_bzBuffToBuffDecompress (stream)

structure Callees (E : Env) : Prop where
  init : BZ2_bzCompressInit.Spec E (E.call "BZ2_bzCompressInit")
  compress : BZ2_bzCompress.Spec E (E.call "BZ2_bzCompress")
  close : BZ2_bzCompressEnd.Spec E (E.call "BZ2_bzCompressEnd")
  free : default_bzfree.Spec E (E.call "default_bzfree")

structure Pre (E : Env) (m : Mem) (a : Args) : Prop extends Api E m a where
  heap : Heap E m
  fits : Fits E m

/-- The middle report determines both the return code and the caller's
memory. On BZ_OK the specification reads the entire original input back
from exactly the bytes delivered to dest. -/
theorem BZ2_bzBuffToBuffCompress_refines (E : Env) (c : Callees E) (m : Mem) (a : Args)
    (hs : StackRoom E m 5408) (p : Pre E m a) :
    ∃ (r : Report) (v : Mem),
      Bzip2.Oracle.Stream.Compress.run a.level.toNat a.wf.toNat a.input
        [(.finish, a.input.size, a.cap)] =
          [{ status := .ok, allocs := 4 }, r, { status := .ok, allocs := 0 }] ∧
      (∀ fuel, (lifted E (fuel + 5) a.dest a.len.ptr a.src a.n a.level a.v a.wf).run m =
        .ok (result r.status, v)) ∧ Post m a r v ∧
      (result r.status = 0 → r.status = .streamEnd ∧
        Bzip2.Spec.Format.ValidCompression a.level.toNat a.input.data.toList
          r.produced.data.toList) := by
  have h := p.toApi
  obtain ⟨o, ha, reach⟩ := allocate p.heap a.level h.level.2
  obtain ⟨t, u, d, run⟩ := compress_call h hs c.init c.compress ha (p.fits _ reach ha.size)
  refine ⟨a.answer, after m a u, one_call h.level (BZ2_bzCompressInit.level_range h.params).2.2 _ _,
    ?_, d.post h, ?_⟩
  · intro fuel
    unfold lifted after
    refine run_frame _ _ _ _ ?_
    rw [run (fuel + 2)]
    exact suffix h hs p.heap c.free c.close d fuel
  · intro ok
    refine ⟨?_, finish_valid (wf := a.wf.toNat) h.level a.input a.cap ok⟩
    obtain ⟨last, _⟩ | err | err := finish_cases (wf := a.wf.toNat) h.level a.input a.cap
    · exact last
    · unfold Args.answer at ok
      rw [err] at ok
      contradiction
    · unfold Args.answer at ok
      rw [err] at ok
      contradiction

def Args.vals (a : Args) : List Val :=
  [.ptr a.dest, .ptr a.len.ptr, .ptr a.src, .int 32 a.n, .int 32 a.level, .int 32 a.v, .int 32 a.wf]

/-- The parameter error path needs neither buffers nor an allocator.
Pre for the other calls includes placement of the compressor's 256-byte yy. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  (∀ (m : Mem) (d len src : Ptr) (n : Bits 32) (level v wf : BitVec 32),
    StackRoom E m 5408 → Usable m d → Usable m len → Usable m src →
    bad d len src level v wf = true →
    (call [.ptr d, .ptr len, .ptr src, .int 32 n, .int 32 level, .int 32 v, .int 32 wf]).run m =
      .ok (.int 32 (Bits.ofBitVec (BitVec.ofInt 32 (-2))),
        m.push { stream E m with live := false })) ∧
  (∀ (m : Mem) (a : Args), StackRoom E m 5408 → Pre E m a →
    ∃ (r : Report) (v : Mem),
      Bzip2.Oracle.Stream.Compress.run a.level.toNat a.wf.toNat a.input
        [(.finish, a.input.size, a.cap)] =
          [{ status := .ok, allocs := 4 }, r, { status := .ok, allocs := 0 }] ∧
      (call a.vals).run m = .ok (.int 32 (result r.status), v) ∧ Post m a r v ∧
      (result r.status = 0 → r.status = .streamEnd ∧
        Bzip2.Spec.Format.ValidCompression a.level.toNat a.input.data.toList
          r.produced.data.toList))

theorem entry_spec (E : Env) (c : Callees E) (fuel : Nat) (hf : 5 ≤ fuel) :
    Spec E (entry E fuel) := by
  constructor
  · intro m d len src n level v wf hs ud ul us bad
    have e := BZ2_bzBuffToBuffCompress_param_error E m d len src n level v wf hs ud ul us bad
      (fuel - 2)
    rw [show fuel - 2 + 2 = fuel by omega] at e
    simp only [entry, Val.asPtr, Val.asInt, ↓reduceDIte, pure_bind, run_bind, e, run_pure]
  · intro m a hs p
    obtain ⟨r, v, o, run, post⟩ := BZ2_bzBuffToBuffCompress_refines E c m a hs p
    refine ⟨r, v, o, ?_, post⟩
    have e := run (fuel - 5)
    rw [Nat.sub_add_cancel hf] at e
    simp only [entry, Args.vals, Val.asPtr, Val.asInt, ↓reduceDIte, pure_bind, run_bind, e,
      run_pure]

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress
