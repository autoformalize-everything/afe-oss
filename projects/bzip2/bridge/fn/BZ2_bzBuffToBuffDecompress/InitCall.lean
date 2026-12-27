import fn.BZ2_bzBuffToBuffDecompress.Init
import fn.BZ2_bzBuffToBuffDecompress.Heap
import Bzip2.Bridge.Proofs.Ops

/-!
# The wrapper's initializer call

The block at `bzlib.c:1319-1323` clears the callback slots and calls
`BZ2_bzDecompressInit`. With a successful allocation, the call reaches `bb27`
with the initialized stream and parser state.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_bzDecompressInit (Address Region Allocation)
open Bzip2.Oracle.Stream.Decompress (init)

/-- The lifted initializer block, using precisely the callee's Spec. -/
theorem init_block (E : Env) (m : Mem) (s : Address)
    (dest destLen source : Ptr) (sourceLen : Bits 32)
    (small : Bool) (verbosity : BitVec 32)
    (hregion : Region m s 80)
    (hspec : BZ2_bzDecompressInit.Spec E (E.call "BZ2_bzDecompressInit"))
    (hroom : StackRoom E (cleared m s) 0)
    (hverb : BZ2_bzDecompressInit.badVerbosity verbosity = false)
    (a : Bzip2.Oracle.Stream.Alloc) (nf : a.failIn = none)
    (r : Allocation)
    (hcall : r.Call E nullCallbacks s (cleared m s))
    (hr : r.Room s) (hm : r.Matches a)
    (fuel : Nat) :
    (Step.run (step E) (fuel + 1)
      (.bb20 dest destLen source sourceLen
        (BZ2_bzDecompressInit.modeBits 32 small) verbosity s.ptr)).run m =
      (Step.run (step E) fuel (.bb27 dest destLen source sourceLen s.ptr)).run
        (BZ2_bzDecompressInit.resultMemory r s verbosity
          (some (BZ2_bzDecompressInit.initialState small))) := by
  let m1 := BZ2_bzDecompressInit.write m s 56 (encodePtr .null)
  let m2 := BZ2_bzDecompressInit.write m1 s 64 (encodePtr .null)
  have h1 : Region m1 s 80 := hregion.after_write s 56 _
  have h2 : Region m2 s 80 := h1.after_write s 64 _
  have hspec' := hspec.2 (cleared m s) s verbosity small nullCallbacks r a hroom hverb
    (cleared_pre hregion) hcall hr hm
  have take : a.take = some { a with live := a.live + 1 } := by
    unfold Bzip2.Oracle.Stream.Alloc.take
    rw [nf]
  simp only [init, take] at hspec'
  have hg56 := BZ2_bzDecompressInit.run_gep_field hregion (i := 56) (by decide)
  have hs56 := BZ2_bzDecompressInit.run_store_ptr_field hregion (i := 56)
    (by decide) (by decide) Ptr.null
  have hg64 := BZ2_bzDecompressInit.run_gep_field h1 (i := 64) (by decide)
  have hs64 := BZ2_bzDecompressInit.run_store_ptr_field h1 (i := 64)
    (by decide) (by decide) Ptr.null
  have hg72 := BZ2_bzDecompressInit.run_gep_field h2 (i := 72) (by decide)
  have hs72 := BZ2_bzDecompressInit.run_store_ptr_field h2 (i := 72)
    (by decide) (by decide) Ptr.null
  simp only [Int.reduceToNat] at hs56 hs64 hs72
  dsimp only [m1, m2] at hg64 hs64 hg72 hs72
  dsimp only [cleared] at hspec'
  rw [run_step_succ]
  simp only [step, bb20, run_bind, hg56, hs56, hg64, hs64, hg72, hs72,
    hspec'.1, Val.asInt, bits_simp]
  simp only [BZ2_bzDecompressInit.initialState]
  rfl

/-- The public valid-parameter path takes the wrapper through a successful Init
call to its one Decompress call, using the wrapper's fresh stack stream
(`bzlib.c:1310-1327`). -/
theorem init_after_prefix (E : Env) (m : Mem) (dest destLen source : Ptr)
    (sourceLen : Bits 32) (small : Bool) (verbosity : BitVec 32)
    (hs : StackRoom E m 112)
    (ud : Usable m dest) (ul : Usable m destLen) (us : Usable m source)
    (dn : dest ≠ .null) (ln : destLen ≠ .null) (sn : source ≠ .null)
    (hverb : BZ2_bzDecompressInit.badVerbosity verbosity = false)
    (hspec : BZ2_bzDecompressInit.Spec E (E.call "BZ2_bzDecompressInit"))
    (a : Bzip2.Oracle.Stream.Alloc) (nf : a.failIn = none)
    (r : Allocation)
    (hcall : r.Call E nullCallbacks ⟨m.size, 0⟩
      (cleared (m.push (stream E m)) ⟨m.size, 0⟩))
    (hr : r.Room ⟨m.size, 0⟩) (hm : r.Matches a)
    (fuel : Nat) :
    (Step.run (step E) (fuel + 4)
        (.bb dest destLen source sourceLen
          (BZ2_bzDecompressInit.modeBits 32 small) verbosity)).run m =
        (Step.run (step E) fuel
          (.bb27 dest destLen source sourceLen (.mem m.size 0))).run
            (BZ2_bzDecompressInit.resultMemory r ⟨m.size, 0⟩ verbosity
              (some (BZ2_bzDecompressInit.initialState small))) := by
  let s : Address := ⟨m.size, 0⟩
  let ms := m.push (stream E m)
  have hreg : Region ms s 80 := stack_stream_region E m
  have hroom : StackRoom E (cleared ms s) 0 := by
    have hp : StackRoom E ms 0 := by
      unfold StackRoom at *
      rw [Mem.stackUse_push_stack m (stream E m) rfl rfl]
      have reserve : Mem.reserve (stream E m).bytes.size = 96 := by
        simp [stream, Mem.reserve]
      omega
    exact BZ2_bzDecompressInit.stackRoom_write
      (BZ2_bzDecompressInit.stackRoom_write
        (BZ2_bzDecompressInit.stackRoom_write hp s 56 _) s 64 _) s 72 _
  have hp := valid_prefix E m dest destLen source sourceLen
    (BZ2_bzDecompressInit.modeBits 32 small) verbosity hs ud ul us dn ln sn
    (by cases small <;> simp [BZ2_bzDecompressInit.modeBits])
    (by simpa only [BZ2_bzDecompressInit.badVerbosity] using hverb) (fuel + 1)
  rw [show fuel + 4 = fuel + 1 + 3 by omega, hp]
  exact init_block E ms s dest destLen source sourceLen small verbosity hreg hspec hroom
    hverb a nf r hcall hr hm fuel

/-- The wrapper's own stream allocation and callback stores leave the malloc
contract applicable at the actual Init call (`bzlib.c:1319-1322`). -/
theorem later_at_init (E : Env) (m : Mem) :
    Later E m (cleared (m.push (stream E m)) ⟨m.size, 0⟩) := by
  let s : Address := ⟨m.size, 0⟩
  have hp : Later E m (m.push (stream E m)) :=
    Later.refl.stack (n := 80) (by omega) (by unfold maxBlock; omega)
  change Later E m (BZ2_bzDecompressInit.write
    (BZ2_bzDecompressInit.write
      (BZ2_bzDecompressInit.write (m.push (stream E m)) s 56 (encodePtr .null))
      s 64 (encodePtr .null)) s 72 (encodePtr .null))
  exact (((hp.frame (write_frame _ s 56 _)).frame (write_frame _ s 64 _)).frame
    (write_frame _ s 72 _))

/-- The `bz_stream` is the one new object at the Init call. -/
theorem size_at_init (E : Env) (m : Mem) :
    (cleared (m.push (stream E m)) ⟨m.size, 0⟩).size < m.size + 5 := by
  let s : Address := ⟨m.size, 0⟩
  have F : BZ2_decompress.Frame (fun _ _ => True) (m.push (stream E m))
      (cleared (m.push (stream E m)) s) :=
    ((write_frame _ s 56 (encodePtr .null)).trans (write_frame _ s 64 (encodePtr .null))).trans
      (write_frame _ s 72 (encodePtr .null))
  rw [F.size, Array.size_push]
  omega

/-- On valid public parameters, the common malloc contract supplies all Init
premises. The returned memory is the callee's exact initialized memory. -/
theorem init_after_prefix_heap (E : Env) (m : Mem) (dest destLen source : Ptr)
    (sourceLen : Bits 32) (small : Bool) (verbosity : BitVec 32)
    (hs : StackRoom E m 112)
    (ud : Usable m dest) (ul : Usable m destLen) (us : Usable m source)
    (dn : dest ≠ .null) (ln : destLen ≠ .null) (sn : source ≠ .null)
    (hverb : BZ2_bzDecompressInit.badVerbosity verbosity = false)
    (hspec : BZ2_bzDecompressInit.Spec E (E.call "BZ2_bzDecompressInit"))
    (hheap : Heap E m)
    (a : Bzip2.Oracle.Stream.Alloc) (nf : a.failIn = none)
    (fuel : Nat) :
    ∃ x,
      (Step.run (step E) (fuel + 4)
        (.bb dest destLen source sourceLen
          (BZ2_bzDecompressInit.modeBits 32 small) verbosity)).run m =
        (Step.run (step E) fuel
          (.bb27 dest destLen source sourceLen (.mem m.size 0))).run
            (BZ2_bzDecompressInit.resultMemory
              (allocation (callbacks.installed
                (cleared (m.push (stream E m)) ⟨m.size, 0⟩) ⟨m.size, 0⟩) 64144 x a)
              ⟨m.size, 0⟩ verbosity
              (some (BZ2_bzDecompressInit.initialState small))) := by
  let s : Address := ⟨m.size, 0⟩
  let ms := m.push (stream E m)
  have hp := init_allocation hheap (later_at_init E m) (size_at_init E m) s
    (cleared_pre (stack_stream_region E m)).region nf
  obtain ⟨x, hc, hr, hm, -⟩ := hp
  refine ⟨x, ?_⟩
  exact init_after_prefix E m dest destLen source sourceLen small verbosity hs ud ul us dn ln sn
    hverb hspec a nf (allocation (callbacks.installed (cleared ms s) s) 64144 x a)
    hc hr hm fuel

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress
