import fn.BZ2_bzBuffToBuffDecompress.Prelude
import fn.BZ2_bzDecompressInit.Spec

/-!
# The wrapper's callback initialization

The three pointer stores at `bzlib.c:1319-1321` establish the precise input
contract of `BZ2_bzDecompressInit`.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_bzDecompressInit (Address Region StreamPre readPtr write)

/-- The three null fields that this wrapper gives to the initializer. -/
def nullCallbacks : BZ2_bzDecompressInit.Callbacks :=
  { alloc := none, free := none, context := .null }

/-- Memory after the wrapper writes the three null callback fields. -/
def cleared (m : Mem) (s : Address) : Mem :=
  write (write (write m s 56 (encodePtr .null)) s 64 (encodePtr .null))
    s 72 (encodePtr .null)

/-- The entry block's fresh stack object is the initializer's 80-byte stream. -/
theorem stack_stream_region (E : Env) (m : Mem) :
    Region (m.push (stream E m)) ⟨m.size, 0⟩ 80 := by
  refine ⟨rfl, stream E m, Array.getElem?_push_size, rfl, rfl, ?_⟩
  simp [stream]

/-- The wrapper's stores give the initializer its actual callback precondition,
including all three pointer reads and a live, writable stream region. -/
theorem cleared_pre {m : Mem} {s : Address} (h : Region m s 80) :
    StreamPre (cleared m s) s nullCallbacks := by
  let m1 := write m s 56 (encodePtr .null)
  let m2 := write m1 s 64 (encodePtr .null)
  have h1 : Region m1 s 80 := h.after_write s 56 _
  have h2 : Region m2 s 80 := h1.after_write s 64 _
  have h3 : Region (cleared m s) s 80 := by
    exact h2.after_write s 72 _
  have r56 : readPtr (cleared m s) s 56 = some .null := by
    change readPtr (write m2 s 72 (encodePtr .null)) s 56 = some .null
    rw [BZ2_bzDecompressInit.readPtr_write_other h2 (by omega) (by simp)]
    change readPtr (write m1 s 64 (encodePtr .null)) s 56 = some .null
    rw [BZ2_bzDecompressInit.readPtr_write_other h1 (by omega) (by simp)]
    exact BZ2_bzDecompressInit.readPtr_write_ptr h (by omega) .null
  have r64 : readPtr (cleared m s) s 64 = some .null := by
    change readPtr (write m2 s 72 (encodePtr .null)) s 64 = some .null
    rw [BZ2_bzDecompressInit.readPtr_write_other h2 (by omega) (by simp)]
    exact BZ2_bzDecompressInit.readPtr_write_ptr h1 (by omega) .null
  have r72 : readPtr (cleared m s) s 72 = some .null := by
    exact BZ2_bzDecompressInit.readPtr_write_ptr h2 (by omega) .null
  exact ⟨h3, r56, r64, r72, usable_null _⟩

/-- In particular, the three wrapper stores prepare the actual fresh stream. -/
theorem stack_stream_pre (E : Env) (m : Mem) :
    StreamPre (cleared (m.push (stream E m)) ⟨m.size, 0⟩)
      ⟨m.size, 0⟩ nullCallbacks :=
  cleared_pre (stack_stream_region E m)

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress
