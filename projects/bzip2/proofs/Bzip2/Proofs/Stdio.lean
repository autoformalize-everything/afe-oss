import Bzip2.Oracle.Stdio

/-!
# Stdio buffer proofs

`BZ2_bzRead` refills its input with at most `BZ_MAX_UNUSED` bytes at a time
(`bzlib.c:1192-1200`). The first invariant below says that, in a file without
read failures, the `fread` part of a refill preserves the unconsumed suffix of
the file. This is the buffer step needed to connect stdio calls to streaming
decompression.
-/

namespace Bzip2.Proofs.Stdio

open Bzip2.Oracle.Stdio

/-- A 5000-byte `fread` without an injected failure advances by the bytes it returns and
partitions the unread part of the file into its buffer and the new remainder. -/
theorem fread_partition (f : File) (hfail : f.failAt = none)
    (hpos : f.pos ≤ f.data.size) :
    let r := f.fread maxUnused
    r.2.error = f.error ∧
      r.1.size = min maxUnused (f.data.size - f.pos) ∧
      r.1 ++ f.data.extract r.2.pos f.data.size =
        f.data.extract f.pos f.data.size := by
  simp only [File.fread, File.readLimit, File.readFails, hfail, Option.any_none,
    Bool.or_false, Bool.and_false, ByteArray.size_extract]
  refine ⟨by trivial, ?_, ?_⟩
  · omega
  · have hbound :
        f.pos + min maxUnused (f.data.size - f.pos) ≤ f.data.size := by omega
    rw [Nat.min_eq_left hbound, Nat.add_sub_cancel_left]
    rw [ByteArray.extract_append_extract]
    congr 2 <;> omega

/-- After `BZ_STREAM_END`, `BZ2_bzReadGetUnused` returns exactly the unread
bytes still in the handle's 5000-byte buffer (`bzlib.c:1224-1241`). -/
theorem readGetUnused_after_end (h : Handle) (alloc : Bzip2.Oracle.Stream.Alloc)
    (hend : h.lastErr = .streamEnd) :
    (readGetUnused (some h) true alloc).code = some .ok ∧
      (readGetUnused (some h) true alloc).value = some h.unused := by
  have hne : (Code.streamEnd != Code.streamEnd) = false := by decide
  simp [readGetUnused, hend, hne, setErr]

end Bzip2.Proofs.Stdio
