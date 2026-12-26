import Bzip2.Oracle.Stdio

/-!
# Stdio buffer proofs

`BZ2_bzRead` refills its input with at most `BZ_MAX_UNUSED` bytes at a time
(`bzlib.c:1192-1200`). The read invariants preserve the concatenation of buffered
input and the unread file suffix, including the `myfeof` probe (`bzlib.c:905-912`).
The write invariant accounts for every byte accepted by a successful `fwrite`
(`bzlib.c:994-999`). These are local steps toward relating stdio call sequences
to the specification's one-stream reader.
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

/-- With no read failure, the `myfeof` probe puts back the byte it read and does not
advance the file (`bzlib.c:905-912`). -/
theorem atEof_preserves_file (f : File) (hfail : f.failAt = none)
    (hpos : f.pos ≤ f.data.size) : (f.atEof).2 = f := by
  by_cases hlt : f.pos < f.data.size
  · simp [File.atEof, File.fgetc, File.ungetc, File.readLimit, hfail, hlt]
    cases f
    simp_all
  · have heq : f.pos = f.data.size := by omega
    simp [File.atEof, File.fgetc, File.readLimit, File.readFails, hfail, heq]
    cases f
    simp_all

/-- Without a read failure, the probe reports end of file exactly at the end of the byte
array (`bzlib.c:905-912`). -/
theorem atEof_reports_end (f : File) (hfail : f.failAt = none)
    (hpos : f.pos ≤ f.data.size) :
    (f.atEof).1 = decide (f.pos = f.data.size) := by
  by_cases hlt : f.pos < f.data.size
  · have hne : f.pos ≠ f.data.size := by omega
    simp [File.atEof, File.fgetc, File.readLimit, hfail, hlt, hne]
  · have heq : f.pos = f.data.size := by omega
    simp [File.atEof, File.fgetc, File.readLimit, hfail, heq]

/-- A failure-free refill leaves the concatenation of buffered input and the file suffix
unchanged, including at end of file (`bzlib.c:1192-1200`). -/
theorem refill_partition (unused : ByteArray) (f : File)
    (hfail : f.failAt = none) (herror : f.error = false)
    (hpos : f.pos ≤ f.data.size) :
    (refill unused f).1.isSome = true ∧
      (refill unused f).2.error = false ∧
      (refill unused f).1.getD .empty ++
        f.data.extract (refill unused f).2.pos f.data.size =
          unused ++ f.data.extract f.pos f.data.size := by
  by_cases he : unused.isEmpty
  · have hpair : f.atEof = (decide (f.pos = f.data.size), f) := by
      apply Prod.ext
      · exact atEof_reports_end f hfail hpos
      · exact atEof_preserves_file f hfail hpos
    have hu : unused = .empty := ByteArray.size_eq_zero_iff.mp
      (by simpa [ByteArray.isEmpty] using he)
    by_cases hend : f.pos = f.data.size
    · simp [refill, hpair, hend, herror, hu]
    · obtain ⟨hfrError, _, hfrBytes⟩ := fread_partition f hfail hpos
      have hno : (f.fread maxUnused).2.ferror = false := by
        simpa [File.ferror, hfrError] using herror
      simp [refill, hpair, hend, hno, hu, ByteArray.isEmpty, hfrError, herror,
        hfrBytes]
  · simp [refill, he, herror]

/-- After `BZ_STREAM_END`, `BZ2_bzReadGetUnused` returns exactly the unread
bytes still in the handle's 5000-byte buffer (`bzlib.c:1224-1241`). -/
theorem readGetUnused_after_end (h : Handle) (alloc : Bzip2.Oracle.Stream.Alloc)
    (hend : h.lastErr = .streamEnd) :
    (readGetUnused (some h) true alloc).code = some .ok ∧
      (readGetUnused (some h) true alloc).value = some h.unused := by
  have hne : (Code.streamEnd != Code.streamEnd) = false := by decide
  simp [readGetUnused, hend, hne, setErr]

/-- A successful `fwrite` accounts for every byte it was given. This is the file-side
invariant used when `BZ2_bzWrite` accepts a compressor buffer (`bzlib.c:998-1002`). -/
theorem fwrite_success (f : File) (bytes : ByteArray)
    (herror : (f.fwrite bytes).2.error = false) :
    (f.fwrite bytes).1 = bytes.size ∧
      (f.fwrite bytes).2.written = f.written ++ bytes := by
  by_cases hempty : bytes.isEmpty
  · have hzero : bytes.size = 0 := by simpa [ByteArray.isEmpty] using hempty
    have hb : bytes = .empty := ByteArray.size_eq_zero_iff.mp hzero
    simp [File.fwrite, hb, ByteArray.isEmpty]
  · cases hscript : f.script with
    | nil => simp [File.fwrite, hempty, hscript]
    | cons outcome rest =>
      cases outcome with
      | ok => simp [File.fwrite, hempty, hscript]
      | fail accepted =>
        simp [File.fwrite, hempty, hscript] at herror

end Bzip2.Proofs.Stdio
