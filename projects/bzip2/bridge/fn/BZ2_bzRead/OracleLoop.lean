import fn.BZ2_bzRead.OracleRead
import Bzip2.Oracle.Stdio

/-!
# `BZ2_bzRead`: one pass of the Oracle's loop

No memory and no lifted code. `atEof_more`, `atEof_end` and `fread_more` say what `myfeof` and
`fread` do to a `File`; the `readLoop_*` lemmas give one pass of `Stdio.readLoop` for each way that
the pass of the C ends; and `Left` is the measure of the loop.

**The measure.** `Left s` is the number of bytes not yet read from the file, and 1, or 2 if there
is unused input. The Oracle's `read` starts `readLoop` with `data.size - pos + 2`, which is at least
`Left` (`left_start`), and every pass that goes on lowers it (`left_next`): such a pass has room
left in the output, so it has used all its input (`StepEnds.progress`), and as the file was not at
its end, the next pass reads a byte or more.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzRead

open Bzip2.Oracle.Stdio
open Bzip2.Oracle
open Bzip2.Oracle.Stream (Alloc)

/-! ## The file -/

theorem readLimit_le (F : File) : F.readLimit ≤ F.data.size := by
  unfold File.readLimit
  split <;> omega

/-- `myfeof` with a byte to read: the file is as it was. -/
theorem atEof_more {F : File} (h : F.pos < F.readLimit) : F.atEof = (false, F) := by
  have e : F.fgetc = (some (F.data.get! F.pos), { F with pos := F.pos + 1 }) := by
    unfold File.fgetc
    rw [ite_eq_left h]
  unfold File.atEof
  rw [e]
  simp [File.ungetc]

/-- `myfeof` with none: only the error indicator may change. -/
theorem atEof_end {F : File} (h : ¬ F.pos < F.readLimit) :
    F.atEof = (true, { F with error := F.error || F.readFails }) := by
  have e : F.fgetc = (none, { F with error := F.error || F.readFails }) := by
    unfold File.fgetc
    rw [ite_eq_right h]
  unfold File.atEof
  rw [e]

theorem atEof_same (F : File) : F.atEof.2.data = F.data ∧ F.atEof.2.pos = F.pos ∧
    F.atEof.2.closed = F.closed := by
  by_cases h : F.pos < F.readLimit
  · rw [atEof_more h]; exact ⟨rfl, rfl, rfl⟩
  · rw [atEof_end h]; exact ⟨rfl, rfl, rfl⟩

/-- Asked again, `myfeof` answers the same. -/
theorem atEof_again (F : File) : F.atEof.2.atEof.1 = F.atEof.1 := by
  by_cases h : F.pos < F.readLimit
  · rw [atEof_more h, atEof_more h]
  · rw [atEof_end h]
    have : ¬ ({ F with error := F.error || F.readFails } : File).pos <
      ({ F with error := F.error || F.readFails } : File).readLimit := h
    rw [atEof_end this]

theorem fread_same (F : File) (n : Nat) : (F.fread n).2.data = F.data ∧
    (F.fread n).2.closed = F.closed ∧ (F.fread n).2.pos = F.pos + (F.fread n).1.size :=
  ⟨rfl, rfl, rfl⟩

theorem fread_size (F : File) (n : Nat) :
    (F.fread n).1.size = min n (F.readLimit - F.pos) := by
  have := readLimit_le F
  show (F.data.extract F.pos (F.pos + min n (F.readLimit - F.pos))).size = _
  rw [ByteArray.size_extract]
  omega

/-! ## A pass -/

/-- `ferror` at the head of the pass (`bzlib.c:1189-1190`). -/
theorem readLoop_error {len fuel : Nat} {s : ReadState} (h : s.file.ferror = true) :
    readLoop len (fuel + 1) s = { s with code := .ioError } := by
  rw [readLoop, ite_eq_left h]

/-- `fread` failed (`bzlib.c:1195-1196`). -/
theorem readLoop_unread {len fuel : Nat} {s : ReadState} {F : File} (h : s.file.ferror = false)
    (r : refill s.unused s.file = (none, F)) :
    readLoop len (fuel + 1) s = { s with code := .ioError, file := F } := by
  rw [readLoop, ite_eq_right (by simp [h]), r]

/-- What the call of the decompressor leaves, with the input `u` and the file `F`. -/
def called (len : Nat) (s : ReadState) (u : ByteArray) (F : File) : ReadState :=
  let r := Stream.Decompress.step s.state u (len - s.out.size) s.alloc
  { code := .stream r.1.status, state := r.2.1, unused := u.extract r.1.consumed u.size,
    file := F, out := s.out ++ r.1.produced, alloc := r.2.2 }

section
variable {len fuel : Nat} {s : ReadState} {u : ByteArray} {F : File}

/-- The decompressor ends with an error or with `BZ_STREAM_END` (`bzlib.c:1204-1205`,
`bzlib.c:1211-1213`). -/
theorem readLoop_ended (h : s.file.ferror = false) (r : refill s.unused s.file = (some u, F))
    (e : (Stream.Decompress.step s.state u (len - s.out.size) s.alloc).1.status ≠ .ok) :
    readLoop len (fuel + 1) s = called len s u F := by
  rw [readLoop, ite_eq_right (by simp [h]), r]
  unfold called
  dsimp only
  generalize Stream.Decompress.step s.state u (len - s.out.size) s.alloc = r at e ⊢
  rcases r with ⟨⟨status, consumed, produced, allocs⟩, s', a'⟩
  cases status <;> first | exact absurd rfl e | rfl

/-- `BZ_OK`, and `myfeof` says that the input ends too soon (`bzlib.c:1207-1209`). -/
theorem readLoop_short (h : s.file.ferror = false) (r : refill s.unused s.file = (some u, F))
    (e : (Stream.Decompress.step s.state u (len - s.out.size) s.alloc).1.status = .ok)
    (c : (F.atEof.1 && (called len s u F).unused.isEmpty &&
      decide ((called len s u F).out.size < len)) = true) :
    readLoop len (fuel + 1) s =
      { called len s u F with code := .unexpectedEof, file := F.atEof.2 } := by
  rw [readLoop, ite_eq_right (by simp [h]), r]
  unfold called at c ⊢
  dsimp only at c ⊢
  generalize Stream.Decompress.step s.state u (len - s.out.size) s.alloc = r at e c ⊢
  rcases r with ⟨⟨status, consumed, produced, allocs⟩, s', a'⟩
  dsimp only at e c ⊢
  simp only [e, show (Stream.Status.ok != Stream.Status.ok) = false from rfl, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, c,
    show (Stream.Status.ok == Stream.Status.ok) = true from rfl]

/-- `BZ_OK`, and the output is full (`bzlib.c:1214-1215`), or round again. -/
theorem readLoop_ok (h : s.file.ferror = false) (r : refill s.unused s.file = (some u, F))
    (e : (Stream.Decompress.step s.state u (len - s.out.size) s.alloc).1.status = .ok)
    (c : (F.atEof.1 && (called len s u F).unused.isEmpty &&
      decide ((called len s u F).out.size < len)) = false) :
    readLoop len (fuel + 1) s =
      if (called len s u F).out.size = len then { called len s u F with file := F.atEof.2 }
      else readLoop len fuel { called len s u F with file := F.atEof.2 } := by
  rw [readLoop, ite_eq_right (by simp [h]), r]
  unfold called at c ⊢
  dsimp only at c ⊢
  generalize Stream.Decompress.step s.state u (len - s.out.size) s.alloc = r at e c ⊢
  rcases r with ⟨⟨status, consumed, produced, allocs⟩, s', a'⟩
  dsimp only at e c ⊢
  simp only [e, show (Stream.Status.ok != Stream.Status.ok) = false from rfl, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, c,
    show (Stream.Status.ok == Stream.Status.ok) = true from rfl,
    show (Stream.Status.ok == Stream.Status.streamEnd) = false from rfl, beq_iff_eq]

end

/-! ## The measure -/

/-- **The measure of the loop**. -/
def Left (s : ReadState) : Nat :=
  s.file.data.size - s.file.pos + if s.unused.isEmpty then 1 else 2

theorem left_start (s : ReadState) : Left s ≤ s.file.data.size - s.file.pos + 2 := by
  unfold Left
  split <;> omega

/-- **A pass that goes on lowers it.** `s'` is the state after the pass, whose decompressor call
got the input `u` and has used all of it. -/
theorem left_next {s s' : ReadState} {u : ByteArray} {F : File}
    (r : refill s.unused s.file = (some u, F)) (empty : s'.unused.isEmpty = true)
    (file : s'.file = F.atEof.2) (more : F.atEof.1 = false) : Left s' < Left s := by
  obtain ⟨d, p, -⟩ := atEof_same F
  unfold Left
  rw [empty, file, d, p]
  unfold refill at r
  by_cases e : s.unused.isEmpty = true
  · rw [ite_eq_right (by simp [e])] at r
    by_cases h : s.file.pos < s.file.readLimit
    · rw [atEof_more h] at r
      dsimp only at r
      rw [ite_eq_right Bool.false_ne_true] at r
      have hF : F = (s.file.fread maxUnused).2 := (Prod.mk.inj r).2.symm
      have sz := fread_size s.file maxUnused
      have le := readLimit_le s.file
      obtain ⟨f1, -, f3⟩ := fread_same s.file maxUnused
      have m0 : maxUnused = 5000 := rfl
      rw [hF, f1, f3, e]
      simp only [↓reduceIte]
      omega
    · rw [atEof_end h] at r
      dsimp only at r
      rw [ite_eq_left rfl] at r
      have hF := (Prod.mk.inj r).2
      have : F.atEof.1 = true := by
        rw [← hF]
        have := atEof_again s.file
        rw [atEof_end h] at this
        exact this
      rw [this] at more
      cases more
  · rw [ite_eq_left (by simp [e])] at r
    have hF := (Prod.mk.inj r).2
    subst hF
    rw [ite_eq_right e]
    simp only [↓reduceIte]
    omega

end Bzip2.Bridge.Fn.BZ2_bzRead
