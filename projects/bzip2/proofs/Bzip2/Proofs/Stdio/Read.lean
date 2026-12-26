import Bzip2.Oracle.Stdio
import Bzip2.Proofs.Stdio.Window
import Bzip2.Proofs.StreamInvariance.Chunks.Call

/-!
# Stdio proofs: reading a file

`BZ2_bzRead` refills its input with at most `BZ_MAX_UNUSED` bytes at a time
(`bzlib.c:1192-1200`) and hands the decompressor what it has buffered. The bytes of the stream
that the decompressor has not consumed are always the buffer followed by what is left of the
file (`At`), so each of its calls is a call on a window of the whole input (`Window`), and the
simulation of chunked decompression (`Bzip2.Proofs.StreamInvariance.Chunks`) carries over to a
run of the loop (`readLoop_spec`) and to a call of `BZ2_bzRead` (`read_spec`). A call that
answers `BZ_OK` moves the decompressor on (`Advances`); one that answers `BZ_STREAM_END` ends the
stream (`Chunks.Relation.Goal`). Nothing is claimed of a call that answers anything else.
-/

namespace Bzip2.Proofs.Stdio.Read

open Bzip2.Oracle Bzip2.Oracle.Stream Bzip2.Oracle.Stream.Decompress Bzip2.Oracle.Stdio
  Bzip2.Proofs.StreamInvariance.Chunks.Relation Bzip2.Proofs.StreamInvariance.Chunks.Call

/-! ### The file -/

/-- A 5000-byte `fread` without an injected failure advances by the bytes it returns and
partitions the unread part of the file into its buffer and the new remainder. -/
theorem fread_partition (f : File) (hfail : f.failAt = none) (hpos : f.pos ≤ f.data.size) :
    let r := f.fread maxUnused
    r.2.data = f.data ∧ r.2.failAt = none ∧ r.2.error = f.error ∧ r.2.pos ≤ f.data.size ∧
      r.1.data.toList ++ f.data.data.toList.drop r.2.pos = f.data.data.toList.drop f.pos := by
  simp only [File.fread, File.readLimit, File.readFails, hfail, Option.any_none,
    Bool.or_false, Bool.and_false, ByteArray.size_extract]
  refine ⟨trivial, trivial, trivial, by omega, ?_⟩
  have h : min (f.pos + min maxUnused (f.data.size - f.pos)) f.data.size - f.pos =
      min maxUnused (f.data.size - f.pos) := by omega
  rw [h, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
    Nat.add_sub_cancel_left, ← List.drop_drop, List.take_append_drop]

/-- With no read failure, the `myfeof` probe puts back the byte it read and does not
advance the file (`bzlib.c:906-912`). -/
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

/-- A refill of a file with no read failure gives the decompressor a buffer, and the buffer
followed by the rest of the file is what the old buffer and rest were
(`bzlib.c:1192-1200`). -/
theorem refill_spec (unused : ByteArray) (f : File) (hfail : f.failAt = none)
    (herror : f.error = false) (hpos : f.pos ≤ f.data.size) :
    ∃ buf f', refill unused f = (some buf, f') ∧ f'.data = f.data ∧ f'.failAt = none ∧
      f'.error = false ∧ f'.pos ≤ f.data.size ∧
      buf.data.toList ++ f.data.data.toList.drop f'.pos =
        unused.data.toList ++ f.data.data.toList.drop f.pos := by
  unfold refill
  by_cases he : unused.isEmpty = true
  · have h2 := atEof_preserves_file f hfail hpos
    rcases hat : f.atEof with ⟨eof, f₁⟩
    rw [hat] at h2
    simp only at h2
    subst f₁
    simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hu : unused = .empty :=
      ByteArray.size_eq_zero_iff.mp (by simpa [ByteArray.isEmpty] using he)
    cases eof with
    | true => exact ⟨unused, f, rfl, rfl, hfail, herror, hpos, rfl⟩
    | false =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := fread_partition f hfail hpos
      have hno : (f.fread maxUnused).2.ferror = false := by
        rw [File.ferror, h3, herror]
      refine ⟨(f.fread maxUnused).1, (f.fread maxUnused).2, ?_, h1, h2, h3.trans herror, h4, ?_⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, hno]
      · rw [h5, hu]
        rfl
  · have he' : unused.isEmpty = false := by simpa using he
    exact ⟨unused, f, by simp [he'], rfl, hfail, herror, hpos, rfl⟩

/-- The bytes of `input` from `pos` on that the decompressor has not consumed are the buffer
`unused` followed by the rest of the file, whose bytes are `data` and which has no read failure
and no error. -/
structure At (input data : ByteArray) (pos : Nat) (unused : ByteArray) (f : File) : Prop where
  /-- The file is the one opened. -/
  data_eq : f.data = data
  /-- No read is to fail. -/
  failAt : f.failAt = none
  /-- The error indicator is clear. -/
  error : f.error = false
  /-- The file's position is in it. -/
  filePos : f.pos ≤ f.data.size
  /-- The position in the stream is in the input. -/
  pos_le : pos ≤ input.size
  /-- The buffer and the rest of the file are the rest of the input. -/
  rest : unused.data.toList ++ f.data.data.toList.drop f.pos = input.data.toList.drop pos

/-! ### One call of the decompressor -/

/-- A call of the decompressor consumes no more than its window, and leaves no allocation to
fail. -/
theorem stepAt_frame {s : Decompress.State} {input : ByteArray} {pos n availOut : Nat}
    {a : Alloc} (hn : pos + n ≤ input.size) (ha : a.failIn = none) {st : Step}
    {s' : Decompress.State} {a' : Alloc} (h : stepAt s input pos n availOut a = (st, s', a')) :
    st.consumed ≤ n ∧ a'.failIn = none := by
  obtain ⟨stage, parser, out, cc⟩ := s
  have he : min (pos + n) input.size = pos + n := Nat.min_eq_left hn
  rcases hl : loop (2 * (min (pos + n) input.size - pos) + 4)
    ⟨stage, { parser with inp := input, pos := pos, inEnd := min (pos + n) input.size, alloc := a },
      out, cc⟩ availOut ByteArray.empty with ⟨status, s₂, produced⟩
  have hfr := Bzip2.Proofs.StreamInvariance.Chunks.Loop.loop_frame _ _ _ _ _ _ _ hl
    (by simp only; omega) (by simpa using ha)
  obtain ⟨-, h2, -, h4, h5⟩ := hfr
  simp only at h2
  unfold stepAt at h
  cases stage with
  | halted status =>
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    exact ⟨Nat.zero_le _, ha⟩
  | idle =>
    simp only [hl, Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    exact ⟨by simp only; omega, h5⟩
  | output =>
    simp only [hl, Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    exact ⟨by simp only; omega, h5⟩
  | parsing =>
    simp only [hl, Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    exact ⟨by simp only; omega, h5⟩

/-- From `c` at byte `pos` the decompressor can report `out` and be `c'` at byte `pos'`: however
the stream ends from there, it ends from `c` with `out` in front. -/
def Advances (input : ByteArray) (c : Decompress.State) (pos : Nat) (out : ByteArray)
    (c' : Decompress.State) (pos' : Nat) : Prop :=
  ∀ (P : ByteArray) (pe : Nat), Goal input c' pos' P pe → Goal input c pos (out ++ P) pe

/-- The call of `BZ2_bzDecompress` that `BZ2_bzRead` makes on its buffer (`bzlib.c:1202`): it
consumes part of the buffer, and moves the decompressor on or ends the stream. -/
theorem step_buf {input buf : ByteArray} {pos availOut : Nat} {a : Alloc}
    {c : Decompress.State} (hpos : pos ≤ input.size) {tail : List UInt8}
    (hbuf : buf.data.toList ++ tail = input.data.toList.drop pos) (ha : a.failIn = none)
    {st : Step} {c' : Decompress.State} {a' : Alloc}
    (h : Decompress.step c buf availOut a = (st, c', a')) :
    st.consumed ≤ buf.size ∧ pos + st.consumed ≤ input.size ∧ a'.failIn = none ∧
      (st.status = .ok → Advances input c pos st.produced c' (pos + st.consumed)) ∧
      (st.status = .streamEnd → Goal input c pos st.produced (pos + st.consumed)) := by
  have hlen : buf.size ≤ input.size - pos := by
    have := congrArg List.length hbuf
    simp only [List.length_append, List.length_drop, Array.length_toList,
      ByteArray.size_data] at this
    omega
  have hext : input.extract pos (pos + buf.size) = buf := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
      Nat.add_sub_cancel_left, ← hbuf]
    exact List.take_left' (by simp)
  have hstep : stepAt c input pos buf.size availOut a = (st, c', a') := by
    rw [← Window.step_extract c input pos buf.size availOut a (by omega), hext]
    exact h
  obtain ⟨h1, h2⟩ := stepAt_frame (by omega) ha hstep
  refine ⟨h1, by omega, h2, fun hok => ?_, fun hend => ?_⟩
  · intro P pe hgoal w hrel
    have := call_sim hrel hpos hlen ha hstep
    exact this.2.2.2.2 (by rw [hok]; decide) (by rw [hok]; rfl) P pe hgoal
  · intro w hrel
    have := call_sim hrel hpos hlen ha hstep
    exact this.2.2.2.1 hend

/-! ### The loop of `BZ2_bzRead` -/

/-- What a run of the loop from the state `s` at byte `pos` leaves, when it answers `BZ_OK` or
`BZ_STREAM_END`. -/
structure Ran (input data : ByteArray) (pos : Nat) (s r : ReadState) : Prop where
  /-- With `BZ_OK`, the decompressor has moved on by the bytes added to the buffer. -/
  ok : r.code = .ok → ∃ pos' X, r.out = s.out ++ X ∧ At input data pos' r.unused r.file ∧
    r.alloc.failIn = none ∧ Advances input s.state pos X r.state pos'
  /-- With `BZ_STREAM_END`, the stream has ended with the bytes added to the buffer. -/
  streamEnd : r.code = .streamEnd → ∃ pos' X, r.out = s.out ++ X ∧
    At input data pos' r.unused r.file ∧ Goal input s.state pos X pos'

/-- A run of the loop that answers neither `BZ_OK` nor `BZ_STREAM_END`: nothing is claimed. -/
theorem ran_of_ne {input data : ByteArray} {pos : Nat} {s r : ReadState} (h1 : r.code ≠ .ok)
    (h2 : r.code ≠ .streamEnd) : Ran input data pos s r :=
  ⟨fun h => absurd h h1, fun h => absurd h h2⟩

/-- The loop of `BZ2_bzRead` (`bzlib.c:1187-1217`). -/
theorem readLoop_spec (input data : ByteArray) (len : Nat) :
    ∀ (fuel : Nat) (s : ReadState) (pos : Nat), At input data pos s.unused s.file →
      s.alloc.failIn = none → Ran input data pos s (readLoop len fuel s) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s pos _ _
    exact ran_of_ne (by simp only [readLoop]; decide) (by simp only [readLoop]; decide)
  | succ fuel ih =>
    intro s pos hat ha
    have herr : s.file.ferror = false := hat.error
    obtain ⟨buf, f₁, hrefill, hd, hfa, he, hp, hrest⟩ :=
      refill_spec s.unused s.file hat.failAt hat.error hat.filePos
    have hbuf : buf.data.toList ++ s.file.data.data.toList.drop f₁.pos =
        input.data.toList.drop pos := hrest.trans hat.rest
    rcases hst : Decompress.step s.state buf (len - s.out.size) s.alloc with ⟨r, state, alloc⟩
    obtain ⟨hcons, hpos', halloc, hadv, hend⟩ := step_buf hat.pos_le hbuf ha hst
    have hat' : At input data (pos + r.consumed) (buf.extract r.consumed buf.size) f₁ := by
      refine ⟨hd.trans hat.data_eq, hfa, he, by rw [hd]; exact hp, hpos', ?_⟩
      have hx : (buf.extract r.consumed buf.size).data.toList =
          buf.data.toList.drop r.consumed := by
        rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
        exact List.take_of_length_le (by simp)
      rw [hx, hd, ← List.drop_drop, ← hbuf,
        List.drop_append_of_le_length (by simpa using hcons)]
    have heof : (f₁.atEof).2 = f₁ := atEof_preserves_file f₁ hfa (by rw [hd]; exact hp)
    simp only [readLoop, herr, Bool.false_eq_true, ↓reduceIte, hrefill, hst]
    by_cases hbad : (r.status != .ok && r.status != .streamEnd) = true
    · rw [ite_eq_left hbad]
      refine ran_of_ne (fun h => ?_) (fun h => ?_) <;>
        · change Code.stream r.status = .stream _ at h
          rw [Code.stream.injEq] at h
          rw [h] at hbad
          exact absurd hbad (by decide)
    rw [ite_eq_right hbad]
    have hstatus : r.status = .ok ∨ r.status = .streamEnd := by
      revert hbad
      cases r.status <;> decide
    rcases hstatus with hs | hs
    · have h1 : (r.status == .ok) = true := by rw [hs]; rfl
      have h2 : (r.status == .streamEnd) = false := by rw [hs]; rfl
      have h3 : (if (r.status == .ok) = true then f₁.atEof else (false, f₁)) =
          ((f₁.atEof).1, f₁) := by
        rw [ite_eq_left h1]
        exact Prod.ext rfl heof
      simp only [h3, h2, Bool.false_eq_true, ↓reduceIte]
      split
      · refine ran_of_ne (fun h => ?_) (fun h => ?_) <;> cases h
      split
      · refine ⟨fun _ => ⟨_, r.produced, rfl, hat', halloc, hadv hs⟩, fun h => ?_⟩
        change Code.stream r.status = .stream .streamEnd at h
        rw [hs] at h
        cases h
      · have hr := ih (ReadState.mk (.stream r.status) state (buf.extract r.consumed buf.size) f₁
          (s.out ++ r.produced) alloc) _ hat' halloc
        refine ⟨fun h => ?_, fun h => ?_⟩
        · obtain ⟨pos', X, hout, hat'', ha'', hadv'⟩ := hr.ok h
          refine ⟨pos', r.produced ++ X, ?_, hat'', ha'', fun P pe hg => ?_⟩
          · rw [hout, ByteArray.append_assoc]
          · rw [ByteArray.append_assoc]
            exact hadv hs _ _ (hadv' P pe hg)
        · obtain ⟨pos', X, hout, hat'', hg⟩ := hr.streamEnd h
          refine ⟨pos', r.produced ++ X, ?_, hat'', hadv hs _ _ hg⟩
          rw [hout, ByteArray.append_assoc]
    · have h1 : (r.status == .ok) = false := by rw [hs]; rfl
      have h2 : (r.status == .streamEnd) = true := by rw [hs]; rfl
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      refine ⟨fun h => ?_, fun _ => ⟨_, r.produced, rfl, hat', hend hs⟩⟩
      change Code.stream r.status = .stream .ok at h
      rw [hs] at h
      cases h

/-! ### `BZ2_bzRead` -/

/-- A read handle whose decompressor `c` is at byte `pos` of `input`. -/
structure Reading (input data : ByteArray) (pos : Nat) (h : Handle) (c : Decompress.State) :
    Prop where
  /-- It is a read handle. -/
  strm : h.strm = .decompress c
  /-- The buffer and the file hold the rest of the input. -/
  here : At input data pos h.unused h.file

/-- A `BZ2_bzRead` that answers `BZ_OK` moves the decompressor on by the bytes it delivers; one
that answers `BZ_STREAM_END` ends the stream with them (`bzlib.c:1164-1220`). -/
theorem read_spec {input data : ByteArray} {pos : Nat} {h : Handle} {c : Decompress.State}
    (hr : Reading input data pos h c) (len : Nat) {alloc : Alloc} (ha : alloc.failIn = none) :
    let r := Stdio.read (some h) true len alloc
    (r.code = some .ok → ∃ h' c' pos', r.handle = some h' ∧ Reading input data pos' h' c' ∧
        r.alloc.failIn = none ∧ Advances input c pos r.value c' pos') ∧
      (r.code = some .streamEnd → ∃ h' pos', r.handle = some h' ∧ h'.lastErr = .streamEnd ∧
        At input data pos' h'.unused h'.file ∧ Goal input c pos r.value pos') := by
  have hcond : (!true || decide ((len : Int) < 0)) = false := by simp
  dsimp only
  unfold Stdio.read
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, hr.strm]
  by_cases h0 : ((len : Int) == 0) = true
  · simp only [h0, ↓reduceIte, setErr, Option.map_some]
    refine ⟨fun _ => ⟨_, c, pos, rfl, ⟨hr.strm, hr.here⟩, ha, fun P pe hg => ?_⟩,
      fun h => absurd h (by decide)⟩
    rwa [ByteArray.empty_append]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, Int.toNat_natCast, setErr, Option.map_some,
      Option.some.injEq]
    have hran := readLoop_spec input data len (h.file.data.size - h.file.pos + 2)
      { code := .ok, state := c, unused := h.unused, file := h.file, out := .empty, alloc }
      pos hr.here ha
    generalize readLoop len (h.file.data.size - h.file.pos + 2)
      { code := .ok, state := c, unused := h.unused, file := h.file, out := .empty, alloc } = s
      at hran ⊢
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · obtain ⟨pos', X, hout, hat, ha', hadv⟩ := hran.ok hc
      have hv : (s.code == .ok || s.code == .streamEnd) = true := by rw [hc]; rfl
      have hX : s.out = X := by rw [hout, ByteArray.empty_append]
      simp only [hv, ↓reduceIte, hX]
      exact ⟨_, s.state, pos', rfl, ⟨rfl, hat⟩, ha', hadv⟩
    · obtain ⟨pos', X, hout, hat, hg⟩ := hran.streamEnd hc
      have hv : (s.code == .ok || s.code == .streamEnd) = true := by rw [hc]; rfl
      have hX : s.out = X := by rw [hout, ByteArray.empty_append]
      simp only [hv, ↓reduceIte, hX]
      exact ⟨_, pos', rfl, hc, hat, hg⟩

/-- A `BZ2_bzReadOpen` with no unused bytes that gives a handle: the handle is at the start of
what is left of the file, with the decompressor Init makes. -/
theorem readOpen_reading (f : File) (verbosity small : Int) (alloc : Alloc) (h : Handle)
    (hfail : f.failAt = none) (hpos : f.pos ≤ f.data.size) (ha : alloc.failIn = none)
    (hopen : (readOpen (some f) verbosity small (some .empty) 0 alloc).handle = some h) :
    ∃ s : Bool, Reading (f.data.extract f.pos f.data.size) f.data 0 h
        ⟨.parsing, Machine.State.init s, Output.State.empty, 0⟩ ∧
      (readOpen (some f) verbosity small (some .empty) 0 alloc).alloc.failIn = none := by
  obtain ⟨live, failIn⟩ := alloc
  subst ha
  unfold readOpen at hopen ⊢
  dsimp only at hopen ⊢
  split at hopen
  · cases hopen
  rename_i hargs
  split at hopen
  · cases hopen
  rename_i herr
  have hinit : Decompress.init (small == 1) { live := live + 1, failIn := none } =
      (.ok, some ⟨.parsing, Machine.State.init (small == 1), Output.State.empty, 0⟩,
        { live := live + 2, failIn := none }) := rfl
  simp only [Alloc.take, hinit, setErr, Option.map_some, Option.some.injEq] at hopen ⊢
  subst hopen
  rw [ite_eq_right hargs, ite_eq_right herr]
  refine ⟨small == 1, ⟨rfl, rfl, hfail, by simpa [File.ferror] using herr, hpos,
    Nat.zero_le _, ?_⟩, rfl⟩
  have he : ((some ByteArray.empty).getD .empty).extract 0 (Int.toNat 0) = .empty := by
    apply ByteArray.ext
    simp
  rw [he, ByteArray.data_empty, ByteArray.data_extract, Array.toList_extract,
    List.extract_eq_take_drop, List.drop_zero, List.take_of_length_le (by simp)]
  rfl

/-- With arguments in range, a clear error indicator and no allocation to fail,
`BZ2_bzReadOpen` gives a handle and answers `BZ_OK`. -/
theorem readOpen_succeeds (f : File) (verbosity small : Nat) (alloc : Alloc)
    (hv : verbosity ≤ 4) (hs : small ≤ 1) (herr : f.error = false) (ha : alloc.failIn = none) :
    (readOpen (some f) verbosity small (some .empty) 0 alloc).code = some .ok ∧
      ∃ h, (readOpen (some f) verbosity small (some .empty) 0 alloc).handle = some h := by
  have hsm : (((small : Int) != 0 && (small : Int) != 1) || decide ((verbosity : Int) < 0)
      || decide (4 < (verbosity : Int)) || ((some ByteArray.empty).isNone && (0 : Int) != 0)
      || ((some ByteArray.empty).isSome && (decide ((0 : Int) < 0) ||
        decide ((maxUnused : Int) < 0)))) = false := by
    have h1 : ((small : Int) != 0 && (small : Int) != 1) = false := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl <;> rfl
    have h2 : decide ((verbosity : Int) < 0) = false := by simp
    have h3 : decide (4 < (verbosity : Int)) = false := by simp; omega
    rw [h1, h2, h3]
    rfl
  have hfe : f.ferror = false := herr
  obtain ⟨live, failIn⟩ := alloc
  subst ha
  have hinit : Decompress.init ((small : Int) == 1) { live := live + 1, failIn := none } =
      (.ok, some ⟨.parsing, Machine.State.init ((small : Int) == 1), Output.State.empty, 0⟩,
        { live := live + 2, failIn := none }) := rfl
  unfold readOpen
  simp only [hsm, hfe, Alloc.take, Bool.false_eq_true, ↓reduceIte, hinit]
  exact ⟨rfl, _, rfl⟩

end Bzip2.Proofs.Stdio.Read
