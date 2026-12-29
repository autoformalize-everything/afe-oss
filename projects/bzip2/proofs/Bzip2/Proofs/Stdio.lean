import Bzip2.Proofs.Stdio.OneCall
import Bzip2.Proofs.Stdio.Progress
import Bzip2.Proofs.Stdio.Read
import Bzip2.Proofs.Stdio.Write
import Bzip2.Proofs.StreamInvariance.Chunks.Run
import Bzip2.Proofs.Decompress.Concat

/-!
# A file written through the stdio layer reads back

Statements about whole sequences of calls on the oracle of the stdio layer
(`Bzip2.Oracle.Stdio`), against the specification's one-stream reader
(`Spec.Format.readStream`). The sequences are `readUntilEnd` (`BZ2_bzRead` until
`BZ_STREAM_END`, `bzlib.c:1164-1220`) and `writeAll` (one `BZ2_bzWrite` per chunk,
`bzlib.c:964-1005`), then `BZ2_bzWriteClose64` with `abandon` 0 (`bzlib.c:1021-1086`).

* `read_reads`: from a file with no read failure, the bytes that reads of any sizes deliver
  up to `BZ_STREAM_END` are what the specification reads from the rest of the file, and
  `BZ2_bzReadGetUnused` (`bzlib.c:1224-1241`) with what is left of the file is what follows the
  stream.
* `read_ends`: if what is left of such a file starts with a stream that the one-shot decoder
  reads, reads of positive sizes reach `BZ_STREAM_END`: any more of them than the stream has
  bytes will do.
* `write_reads_back`: with no failing output call, the open, every write and the close answer
  `BZ_OK`, and the specification reads the file back to the chunks in order. `len` is an `int`,
  so each chunk has fewer than `2 ^ 31` bytes.
* `ok_accepts`: failures are not silent. Whatever output calls fail, if every write and the
  close answer `BZ_OK`, the file has taken a whole stream of the chunks.
* `write_then_read`: what `writeAll` writes, `readUntilEnd` reads.

The buffer of `BZ_MAX_UNUSED` bytes is in `Stdio.Read` (reading) and `Stdio.Write` (writing);
decompression in chunks and compression in chunks are `Bzip2.Proofs.StreamInvariance`. That no
call of a chunked read of a valid stream fails or stops short is `Stdio.Progress`; it rests on
`Stdio.Accept`, where the parser is shown to take every stream the one-shot decoder reads.
-/

namespace Bzip2.Proofs.Stdio

open Bzip2.Oracle Bzip2.Oracle.Stream Bzip2.Oracle.Stdio
  Bzip2.Proofs.StreamInvariance.Chunks.Relation Bzip2.Proofs.Stdio.Read
  Bzip2.Proofs.Stdio.Write Bzip2.Proofs.Stdio.Progress
  Bzip2.Proofs.StreamInvariance.Roundtrip.Inv

/-! ### The call sequences -/

/-- `BZ2_bzRead` with each of the sizes `lens` in turn for as long as it answers `BZ_OK`: the
bytes delivered, the handle and the allocator once a call answers `BZ_STREAM_END`, and `none`
if a call answers anything else or the sizes run out first. -/
def readUntilEnd : List Nat → Handle → Alloc → Option (ByteArray × Handle × Alloc)
  | [], _, _ => none
  | len :: lens, h, alloc =>
    let r := Stdio.read (some h) true len alloc
    match r.code, r.handle with
    | some .streamEnd, some h' => some (r.value, h', r.alloc)
    | some .ok, some h' =>
      (readUntilEnd lens h' r.alloc).map fun (out, h'', a) => (r.value ++ out, h'', a)
    | _, _ => none

/-- One `BZ2_bzWrite` for each chunk, whole, whatever the earlier calls answered: the codes,
the handle and the allocator after them. -/
def writeAll : List ByteArray → Option Handle → Alloc →
    List (Option Code) × Option Handle × Alloc
  | [], h, alloc => ([], h, alloc)
  | c :: chunks, h, alloc =>
    let r := Stdio.write h (some c) c.size alloc
    let rest := writeAll chunks r.handle r.alloc
    (r.code :: rest.1, rest.2)

/-- What a writer of a whole file sees: the reply of `BZ2_bzWriteClose64` without `abandon`
after `writeAll`, from the handle `h`. -/
def writeThenClose (chunks : List ByteArray) (h : Handle) (alloc : Alloc) : Reply (Option Counts) :=
  let w := writeAll chunks (some h) alloc
  writeClose64 w.2.1 false w.2.2

/-- The bytes of the chunks, in order. -/
def joined (chunks : List ByteArray) : List UInt8 := chunks.flatMap fun c => c.data.toList

/-! ### The specification's reader -/

/-- The specification's bits of the bytes after the first `k`. -/
theorem bits_drop (l : List UInt8) (k : Nat) :
    (Spec.Format.bits l).drop (k * 8) = Spec.Format.bits (l.drop k) := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => simp [Spec.Format.bits]
    | cons b l =>
      have h8 : (Spec.Format.byteBits b).length = 8 := by simp [Spec.Format.byteBits]
      have hc : Spec.Format.bits (b :: l) = Spec.Format.byteBits b ++ Spec.Format.bits l := rfl
      rw [hc, show (k + 1) * 8 = (Spec.Format.byteBits b).length + k * 8 by omega,
        List.drop_length_add_append, ih, List.drop_succ_cons]

/-- Only no bytes have no bits. -/
theorem eq_nil_of_bits (l : List UInt8) (h : Spec.Format.bits l = []) : l = [] := by
  cases l with
  | nil => rfl
  | cons b l =>
    have h8 : (Spec.Format.byteBits b).length = 8 := by simp [Spec.Format.byteBits]
    have hc : Spec.Format.bits (b :: l) = Spec.Format.byteBits b ++ Spec.Format.bits l := rfl
    have := congrArg List.length h
    rw [hc, List.length_append, h8, List.length_nil] at this
    omega

/-- When the oracle's one-stream decoder succeeds, the specification's `readStream` reads the
same bytes and leaves the bits of what follows the stream. -/
theorem readStream_of_decompressStream (input out : ByteArray) (used : Nat)
    (h : decompressStream input = .ok (out, used)) :
    ∃ level, Spec.Format.readStream .upstream (Spec.Format.bits input.data.toList) =
      .ok ((level, out.data.toList), Spec.Format.bits (input.data.toList.drop used)) := by
  have hsim := Bzip2.Proofs.Decompress.Stream.sim_decode input 0
  have h' : Decompress.Stream.decode input 0 = .ok (out, used) := h
  rw [h', Bzip2.Proofs.Decompress.Concat.bits_readerAt_zero] at hsim
  cases hs : Spec.Format.readStream .upstream (Spec.Format.bits input.data.toList) with
  | error e => rw [hs] at hsim; exact hsim.elim
  | ok y =>
    obtain ⟨⟨level, o⟩, rest⟩ := y
    rw [hs] at hsim
    obtain ⟨⟨ho, -⟩, -, hrest⟩ := hsim
    have hb : Bzip2.Proofs.Huffman.Bits.bits
        (Bzip2.Proofs.Decompress.Stream.readerAt input used) =
          Spec.Format.bits (input.data.toList.drop used) := by
      rw [← bits_drop, ← Bzip2.Proofs.Decompress.Concat.bits_readerAt_zero]
      simp only [Bzip2.Proofs.Huffman.Bits.bits, Bzip2.Proofs.Decompress.Stream.readerAt,
        Nat.zero_mul, Nat.sub_zero, ← List.map_drop, List.drop_range', Nat.zero_add, Nat.mul_one]
    simp only [Nat.zero_add] at hrest
    refine ⟨level, ?_⟩
    rw [ho, ← hrest, hb]

/-- A compressor that has closed its last block and copied it all out has put out one stream,
of its level, that the specification reads back to the bytes it consumed. -/
theorem readStream_of_fin {wf lv : Nat} {s : Stream.Compress.State}
    {bs : List Oracle.Compress.Blocks.Block} {P O : List UInt8} (h : SInv wf lv s bs P O true)
    (hpend : pend s = []) :
    Spec.Format.readStream .upstream (Spec.Format.bits O) = .ok ((lv, P), []) := by
  obtain ⟨-, hout, -, hrl, -, pad, hpad, hbits⟩ := h.bitsFin rfl
  rw [hpend, List.append_nil] at hbits
  have hcur : cur s = s.rl.next := by simp [cur, hout]
  have hrle := h.rle
  rw [hcur] at hrle
  have hflat := flatten_of_fin lv bs s.rl.next P hrle rfl (by
    rw [rlEmpty_eq, hcur] at hrl
    exact hrl)
  have hread := Bzip2.Proofs.StreamInvariance.BlockBits.reads_readStreamW wf lv h.levelOk bs
    (goodW_of_rInv wf lv h.levelOk bs _ P hrle) pad hpad
  rw [← hbits, hflat] at hread
  exact hread

/-! ### Reading -/

/-- The calls of `readUntilEnd` that reach `BZ_STREAM_END` end the stream with the bytes they
deliver, and leave the rest of the input in the buffer and the file. -/
theorem readUntilEnd_spec (input data : ByteArray) :
    ∀ (lens : List Nat) (h : Handle) (c : Stream.Decompress.State) (pos : Nat) (alloc : Alloc),
      Reading input data pos h c → alloc.failIn = none →
      ∀ (out : ByteArray) (h' : Handle) (a' : Alloc),
        readUntilEnd lens h alloc = some (out, h', a') →
        ∃ pos', h'.lastErr = .streamEnd ∧ At input data pos' h'.unused h'.file ∧
          Goal input c pos out pos' := by
  intro lens
  induction lens with
  | nil => intro h c pos alloc _ _ out h' a' hrun; simp [readUntilEnd] at hrun
  | cons len lens ih =>
    intro h c pos alloc hr ha out h' a' hrun
    have hs := read_spec hr len ha
    dsimp only at hs
    unfold readUntilEnd at hrun
    dsimp only at hrun
    split at hrun
    · rename_i h₁ hcode hhandle
      obtain ⟨h₂, pos', hh, hlast, hat, hg⟩ := hs.2 hcode
      rw [hhandle, Option.some.injEq] at hh
      subst hh
      simp only [Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl, -⟩ := hrun
      exact ⟨pos', hlast, hat, hg⟩
    · rename_i h₁ hcode hhandle
      obtain ⟨h₂, c', pos', hh, hr', ha', hadv⟩ := hs.1 hcode
      rw [hhandle, Option.some.injEq] at hh
      subst hh
      obtain ⟨⟨o, h'', a''⟩, hrec, heq⟩ := Option.map_eq_some_iff.mp hrun
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, -⟩ := heq
      obtain ⟨pe, hlast, hat, hg⟩ := ih _ _ _ _ hr' ha' _ _ _ hrec
      exact ⟨pe, hlast, hat, hadv _ _ hg⟩
    · cases hrun

/-- **Reading.** Open a file that has no read failure and is not positioned past its end, with
no allocation to fail in the open or the reads, and read with any sizes until `BZ_STREAM_END`:
the bytes delivered are what the specification's one-stream reader gives for the rest of the
file, and the bytes `BZ2_bzReadGetUnused` returns, followed by what is left of the file, are
exactly what follows the stream. -/
theorem read_reads (f : File) (verbosity small : Int) (alloc a : Alloc) (h h' : Handle)
    (lens : List Nat) (out : ByteArray) (hfail : f.failAt = none) (hpos : f.pos ≤ f.data.size)
    (halloc : alloc.failIn = none)
    (hopen : (readOpen (some f) verbosity small (some .empty) 0 alloc).handle = some h)
    (hread : readUntilEnd lens h
      (readOpen (some f) verbosity small (some .empty) 0 alloc).alloc = some (out, h', a)) :
    ∃ (level used : Nat) (unused : ByteArray),
      Spec.Format.readStream .upstream (Spec.Format.bits (f.data.data.toList.drop f.pos)) =
        .ok ((level, out.data.toList),
          Spec.Format.bits ((f.data.data.toList.drop f.pos).drop used)) ∧
      (readGetUnused (some h') true a).code = some .ok ∧
      (readGetUnused (some h') true a).value = some unused ∧
      h'.file.data = f.data ∧
      unused.data.toList ++ f.data.data.toList.drop h'.file.pos =
        (f.data.data.toList.drop f.pos).drop used := by
  have hbytes : (f.data.extract f.pos f.data.size).data.toList =
      f.data.data.toList.drop f.pos := by
    rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
    exact List.take_of_length_le (by simp)
  obtain ⟨s, hr, ha⟩ := readOpen_reading f verbosity small alloc h hfail hpos halloc hopen
  obtain ⟨pos', hlast, hat, hg⟩ :=
    readUntilEnd_spec _ _ lens h _ 0 _ hr ha out h' a hread
  obtain ⟨fuel, room, s', hloop, hp⟩ :=
    hg _ (Bzip2.Proofs.StreamInvariance.Chunks.Run.rel_init s _)
  have hd := Bzip2.Proofs.StreamInvariance.Single.single_ref _ _ _ _ _ _ hloop
  rw [hp] at hd
  obtain ⟨level, hspec⟩ := readStream_of_decompressStream _ _ _ hd
  rw [hbytes] at hspec
  have hu : (readGetUnused (some h') true a).code = some .ok ∧
      (readGetUnused (some h') true a).value = some h'.unused := by
    have hne : (Code.streamEnd != Code.streamEnd) = false := by decide
    simp [readGetUnused, hlast, hne, setErr]
  refine ⟨level, pos', h'.unused, hspec, hu.1, hu.2, hat.data_eq, ?_⟩
  have hrest := hat.rest
  rw [hat.data_eq, hbytes] at hrest
  exact hrest

/-- Reads of positive sizes from a handle whose stream is still to end with the bytes `P` reach
`BZ_STREAM_END`, if there are more of them than `P` has bytes. -/
theorem readUntilEnd_live (input data : ByteArray) (pe : Nat) :
    ∀ (lens : List Nat) (h : Handle) (c : Stream.Decompress.State) (pos : Nat) (alloc : Alloc)
      (P : ByteArray), Reading input data pos h c → alloc.failIn = none →
      Live input pos c P pe → (∀ n ∈ lens, 0 < n) → P.size < lens.length →
      ∃ res, readUntilEnd lens h alloc = some res := by
  intro lens
  induction lens with
  | nil => intro h c pos alloc P _ _ _ _ hlen; simp at hlen
  | cons len lens ih =>
    intro h c pos alloc P hr ha hl hpos hlen
    have hn := hpos len List.mem_cons_self
    have hs := read_live hr hl hn ha
    dsimp only at hs
    unfold readUntilEnd
    dsimp only
    rcases hs with ⟨hc, h', hh⟩ | ⟨hc, hsize, ha', h', c', pos', P', hh, hr', hl', hP⟩
    · rw [hc, hh]
      exact ⟨_, rfl⟩
    · rw [hc, hh]
      have hlen' : P'.size < lens.length := by
        have := congrArg ByteArray.size hP
        rw [ByteArray.size_append, hsize] at this
        rw [List.length_cons] at hlen
        omega
      obtain ⟨res, hres⟩ := ih h' c' pos' _ P' hr' ha' hl'
        (fun n hn => hpos n (List.mem_cons_of_mem _ hn)) hlen'
      exact ⟨_, by simp only [hres, Option.map_some]; rfl⟩

/-- **Reading a valid stream gets to its end.** Open a file that has no read failure and is not
positioned past its end, with no allocation to fail, whose remaining bytes start with a stream
that the one-shot decoder reads: reads of any positive sizes reach `BZ_STREAM_END`, if there are
more of them than the stream has bytes. `read_reads` then says what they deliver. -/
theorem read_ends (f : File) (verbosity small : Int) (alloc : Alloc) (h : Handle)
    (bytes : ByteArray) (used : Nat) (hfail : f.failAt = none) (hpos : f.pos ≤ f.data.size)
    (halloc : alloc.failIn = none)
    (hopen : (readOpen (some f) verbosity small (some .empty) 0 alloc).handle = some h)
    (hvalid : decompressStream (f.data.extract f.pos f.data.size) = .ok (bytes, used))
    (lens : List Nat) (hlens : ∀ n ∈ lens, 0 < n) (hlen : bytes.size < lens.length) :
    ∃ res, readUntilEnd lens h
      (readOpen (some f) verbosity small (some .empty) 0 alloc).alloc = some res := by
  obtain ⟨s, hr, ha⟩ := readOpen_reading f verbosity small alloc h hfail hpos halloc hopen
  exact readUntilEnd_live _ _ used lens h _ 0 _ bytes hr ha (live_start s _ _ _ hvalid) hlens
    hlen

/-! ### Writing -/

/-- The calls of `writeAll` that all answer `BZ_OK` leave a handle holding the chunks. -/
theorem writeAll_ok {wf lv : Nat} :
    ∀ (chunks : List ByteArray) (h : Handle) (alloc : Alloc) (P O : List UInt8),
      Holds wf lv h P O → (∀ c ∈ (writeAll chunks (some h) alloc).1, c = some .ok) →
      ∃ h' O', (writeAll chunks (some h) alloc).2.1 = some h' ∧
        Holds wf lv h' (P ++ joined chunks) O' := by
  intro chunks
  induction chunks with
  | nil => intro h alloc P O hh _; exact ⟨h, O, rfl, by simpa [joined] using hh⟩
  | cons c chunks ih =>
    intro h alloc P O hh hall
    simp only [writeAll, List.mem_cons, forall_eq_or_imp] at hall ⊢
    obtain ⟨h₁, O₁, hhandle, hh₁⟩ := write_ok hh c alloc hall.1
    rw [hhandle] at hall ⊢
    obtain ⟨h', O', h1, h2⟩ := ih h₁ _ _ _ hh₁ hall.2
    refine ⟨h', O', h1, ?_⟩
    simpa [joined, List.append_assoc] using h2

/-- With no failing output call, every call of `writeAll` answers `BZ_OK`, and none is to fail
after them. -/
theorem writeAll_succeeds {wf lv : Nat} :
    ∀ (chunks : List ByteArray) (h : Handle) (alloc : Alloc) (P O : List UInt8),
      Holds wf lv h P O → NoFail h.file → (∀ c ∈ chunks, c.size < 2 ^ 31) →
      (∀ c ∈ (writeAll chunks (some h) alloc).1, c = some .ok) ∧
        ∀ h', (writeAll chunks (some h) alloc).2.1 = some h' → NoFail h'.file := by
  intro chunks
  induction chunks with
  | nil =>
    intro h alloc P O _ hf _
    exact ⟨fun c hc => by simp [writeAll] at hc, fun h' e => by
      simp only [writeAll, Option.some.injEq] at e
      exact e ▸ hf⟩
  | cons c chunks ih =>
    intro h alloc P O hh hf hsize
    obtain ⟨hok, hfail⟩ := write_succeeds hh c alloc hf (hsize c List.mem_cons_self)
    obtain ⟨h₁, O₁, hhandle, hh₁⟩ := write_ok hh c alloc hok
    obtain ⟨h1, h2⟩ := ih h₁ (Stdio.write (some h) (some c) c.size alloc).alloc _ _ hh₁
      (hfail h₁ hhandle) (fun d hd => hsize d (List.mem_cons_of_mem _ hd))
    simp only [writeAll, List.mem_cons, forall_eq_or_imp, hhandle]
    exact ⟨⟨hok, h1⟩, h2⟩

/-- **Failures are not silent when writing.** Open a new file for writing, write any chunks
and close without `abandon`, whatever output calls fail: if every write and the close answer
`BZ_OK`, the file has taken a whole stream of the chunks, and nothing else. -/
theorem ok_accepts (f : File) (blockSize100k verbosity workFactor : Int) (alloc : Alloc)
    (h : Handle) (chunks : List ByteArray) (hnew : f.written = .empty)
    (hopen : (writeOpen (some f) blockSize100k verbosity workFactor alloc).handle = some h) :
    let a := (writeOpen (some f) blockSize100k verbosity workFactor alloc).alloc
    (∀ c ∈ (writeAll chunks (some h) a).1, c = some .ok) →
      (writeThenClose chunks h a).code = some .ok →
      ∃ file, (writeThenClose chunks h a).file = some file ∧
        Spec.Format.readStream .upstream (Spec.Format.bits file.written.data.toList) =
          .ok ((blockSize100k.toNat, joined chunks), []) := by
  intro a hwrites hclose
  obtain ⟨wf, hh, -, -, -⟩ := writeOpen_holds f _ _ _ _ h hopen hnew
  obtain ⟨h', O, hhandle, hh'⟩ := writeAll_ok chunks h a _ _ hh hwrites
  unfold writeThenClose at hclose ⊢
  dsimp only at hclose ⊢
  rw [hhandle] at hclose ⊢
  obtain ⟨file, s, bs, O', hfile, hinv, hpend, hw⟩ := close_ok hh' _ hclose
  refine ⟨file, hfile, ?_⟩
  rw [hw]
  simpa using readStream_of_fin hinv hpend

/-- **Writing.** Open a new file for writing, write any chunks and close, with no failing
output call: every call answers `BZ_OK`, and the specification reads the bytes in the file back
to the chunks in order. -/
theorem write_reads_back (f : File) (blockSize100k verbosity workFactor : Nat) (alloc : Alloc)
    (chunks : List ByteArray) (hlevel : 1 ≤ blockSize100k ∧ blockSize100k ≤ 9)
    (hverb : verbosity ≤ 4) (hwork : workFactor ≤ 250) (hnew : f.written = .empty)
    (hfile : NoFail f) (halloc : alloc.failIn = none) (hsize : ∀ c ∈ chunks, c.size < 2 ^ 31) :
    let opened := writeOpen (some f) blockSize100k verbosity workFactor alloc
    opened.code = some .ok ∧ ∃ h, opened.handle = some h ∧
      (∀ c ∈ (writeAll chunks (some h) opened.alloc).1, c = some .ok) ∧
      (writeThenClose chunks h opened.alloc).code = some .ok ∧
      ∃ file, (writeThenClose chunks h opened.alloc).file = some file ∧
        Spec.Format.readStream .upstream (Spec.Format.bits file.written.data.toList) =
          .ok ((blockSize100k, joined chunks), []) := by
  intro opened
  obtain ⟨hcode, h, hhandle⟩ := writeOpen_succeeds f blockSize100k verbosity workFactor alloc
    hlevel hverb hwork hfile.1 halloc
  obtain ⟨wf, hh, hf, -, -⟩ := writeOpen_holds f _ _ _ _ h hhandle hnew
  obtain ⟨hwrites, hafter⟩ := writeAll_succeeds chunks h opened.alloc _ _ hh (hf ▸ hfile) hsize
  have hclose : (writeThenClose chunks h opened.alloc).code = some .ok := by
    obtain ⟨h', O, hh', hholds⟩ := writeAll_ok chunks h opened.alloc _ _ hh hwrites
    unfold writeThenClose
    dsimp only
    rw [hh']
    exact close_succeeds hholds _ (hafter h' hh')
  refine ⟨hcode, h, hhandle, hwrites, hclose, ?_⟩
  exact ok_accepts f _ _ _ alloc h chunks hnew hhandle hwrites hclose

/-! ### Both -/

/-- The one-shot decoder reads what the specification's one-stream reader does. -/
theorem decompressStream_of_readStream (input : ByteArray) (level : Nat) (bytes : List UInt8)
    (rest : List Bool)
    (h : Spec.Format.readStream .upstream (Spec.Format.bits input.data.toList) =
      .ok ((level, bytes), rest)) :
    ∃ (out : ByteArray) (used : Nat), decompressStream input = .ok (out, used) ∧
      out.data.toList = bytes := by
  have hsim := Bzip2.Proofs.Decompress.Stream.sim_decode input 0
  rw [Bzip2.Proofs.Decompress.Concat.bits_readerAt_zero, h] at hsim
  unfold decompressStream
  cases hd : Decompress.Stream.decode input 0 with
  | error e => rw [hd] at hsim; exact hsim.elim
  | ok y =>
    obtain ⟨out, used⟩ := y
    rw [hd] at hsim
    exact ⟨out, used, rfl, hsim.1.1⟩

/-- **Both together.** What `writeAll` and the close write, reading reads: with no allocation to
fail, a read open of a file of those bytes gives a handle, and reads of any positive sizes, more
of them than there are bytes, get to `BZ_STREAM_END`, deliver the chunks in order, and leave
nothing in the buffer or the file. `verbosity'` and `small` are the arguments of the read
open, in their ranges (`bzlib.c:1103-1108`). -/
theorem write_then_read (f : File) (blockSize100k verbosity workFactor : Int) (alloc : Alloc)
    (h : Handle) (chunks : List ByteArray) (hnew : f.written = .empty)
    (hopen : (writeOpen (some f) blockSize100k verbosity workFactor alloc).handle = some h)
    (hwrites : ∀ c ∈ (writeAll chunks (some h)
      (writeOpen (some f) blockSize100k verbosity workFactor alloc).alloc).1, c = some .ok)
    (hclose : (writeThenClose chunks h
      (writeOpen (some f) blockSize100k verbosity workFactor alloc).alloc).code = some .ok)
    (file : File)
    (hfile : (writeThenClose chunks h
      (writeOpen (some f) blockSize100k verbosity workFactor alloc).alloc).file = some file)
    (verbosity' small : Nat) (hverb : verbosity' ≤ 4) (hsmall : small ≤ 1) (alloc' : Alloc)
    (halloc : alloc'.failIn = none) :
    let opened := readOpen (some { data := file.written }) verbosity' small (some .empty) 0 alloc'
    ∃ r, opened.handle = some r ∧ ∀ lens : List Nat, (∀ n ∈ lens, 0 < n) →
      (joined chunks).length < lens.length →
      ∃ (out : ByteArray) (r' : Handle) (a : Alloc),
        readUntilEnd lens r opened.alloc = some (out, r', a) ∧
        out.data.toList = joined chunks ∧ (readGetUnused (some r') true a).value = some .empty ∧
        r'.file.data = file.written ∧ file.written.data.toList.drop r'.file.pos = [] := by
  intro opened
  obtain ⟨file', hfile', hspec⟩ :=
    ok_accepts f _ _ _ alloc h chunks hnew hopen hwrites hclose
  rw [hfile, Option.some.injEq] at hfile'
  subst hfile'
  obtain ⟨-, r, hr⟩ := readOpen_succeeds { data := file.written } verbosity' small alloc' hverb
    hsmall rfl halloc
  refine ⟨r, hr, fun lens hlens hlen => ?_⟩
  obtain ⟨bytes, used, hvalid, hbytes⟩ := decompressStream_of_readStream _ _ _ _ hspec
  have hwhole : file.written.extract 0 file.written.size = file.written := by simp
  obtain ⟨⟨out, r', a⟩, hread⟩ := read_ends { data := file.written } verbosity' small alloc' r
    bytes used rfl (Nat.zero_le _) halloc hr (by dsimp only; rw [hwhole]; exact hvalid) lens
    hlens (by
      have hsize : bytes.size = (joined chunks).length := by
        rw [← hbytes, Array.length_toList, ByteArray.size_data]
      omega)
  refine ⟨out, r', a, hread, ?_⟩
  obtain ⟨level, used', unused, hspec', -, hu, hdata, hrest⟩ :=
    read_reads { data := file.written } verbosity' small alloc' a r r' lens out rfl
      (Nat.zero_le _) halloc hr hread
  dsimp only at hspec' hdata hrest
  rw [List.drop_zero] at hspec' hrest
  rw [hspec, Except.ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at hspec'
  obtain ⟨⟨-, hout⟩, hnil⟩ := hspec'
  have h0 := eq_nil_of_bits _ hnil.symm
  rw [h0, List.append_eq_nil_iff] at hrest
  have he : unused = .empty := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simpa using hrest.1
  exact ⟨hout.symm, he ▸ hu, hdata, hrest.2⟩

end Bzip2.Proofs.Stdio
