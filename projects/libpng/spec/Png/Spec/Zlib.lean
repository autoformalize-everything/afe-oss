import Png.Spec.Quirks

/-!
# The zlib stream, abstractly

The standard fixes the compression of the image data (`png-3.md §10.1`): the IDAT contents,
concatenated, are one zlib datastream, and the chunk boundaries are arbitrary (`png-3.md §10.2`).
DEFLATE itself is outside this formalization (`docs/PLAN.md`, section 4, "zlib"): the spec is
parameterised by an abstract inflate, and executables reach zlib through the FFI. What libpng makes
of the datastream depends on how it calls zlib (`docs/PLAN.md`, section 3), so the abstract inflate
is fed call by call, as zlib is.

## What this module defines

* `Inflate`: one call of zlib's `inflate(strm, Z_SYNC_FLUSH)` with this input and room for this many
  bytes of output, from a state: it answers with an `Inflated` (the bytes written, the input
  consumed and a `Status`) and the next state. `Inflate.run` is one call on a new stream and
  `Inflate.feed` a sequence of calls.
* `adler32`: RFC 1950's check value, as a bitwise definition.
* `stored`: a computable `Inflate` for zlib streams made only of stored blocks, which the examples
  and the golden vectors use.
* `readImage`: libpng's progressive reading of the IDAT payloads (`png_process_IDAT_data`,
  `pngpread.c:496-606`), with the whole datastream given in one `png_process_data` call
  (`docs/PLAN.md`, section 3): the image data it delivers and what it met after the last row
  (`After`).
* `decompress`: the filtered image data the IDAT payloads stand for, under the standard
  (`Quirks.strict`) and under each `Quirks`.

## What real zlib guarantees that `Inflate` does not state

`Inflate` is any function of its shape, and no theorem about it assumes more (`libpng/proofs/decode`
is stated for every `Inflate`). Real zlib, though, behaves in two ways that the examples and the
meaning of `decompress` rely on, and a reader of the definitions should have them in mind:

* The output does not depend on how the input and the room are split into calls: the bytes written
  in all, and whether the stream ends and where, are those of one call with all the input and
  unlimited room. This is why the standard's reading of the data (one call, room for the image and
  one byte more) is a fair summary of what any splitting reads, and why the corners of `readImage`
  (an error or output after the last row, the end of the stream before the last IDAT) are the
  only places where the chunking shows.
* A call with some input and some room makes progress: it consumes input or writes output, or it
  ends the stream or fails. zlib returns `Z_BUF_ERROR` only when a call consumes and writes nothing
  (`inf_leave`), so `readImage` reads a call that consumes nothing, writes nothing and is
  `needMore` as the failure it is for libpng (`pngpread.c:544-567`: any return other than `Z_OK` and
  `Z_STREAM_END`).

A real `inflate` does not consume more input than it is given nor write more output than it has
room for; `readImage` clamps the results it reads to that (`Inflate.call`), which keeps it total
whatever the function it is given.

## `stored`

`stored` reads a zlib stream whose blocks are all stored (`BTYPE = 00`, RFC 1951 section 3.2.4). It
makes the header checks of `png-3.md §10.1`: compression method 8, a window of at most 32 KiB
(`CINFO ≤ 7`), no preset dictionary, and the check bits (`CMF * 256 + FLG` a multiple of 31). Then
it reads the block header, `LEN` and `NLEN`, the stored bytes and the Adler-32 trailer. It follows
zlib 1.2.13's `inflate` mode by mode (`checks/oracle/zlib.lean` has the numbers; the oracle's
`Png.Oracle.Zlib.stored` is the same machine on `ByteArray`s):

* the header, the block header, `LEN`/`NLEN` and the trailer are read without room, byte by byte as
  they arrive, so a call that ends in the middle of one has consumed its bytes (zlib keeps them in
  its bit buffer);
* a stored byte is read only when there is room for it, so a call stops, with `needMore`, when the
  input runs out or when the next byte to copy has no room;
* after the end of the stream a call consumes nothing and is `streamEnd` again, and after an error
  it is `dataError` again (zlib's `DONE` and `BAD` modes);
* a stream with a preset dictionary (`FDICT`) reads the four bytes of the dictionary's identifier,
  as zlib does, and is then `dataError`: zlib answers `Z_NEED_DICT`, which libpng treats as an
  error like any return other than `Z_OK` and `Z_STREAM_END`, and `Status` has no case for it;
* **anything with a compressed block (`BTYPE` 01 or 10) is `dataError`**: `stored` does not decode
  DEFLATE, it is the reference for streams that need none. A block of type 3 is `dataError` in zlib
  too ("invalid block type").

Choices: the machine keeps the running Adler-32 of the output in its state and compares it to the
trailer, rather than keeping the output; the fields it reads (two, four bytes) are collected in a
list of the bytes read so far.

## `readImage`

`readImage i rows full idat` feeds the IDAT payloads `idat` (the data fields of the IDAT chunks, in
order) to `i` as `png_process_IDAT_data` does (`pngpread.c:496-606`). `rows` is each row's size in
bytes, filter byte included, in order, and `full` the room of a call once the last row is written;
`spec/decode` passes `full = 1 + h.rowBytes h.width`, since after the last row libpng's `iwidth` is
the image width (`pngpread.c:865-868` computes pass 6's) and its room is
`PNG_ROWBYTES(pixel_depth, iwidth) + 1` (`pngpread.c:528-529`). The sizes in `rows` and `full` are
positive, as a row with its filter byte is.

* Each non-empty payload is fed in calls while it has bytes left and the stream has not ended
  (`pngpread.c:515-516`). A call's room is what is left of the current row, and a row's room is
  renewed only once the row is full (`pngpread.c:525-532`).
* Before the last row is written, a call that fails or makes no progress is `none` (the application
  rule of `docs/PLAN.md`, section 3, that missing rows are an error), and so is the stream ending,
  and so is the IDAT data running out. The error test comes before the row is processed
  (`pngpread.c:544-567`), so the call that would fill the last row and also meets an error loses
  that row: a wrong Adler-32 in the same IDAT as the end of the image is `none`.
* Once the last row is written, the reading goes on with room `full` per call (unless the call that
  wrote it already ended the stream), until one of these:
  * a failing call is `.error`: libpng's warning "Truncated compressed data in IDAT" and the image
    is kept (`pngpread.c:553-555`);
  * a call that writes anything is `.extra`: "Extra compressed data in IDAT"
    (`pngpread.c:576-588`);
  * the end of the stream. Let `stop` be where it ended, counted in the bytes of all the payloads
    taken together, `total` their number and `lastStart` the number in all the payloads but the
    last. It is `.streamEnd` when `stop = total`; `.unused` when `lastStart ≤ stop < total`, every
    byte left lying in the last payload (the unused trailing bytes of `png-3.md §11.2.3`); and
    `.trailing` when `stop < lastStart`, bytes being left in a payload that another follows. In
    the last two libpng warns "Extra compression data in IDAT" (`pngpread.c:600-605`) and keeps the
    image. The last payload is the last IDAT chunk, empty or not;
  * running out of IDAT data, which is `.needMore`: the next chunk that is not an IDAT finds the
    stream not ended, "Not enough compressed data" (`pngpread.c:420-425`).
* The value is the rows' bytes, in order, with what came after them.

The corners (each is an example in `tests/Png/Test/SpecZlib.lean`, run on libpng 1.6.59 for the
`stored` ones): a wrong Adler-32, or any other error, met by the call that fills the last row loses
that row; met by a later call it is `.error`. An IDAT stream that ends before the zlib stream does
is `.needMore`, which includes a stream with more data than the image when the last row's call used
up the input: zlib holds a decoded literal or back-reference it has no room for, so that call
consumes the extra data without writing it, and libpng has nothing more to call it with.

## `decompress`

The standard: one call on the concatenated payloads, with room for one byte more than the image's
`rows.sum`, must end the stream and write exactly `rows.sum` bytes (`png-3.md §10.1`,
`png-3.md §10.2`, `png-3.md §15.3.3`). It need not use every byte: `png-3.md §11.2.3` says "Some
images have unused trailing bytes at the end of the final IDAT chunk. ... A decoder should ignore
these trailing bytes", and `Quirks.strict` does, as a validating decoder that follows the
standard's advice (there is no `Quirks` field for it). So the bytes the call leaves must all lie in
the last payload: `lastStart ≤ used`. That includes a stream that ends where the last payload
begins, which then holds nothing but unused bytes: the chunk boundaries are arbitrary
(`png-3.md §10.2`), and the reason `png-3.md §11.2.3` gives, a whole buffer stored in place of its
used part, holds for a buffer with no used part. Then the value is the `rows.sum` bytes.

Otherwise the value comes from `readImage`: `.trailing` under `allowTrailingIdatData` (the bytes
after the stream's end that `png-3.md §11.2.3` does not cover: some lie in an IDAT chunk that
another follows), `.extra` under `allowExtraImageData`, and `.error` under
`ignoreZlibErrorAfterImage`. Everything else is `none`: `.needMore` under every `Quirks`, and
`.streamEnd` and `.unused`, which the standard's call has already accepted whenever the inflate
gives the same results however its calls are split, as zlib does.
-/

namespace Png.Spec.Zlib

/-- How one call of `inflate` ended: the stream ended (`Z_STREAM_END`), the call stopped with the
stream unfinished (out of input, or out of room for output: `Z_OK`, or `Z_BUF_ERROR` when it made no
progress), or the data is corrupt (`Z_DATA_ERROR`, a wrong Adler-32 included). -/
inductive Status where
  /-- The stream ended, its check value included. -/
  | streamEnd
  /-- The call stopped with the stream unfinished. -/
  | needMore
  /-- The data is corrupt. -/
  | dataError
  deriving DecidableEq, Repr

/-- One call's result: the bytes it wrote, the input bytes it consumed, and how it ended. -/
structure Inflated where
  /-- The bytes this call wrote. -/
  out : List UInt8
  /-- The input bytes this call consumed. -/
  used : Nat
  /-- How the call ended. -/
  status : Status
  deriving DecidableEq, Repr

/-- An abstract inflate: a state, a new stream's state, and one call of zlib's
`inflate(strm, Z_SYNC_FLUSH)` with this input and room for this many bytes of output, from a
state. -/
structure Inflate where
  /-- The state of a stream between calls. -/
  State : Type
  /-- The state of a new stream. -/
  init : State
  /-- One call: the input, the room for output, the result and the next state. -/
  step : State → List UInt8 → Nat → Inflated × State

namespace Inflate

/-- One call on a new stream. -/
def run (i : Inflate) (input : List UInt8) (room : Nat) : Inflated :=
  (i.step i.init input room).1

/-- The calls, each with its input and room, in turn from the state `s`. -/
def feedFrom (i : Inflate) : i.State → List (List UInt8 × Nat) → List Inflated
  | _, [] => []
  | s, (input, room) :: calls =>
    let r := i.step s input room
    r.1 :: i.feedFrom r.2 calls

/-- The results of the calls in turn, from a new stream. -/
def feed (i : Inflate) (calls : List (List UInt8 × Nat)) : List Inflated :=
  i.feedFrom i.init calls

/-- A call as `readImage` reads it: a real `inflate` consumes no more than its input and writes no
more than its room, so the result is cut to that. -/
def call (i : Inflate) (s : i.State) (input : List UInt8) (room : Nat) : Inflated × i.State :=
  let r := i.step s input room
  ({ r.1 with used := min r.1.used input.length, out := r.1.out.take room }, r.2)

end Inflate

/-- The Adler-32 running sum `s` (`b` in the high 16 bits, `a` in the low ones) after one more byte
(RFC 1950 section 8.2): `a` adds the byte and `b` adds the new `a`, both modulo 65521. -/
def adlerStep (s : UInt32) (x : UInt8) : UInt32 :=
  let a := ((s &&& 0xFFFF) + x.toUInt32) % 65521
  let b := ((s >>> 16) + a) % 65521
  (b <<< 16) ||| a

/-- RFC 1950's Adler-32 of a byte string: the running sum starts at 1 (`a = 1`, `b = 0`) and the
check value is `b * 65536 + a`. -/
def adler32 (bytes : List UInt8) : UInt32 :=
  bytes.foldl adlerStep 1

namespace Stored

/-- Where the stored-blocks reference is in the stream: the modes of zlib's `inflate` that a stream
of stored blocks passes through (`HEAD`, `DICTID`, `TYPE`, `STORED`, `COPY`, `CHECK`, `DONE`,
`BAD`). -/
inductive Mode where
  /-- Reading the two header bytes. -/
  | head
  /-- Reading the four bytes of a preset dictionary's identifier. -/
  | dictid
  /-- Reading a block header. -/
  | type
  /-- Reading `LEN` and `NLEN` of a stored block. -/
  | stored
  /-- Copying the bytes of a stored block, of which some are left. -/
  | copy
  /-- Reading the four bytes of the Adler-32 trailer. -/
  | check
  /-- The stream has ended. -/
  | done
  /-- The data was corrupt, or has a compressed block. -/
  | bad
  deriving DecidableEq, Repr

/-- The state of the reference between calls. -/
structure State where
  /-- The mode. -/
  mode : Mode
  /-- The block being read or copied is the last one (`BFINAL`). -/
  last : Bool
  /-- The bytes of the field being read that have arrived, in order. -/
  hold : List UInt8
  /-- The bytes of the stored block still to copy. -/
  length : Nat
  /-- The Adler-32 of the output so far. -/
  check : UInt32
  deriving Repr

/-- A new stream. -/
def init : State :=
  { mode := .head, last := false, hold := [], length := 0, check := 1 }

/-- The state after a stored block's bytes have all been copied: the trailer after the last block,
else the next block's header. -/
def State.settle (s : State) : State :=
  if s.mode = .copy ∧ s.length = 0 then
    { s with mode := if s.last then .check else .type, hold := [] }
  else s

/-- The big-endian number of up to four bytes (the check value, the dictionary identifier). -/
def be (bytes : List UInt8) : Nat :=
  bytes.foldl (fun n x => n * 256 + x.toNat) 0

/-- The header is valid for `png-3.md §10.1`: compression method 8 (`CMF` low nibble), a window of
at most 32 KiB (`CINFO ≤ 7`) and the check bits (`CMF * 256 + FLG` a multiple of 31). -/
def headerOk (cmf flg : UInt8) : Prop :=
  cmf.toNat % 16 = 8 ∧ cmf.toNat / 16 ≤ 7 ∧ (cmf.toNat * 256 + flg.toNat) % 31 = 0

instance (cmf flg : UInt8) : Decidable (headerOk cmf flg) := by unfold headerOk; infer_instance

/-- The bytes of the field being read, with one more at its end. -/
def State.push (s : State) (b : UInt8) : List UInt8 :=
  s.hold ++ [b]

/-- The reference reads one input byte: the next state, and the byte it writes, if it wrote one. A
stored byte is written in `copy` mode only; every other mode reads a field. -/
def State.take (s : State) (b : UInt8) : State × Option UInt8 :=
  let h := s.push b
  match s.mode with
  | .head =>
    match h with
    | [cmf, flg] =>
      if headerOk cmf flg then
        if flg.toNat / 32 % 2 = 1 then ({ s with mode := .dictid, hold := [] }, none)
        else ({ s with mode := .type, hold := [] }, none)
      else ({ s with mode := .bad, hold := [] }, none)
    | _ => ({ s with hold := h }, none)
  | .dictid =>
    if h.length = 4 then ({ s with mode := .bad, hold := [] }, none)
    else ({ s with hold := h }, none)
  | .type =>
    let last := b.toNat % 2 = 1
    if b.toNat / 2 % 4 = 0 then ({ s with mode := .stored, last, hold := [] }, none)
    else ({ s with mode := .bad, last, hold := [] }, none)
  | .stored =>
    match h with
    | [l0, l1, n0, n1] =>
      if (l0.toNat + 256 * l1.toNat) + (n0.toNat + 256 * n1.toNat) = 0xFFFF then
        ({ s with mode := .copy, length := l0.toNat + 256 * l1.toNat, hold := [] }.settle, none)
      else ({ s with mode := .bad, hold := [] }, none)
    | _ => ({ s with hold := h }, none)
  | .copy =>
    ({ s with length := s.length - 1, check := adlerStep s.check b }.settle, some b)
  | .check =>
    if h.length = 4 then
      if be h = s.check.toNat then ({ s with mode := .done, hold := [] }, none)
      else ({ s with mode := .bad, hold := [] }, none)
    else ({ s with hold := h }, none)
  | .done => (s, none)
  | .bad => (s, none)

/-- The bytes `go` has written, newest first, and the bytes it has used, are the accumulators; the
call stops when the stream is `done` or `bad`, when the input runs out, or when the next byte is a
stored byte and there is no room. -/
def go : State → List UInt8 → Nat → Nat → List UInt8 → Inflated × State
  | s, input, room, used, out =>
    match s.mode with
    | .done => ({ out := out.reverse, used, status := .streamEnd }, s)
    | .bad => ({ out := out.reverse, used, status := .dataError }, s)
    | _ =>
      match input with
      | [] => ({ out := out.reverse, used, status := .needMore }, s)
      | b :: rest =>
        if s.mode = .copy ∧ room = 0 then
          ({ out := out.reverse, used, status := .needMore }, s)
        else
          match s.take b with
          | (s', none) => go s' rest room (used + 1) out
          | (s', some x) => go s' rest (room - 1) (used + 1) (x :: out)

end Stored

/-- A computable reference for zlib streams made only of stored blocks, call by call as zlib reads
them (the module doc has the rules). A stream with a compressed block is `dataError`. -/
def stored : Inflate where
  State := Stored.State
  init := Stored.init
  step := fun s input room => Stored.go s input room 0 []

/-- What libpng's reading met after the last row: the end of the stream with nothing after it, the
unused bytes of the final IDAT chunk (`png-3.md §11.2.3`), bytes left after the end of the stream in
an IDAT chunk that another follows, more output than the image, an error, or the end of the IDAT
data before the end of the stream. -/
inductive After where
  /-- The stream ended where the IDAT data did. -/
  | streamEnd
  /-- The stream ended with bytes left, all in the last IDAT chunk. -/
  | unused
  /-- The stream ended with bytes left in an IDAT chunk that another follows. -/
  | trailing
  /-- The stream gave more output than the image. -/
  | extra
  /-- A call after the last row failed. -/
  | error
  /-- The IDAT data ran out before the stream ended. -/
  | needMore
  deriving DecidableEq, Repr

/-- What libpng makes of a stream that ended after `stop` bytes of `total` in all, `lastStart` of
which are in the payloads before the last one. -/
def After.ofEnd (stop total lastStart : Nat) : After :=
  if stop = total then .streamEnd else if lastStart ≤ stop then .unused else .trailing

/-- A call failed as libpng reads it (`pngpread.c:544-567`): any return other than `Z_OK` and
`Z_STREAM_END`, which is `Z_DATA_ERROR`, and `Z_BUF_ERROR` for a call that consumed and wrote
nothing. -/
def Inflated.failed (r : Inflated) : Prop :=
  r.status = .dataError ∨ (r.status = .needMore ∧ r.used = 0 ∧ r.out = [])

instance (r : Inflated) : Decidable r.failed := by unfold Inflated.failed; infer_instance

/-- The rows still to write after a call has written `n` bytes of the first, `done` of which were
written before, and how many bytes of the next first row are written: a row that a call wrote to is
processed once it is full, `png_push_process_row` (`pngpread.c:591-592`), and then the next one
starts. -/
def advance (rows : List Nat) (done n : Nat) : List Nat × Nat :=
  match rows with
  | [] => ([], 0)
  | r :: rows => if 0 < n ∧ r ≤ done + n then (rows, 0) else (r :: rows, done + n)

theorem call_used_le (i : Inflate) (s : i.State) (input : List UInt8) (room : Nat) :
    (i.call s input room).1.used ≤ input.length := by
  simp only [Inflate.call]
  exact Nat.min_le_right _ _

theorem call_out_length_le (i : Inflate) (s : i.State) (input : List UInt8) (room : Nat) :
    (i.call s input room).1.out.length ≤ room := by
  simp only [Inflate.call, List.length_take]
  exact Nat.min_le_left _ _

theorem progress_of_not_failed (r : Inflated) (h : ¬ r.failed) (h' : r.status ≠ .streamEnd) :
    0 < r.used ∨ r.out ≠ [] := by
  unfold Inflated.failed at h
  cases hs : r.status <;> simp_all
  by_cases hu : r.used = 0
  · exact Or.inr (h hu)
  · exact Or.inl (Nat.pos_of_ne_zero hu)

/-- A call that writes something to the current row moves the reading forward: what is left to
write, `rows.sum - done`, decreases. -/
theorem advance_lt (rows : List Nat) (done n : Nat) (hn : 0 < n)
    (hle : n ≤ rows.headD 0 - done) :
    (advance rows done n).1.sum - (advance rows done n).2 < rows.sum - done := by
  cases rows with
  | nil => simp at hle; omega
  | cons r rows =>
    simp only [advance, List.headD_cons] at *
    split <;> simp_all <;> omega

/-- The room of a call: what is left of the current row, whose first `done` bytes are written, or
`full` once every row is (`pngpread.c:525-532`). -/
def roomOf (rows : List Nat) (done full : Nat) : Nat :=
  match rows with
  | [] => full
  | r :: _ => r - done

/-- The loop of `readImage`: the stream in state `s`, the rows still to write (the first with
`done` of its bytes written), `consumed` bytes read of the payloads so far, the output so far
`acc`, and the rest of the current payload `input`, then the payloads `later`. -/
def readFrom (i : Inflate) (full total lastStart : Nat) (s : i.State) (rows : List Nat)
    (done consumed : Nat) (acc input : List UInt8) (later : List (List UInt8)) :
    Option (List UInt8 × After) :=
  match input with
  | [] =>
    match later with
    | [] => if rows = [] then some (acc, .needMore) else none
    | p :: ps => readFrom i full total lastStart s rows done consumed acc p ps
  | b :: bs =>
    match _hc : i.call s (b :: bs) (roomOf rows done full) with
    | (r, s') =>
      let stop := consumed + r.used
      if r.failed then (if rows = [] then some (acc, .error) else none)
      else if rows = [] then
        if r.out ≠ [] then some (acc, .extra)
        else if r.status = .streamEnd then some (acc, After.ofEnd stop total lastStart)
        else readFrom i full total lastStart s' [] 0 stop acc ((b :: bs).drop r.used) later
      else
        let next := advance rows done r.out.length
        if r.status = .streamEnd then
          if next.1 = [] then some (acc ++ r.out, After.ofEnd stop total lastStart) else none
        else
          readFrom i full total lastStart s' next.1 next.2 stop (acc ++ r.out)
            ((b :: bs).drop r.used) later
termination_by (later.length, input.length, rows.sum - done)
decreasing_by
  · exact Prod.Lex.left _ _ (by simp)
  · rename_i hfail hrows hout hst
    have hu := call_used_le i s (b :: bs) (roomOf rows done full)
    rw [_hc] at hu
    have hp := progress_of_not_failed r hfail hst
    simp at hout
    simp [hout] at hp
    subst hrows
    apply Prod.Lex.right'
    · simp
    · exact Prod.Lex.left _ _ (by simp only [List.length_drop, List.length_cons] at *; omega)
  · rename_i hfail hrows hst
    have hu := call_used_le i s (b :: bs) (roomOf rows done full)
    have ho := call_out_length_le i s (b :: bs) (roomOf rows done full)
    rw [_hc] at hu ho
    dsimp only at hu ho
    have hp := progress_of_not_failed r hfail hst
    obtain ⟨r0, rs, rfl⟩ := List.exists_cons_of_ne_nil hrows
    simp only [List.length_drop, List.length_cons, roomOf] at *
    by_cases hz : r.used = 0
    · have hn : 0 < r.out.length := by
        rcases hp with hp | hp
        · omega
        · exact List.length_pos_iff.mpr hp
      have := advance_lt (r0 :: rs) done r.out.length hn ho
      rw [hz, Nat.sub_zero]
      exact Prod.Lex.right _ (Prod.Lex.right _ (by simpa using this))
    · exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))

/-- libpng's progressive reading of the IDAT payloads `idat` (`png_process_IDAT_data`,
`pngpread.c:496-606`) with the whole datastream given in one call: the bytes of the rows it wrote,
in order, and what it met after the last row; `none` when the rows are not all written (a call
failed first, the stream ended first, or the IDAT data ran out first). `rows` is each row's size,
filter byte included, and `full` the room of a call after the last row. -/
def readImage (i : Inflate) (rows : List Nat) (full : Nat) (idat : List (List UInt8)) :
    Option (List UInt8 × After) :=
  readFrom i full (idat.map List.length).sum (idat.dropLast.map List.length).sum i.init rows 0 0
    [] [] idat

/-- The filtered image data that the IDAT payloads `idat` stand for, for an image of rows of these
sizes, under the departures `q`, and `none` when they stand for none: the standard's reading is one
call on the concatenated payloads with room for one byte more than the image, which must end the
stream with exactly the image's bytes (`png-3.md §10.1`, `png-3.md §10.2`), leaving at most the
unused bytes of the final IDAT chunk (`png-3.md §11.2.3`); the rest is libpng's reading
(`readImage`) under the quirks that accept what comes after the image. -/
def decompress (q : Quirks) (i : Inflate) (rows : List Nat) (full : Nat)
    (idat : List (List UInt8)) : Option (List UInt8) :=
  let r := i.run idat.flatten (rows.sum + 1)
  if r.status = .streamEnd ∧ r.out.length = rows.sum ∧ (idat.dropLast.map List.length).sum ≤ r.used
  then some r.out
  else
    match readImage i rows full idat with
    | some (out, .trailing) => if q.allowTrailingIdatData then some out else none
    | some (out, .extra) => if q.allowExtraImageData then some out else none
    | some (out, .error) => if q.ignoreZlibErrorAfterImage then some out else none
    | _ => none

end Png.Spec.Zlib
