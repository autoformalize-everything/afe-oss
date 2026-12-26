import Png.Spec.Quirks

/-!
# PNG decoder: the zlib stream, abstractly

The decoder's side of `Png.Spec.Zlib`, under the same names and types, so that
`libpng/proofs/zlib` states `decoder = spec` plainly; nothing is proved here. The image data of a
PNG is one zlib datastream (`png-3.md §10.1`), the concatenation of the IDAT chunks' data fields,
whose boundaries are arbitrary (`png-3.md §10.2`). DEFLATE itself is not written here
(`docs/PLAN.md`, section 4, "zlib"): the decoder takes an abstract inflate, and the Lean
executables reach real zlib through `fuzz/ffi`, which supplies an `Inflate` built on the C library.

## What this module defines

* `Status`, `Inflated` and `Inflate`: one call of zlib's `inflate(strm, Z_SYNC_FLUSH)` with this
  input and room for this many bytes of output, from a state; `Inflate.run` is one call on a new
  stream and `Inflate.feed` a sequence of calls from a new stream.
* `adler32`: RFC 1950's check value, the one `png-3.md §10.1` puts at the end of the zlib
  datastream, in one pass and without a table.
* `stored`: an `Inflate` for zlib streams made only of stored blocks.
* `sumTR`: `List.sum` in constant stack, which the compiled code uses in its place.
* `After`, `readImage`: libpng's reading of the IDAT payloads, call by call, and what it met after
  the last row.
* `decompress`: the filtered image data the IDAT payloads stand for, under each `Quirks`.

## `stored`

It makes the header checks of `png-3.md §10.1`: compression method 8 (the low nibble of the first
byte), a window of at most 32768 bytes (`CINFO ≤ 7`), and the check bits (`CMF * 256 + FLG` a
multiple of 31). A preset dictionary (`FDICT`), which `png-3.md §10.1` forbids, is read as zlib
reads it: the four bytes of its identifier, and then `dataError`. Then come the blocks: a block
header byte (`BFINAL`, `BTYPE`), and for a stored block `LEN` and `NLEN` (little-endian, `NLEN` the
complement of `LEN`) and `LEN` bytes copied to the output; after the final block, the Adler-32 of
the output, big-endian. **A compressed block (`BTYPE` 01 or 10) is `dataError`**: `stored` does not
decode DEFLATE, it is the reference for streams that need none; a block of type 3 is invalid in
any stream.

Call by call it has zlib's limits. The header, a block header, `LEN`/`NLEN` and the trailer need
no room and are read byte by byte as they arrive, so a call that stops in the middle of one has
consumed its bytes. A stored byte is copied only when there is room for it: a call stops, with
`needMore`, when the input runs out or when the next byte to copy has no room. After the end of
the stream a call consumes nothing and is `streamEnd` again; after an error it is `dataError`
again. A stored block of length 0 is done as soon as its `NLEN` is read.

Choices: the field being read is kept as a `UInt32` of the bytes read so far (big-endian) with
their count, not as a list; the running Adler-32 is kept as its two sums `a` and `b`, below 65521
each, and compared with the trailer, rather than keeping the output. A call collects its output in
an `Array` and returns it as a list.

## `readImage`

It follows libpng's progressive reader, `png_process_IDAT_data` (`pngpread.c:496-606`), with the
whole datastream given in one `png_process_data` call (`docs/PLAN.md`, section 3), in the default
configuration that `Quirks.libpng` describes: it is where the three quirks of this module come
from. The sequential reader (`png_read_row`) is not modelled. `rows` is each row's size in bytes,
filter byte included, in order, and `full` the room of a call once every row is written. The loop
runs over the payloads and the rows that remain:

* each non-empty payload is fed in calls while it has bytes left and the stream has not ended
  (`pngpread.c:515-516`); a call's room is what is left of the current row, renewed only once the
  row is full, and `full` after the last row (`pngpread.c:525-532`);
* a call is read as a real `inflate` behaves: it consumes no more than its input and writes no
  more than its room, so its result is cut to that, which also keeps the loop total for any
  `Inflate`; a call fails when it is `dataError`, or when it consumes nothing and writes nothing
  (zlib's `Z_BUF_ERROR`): libpng's test is any return other than `Z_OK` and `Z_STREAM_END`
  (`pngpread.c:544-567`);
* before the last row is written, a failing call is `none` (the row it would fill is lost: the
  test comes before the row is processed), and so is the end of the stream or of the IDAT data:
  rows are missing, an error by the reference application's rule (`docs/PLAN.md`, section 3);
* after it, a failing call is `.error` ("Truncated compressed data in IDAT",
  `pngpread.c:553-555`), output is `.extra` ("Extra compressed data in IDAT",
  `pngpread.c:576-588`), the IDAT data running out is
  `.needMore` ("Not enough compressed data", `pngpread.c:420-425`), and the end of the stream is
  `.streamEnd` when every byte was used, `.unused` when the bytes left all lie in the last payload
  (`png-3.md §11.2.3`) and `.trailing` when some lie in a payload that another follows; libpng
  warns "Extra compression data in IDAT" for the last two (`pngpread.c:600-605`).

Choices: the rows that remain are a list with the number of bytes written of the first; the output
is collected in an `Array`; the loop carries the length of what is left of the current payload, so
that cutting a call's `used` to its input costs nothing, and the length of each payload is counted
once.

## Sums

`readImage` and `decompress` add up one number for each row or payload, and an image within
libpng's default limits can have more than a million rows. Lean core's `List.sum` is a `foldr`
that takes a stack frame for each element, which overflows the stack on such a list, so both are
compiled with `sumTR`, which runs in constant stack, in its place (the `@[csimp]` lemma
`sum_eq_sumTR`). What they compute, and what is proved about them, is still stated with
`List.sum`.

## `decompress`

The standard's reading is one call on the concatenated payloads with room for one byte more than
the image, which must end the stream and write exactly the image's bytes (`png-3.md §10.1`,
`png-3.md §10.2`). The bytes it leaves must all lie in the last payload: they are the unused
trailing bytes of the final IDAT chunk, which a decoder should ignore (`png-3.md §11.2.3`), also
when the stream ends where that payload begins. Otherwise the value is `readImage`'s, under the
quirk of what it met: `.trailing` under `allowTrailingIdatData`, `.extra` under
`allowExtraImageData` and `.error` under `ignoreZlibErrorAfterImage`; everything else is `none`.
-/

namespace Png.Decoder.Zlib

open Png.Spec (Quirks)

/-- How one call of `inflate` ended: the stream ended, the call stopped with the stream unfinished
(out of input, or out of room for output), or the data is corrupt (a wrong Adler-32 included). -/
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

/-- The results of the calls in turn from the state `s`, after the results `acc`. -/
def feedLoop (i : Inflate) (s : i.State) (acc : Array Inflated) :
    List (List UInt8 × Nat) → List Inflated
  | [] => acc.toList
  | (input, room) :: calls =>
    let r := i.step s input room
    feedLoop i r.2 (acc.push r.1) calls

/-- The results of the calls, each with its input and room, in turn from a new stream. -/
def feed (i : Inflate) (calls : List (List UInt8 × Nat)) : List Inflated :=
  i.feedLoop i.init #[] calls

end Inflate

/-- The Adler-32 sums after more bytes, from the sums `a` and `b` (RFC 1950 section 8.2: `a` adds
each byte and `b` each new `a`, both modulo 65521), as the check value `b * 65536 + a`. -/
def adlerLoop (a b : UInt32) : List UInt8 → UInt32
  | [] => (b <<< 16) ||| a
  | x :: xs =>
    let a := (a + x.toUInt32) % 65521
    adlerLoop a ((b + a) % 65521) xs

/-- RFC 1950's Adler-32 of a byte string, the check value of a zlib datastream
(`png-3.md §10.1`). -/
def adler32 (bytes : List UInt8) : UInt32 :=
  adlerLoop 1 0 bytes

namespace Stored

/-- Where the stored-blocks reference is in the stream. -/
inductive Mode where
  /-- Reading the two header bytes. -/
  | head
  /-- Reading the four bytes of a preset dictionary's identifier. -/
  | dictid
  /-- Reading a block header. -/
  | type
  /-- Reading `LEN` and `NLEN` of a stored block. -/
  | lens
  /-- Copying the bytes of a stored block, of which some are left. -/
  | copy
  /-- Reading the four bytes of the Adler-32 trailer. -/
  | check
  /-- The stream has ended. -/
  | done
  /-- The data was corrupt, or has a compressed block. -/
  | bad
  deriving DecidableEq, Repr

/-- The number of bytes of the field a mode reads (none for the modes that read no field). -/
def Mode.need : Mode → Nat
  | .head => 2
  | .dictid => 4
  | .type => 1
  | .lens => 4
  | .check => 4
  | .copy | .done | .bad => 0

/-- The state of the reference between calls. -/
structure State where
  /-- The mode. -/
  mode : Mode
  /-- The block being read or copied is the last one (`BFINAL`). -/
  last : Bool
  /-- The bytes of the field being read that have arrived, big-endian. -/
  hold : UInt32
  /-- How many bytes of the field being read have arrived. -/
  count : Nat
  /-- The bytes of the stored block still to copy. -/
  length : Nat
  /-- The Adler-32 sum `a` of the output so far. -/
  a : UInt32
  /-- The Adler-32 sum `b` of the output so far. -/
  b : UInt32
  deriving Repr

/-- A new stream. -/
def init : State :=
  { mode := .head, last := false, hold := 0, count := 0, length := 0, a := 1, b := 0 }

/-- The mode after a stored block's bytes are all copied: the trailer after the last block, else
the next block's header. -/
def State.afterBlock (s : State) : Mode :=
  if s.last then .check else .type

/-- The state once the field being read is complete, with the value `v` (its bytes, big-endian). -/
def State.field (s : State) (v : UInt32) : State :=
  let s := { s with hold := 0, count := 0 }
  match s.mode with
  | .head =>
    let cmf := v >>> 8
    if cmf &&& 15 == 8 && cmf >>> 4 ≤ 7 && v % 31 == 0 then
      if v &&& 0x20 == 0 then { s with mode := .type } else { s with mode := .dictid }
    else { s with mode := .bad }
  | .type =>
    let last := v &&& 1 == 1
    if (v >>> 1) &&& 3 == 0 then { s with mode := .lens, last } else { s with mode := .bad, last }
  | .lens =>
    let len : UInt32 := (v >>> 24) ||| ((v >>> 8) &&& (0xFF00 : UInt32))
    let nlen : UInt32 := ((v >>> 8) &&& (0xFF : UInt32)) ||| ((v &&& (0xFF : UInt32)) <<< 8)
    if len ^^^ nlen == 0xFFFF then
      if len == 0 then { s with mode := s.afterBlock }
      else { s with mode := .copy, length := len.toNat }
    else { s with mode := .bad }
  | .check =>
    if v == (s.b <<< 16) ||| s.a then { s with mode := .done } else { s with mode := .bad }
  | .dictid | .copy | .done | .bad => { s with mode := .bad }

/-- The rest of a call from the state `s`, with the input `input` left, `room` bytes of room left,
`used` bytes consumed and `out` written so far. -/
def go (s : State) (input : List UInt8) (room used : Nat) (out : Array UInt8) :
    Inflated × State :=
  match s.mode, input with
  | .done, _ => ({ out := out.toList, used, status := .streamEnd }, s)
  | .bad, _ => ({ out := out.toList, used, status := .dataError }, s)
  | _, [] => ({ out := out.toList, used, status := .needMore }, s)
  | .copy, x :: rest =>
    if room = 0 then ({ out := out.toList, used, status := .needMore }, s)
    else
      let a := (s.a + x.toUInt32) % 65521
      let b := (s.b + a) % 65521
      let s' :=
        if s.length ≤ 1 then { s with mode := s.afterBlock, length := 0, a, b }
        else { s with length := s.length - 1, a, b }
      go s' rest (room - 1) (used + 1) (out.push x)
  | _, x :: rest =>
    let v := (s.hold <<< 8) ||| x.toUInt32
    if s.count + 1 < s.mode.need then
      go { s with hold := v, count := s.count + 1 } rest room (used + 1) out
    else go (s.field v) rest room (used + 1) out

end Stored

/-- The reference inflate for zlib streams made only of stored blocks, call by call with zlib's
limits; a stream with a compressed block is `dataError`. -/
def stored : Inflate where
  State := Stored.State
  init := Stored.init
  step := fun s input room => Stored.go s input room 0 #[]

/-- What libpng's reading met after the last row: the end of the stream with nothing after it, the
unused bytes of the final IDAT chunk (`png-3.md §11.2.3`), bytes left after the end of the stream
in an IDAT chunk that another follows, more output than the image, an error, or the end of the IDAT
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

/-- What a stream that ended after `stop` bytes of `total` in all is, `lastStart` of which are in
the payloads before the last one. -/
def After.ofEnd (stop total lastStart : Nat) : After :=
  if stop = total then .streamEnd else if lastStart ≤ stop then .unused else .trailing

/-- A call that ended with `status`, consumed `used` bytes and wrote `out` failed: it is
`dataError`, or it made no progress. -/
def failed (status : Status) (used : Nat) (out : List UInt8) : Bool :=
  status == .dataError || (status == .needMore && used == 0 && out.isEmpty)

/-- The rows still to write, and how many bytes of the first are written, after a call wrote `n`
bytes to the first of `rows`, `done` of whose bytes were written before: a full row is processed
and the next one starts. -/
def advance (rows : List Nat) (done n : Nat) : List Nat × Nat :=
  match rows with
  | [] => ([], 0)
  | r :: rows => if 0 < n ∧ r ≤ done + n then (rows, 0) else (r :: rows, done + n)

/-- The room of a call: what is left of the current row, `done` of whose bytes are written, or
`full` once every row is. -/
def roomOf (rows : List Nat) (done full : Nat) : Nat :=
  match rows with
  | [] => full
  | r :: _ => r - done

/-- The loop of `readImage`: the stream in state `s`, the rows still to write (`done` bytes of the
first written), `consumed` bytes of the payloads read so far, the output `acc`, and the rest
`input` of the current payload, `len` bytes long, then the payloads `later`. -/
def readLoop (i : Inflate) (full total lastStart : Nat) (s : i.State) (rows : List Nat)
    (done consumed : Nat) (acc : Array UInt8) (input : List UInt8) (len : Nat)
    (later : List (List UInt8)) : Option (List UInt8 × After) :=
  match input with
  | [] =>
    match later with
    | [] => if rows.isEmpty then some (acc.toList, .needMore) else none
    | p :: ps => readLoop i full total lastStart s rows done consumed acc p p.length ps
  | b :: bs =>
    let room := roomOf rows done full
    let r := i.step s (b :: bs) room
    let used := min r.1.used len
    let out := r.1.out.take room
    let stop := consumed + used
    if _hf : failed r.1.status used out then
      if rows.isEmpty then some (acc.toList, .error) else none
    else
      match _hr : rows with
      | [] =>
        if !out.isEmpty then some (acc.toList, .extra)
        else if r.1.status = .streamEnd then some (acc.toList, After.ofEnd stop total lastStart)
        else
          readLoop i full total lastStart r.2 [] 0 stop acc ((b :: bs).drop used) (len - used)
            later
      | row :: rest =>
        let next := advance (row :: rest) done out.length
        if r.1.status = .streamEnd then
          if next.1.isEmpty then some ((acc ++ out).toList, After.ofEnd stop total lastStart)
          else none
        else
          readLoop i full total lastStart r.2 next.1 next.2 stop (acc ++ out)
            ((b :: bs).drop used) (len - used) later
termination_by (later.length, len, rows.sum - done)
decreasing_by
  · exact Prod.Lex.left _ _ (by simp)
  · rename_i hne hst
    apply Prod.Lex.right
    apply Prod.Lex.left
    revert _hf hne hst
    simp only [failed, used, out, r, room]
    generalize i.step s (b :: bs) (roomOf rows done full) = r
    rcases r with ⟨⟨o, u, st⟩, s'⟩
    intro hf hne hst
    dsimp only at hf hne hst ⊢
    have hu : min u len ≠ 0 := by
      intro h0
      apply hf
      cases st <;> simp_all
    omega
  · rename_i hst
    revert _hf hst
    simp only [failed, used, out, r, room]
    subst _hr
    simp only [roomOf]
    generalize i.step s (b :: bs) (row - done) = r
    rcases r with ⟨⟨o, u, st⟩, s'⟩
    intro hf hst
    dsimp only at hf hst ⊢
    by_cases hu : min u len = 0
    · have hn : 0 < (o.take (row - done)).length := by
        rw [List.length_pos_iff]
        intro h0
        apply hf
        cases st <;> simp_all
      have hle : (o.take (row - done)).length ≤ row - done := by
        rw [List.length_take]
        omega
      rw [hu, Nat.sub_zero]
      apply Prod.Lex.right
      apply Prod.Lex.right
      revert hn hle
      generalize (o.take (row - done)).length = n
      intro hn hle
      simp only [advance, List.sum_cons]
      split <;> simp <;> omega
    · apply Prod.Lex.right
      apply Prod.Lex.left
      omega

/-- The sum of a list, its elements added from the last to the first as `List.sum` adds them, in
constant stack. -/
def sumTR.{u} {α : Type u} [Add α] [Zero α] (l : List α) : α :=
  l.reverse.foldl (fun s x => x + s) 0

/-- `List.sum` is `sumTR`: the definitions below are compiled with `sumTR` in its place. -/
@[csimp]
theorem sum_eq_sumTR.{u} : @List.sum.{u} = @sumTR.{u} := by
  funext α _ _ l
  rw [sumTR, List.foldl_reverse]
  rfl

/-- libpng's progressive reading of the IDAT payloads `idat` (`png_process_IDAT_data`,
`pngpread.c:496-606`) with the whole datastream given in one call: the bytes of the rows, in order,
and what it met after the last row; `none` when the rows are not all written. `rows` is each row's
size, filter byte included, and `full` the room of a call after the last row. -/
def readImage (i : Inflate) (rows : List Nat) (full : Nat) (idat : List (List UInt8)) :
    Option (List UInt8 × After) :=
  readLoop i full (idat.map List.length).sum (idat.dropLast.map List.length).sum i.init rows 0 0
    #[] [] 0 idat

/-- The filtered image data that the IDAT payloads `idat` stand for, for an image of rows of these
sizes, under the departures `q`, and `none` when they stand for none (the module doc has the
rules). -/
def decompress (q : Quirks) (i : Inflate) (rows : List Nat) (full : Nat)
    (idat : List (List UInt8)) : Option (List UInt8) :=
  let r := i.run idat.flatten (rows.sum + 1)
  let lastStart := (idat.dropLast.map List.length).sum
  if r.status = .streamEnd ∧ r.out.length = rows.sum ∧ lastStart ≤ r.used then some r.out
  else
    match readImage i rows full idat with
    | some (out, .trailing) => if q.allowTrailingIdatData then some out else none
    | some (out, .extra) => if q.allowExtraImageData then some out else none
    | some (out, .error) => if q.ignoreZlibErrorAfterImage then some out else none
    | _ => none

end Png.Decoder.Zlib
