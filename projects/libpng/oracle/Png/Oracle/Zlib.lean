/-!
# The oracle's zlib: `inflate` as libpng calls it

What the oracle needs of zlib, and nothing more (`docs/PLAN.md`, section 4, "zlib"). The
progressive reader (`png_process_data`) decompresses IDAT data by calling
`inflate(&png_ptr->zstream, Z_SYNC_FLUSH)` through `PNG_INFLATE` (`pngpriv.h:1729`) with an
input window (`next_in`, `avail_in`) and an output window (`next_out`, `avail_out`), and reads
what happened from the return code, the windows and `z_stream.msg` (`png_process_IDAT_data`,
`pngpread.c:515-598`). `png_inflate_claim` creates the stream with `inflateInit2(strm, 0)` the
first time and resets it with `inflateReset2(strm, 0)` afterwards (`pngrutil.c:482-501`):
`window_bits` is 15 only if the application turns the `PNG_MAXIMUM_INFLATE_WINDOW` option on
with `png_set_option`, and 0 otherwise (`pngrutil.c:462-475`); `init` and `reset` are the 0
case, the reference application's (`docs/PLAN.md`, section 3), and for a stored-block stream
the two differ in nothing, since zlib then rejects the same windows (`CINFO > 7`). The
default `pnglibconf.h` leaves `PNG_DISABLE_ADLER32_CHECK_SUPPORTED` undefined, so the
`inflateValidate(strm, 0)` that would skip the Adler-32 is not compiled (`pngrutil.c:503-507`)
and zlib always checks it.

* `Code` is zlib's return codes, `Step` what one call did, and `Impl` an incremental inflate:
  a state, `init`, `reset` and one `inflate` call with `Z_SYNC_FLUSH`. The oracle is
  parameterised by an `Impl`; executables supply one built on the C library (`libpng/fuzz/ffi`),
  so no DEFLATE is written anywhere in the oracle.
* `stored` is an `Impl` for zlib streams whose blocks are all stored (`BTYPE = 00`), which the
  unit tests and the golden vectors use, so that they run without zlib.

`png_zlib_inflate`'s own check of the first byte (`pngrutil.c:530-545`, "invalid window size
(libpng)") is libpng's, not zlib's: it belongs to the caller that mirrors `PNG_INFLATE`, not to
an `Impl`. The chunk handlers' `png_inflate` passes `Z_NO_FLUSH` or `Z_FINISH` as well
(`pngrutil.c:642-643`); this interface has the IDAT path's `Z_SYNC_FLUSH` only.

## The stored-block reference

zlib is not vendored here (the project image has zlib 1.2.13), so `stored` cannot be cited
line by line; it follows zlib 1.2.13's `inflate()` (`inflate.c`) mode by mode, under the names
of its `inflate_mode`s, restricted to what a stream of stored blocks passes through:

* `HEAD`: two bytes; `incorrect header check` if `(CMF * 256 + FLG) % 31 != 0`, `unknown
  compression method` if `CM != 8`, `invalid window size` if `CINFO > 7` (with `windowBits` 0
  zlib takes the header's window size, so only the limit of 15 applies), then `DICTID` if
  `FDICT` is set, else `TYPE`;
* `DICTID`: four bytes, then `DICT`, which returns `Z_NEED_DICT` on every call (no dictionary
  is ever set);
* `TYPE`: if the last block has been read, skip to a byte boundary and go to `CHECK`; else read
  `BFINAL` and `BTYPE`: 00 is `STORED`, 11 is `invalid block type`, and 01 and 10 stop the
  reference with `Code.errno` and `compressed block: not supported by the reference` (this
  reference's limit, not zlib's);
* `STORED`: skip to a byte boundary, four bytes `LEN`, `NLEN`; `invalid stored block lengths`
  if `NLEN` is not `LEN`'s complement; then `COPY`;
* `COPY`: as many of the `LEN` bytes as there is both input and output room for; then `TYPE`;
* `CHECK`: four bytes, the Adler-32 of the output, big-endian; `incorrect data check` if it
  differs; then `DONE`, which returns `Z_STREAM_END` on every call;
* `BAD` returns `Z_DATA_ERROR` on every call, with the message kept.

So the reference consumes input eagerly, as zlib does: everything that needs no output room
(the header, block headers, the trailer, and the bytes of a field that is not complete yet,
which zlib keeps in its bit buffer `hold`) is read whatever the room, and a stored byte only
when there is room for it. Bytes after the end of the stream are not consumed. A call that
consumed nothing and wrote nothing and would return `Z_OK` returns `Z_BUF_ERROR` instead, as
zlib's `inf_leave` does for `Z_SYNC_FLUSH`. `z_stream.msg` stays set until `reset`.

Choices: zlib checks `NEEDBITS(n)` inside each mode; here it is checked once at the top of the
loop for the current mode's `need`, which is the same since each mode reads its bits before it
does anything else. `STORED`'s skip to a byte boundary is done on the way from `TYPE`, the only
mode that enters it, so that the bit buffer never holds more than 32 bits (a `UInt32`, as the
bytes of a 32-bit field). The Adler-32 is updated as bytes are copied, where zlib updates it
when a call leaves or reaches `CHECK`: the value compared is the same. zlib's allocation of its
window, and the `Z_MEM_ERROR` it could give, are not modelled.
-/

namespace Png.Oracle.Zlib

/-- A return code of zlib's `inflate`, `inflateInit2` and `inflateReset2` (`zlib.h`). -/
inductive Code where
  /-- `Z_OK`: progress was made. -/
  | ok
  /-- `Z_STREAM_END`: the end of the stream, its check value included, was read. -/
  | streamEnd
  /-- `Z_NEED_DICT`: the stream asks for a preset dictionary. -/
  | needDict
  /-- `Z_ERRNO`: zlib's file error; here, the stored reference's own limit. -/
  | errno
  /-- `Z_STREAM_ERROR`: the stream structure is inconsistent. -/
  | streamError
  /-- `Z_DATA_ERROR`: the input is not a valid zlib stream. -/
  | dataError
  /-- `Z_MEM_ERROR`: an allocation failed. -/
  | memError
  /-- `Z_BUF_ERROR`: no progress was possible. -/
  | bufError
  /-- `Z_VERSION_ERROR`: the library is incompatible with the header it was built with. -/
  | versionError
  deriving DecidableEq, Repr

/-- The C value of a return code (`zlib.h`: `Z_OK` is 0, the errors are negative). -/
def Code.toInt : Code → Int
  | .ok => 0
  | .streamEnd => 1
  | .needDict => 2
  | .errno => -1
  | .streamError => -2
  | .dataError => -3
  | .memError => -4
  | .bufError => -5
  | .versionError => -6

/-- What one `inflate` call did, as the caller reads it from the `z_stream` afterwards. -/
structure Step where
  /-- The return code. -/
  code : Code
  /-- The bytes of input consumed: `avail_in` decreased by this much. -/
  used : Nat
  /-- The bytes written to the output window (no more than its room). -/
  out : ByteArray
  /-- `z_stream.msg` after the call. -/
  msg : Option String

/-- An incremental inflate, as libpng drives zlib's: a stream state, its creation, its reset,
and one call of `inflate(strm, Z_SYNC_FLUSH)`. -/
structure Impl where
  /-- The stream's state (zlib's `z_stream` and its `inflate_state`). -/
  State : Type
  /-- A stream as `inflateInit2(strm, 0)` creates it. -/
  init : State
  /-- `inflateReset2(strm, 0)`: the stream starts again. -/
  reset : State → State
  /-- One `inflate(strm, Z_SYNC_FLUSH)` call with this input and this much output room. -/
  inflate : State → ByteArray → Nat → Step × State

namespace Stored

/-- zlib's `adler32(adler, buf, len)`: the Adler-32 running sum `adler` continued over `buf`. -/
def adler32 (adler : UInt32) (buf : ByteArray) : UInt32 := Id.run do
  let mut a := adler &&& 0xffff
  let mut b := adler >>> 16
  for x in buf do
    a := (a + x.toUInt32) % 65521
    b := (b + a) % 65521
  return (b <<< 16) ||| a

/-- zlib's `ZSWAP32`: the four bytes of a 32-bit word in the opposite order. -/
def swap32 (q : UInt32) : UInt32 :=
  (q >>> 24) ||| ((q >>> 8) &&& (0xff00 : UInt32)) ||| ((q &&& (0xff00 : UInt32)) <<< 8) |||
    (q <<< 24)

/-- Where the reference is in the stream: the `inflate_mode`s of zlib's `inflate.c` that a
stream of stored blocks passes through, and `unsupported`, where a compressed block stopped it. -/
inductive Mode where
  /-- `HEAD`: reading the two-byte zlib header. -/
  | head
  /-- `DICTID`: reading the dictionary's Adler-32. -/
  | dictid
  /-- `DICT`: waiting for a dictionary that is never set. -/
  | dict
  /-- `TYPE`: reading a block header, or done with the blocks. -/
  | type
  /-- `STORED`: reading a stored block's `LEN` and `NLEN`. -/
  | stored
  /-- `COPY`: copying a stored block's bytes. -/
  | copy
  /-- `CHECK`: reading the Adler-32 trailer. -/
  | check
  /-- `DONE`: the stream has ended. -/
  | done
  /-- `BAD`: the stream had an error. -/
  | bad
  /-- A compressed block was found; this reference does not decode it. -/
  | unsupported
  deriving DecidableEq, Repr

/-- The bits a mode reads into the bit buffer before it acts (its `NEEDBITS`): two bytes of
header, the 3-bit block header, the four-byte `LEN`/`NLEN`, dictionary id and trailer. -/
def Mode.need (m : Mode) (last : Bool) : Nat :=
  match m with
  | .head => 16
  | .dictid | .stored | .check => 32
  | .type => if last then 0 else 3
  | _ => 0

/-- An order on the modes the loop moves between without reading or writing a byte. -/
def Mode.rank : Mode → Nat
  | .copy => 2
  | .type => 1
  | _ => 0

/-- The reference's stream: the fields of zlib's `inflate_state` it uses, and `z_stream.msg`. -/
structure State where
  /-- The current mode. -/
  mode : Mode
  /-- `last`: the block being read is the last (`BFINAL`). -/
  last : Bool
  /-- `hold`: the bit buffer, bits read but not yet used, least significant first. -/
  hold : UInt32
  /-- `bits`: how many bits `hold` holds. -/
  bits : Nat
  /-- `length`: the bytes of the current stored block still to copy. -/
  length : Nat
  /-- `check`: the Adler-32 of the output so far. -/
  check : UInt32
  /-- `z_stream.msg`: the message of the error, if any. -/
  msg : Option String

/-- A new stream: `inflateInit2(strm, 0)`, or `inflateReset2(strm, 0)` on an old one. -/
def init : State :=
  { mode := .head, last := false, hold := 0, bits := 0, length := 0, check := 1, msg := none }

/-- The `BAD` mode, with zlib's message. -/
def State.bad (s : State) (msg : String) : State := { s with mode := .bad, msg := some msg }

/-- `inf_leave`: the call ends with `ret`, having consumed `next` bytes and written `out`; a call
that would return `Z_OK` having done neither returns `Z_BUF_ERROR`. -/
def leave (ret : Code) (s : State) (next : Nat) (out : ByteArray) : Step × State :=
  let ret := if ret == .ok && next == 0 && out.size == 0 then .bufError else ret
  ({ code := ret, used := next, out := out, msg := s.msg }, s)

/-- The loop of `inflate`: the stream `s` with `input` read up to `next` and `out` written, of
`room` bytes of output room. -/
def loop (input : ByteArray) (room : Nat) (s : State) (next : Nat) (out : ByteArray) :
    Step × State :=
  if hb : s.bits < s.mode.need s.last then
    -- `NEEDBITS`: a byte more into `hold`, or leave if the input is used up.
    if hn : next < input.size then
      loop input room
        { s with hold := s.hold + (input[next].toUInt32 <<< s.bits.toUInt32),
                 bits := s.bits + 8 } (next + 1) out
    else leave .ok s next out
  else
    match hm : s.mode with
    | .head =>
      if ((s.hold &&& 0xff) <<< 8 ||| (s.hold >>> 8)) % 31 != 0 then
        leave .dataError (s.bad "incorrect header check") next out
      else if s.hold &&& 0x0f != 8 then
        leave .dataError (s.bad "unknown compression method") next out
      else
        -- `DROPBITS(4)`: `hold` is `CINFO` and `FLG` now, and `len` the window's bits.
        let hold := s.hold >>> 4
        let len := (hold &&& 0x0f) + 8
        if len > 15 then
          leave .dataError (s.bad "invalid window size") next out
        else
          loop input room
            { s with mode := if hold &&& 0x200 != 0 then .dictid else .type, check := 1,
                     hold := 0, bits := 0 } next out
    | .dictid =>
      loop input room { s with mode := .dict, check := swap32 s.hold, hold := 0, bits := 0 }
        next out
    | .dict => (⟨.needDict, next, out, s.msg⟩, s)
    | .type =>
      if hl : s.last then
        -- `BYTEBITS`, then the trailer.
        loop input room
          { s with mode := .check, hold := s.hold >>> (s.bits % 8).toUInt32,
                   bits := s.bits - s.bits % 8 } next out
      else
        let last := s.hold &&& 1 == 1
        let btype := (s.hold >>> 1) &&& 3
        let s := { s with last := last, hold := s.hold >>> 3, bits := s.bits - 3 }
        if btype == 0 then
          -- `DROPBITS(3)` and `STORED`'s `BYTEBITS`.
          loop input room
            { s with mode := .stored, hold := s.hold >>> (s.bits % 8).toUInt32,
                     bits := s.bits - s.bits % 8 } next out
        else if btype == 3 then
          leave .dataError (s.bad "invalid block type") next out
        else
          leave .errno
            { s with mode := .unsupported,
                     msg := some "compressed block: not supported by the reference" } next out
    | .stored =>
      if s.hold &&& (0xffff : UInt32) != (s.hold >>> 16) ^^^ (0xffff : UInt32) then
        leave .dataError (s.bad "invalid stored block lengths") next out
      else
        loop input room
          { s with mode := .copy, length := (s.hold &&& 0xffff).toNat, hold := 0, bits := 0 }
          next out
    | .copy =>
      if s.length != 0 then
        let copy := min (min s.length (input.size - next)) (room - out.size)
        if hc : copy = 0 then leave .ok s next out
        else
          let bytes := input.extract next (next + copy)
          loop input room
            { s with length := s.length - copy, check := adler32 s.check bytes } (next + copy)
            (out ++ bytes)
      else loop input room { s with mode := .type } next out
    | .check =>
      if swap32 s.hold != s.check then
        leave .dataError (s.bad "incorrect data check") next out
      else loop input room { s with mode := .done, hold := 0, bits := 0 } next out
    | .done => leave .streamEnd s next out
    | .bad => leave .dataError s next out
    | .unsupported => leave .errno s next out
termination_by (input.size - next) * 512 + s.bits * 8 + s.mode.rank
decreasing_by
  all_goals simp_all [Mode.need, Mode.rank]
  all_goals try split
  all_goals omega

/-- One `inflate(strm, Z_SYNC_FLUSH)` call of the stored reference: this input, this much
output room. -/
def inflate (s : State) (input : ByteArray) (room : Nat) : Step × State :=
  loop input room s 0 ByteArray.empty

end Stored

/-- The reference inflate for zlib streams of stored blocks only, call by call as zlib 1.2.13
does it; a compressed block is `Code.errno`. -/
def stored : Impl where
  State := Stored.State
  init := Stored.init
  reset := fun _ => Stored.init
  inflate := Stored.inflate

end Png.Oracle.Zlib
