import Png.Oracle.Zlib

/-!
# Unit tests of `Png.Oracle.Zlib`

zlib's return codes, the Adler-32, and the stored-block reference `stored` call by call. The
expected values of `stored` are what zlib 1.2.13's `inflate(strm, Z_SYNC_FLUSH)` gave on a stream
made by `inflateInit2(strm, 0)` for the same calls (return code, bytes consumed, bytes written,
`z_stream.msg`), measured with a C program; the compressed block is the exception, where the
reference stops by design.
-/

namespace Png.Test.OracleZlib

open Png.Oracle.Zlib

/-- What `stored` does on `d` fed in calls `(chunk, room)`: each call is given the input not
consumed yet plus `chunk` more bytes, and `room` bytes of output room. Each call gives its code,
the bytes it consumed, the bytes it wrote and the message. -/
def calls (d : ByteArray) (cs : List (Nat × Nat)) : List (Int × Nat × List UInt8 × String) :=
  (cs.foldl (fun (acc, st, pos, fin) (chunk, room) =>
      let fin := min d.size (fin + chunk)
      let (r, st) := stored.inflate st (d.extract pos fin) room
      (acc ++ [(r.code.toInt, r.used, r.out.toList, r.msg.getD "-")], st, pos + r.used, fin))
    (([] : List (Int × Nat × List UInt8 × String)), stored.init, 0, 0)).1

/-- A zlib stream of one stored block, six bytes of data, and its Adler-32. -/
def z : ByteArray := ⟨#[120, 1, 1, 6, 0, 249, 255, 0, 16, 32, 0, 48, 64, 1, 118, 0, 161]⟩

-- zlib's values of the codes (`zlib.h`).
#guard [Code.ok, .streamEnd, .needDict, .errno, .streamError, .dataError, .memError, .bufError,
  .versionError].map Code.toInt == [0, 1, 2, -1, -2, -3, -4, -5, -6]

-- The Adler-32 of "Wikipedia" (RFC 1950's sum), of nothing, and of `z`'s data (its trailer).
#guard Stored.adler32 1 "Wikipedia".toUTF8 == 0x11E60398
#guard Stored.adler32 1 .empty == 1
#guard Stored.adler32 1 ⟨#[0, 16, 32, 0, 48, 64]⟩ == 0x017600a1
#guard Stored.swap32 0x11223344 == 0x44332211

-- Byte by byte: every byte is consumed by its own call, the data comes out as it arrives, and
-- the call that reads the last byte of the trailer ends the stream.
#guard calls z (List.replicate 17 (1, 100)) ==
  (List.replicate 7 (0, 1, [], "-")) ++ [(0, 1, [0], "-"), (0, 1, [16], "-"), (0, 1, [32], "-"),
    (0, 1, [0], "-"), (0, 1, [48], "-"), (0, 1, [64], "-")] ++ (List.replicate 3 (0, 1, [], "-")) ++
    [(1, 1, [], "-")]

-- No room: the headers are read all the same; a call that can then do nothing is `Z_BUF_ERROR`.
#guard calls z [(17, 0), (17, 0), (17, 100)] ==
  [(0, 7, [], "-"), (-5, 0, [], "-"), (1, 10, [0, 16, 32, 0, 48, 64], "-")]

-- An empty stored block that is not the last, then the last one.
#guard calls ⟨#[120, 1, 0, 0, 0, 255, 255, 1, 2, 0, 253, 255, 7, 9, 0, 25, 0, 17]⟩ [(100, 100)] ==
  [(1, 18, [7, 9], "-")]

-- `BTYPE` 11 is zlib's error; `CM` 9 (with a header check that holds) too.
#guard calls ⟨#[120, 1, 7, 0, 0]⟩ [(100, 100)] == [(-3, 3, [], "invalid block type")]
#guard calls ⟨#[0x79, 0x18, 1, 0, 0, 255, 255]⟩ [(100, 100)] ==
  [(-3, 2, [], "unknown compression method")]

-- A window of 256 bytes (`CINFO` 0) is accepted.
#guard calls ⟨#[0x08, 0x1d, 1, 0, 0, 255, 255, 0, 0, 0, 1]⟩ [(100, 100)] == [(1, 11, [], "-")]

-- A first byte alone is consumed (zlib keeps it in its bit buffer): `Z_OK`, not `Z_BUF_ERROR`.
#guard calls ⟨#[0x78]⟩ [(100, 100)] == [(0, 1, [], "-")]

-- After the end, after an error and at `FDICT`, every call returns the same, consuming nothing.
#guard calls z [(100, 100), (100, 100)] == [(1, 17, [0, 16, 32, 0, 48, 64], "-"), (1, 0, [], "-")]
#guard calls ⟨#[0x78, 0x00, 1, 0, 0, 255, 255]⟩ [(100, 100), (100, 100)] ==
  [(-3, 2, [], "incorrect header check"), (-3, 0, [], "incorrect header check")]
#guard calls ⟨#[0x78, 0x20, 0, 0, 0, 0, 0]⟩ [(100, 100), (100, 100)] ==
  [(2, 6, [], "-"), (2, 0, [], "-")]

-- A compressed block (`BTYPE` 01) is the reference's limit: `Z_ERRNO` once its header byte is
-- read, and on every call after. (zlib itself goes on: it returns `Z_OK` having consumed all
-- five bytes.)
#guard calls ⟨#[120, 1, 3, 0, 0]⟩ [(100, 100), (100, 100)] ==
  [(-1, 3, [], "compressed block: not supported by the reference"),
    (-1, 0, [], "compressed block: not supported by the reference")]

-- `reset` clears the message and starts a new stream.
#guard
  let s := (stored.inflate stored.init ⟨#[0x78, 0x00]⟩ 100).2
  let r := (stored.inflate (stored.reset s) z 100).1
  r.code == .streamEnd && r.msg == none && r.out.size == 6

end Png.Test.OracleZlib
