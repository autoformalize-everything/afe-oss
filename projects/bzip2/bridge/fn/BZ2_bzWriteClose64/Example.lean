import fn.BZ2_bzWriteClose64.Stack
import Bzip2.Bridge.Lifted.Library
import fn.BZ2_bzWriteOpen.Example

/-! Run the linked library on a one-byte input. Closing it finishes a nonempty block,
which exercises the full compressor stack. -/

namespace Bzip2.Bridge.Fn.BZ2_bzWriteClose64.Example

open Bzip2.Bridge
open Bzip2.Bridge.Stdio
open Bzip2.Oracle.Stdio (File Handle Code Counts writeOpen write writeClose64)

def env (stack : Nat) : Env :=
  Library.link { BZ2_bzWriteOpen.Example.base [] with stack } (10 ^ 9)

def slot (offset : Nat) : Ptr := .mem (Model.base + 5) offset

/-- One object for the error slot and four counters, followed by the input byte. -/
def start (F : File) : Mem :=
  Meets.start { stdout := F }
    |>.push { bytes := Array.replicate 20 .undef, kind := .heap }
    |>.push { bytes := #[.val 65], kind := .heap }

def prepare (F : File) : Option (Nat × Mem × Handle) := do
  let E := env 5312
  let .ok (.ptr (.mem b 0), m) := (E.call "BZ2_bzWriteOpen" [.ptr .null, .ptr (Model.stream 1),
    .int 32 (1 : BitVec 32), .int 32 (0 : BitVec 32), .int 32 (0 : BitVec 32)]).run (start F)
    | none
  let .ok (.void, m) := (E.call "BZ2_bzWrite" [.ptr .null, .ptr (.mem b 0),
    .ptr (.mem (Model.base + 6) 0), .int 32 (1 : BitVec 32)]).run m | none
  let h := (writeOpen (some { F with std := true }) 1 0 0 {}).handle
  let h ← (write h (some "A".toUTF8) 1 {}).handle
  return (b, m, h)

def close (stack b : Nat) (m : Mem) : Except Stop (Unit × Mem) :=
  (lifted (env stack) 100 (slot 0) (.mem b 0) (0 : BitVec 32)
    (slot 4) (slot 8) (slot 12) (slot 16)).run m

def word (m : Mem) (off : Nat) : Option (BitVec 32) :=
  m[Model.base + 5]?.bind fun o => decode 32 (readBytes o.bytes off 4)

def counters (m : Mem) (c : Counts) : Bool :=
  word m 4 == some c.inLo.toBitVec && word m 8 == some c.inHi.toBitVec &&
    word m 12 == some c.outLo.toBitVec && word m 16 == some c.outHi.toBitVec

def released (b : Nat) (m : Mem) : Bool :=
  (List.range (m.size - b)).all fun i => !m[b + i]!.live

/-- Compare the file, error code and all counters with the Oracle. On an I/O error
retry with abandon and all optional pointers null, as permitted by bzlib.c:1037-1046. -/
def checkClose (F : File) (code : Code) : Bool :=
  (prepare F).any fun (b, m, h) =>
    let r := writeClose64 (some h) false { live := 5 }
    match close 5312 b m, r.value with
    | .ok (_, after), some c =>
      Mem.stackUse m == 0 && (env 5312).stack == 5312 &&
      r.code == some code && word after 0 == some (BitVec.ofInt 32 code.value) &&
      counters after c && (Model.find after (Model.stream 1)).map (·.2.2.2) == r.file &&
      if code == .ok then r.handle.isNone && released b after
      else
        r.handle.isSome && (List.range 5).all (fun i => after[b + i]!.live) &&
          match (lifted (env 0) 40 .null (.mem b 0) (1 : BitVec 32)
              .null .null .null .null).run after with
          | .ok (_, last) => released b last
          | _ => false
    | _, _ => false

#guard checkClose {} .ok
#guard (prepare {}).any fun (b, m, _) =>
  match close 5296 b m with
  | .error .stack => true
  | _ => false

-- A short write and a failed flush, each followed by an abandoning close.
#guard checkClose { script := [.fail 3] } .ioError
#guard checkClose { script := [.ok, .fail 0] } .ioError

end Bzip2.Bridge.Fn.BZ2_bzWriteClose64.Example
