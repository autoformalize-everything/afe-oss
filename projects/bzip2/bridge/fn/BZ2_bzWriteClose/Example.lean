import fn.BZ2_bzWriteClose.Stack
import fn.BZ2_bzWriteClose64.Example

/-! The five-argument call closes the same one-byte stream used by close64's example.
The two omitted high-counter arguments are null (`bzlib.c:1015-1017`). -/

namespace Bzip2.Bridge.Fn.BZ2_bzWriteClose.Example

open Bzip2.Bridge
open Bzip2.Oracle.Stdio (File Code writeClose)
open BZ2_bzWriteClose64.Example (env slot prepare word released)

def close (stack b : Nat) (m : Mem) : Except Stop (Unit × Mem) :=
  (lifted (env stack) 100 (slot 0) (.mem b 0) (0 : BitVec 32) (slot 4) (slot 12)).run m

/-- Compare the error code, the two low counters and the file with the Oracle. The words
next to the low counters, where close64's example puts the high halves, stay undefined.
After an I/O error, abandon with null pointers as `BZ2_bzclose` does (`bzlib.c:1527`). -/
def checkClose (F : File) (code : Code) : Bool :=
  (prepare F).any fun (b, m, h) =>
    let r := writeClose (some h) false { live := 5 }
    match close 5312 b m, r.value with
    | .ok (_, after), some (inLo, outLo) =>
      r.code == some code && word after 0 == some (BitVec.ofInt 32 code.value) &&
      word after 4 == some inLo.toBitVec && word after 12 == some outLo.toBitVec &&
      word after 8 == none && word after 16 == none &&
      (Stdio.Model.find after (Stdio.Model.stream 1)).map (·.2.2.2) == r.file &&
      if code == .ok then r.handle.isNone && released b after
      else
        r.handle.isSome && (List.range 5).all (fun i => after[b + i]!.live) &&
          match (lifted (env 5312) 40 .null (.mem b 0) (1 : BitVec 32) .null .null).run after with
          | .ok (_, last) => released b last
          | _ => false
    | _, _ => false

#guard checkClose {} .ok
#guard checkClose { script := [.fail 3] } .ioError
#guard checkClose { script := [.ok, .fail 0] } .ioError

#guard (prepare {}).any fun (b, m, _) =>
  match close 5296 b m with
  | .error .stack => true
  | _ => false

end Bzip2.Bridge.Fn.BZ2_bzWriteClose.Example
