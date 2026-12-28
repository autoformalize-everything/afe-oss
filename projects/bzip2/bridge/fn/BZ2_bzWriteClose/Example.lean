import fn.BZ2_bzWriteClose.Stack
import fn.BZ2_bzWriteClose64.Example

/-! The five-argument call closes the same one-byte stream used by close64's example.
The two omitted high-counter arguments are null (`bzlib.c:1015-1017`). -/

namespace Bzip2.Bridge.Fn.BZ2_bzWriteClose.Example

open Bzip2.Bridge

def close (stack b : Nat) (m : Mem) : Except Stop (Unit × Mem) :=
  (lifted (BZ2_bzWriteClose64.Example.env stack) 100
    (BZ2_bzWriteClose64.Example.slot 0) (.mem b 0) (0 : BitVec 32)
    (BZ2_bzWriteClose64.Example.slot 4)
    (BZ2_bzWriteClose64.Example.slot 12)).run m

#guard (BZ2_bzWriteClose64.Example.prepare {}).any fun (b, m, _) =>
  match close 5312 b m with
  | .ok (_, after) => BZ2_bzWriteClose64.Example.released b after
  | _ => false

#guard (BZ2_bzWriteClose64.Example.prepare {}).any fun (b, m, _) =>
  match close 5296 b m with
  | .error .stack => true
  | _ => false

end Bzip2.Bridge.Fn.BZ2_bzWriteClose.Example
