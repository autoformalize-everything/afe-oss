import Bzip2.Bridge.Stdio

/-!
# What `myfeof` does (`bzlib.c:906-912`)

`myfeof` asks whether the input is at its end: it reads a character and puts it back. It is
specified against `Bzip2.Oracle.Stdio.File.atEof`, given what the contract for C's stdio
(`Bzip2/Bridge/Stdio.lean`) says of `fgetc` and `ungetc`.
-/

namespace Bzip2.Bridge.Fn.myfeof

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Region Contract)
open Bzip2.Oracle.Stdio (File)

/-- What `myfeof` needs of the C library: the contract's clauses for its two calls. -/
def Callees (E : Env) (L : Lib) : Prop :=
  L.Fgetc (fun args => callExt E "fgetc" args) ∧
    L.Ungetc (fun args => callExt E "fgetc" args) (fun args => callExt E "ungetc" args)

/-- The contract gives it. -/
theorem Callees.of_contract {E : Env} {L : Lib} (h : Contract E L) : Callees E L :=
  ⟨h.fgetc, h.ungetc⟩

/-- The result is whether the file is at its end, the stream holds the file the oracle leaves,
and nothing else changes: no byte outside the C library's footprint and no other stream. -/
def Post (L : Lib) (f : Ptr) (F : File) (m : Mem) (r : BitVec 8) (m' : Mem) : Prop :=
  r = (if F.atEof.1 then 1 else 0) ∧ L.Holds .read f F.atEof.2 m' ∧
    L.Step Region.none m m' ∧ L.Others f m m'

/-- What a caller may assume of `E.call "myfeof"`: on a stream open for reading that holds `F`,
from a memory with room for its stack objects (`StackRoom E m 0`: it has none), it does what
`File.atEof` does. `BZ2_bzRead`, its only caller, calls it with `bzf->handle` (`bzlib.c:1192`,
`bzlib.c:1207`). -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ L : Lib, Callees E L → ∀ (f : Ptr) (F : File) (m : Mem), StackRoom E m 0 →
    L.Holds .read f F m → F.closed = false →
    ∃ (r : BitVec 8) (m' : Mem), (call [.ptr f]).run m = .ok (.int 8 r, m') ∧ Post L f F m r m'

/-- `myfeof` does not close the file, so the next call may be made on it. -/
theorem atEof_closed (F : File) : F.atEof.2.closed = F.closed := by
  unfold File.atEof File.fgetc File.ungetc
  split_ifs <;> dsimp only
  split_ifs <;> rfl

end Bzip2.Bridge.Fn.myfeof
