import fn.BZ2_bzWriteClose.Lifted
import fn.BZ2_bzWriteClose64.Spec
import Bzip2.Bridge.Proofs.Ops

/-! The five-argument close delegates to the seven-argument close with null high counters.
The Oracle makes the same projection (`bzlib.c:1015-1017`). -/

namespace Bzip2.Bridge.Fn.BZ2_bzWriteClose

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib)
open Bzip2.Oracle.Stdio (writeClose)

abbrev Args := BZ2_bzWriteClose64.Args

/-- Supply the two null high-counter pointers from bzlib.c:1015-1017. -/
def wide (x : Args) : BZ2_bzWriteClose64.Args :=
  { x with d := { x.d with ih := none, oh := none } }

def vals (x : Args) : List Val :=
  [.ptr (BZ2_bzWriteOpen.errPtr x.err), .ptr x.ptr, .int 32 x.abandon,
    .ptr (BZ2_bzWriteOpen.errPtr x.d.il), .ptr (BZ2_bzWriteOpen.errPtr x.d.ol)]

/-- The full callee postcondition, with the Oracle's two low totals exposed. -/
def Post (E : Env) (Lb : Lib) (m : Mem) (x : Args)
    (r : Bzip2.Oracle.Stdio.Reply (Option (UInt32 × UInt32))) (m' : Mem) : Prop :=
  ∃ q, BZ2_bzWriteClose64.Post E Lb m (wide x) q m' ∧
    r = q.map (·.map fun c => (c.inLo, c.outLo))

/-- What a caller may assume of the five-argument close. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ Lb : Lib, BZ2_bzWriteClose64.Callees E Lb → ∀ (m : Mem) (x : Args),
    StackRoom E m 5312 → BZ2_bzWriteClose64.Pre E Lb m (wide x) →
    ∃ m', (call (vals x)).run m = .ok (.void, m') ∧
      Post E Lb m x (writeClose x.handle (x.abandon != 0) x.alloc) m'

end Bzip2.Bridge.Fn.BZ2_bzWriteClose
