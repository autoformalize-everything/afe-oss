import fn.bzopen_or_bzdopen.Spec
import fn.BZ2_bzopen.Lifted

/-! The public two-argument wrapper uses the same file model as its four-argument callee. -/

namespace Bzip2.Bridge.Fn.BZ2_bzopen

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib)
open Bzip2.Bridge.Fn.bzopen_or_bzdopen (Pre Post text)
open Bzip2.Oracle.Stdio (Host bzopen)
open Bzip2.Oracle.Stream (Alloc)

/-- The arguments of `BZ2_bzopen`, including the host and allocator used by the Oracle. -/
structure Args where
  pathPtr : Ptr
  path : Option (List (BitVec 8))
  modePtr : Ptr
  mode : Option (List (BitVec 8))
  host : Host
  alloc : Alloc

namespace Args

def inner (a : Args) : bzopen_or_bzdopen.Args where
  pathPtr := a.pathPtr
  path := a.path
  fd := BitVec.ofInt 32 (-1)
  modePtr := a.modePtr
  mode := a.mode
  openMode := 0
  host := a.host
  alloc := a.alloc

def vals (a : Args) : List Val := [.ptr a.pathPtr, .ptr a.modePtr]

end Args

/-- The contract offered to callers of the public wrapper for mode strings of length at most
`n`. The postcondition describes the Oracle's answer and the caller's memory. -/
def Spec (n : Nat) (E : Env) (call : List Val → M Val) : Prop :=
  ∀ (L : Lib) (ok : Mem → Nat → Bool) (place : Mem → Nat → Nat),
    bzopen_or_bzdopen.Callees E L →
    BZ2_bzWriteOpen.Heap E ok (fun m n => some (place m n)) →
    ∀ (m : Mem) (a : Args), (a.mode.getD []).length ≤ n → StackRoom E m 5040 →
      Pre E L ok place m a.inner →
      ∃ (p : Ptr) (m' : Mem), (call a.vals).run m = .ok (.ptr p, m') ∧
        Post E L m a.inner (bzopen a.host (a.path.map text) (a.mode.map text) a.alloc) p m'

end Bzip2.Bridge.Fn.BZ2_bzopen
