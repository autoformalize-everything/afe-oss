import fn.BZ2_bzlibVersion.Lifted
import Bzip2.Bridge.Proofs.Ops
import Bzip2.Bridge.Lifted.Globals

/-!
# `BZ2_bzlibVersion`, lifted from C, returns the address of `BZ_VERSION`

`Bzip2.Bridge.Fn.BZ2_bzlibVersion.lifted` is `BZ2_bzlibVersion` (`bzlib.c:1369-1372`) as
`bridge/tools/lift_llvm.py` lifts it from Clang's LLVM IR. The C is `return BZ_VERSION;`
(`bzlib.c:1371`), and `BZ_VERSION` (`bzlib_private.h:39`) is the string literal
`"1.0.8, 13-Jul-2019"`. The IR is one block, `bb`, that returns the constant
`getelementptr inbounds ([19 x i8], [19 x i8]* @.str.5, i64 0, i64 0)`: the address of byte 0 of
the literal's 19-byte global. The lifter translates a constant `getelementptr` into a global only
when its offset is 0, as here, and then as the global's address, so the lifted block is
`pure (.ret (E.glob "bzlib.c:.str.5"))`: no memory access, no arithmetic, no call.

* `bzlibVersion_returns`: in any `Env`, from any memory, with one block of fuel or more, the run
  returns `E.glob "bzlib.c:.str.5"` and leaves the memory as it was. So there is no undefined
  behaviour and the function returns, whatever the `Env` and the memory.
* `bzlibVersion_safe` (L1): the statement `bridge/AGENTS.md` gives for L1, from it.
* `bzlibVersion_version`: what the result points at. With the library's globals laid out as the
  differential test of the linked library lays them out (`bridge/tests/RunLibrary.lean`:
  `globalAddr Globals.all ext`), the result is byte 0 of an object that, in the memory the
  globals start as (`globalMem Globals.all ext`), is `versionObj`: a live, read-only global
  holding the 18 characters of `BZ_VERSION` and a NUL. Its proof checks
  `cString "1.0.8, 13-Jul-2019"` byte by byte against the initializer the lifter took from the
  IR (`Bzip2.Bridge.Globals.bzlib__str_5`).

`Spec.lean` says what a caller may assume of `E.call "BZ2_bzlibVersion"`.

L1 is this function's highest level: no Oracle function corresponds to it
(`trial/oracle-map.tsv`), so there is no L2 statement to prove.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzlibVersion

open Bzip2.Bridge

/-- **The run.** In any `Env`, from any memory `m`, with one block of fuel or more (the function
is one block): no undefined behaviour, the function returns the address `E` gives
`BZ_VERSION`'s literal, and the memory is `m`, unchanged. -/
theorem bzlibVersion_returns (E : Env) (m : Mem) (_hstack : StackRoom E m 0) (fuel : Nat) :
    (lifted E (fuel + 1)).run m = .ok (E.glob "bzlib.c:.str.5", m) := by
  simp only [lifted, run_step_succ, step, bb, run_pure]

/-- **L1, safe**, in the form `bridge/AGENTS.md` gives: no undefined behaviour, and the function
returns, in any `Env` and from any memory, with `k = 1` block of fuel and any more. -/
theorem bzlibVersion_safe (E : Env) (m : Mem) (hstack : StackRoom E m 0) :
    ∃ k, ∀ fuel, ∃ r m', (lifted E (fuel + k)).run m = .ok (r, m') :=
  ⟨1, fun fuel => ⟨_, _, bzlibVersion_returns E m hstack fuel⟩⟩

/-! ## What the result points at -/

/-- The bytes C stores for an ASCII string literal `s`: each character's code, one byte each,
then the NUL. (A character past ASCII would take more than one byte; `BZ_VERSION` has none.) -/
def cString (s : String) : List Byte :=
  (s.toList.map fun c => .val (BitVec.ofNat 8 c.toNat)) ++ [.val 0]

/-- The object holding `BZ_VERSION` (`bzlib_private.h:39`) when the library's memory starts: a
live, read-only global of 19 bytes, the 18 characters of `"1.0.8, 13-Jul-2019"` and the NUL. -/
def versionObj : Obj where
  bytes := (cString "1.0.8, 13-Jul-2019").toArray
  kind := .global
  live := true
  writable := false

/-- In the library's layout of the globals, `BZ_VERSION`'s literal is object 30 (the 31st global
of `Globals.all`), at byte 0, whatever the addresses `ext` of the C library's own globals. -/
theorem globalAddr_version (ext : String → Ptr) :
    globalAddr Globals.all ext "bzlib.c:.str.5" = .mem 30 0 := rfl

/-- Object 30 of the memory the library's globals start as is `versionObj`. -/
theorem globalMem_version (ext : String → Ptr) :
    (globalMem Globals.all ext)[30]? = some versionObj := rfl

/-- **What the result points at.** With the library's globals at the addresses the differential
test gives them (`bridge/tests/RunLibrary.lean`: `globalAddr Globals.all ext`, for any addresses
`ext` of the C library's own globals), from any memory `m`, the run returns byte 0 of an object
`b` and leaves `m` unchanged, and object `b` of the memory the globals start as
(`globalMem Globals.all ext`) is `versionObj`: `BZ_VERSION`'s 18 characters and its NUL, live
and read-only. -/
theorem bzlibVersion_version (E : Env) (ext : String → Ptr)
    (hglob : E.glob = globalAddr Globals.all ext) (m : Mem) (hstack : StackRoom E m 0)
    (fuel : Nat) :
    ∃ b, (lifted E (fuel + 1)).run m = .ok (.mem b 0, m) ∧
      (globalMem Globals.all ext)[b]? = some versionObj :=
  ⟨30, by rw [bzlibVersion_returns E m hstack, hglob, globalAddr_version],
    globalMem_version ext⟩

end Bzip2.Bridge.Fn.BZ2_bzlibVersion
