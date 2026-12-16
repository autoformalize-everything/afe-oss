import Bzip2.Oracle.Compress.MainSort
import Bzip2.Ffi.Unit.Bytes

/-!
The Oracle function of `mainGtU` (`blocksort.c:345-469`), `Bzip2.Oracle.Compress.MainSort.gt`, for
`trial/difffuzz/mainGtU.c`, which compares it with its Rocq copy (`rocqspec/theories/Gt.v`,
extracted to OCaml).

`gt` is private to `Bzip2.Oracle.Compress.MainSort`, and Lean 4.36 has no `open private` of its
own. Batteries' `open private`, which the Lean proofs use
(`proofs/Bzip2/Proofs/Compress/MainSort/Gt.lean`), cannot be used here: importing it makes this
module's initializer call `lean_initialize` (Lean's elaborator) and Batteries' initializer, and
`build.sh` links neither. So `oracleGt` reaches `gt` through the symbol Lean compiles it to, in the
Oracle's library: `gt`'s `___boxed` form
(`.lake/build/ir/Bzip2/Oracle/Compress/MainSort.c`). That form takes every argument owned, as a
call of an `@[extern]` function passes them (`gt` itself borrows `block` and `quadrant`). Its
type is `gt`'s (`MainSort.lean:27-28`). If the name were wrong, linking would fail; if the type
were wrong, the harness's first check would fail at once.
-/

namespace Bzip2.DiffFuzz.mainGtU

open Bzip2.Ffi.Unit

/-- `Bzip2.Oracle.Compress.MainSort.gt` (private), by its compiled symbol (one string: the `\`
at the end of the line and the indentation after it are not part of it). -/
@[extern "lp_bzip2___private_Bzip2_Oracle_Compress_MainSort_0__\
  Bzip2_Oracle_Compress_MainSort_gt___boxed"]
opaque oracleGt (block : ByteArray) (quadrant : Array Nat) (n a b : Nat) (budget : Int) :
    Bool × Int

/-- `gt block quadrant n a b budget`, with `quadrant` as 32-bit little-endian words and `budget`
an `Int32` in two's complement. The result is three words: the answer (1 for `true`), then the
budget `gt` returns, as an `Int64` in two's complement, low word first. The budget is within
`budget - (n / 8 + 2) .. budget`, so the `Int64` is exact. It goes through `Int64` and `UInt64`,
not `% 2 ^ 64`, to keep clear of GMP numbers (`Bytes.ofInts`). -/
@[export bzip2_difffuzz_lean_gt]
def gtWords (block quadrant : ByteArray) (n a b budget : UInt32) : ByteArray :=
  let r := oracleGt block (Bytes.words quadrant) n.toNat a.toNat b.toNat budget.toInt32.toInt
  let left := r.2.toInt64.toUInt64
  Bytes.ofNats #[if r.1 then 1 else 0, (left &&& 0xffffffff).toNat, (left >>> 32).toNat]

end Bzip2.DiffFuzz.mainGtU
