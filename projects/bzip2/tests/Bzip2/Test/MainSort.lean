import Batteries.Tactic.OpenPrivate
import Bzip2.Oracle.Compress.MainSort

/-!
Unit tests of the two sorts of small buckets in `Bzip2.Oracle.Compress.MainSort`: `simpleSort`,
for `mainSimpleSort` (`blocksort.c:484-555`), and `quickSort`, for `mainQSort3`
(`blocksort.c:620-717`): the rotation map and the work budget each leaves.

The expected values are what the C functions leave, not the oracle. They were printed by a scratch
program that `#include`s `upstream/blocksort.c`, defines `BZ2_bz__AssertH__fail`, is compiled with
`gcc`, and calls `mainSimpleSort` or `mainQSort3` on a 40-byte block followed by its first
`BZ_N_OVERSHOOT` bytes, with every entry of `quadrant` zero, and on the `ptr`, `lo`, `hi`, `d` and
`budget` of each test.

In the tests of `simpleSort` the block is 39 `a` and one `b`, so the rotations are in order by
their start, and the gaps are 4 and then 1.
-/

open private simpleSort quickSort from Bzip2.Oracle.Compress.MainSort

namespace Bzip2.Test.MainSort

/-- The working copy of a block: the block and its first 34 bytes again. -/
def overshoot (s : String) : ByteArray :=
  let b := s.toUTF8
  b ++ b.extract 0 34

/-- The quadrant values of a 40-byte block before any big bucket is done. -/
def quadrant : Array Nat := Array.replicate 74 0

/-- 39 `a` and one `b`. -/
def oneB : ByteArray := overshoot "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab"

/-- `aaaaaaaaab` four times: every rotation occurs four times. -/
def periodic : ByteArray := overshoot "aaaaaaaaabaaaaaaaaabaaaaaaaaabaaaaaaaaab"

/-- The rotation starts 39 down to 0. -/
def descending : Array Nat := (Array.range 40).reverse

/-! ### `simpleSort` -/

/- The budget does not run out. -/
#guard simpleSort #[6, 5, 4, 3, 2, 1, 0] oneB quadrant 40 0 6 0 100 ==
  (#[0, 1, 2, 3, 4, 5, 6], 70)

/- The budget runs out in the first insertion of a group (the gap 1, the place 1): the second and
third are still made. -/
#guard simpleSort #[6, 5, 4, 3, 2, 1, 0] oneB quadrant 40 0 6 0 8 ==
  (#[0, 1, 2, 3, 6, 5, 4], -10)

/- It runs out in the second insertion of a group (the gap 1, the place 2): the third is still
made. -/
#guard simpleSort #[5, 3, 1, 0, 4, 6, 2] oneB quadrant 40 0 6 0 13 ==
  (#[0, 1, 3, 4, 5, 6, 2], -9)

/- It runs out in the third insertion of a group (the gap 1, the place 3): the sort stops there,
with the places 4 to 6 as the gap 4 left them. -/
#guard simpleSort #[6, 5, 4, 3, 2, 1, 0] oneB quadrant 40 0 6 0 16 ==
  (#[0, 1, 2, 3, 6, 5, 4], -2)

/- It runs out in a group that `i > hi` ends early (the gap 4, the second of the places 4 and 5):
no check is made there, and the pass with the gap 1 makes one group before it stops. -/
#guard simpleSort #[5, 4, 3, 2, 1, 0] oneB quadrant 40 0 5 0 3 ==
  (#[0, 1, 2, 3, 5, 4], -13)

/-! ### `quickSort` -/

/- The budget does not run out. -/
#guard quickSort descending periodic quadrant 40 0 39 0 1000 ==
  (#[20, 30, 0, 10, 21, 1, 11, 31, 22, 2, 12, 32, 13, 23, 3, 33, 24, 34, 14, 4,
     15, 35, 5, 25, 6, 26, 16, 36, 7, 37, 17, 27, 38, 18, 8, 28, 39, 29, 9, 19], 727)

/- It runs out in the Shell sort of the places 32 to 35 (depth 1): the places 0 to 31 (depth 2), a
range still on the stack, are left as the partitions made them. -/
#guard quickSort descending periodic quadrant 40 0 39 0 30 ==
  (#[3, 2, 1, 0, 7, 6, 5, 4, 37, 36, 35, 34, 33, 32, 31, 30, 27, 26, 25, 24,
     23, 22, 21, 20, 17, 16, 15, 14, 13, 12, 11, 10, 38, 18, 8, 28, 39, 29, 9, 19], -12)

/- On 39 `a` and one `b`, the range left at a depth above 14 goes to the Shell sort, which runs out
of a budget of 0. -/
#guard quickSort descending oneB quadrant 40 0 39 0 0 ==
  (#[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 24, 23, 22, 21, 20,
     19, 18, 17, 16, 15, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], -1)

/- A budget that ends at 0 has not run out: the range is sorted. -/
#guard quickSort descending oneB quadrant 40 0 39 0 5 ==
  (Array.range 40, 0)

end Bzip2.Test.MainSort
