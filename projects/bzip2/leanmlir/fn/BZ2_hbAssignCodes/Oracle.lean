/-!
# A copy of the Oracle's `assignCodes`

`projects/bzip2` is on Lean `v4.36.0`; Lean-MLIR is on `nightly-2025-12-01`, about ten releases
older, so this library cannot import `Bzip2.Oracle`. The definition below is copied verbatim from
`oracle/Bzip2/Oracle/Compress/Huffman.lean`; `check-task.sh` checks that the text between the
`BEGIN`/`END ORACLE COPY` lines occurs, character for character, in that file.
-/

namespace Bzip2.Oracle.Compress.Huffman

-- BEGIN ORACLE COPY Bzip2/Oracle/Compress/Huffman.lean
/-- `BZ2_hbAssignCodes` (`huffman.c:152-166`): canonical codes for the code lengths `length`,
by increasing length and then symbol (`huffman.c:160-165`). -/
def assignCodes (length : Array Nat) (minLen maxLen : Nat) : Array Nat := Id.run do
  let mut code : Array Nat := Array.replicate length.size 0
  let mut vec := 0
  for n in [minLen:maxLen + 1] do
    for i in [0:length.size] do
      if length[i]! == n then
        code := code.set! i vec
        vec := vec + 1
    vec := vec <<< 1
  return code
-- END ORACLE COPY

end Bzip2.Oracle.Compress.Huffman
