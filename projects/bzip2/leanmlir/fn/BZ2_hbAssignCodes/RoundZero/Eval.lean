import BZ2_hbAssignCodes.RoundZero.HandProgram
import Bzip2.Oracle.Compress.Huffman

/-!
# Running the program: Lean-MLIR's semantics against the Oracle

`Com.denote` is executable. `run` lays out `code` (32-bit words) and `length` (bytes) as two
SLLVM memory blocks, runs `HbAssignCodes.hbAssignCodes` from them and reads the code words back.
The `#guard`s compare it with the Oracle's `assignCodes` on fixed inputs and on 200
pseudo-random ones. This is a test of the transcription and the patched semantics, not a proof.
-/

namespace Bzip2LeanMLIR.Eval

open LeanMLIR ScfFunctor Bzip2LeanMLIR.HbAssignCodes

/-- Little-endian words of `bits` bits, as one bit vector of `8 * bytes` bits. -/
def pack (bits bytes : Nat) (xs : Array Nat) : BitVec (8 * bytes) :=
  BitVec.ofNat _ <| (List.range xs.size).foldl (fun acc i => acc + xs[i]! * 2 ^ (bits * i)) 0

/-- A memory with `code` in block 0 and `length` in block 1. -/
def initState (code length : Array Nat) : GlobalState where
  alloc := ⟨2⟩
  mem := ⟨(∅ : Std.HashMap BlockId Block)
    |>.insert ⟨0⟩ (.live ⟨4 * code.size, pack 32 (4 * code.size) code⟩)
    |>.insert ⟨1⟩ (.live ⟨length.size, pack 8 length.size length⟩)⟩

/-- Run `hbAssignCodes` with `code` and `length` at the start of blocks 0 and 1. `none` if it
had UB; else the code words afterwards. -/
def run (code length : Array Nat) (minLen maxLen alphaSize : Int) : Option (Array Nat) :=
  let V : Ctxt.Valuation Γargs := Ctxt.Valuation.ofHVector <|
    (show SLLVM.Ptr from .value ⟨⟨0⟩, 0⟩) ::ₕ (show SLLVM.Ptr from .value ⟨⟨1⟩, 0⟩) ::ₕ
    (show LLVM.IntW 32 from .value (BitVec.ofInt 32 minLen)) ::ₕ
    (show LLVM.IntW 32 from .value (BitVec.ofInt 32 maxLen)) ::ₕ
    (show LLVM.IntW 32 from .value (BitVec.ofInt 32 alphaSize)) ::ₕ .nil
  match (hbAssignCodes.denote V).run (initState code length) with
  | .poison => none
  | .value (_, s) =>
    match s.mem.mem[(⟨0⟩ : BlockId)]? with
    | some (.live blk) =>
      some <| Array.ofFn (n := code.size) fun i => (blk.bytes.extractLsb' (32 * i) 32).toNat
    | _ => none

/-- The Oracle, on the first `alphaSize` lengths, as `sendMTFValues` uses it. -/
def oracle (length : Array Nat) (minLen maxLen alphaSize : Nat) : Array Nat :=
  Bzip2.Oracle.Compress.Huffman.assignCodes (length.extract 0 alphaSize) minLen maxLen

-- A canonical code for lengths 2,3,3,3,4,4 (the C's codes: 00, 010, 011, 100, 1010, 1011).
#guard run #[9, 9, 9, 9, 9, 9] #[2, 3, 3, 3, 4, 4] 2 4 6 == some #[0, 2, 3, 4, 10, 11]
#guard run #[9, 9, 9, 9, 9, 9] #[2, 3, 3, 3, 4, 4] 2 4 6 == some (oracle #[2, 3, 3, 3, 4, 4] 2 4 6)
-- Words past `alphaSize` are left alone.
#guard run #[7, 7, 7, 7] #[1, 1, 5, 5] 1 1 2 == some #[0, 1, 7, 7]
-- An empty length range writes nothing.
#guard run #[5, 6] #[1, 2] 3 2 2 == some #[5, 6]
-- UB: `alphaSize` past the end of `length` (the load is out of bounds).
#guard run #[0, 0, 0] #[1, 1] 1 1 3 == none

/-- A linear congruential generator, for test inputs. -/
def lcg (x : Nat) : Nat := (x * 1103515245 + 12345) % 2 ^ 31

/-- Case `k`: `alphaSize` up to 258, lengths in `[minLen, maxLen] ⊆ [1, 20]`, codes arbitrary. -/
def case (k : Nat) : Array Nat × Nat × Nat × Nat := Id.run do
  let mut s := lcg (k + 1)
  let a := s % 259
  s := lcg s
  let mn := 1 + s % 20
  s := lcg s
  let mx := mn + s % (21 - mn)
  let mut L := #[]
  for _ in [0:a] do
    s := lcg s
    L := L.push (mn + s % (mx + 1 - mn))
  return (L, mn, mx, a)

/-- The cases among the first `count` where `run` and the Oracle disagree. -/
def mismatches (count : Nat) : List Nat :=
  (List.range count).filter fun k =>
    let (L, mn, mx, a) := case k
    run (Array.replicate a 0) L mn mx a != some (oracle L mn mx a)

#guard mismatches 200 == []

end Bzip2LeanMLIR.Eval
