import BZ2_hbAssignCodes.Program
import bsW.Program
import Bzip2.Oracle.Compress.Huffman

/-!
# Tests of the importer: running imported programs

`Fn.runBounded` is executable. These `#guard`s run imported programs on concrete memories:

* `BZ2_hbAssignCodes` against the Oracle's `assignCodes`, on the cases round 0's `Eval.lean`
  ran on its hand transcription, and on 40 pseudo-random ones (alphaSize up to 40: the
  interpreted state is a chain of `Function.update`s, slow on long runs);
* `bsW`, which reads and writes `EState` fields and stores through a pointer loaded from the
  struct (patch 0004's encoding), on a sequence of writes whose bytes are known.

They test the importer, the CFG semantics and the patched SLLVM together. They are not proofs.
-/

namespace Bzip2LeanMLIR.ImportTests

open LeanMLIR Bzip2LeanMLIR.CFG

/-- An environment with no globals and no callees: every call is UB. -/
def env0 : Env where
  global _ := PoisonOr.poison
  call _ _ _ _ := throwUB
  callPtr _ _ _ _ := throwUB

/-- Little-endian words of `bits` bits, as one bit vector of `8 * bytes` bits. -/
def pack (bits bytes : Nat) (xs : Array Nat) : BitVec (8 * bytes) :=
  BitVec.ofNat _ <| (List.range xs.size).foldl (fun acc i => acc + xs[i]! * 2 ^ (bits * i)) 0

def ptr (id off : Nat) : SLLVM.Ptr := .value ⟨⟨id⟩, BitVec.ofNat 64 off⟩
def i32 (x : Int) : LLVM.IntW 32 := .value (BitVec.ofInt 32 x)

/-- Word `i` (of `bits` bits) of block `id`, if it is live. -/
def word (s : GlobalState) (id bits i : Nat) : Option Nat :=
  match s.mem.mem[(⟨id⟩ : BlockId)]? with
  | some (.live blk) => some (blk.bytes.extractLsb' (bits * i) bits).toNat
  | _ => none

/-! ## `BZ2_hbAssignCodes` -/

def assignState (code length : Array Nat) : GlobalState where
  alloc := ⟨3⟩
  mem := ⟨(∅ : Std.HashMap BlockId Block)
    |>.insert ⟨1⟩ (.live ⟨4 * code.size, pack 32 (4 * code.size) code⟩)
    |>.insert ⟨2⟩ (.live ⟨length.size, pack 8 length.size length⟩)⟩

/-- Run the imported `BZ2_hbAssignCodes` with `code` in block 1 and `length` in block 2. -/
def assign (code length : Array Nat) (minLen maxLen alphaSize : Int) : Option (Array Nat) :=
  let args : HVector TyDenote.toType Fn.BZ2_hbAssignCodes.fn.argTys :=
    (show SLLVM.Ptr from ptr 1 0) ::ₕ (show SLLVM.Ptr from ptr 2 0) ::ₕ
    (show LLVM.IntW 32 from i32 minLen) ::ₕ (show LLVM.IntW 32 from i32 maxLen) ::ₕ
    (show LLVM.IntW 32 from i32 alphaSize) ::ₕ .nil
  match (Fn.BZ2_hbAssignCodes.fn.runBounded env0 100000 args).run (assignState code length) with
  | .poison => none
  | .value (_, s) => (List.range code.size).mapM (word s 1 32) |>.map List.toArray

def oracle (length : Array Nat) (minLen maxLen alphaSize : Nat) : Array Nat :=
  Bzip2.Oracle.Compress.Huffman.assignCodes (length.extract 0 alphaSize) minLen maxLen

#guard assign #[9, 9, 9, 9, 9, 9] #[2, 3, 3, 3, 4, 4] 2 4 6 == some #[0, 2, 3, 4, 10, 11]
#guard assign #[7, 7, 7, 7] #[1, 1, 5, 5] 1 1 2 == some #[0, 1, 7, 7]
#guard assign #[5, 6] #[1, 2] 3 2 2 == some #[5, 6]
-- UB: `alphaSize` past the end of `length`.
#guard assign #[0, 0, 0] #[1, 1] 1 1 3 == none

def lcg (x : Nat) : Nat := (x * 1103515245 + 12345) % 2 ^ 31

def case (k : Nat) : Array Nat × Nat × Nat × Nat := Id.run do
  let mut s := lcg (k + 1)
  let a := s % 41
  s := lcg s
  let mn := 1 + s % 20
  s := lcg s
  let mx := mn + s % (21 - mn)
  let mut L := #[]
  for _ in [0:a] do
    s := lcg s
    L := L.push (mn + s % (mx + 1 - mn))
  return (L, mn, mx, a)

def mismatches (count : Nat) : List Nat :=
  (List.range count).filter fun k =>
    let (L, mn, mx, a) := case k
    assign (Array.replicate a 0) L mn mx a != some (oracle L mn mx a)

#guard mismatches 40 == []

/-! ## `bsW`: struct fields and a pointer stored in the struct -/

/-- `EState` is 55768 bytes (x86-64); `zbits` (a pointer) is at byte 80, `numZ` at 116,
`bsBuff` at 640 and `bsLive` at 644. Block 1 is the `EState`, block 2 the 16 bytes of `zbits`. -/
def bsState : GlobalState where
  alloc := ⟨3⟩
  mem := ⟨(∅ : Std.HashMap BlockId Block)
    |>.insert ⟨1⟩ (.live ⟨55768, BitVec.ofNat _ ((2 * 2 ^ 40) * 2 ^ (8 * 80))⟩)
    |>.insert ⟨2⟩ (.live ⟨16, 0#_⟩)⟩

def bsW (s : GlobalState) (n v : Nat) : Option GlobalState :=
  let args : HVector TyDenote.toType Fn.bsW.fn.argTys :=
    (show SLLVM.Ptr from ptr 1 0) ::ₕ (show LLVM.IntW 32 from i32 n) ::ₕ
    (show LLVM.IntW 32 from i32 v) ::ₕ .nil
  match (Fn.bsW.fn.runBounded env0 1000 args).run s with
  | .poison => none
  | .value (_, s) => some s

/-- Write 0xAB, 0xCD and 0xE (4 bits) then 0xF (4 bits): bytes AB CD EF, with `numZ` 2
after the third call (a byte is flushed only when 8 bits are waiting at the start of a call). -/
def bsRun : Option (Option Nat × Option Nat × Option Nat × Option Nat) := do
  let s ← bsW bsState 8 0xAB
  let s ← bsW s 8 0xCD
  let s ← bsW s 4 0xE
  let s ← bsW s 4 0xF
  return (word s 2 8 0, word s 2 8 1, word s 1 32 (116 / 4), word s 1 32 (644 / 4))

#guard bsRun == some (some 0xAB, some 0xCD, some 2, some 8)

/-! ## Symbolic: one step of an imported program reduces by `simp`

A smoke test of the proof path (not a property of the function): node 7 of
`BZ2_hbAssignCodes` (`bb28: ret void`) jumps to the `ret` node and leaves every slot alone. -/

open Bzip2LeanMLIR.Fn.BZ2_hbAssignCodes in
theorem hb_nodes7 : fn.nodes[7]? = some (.code [] [] node7) := rfl

open Bzip2LeanMLIR.Fn.BZ2_hbAssignCodes in
theorem hb_node7_denote (V) : node7.denote V =
    (pure ((show LLVM.IntW 32 from PoisonOr.value 8#32) ::ₕ .nil) :
      EffectM (HVector TyDenote.toType [SLLVM.Ty.bitvec 32])) := by
  simp only [node7, op]; sllvm_denote; rfl

open Bzip2LeanMLIR.Fn.BZ2_hbAssignCodes in
example (st : State tys) (s : GlobalState) :
    (Fn.step env0 fn 7 st : StateT GlobalState PoisonOr _) s = .value (.inl (8, st), s) := by
  rw [Fn.step_code env0 fn hb_nodes7, hb_node7_denote]
  simp

end Bzip2LeanMLIR.ImportTests
