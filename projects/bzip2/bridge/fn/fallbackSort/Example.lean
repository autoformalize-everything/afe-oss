import fn.fallbackSort.Stack
import fn.fallbackSort.Proof
import fn.fallbackQSort3.Stack
import fn.fallbackSimpleSort.Stack
import Bzip2.Oracle.Compress.FallbackSort

/-!
# Runs of `fallbackSort`, and the stack bound of 2912 bytes is tight

Object 0 is `fmap`, object 1 is `eclass` with the block in its first bytes, and object 2 is
`bhtab`. `fmap` and `bhtab` start undefined, and so does `eclass` past the block. The callees are
the lifted `fallbackQSort3` and `fallbackSimpleSort`.

* The runs on blocks of 0, 6, 32, 40 and 64 bytes return with the block in place and `fmap` as the
  Oracle's `sort` gives it, which `fallbackSort_refines` (`Proof.lean`) proves of every block. For
  6 and 40 bytes
  (`N % 32 ≠ 0`) the sentinels reach the undefined word `bhtab[2 + N / 32]`.
* `pre`: the memory of the run on 6 bytes meets `Args` and `Input`, and `pre_block`: it holds the
  block, as `Block` asks.
* The stack: `ftab` and `ftabCopy` take 1040 bytes each and the call of `fallbackQSort3` 832. The
  run returns with exactly 2912 bytes, and stops with `Stop.stack` with one 16-byte step less.
-/

namespace Bzip2.Bridge.Fn.fallbackSort.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.fallbackSort

/-- The caller's memory for a block. -/
def mem (blk : List Nat) : Mem :=
  let n := blk.length
  #[{ bytes := Array.replicate (4 * n) .undef, kind := .heap },
    { bytes := (blk.map fun b => Byte.val (BitVec.ofNat 8 b)).toArray ++
        Array.replicate (3 * n) .undef, kind := .heap },
    { bytes := Array.replicate (4 * ((n + 63) / 32 + 1)) .undef, kind := .heap }]

/-- An `Env` with `room` bytes of stack in which nothing can be called. -/
def leaf (room : Nat) : Env where
  glob _ := .null
  call _ _ := ub "no call"
  arb _ := 0
  stack := room

/-- With the lifted `fallbackSimpleSort`. -/
def mid (room : Nat) : Env :=
  { leaf room with
    call := fun f args =>
      if f = "fallbackSimpleSort" then fallbackSimpleSort.entry (leaf room) 100000 args
      else ub "no call" }

/-- With the lifted `fallbackQSort3`. -/
def env (room : Nat) : Env :=
  { leaf room with
    call := fun f args =>
      if f = "fallbackQSort3" then fallbackQSort3.entry (mid room) 100000 args
      else ub "no call" }

/-- The run on a block. -/
def run (room : Nat) (blk : List Nat) : Except Stop (Val × Mem) :=
  (entry (env room) 1000000 [.ptr (.mem 0 0), .ptr (.mem 1 0), .ptr (.mem 2 0),
    .int 32 (BitVec.ofNat 32 blk.length), .int 32 (BitVec.ofNat 32 0)]).run (mem blk)

/-- The memory the run leaves, if it returns. -/
def after? (room : Nat) (blk : List Nat) : Option Mem :=
  match run room blk with
  | .ok (_, m') => some m'
  | .error _ => none

/-- How the run stops, if it does. -/
def stop? (room : Nat) (blk : List Nat) : Option Stop :=
  match run room blk with
  | .error e => some e
  | .ok _ => none

/-- Whether the run returns, `fmap` is the Oracle's order and the block is back in `eclass`. -/
def agrees (room : Nat) (blk : List Nat) : Bool :=
  match after? room blk with
  | none => false
  | some m' =>
    let n := blk.length
    let order := Bzip2.Oracle.Compress.FallbackSort.sort ⟨(blk.map UInt8.ofNat).toArray⟩
    (List.range n).all (fun i =>
      decode 32 (readBytes m'[0]!.bytes (4 * i) 4) == some (BitVec.ofNat 32 order[i]!) &&
      m'[1]!.bytes[i]! == Byte.val (BitVec.ofNat 8 blk[i]!)) &&
    m'[0]!.bytes.size == 4 * n && m'[1]!.bytes.size == 4 * n

/-- `banana`. -/
def banana : List Nat := [98, 97, 110, 97, 110, 97]

/-- A block of `n` bytes with many repeats. -/
def repeats (n : Nat) : List Nat := (List.range n).map fun i => i * i % 7 % 3

#guard agrees 2912 []
#guard agrees 2912 banana
#guard agrees 2912 (repeats 32)
#guard agrees 2912 (repeats 40)
#guard agrees 2912 (List.replicate 64 5)
-- The two arrays of the frame and those of each call are dead at the end.
#guard (after? 2912 banana).map Mem.stackUse == some 0

/-! ## The preconditions can be met -/

/-- The memory of the run on `banana` meets the preconditions of `fallbackSort_run`. -/
theorem pre : Args (mem banana) 0 1 2 (mem banana)[0]! (mem banana)[1]! (mem banana)[2]! 6 ∧
    Input (mem banana)[1]! (mem banana)[2]! 6 := by
  refine ⟨⟨rfl, rfl, rfl, by decide, rfl, rfl, rfl, by decide, rfl, rfl, rfl, by decide, by decide,
    by decide, by decide, by decide⟩, fun j hj => ?_, fun x h1 h2 => ?_⟩
  · interval_cases j <;> exact ⟨_, rfl⟩
  · simp only [Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul] at h1 h2
    interval_cases x <;> decide

theorem pre_block : Block (mem banana)[1]! 6 ⟨(banana.map UInt8.ofNat).toArray⟩ := by
  refine ⟨rfl, fun j hj => ?_⟩
  interval_cases j <;> rfl

/-! ## The stack bound is tight -/

/-- The room is exactly 2912 bytes: nothing of the caller's is on the stack. -/
theorem room_exact : StackRoom (env 2912) (mem banana) 2912 ∧
    Mem.stackUse (mem banana) + 2912 = (env 2912).stack := ⟨by decide, by decide⟩

/-- With 16 bytes less there is no room for 2912. -/
theorem room_short : ¬ StackRoom (env 2896) (mem banana) 2912 := by decide

#guard stop? 2912 banana == none
-- One 16-byte step less stops in the call of `fallbackQSort3`, at its second array.
#guard stop? 2896 banana == some .stack
-- The two arrays of the frame alone need 2080 bytes.
#guard stop? 2064 banana == some .stack

end Bzip2.Bridge.Fn.fallbackSort.Example
