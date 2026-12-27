import fn.BZ2_bzWriteOpen.Refines
import fn.BZ2_bzCompressInit.Lifted
import fn.bz_config_ok.Lifted
import fn.default_bzalloc.Lifted
import fn.default_bzfree.Lifted
import fn.init_RL.Lifted
import fn.prepare_new_block.Lifted
import Bzip2.Bridge.Stdio.Meets

/-!
# `BZ2_bzWriteOpen`, run with zero stack bytes

The lifted function with its lifted callees, the C library of `Stdio/Model.lean` and `Libc`'s
`malloc` and `free`, opening a handle on `stdout`. The stack holds 0 bytes, the bound of
`BZ2_bzWriteOpen_stack`. `malloc` returns null for chosen sizes, so each of the five allocations
of level 1 can be made to fail: 5104 bytes for the `bzFile`, 55768 for the state, 400000 for
`arr1`, 400136 for `arr2`, 262148 for `ftab`.

`contract_and_heap`: the assumptions about the C library and about the allocator hold together.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzWriteOpen.Example

open Bzip2.Bridge
open Bzip2.Bridge.Stdio
open Bzip2.Oracle.Stdio (File)

/-- `malloc`'s placement: after the last object, but an address C does not allow (so that `malloc`
returns null) for the sizes in `bad`. -/
def place (bad : List Nat) : Placement := fun m n =>
  if n ∈ bad then 1 else Placement.fresh 4096 m n

/-- No stack, the C library of `Stdio/Model.lean`, and `malloc` and `free`. -/
def base (bad : List Nat) : Env :=
  { Model.env with
    stack := 0
    call := fun f args =>
      if f = "malloc" ∨ f = "free" then
        Libc.extAt (place bad) (fun _ _ => ub "unexpected call") f args
      else Model.env.call f args }

/-- **The two contracts hold together**, for every choice of sizes that fail. -/
theorem contract_and_heap (bad : List Nat) :
    Contract (base bad) Model.lib ∧
      Heap (base bad) (fun m n => Placement.valid 4096 m n (place bad m n))
        fun m n => some (place bad m n) := by
  constructor
  · refine Meets.contract.congr rfl fun f hf args => ?_
    have hn : ¬ (f = "malloc" ∨ f = "free") := by
      rintro (rfl | rfl) <;> simp at hf
    unfold callExt
    simp only [base, hn, ↓reduceIte]
  · refine heap_extAt (other := fun _ _ => ub "unexpected call") fun f args hf => ?_
    simp only [base, hf, ↓reduceIte]

/-- The initializer's lifted callees. -/
def callees (bad : List Nat) : Env :=
  { base bad with call := fun
      | "bz_config_ok", args => Fn.bz_config_ok.entry (base bad) 1 args
      | "default_bzalloc", args => Fn.default_bzalloc.entry (base bad) 1 args
      | "default_bzfree", args => Fn.default_bzfree.entry (base bad) 3 args
      | "init_RL", args => Fn.init_RL.entry (base bad) 1 args
      | "prepare_new_block", args => Fn.prepare_new_block.entry (base bad) 515 args
      | name, args => (base bad).call name args }

/-- The lifted initializer on top of them. -/
def env (bad : List Nat) : Env :=
  { base bad with call := fun
      | "BZ2_bzCompressInit", args => Fn.BZ2_bzCompressInit.entry (callees bad) 20 args
      | name, args => (base bad).call name args }

/-- The library's globals, the C library's objects, with `out` for `stdout`, and an `int`, which
is the last object. -/
def mem (out : File) : Mem :=
  (Meets.start { stdout := out }).push { bytes := Array.replicate 4 .undef, kind := .heap }

/-- `&bzerror`. -/
def slot : Ptr := .mem (mem {}).size.pred 0

/-- The memory has room for exactly 0 bytes of stack objects. -/
theorem room : StackRoom (env []) #[] 0 ∧ Mem.stackUse #[] = (env []).stack := ⟨by decide, rfl⟩

#guard Mem.stackUse (mem {}) == (env []).stack

/-- With 17 blocks of fuel: whether the pointer is null, `bzerror`, and which of the objects that
are new are live. -/
def result (bad : List Nat) (out : File) (err f : Ptr) (level v wf : BitVec 32) :
    Option (Bool × Option (BitVec 32) × List Bool) :=
  match (lifted (env bad) 17 err f level v wf).run (mem out) with
  | .ok (p, m) => some (p == .null,
      m[(mem out).size.pred]?.bind fun o => decode 32 (readBytes o.bytes 0 4),
      (m.toList.drop (mem out).size).map (·.live))
  | .error _ => none

/-- `stdout`, as `Stdio/Model.lean` has it. -/
def stdout : Ptr := Model.stream 1

-- Success: `BZ_OK`, and the `bzFile`, the state and the three workspaces are live.
#guard result [] {} slot stdout 1 0 0 == some (false, some 0, [true, true, true, true, true])
#guard result [] {} slot stdout 9 4 250 == some (false, some 0, [true, true, true, true, true])
-- The same with a null `bzerror`, which stays undefined.
#guard result [] {} .null stdout 1 0 0 == some (false, none, [true, true, true, true, true])
-- `BZ_MEM_ERROR` for each allocation: a null pointer, and nothing new is live.
#guard result [5104] {} slot stdout 1 0 0 == some (true, some (BitVec.ofInt 32 (-3)), [])
#guard result [55768] {} slot stdout 1 0 0 == some (true, some (BitVec.ofInt 32 (-3)), [false])
#guard result [400000] {} slot stdout 1 0 0 ==
  some (true, some (BitVec.ofInt 32 (-3)), [false, false, false, false])
#guard result [400136] {} slot stdout 1 0 0 ==
  some (true, some (BitVec.ofInt 32 (-3)), [false, false, false, false])
#guard result [262148] {} .null stdout 1 0 0 ==
  some (true, none, [false, false, false, false])
-- `BZ_IO_ERROR`: the file has its error indicator set.
#guard result [] { error := true } slot stdout 1 0 0 ==
  some (true, some (BitVec.ofInt 32 (-6)), [])
-- `BZ_PARAM_ERROR`: a null file, and each parameter out of range.
#guard result [] {} slot .null 1 0 0 == some (true, some (BitVec.ofInt 32 (-2)), [])
#guard result [] {} slot stdout 0 0 0 == some (true, some (BitVec.ofInt 32 (-2)), [])
#guard result [] {} slot stdout 1 5 0 == some (true, some (BitVec.ofInt 32 (-2)), [])
#guard result [] {} slot stdout 1 0 (-1) == some (true, some (BitVec.ofInt 32 (-2)), [])

/-- The new `bzFile`'s fields: `bufN`, `avail_in` and `lastErr`, and the handle itself. -/
def fields : Option (List (Option (BitVec 32)) × Option Ptr) :=
  match (lifted (env []) 17 slot stdout (1 : BitVec 32) (0 : BitVec 32) (0 : BitVec 32)).run
      (mem {}) with
  | .ok (.mem b 0, m) => m[b]?.map fun o =>
      ([5008, 5024, 5096].map fun i => decode 32 (readBytes o.bytes i 4),
        decodePtr (readBytes o.bytes 0 8))
  | _ => none

#guard fields == some ([some 0, some 0, some 0], some stdout)

end Bzip2.Bridge.Fn.BZ2_bzWriteOpen.Example
