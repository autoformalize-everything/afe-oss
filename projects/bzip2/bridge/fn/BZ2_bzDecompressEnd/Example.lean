import Bzip2.Bridge.Link
import fn.BZ2_bzDecompressEnd.Lifted

/-!
# Teardown with zero stack room

The examples run the lift with the default free behavior (`bzlib.c:108-112`) and zero bytes
available for stack objects. The workspace objects need no contents, since teardown only
reads their pointers and passes them to the callback (`bzlib.c:870-874`).
-/

namespace Bzip2.Bridge.Fn.BZ2_bzDecompressEnd.Example

open Bzip2.Bridge

/-- An environment at the stack bound, with a callback that frees the allocation it receives. -/
private def env : Env where
  glob _ := .null
  call
    | "bzfree", [.ptr _, .ptr target] => do
      Libc.free target
      pure .void
    | _, _ => ub "unexpected callback"
  arb _ := 0
  stack := 0

/-- Stream, state, and sample workspaces, with absent workspaces encoded as null pointers. -/
private def memory (owner : Ptr) (tt ll16 ll4 : Bool) : Mem :=
  let workspace (present : Bool) (block : Nat) :=
    encodePtr (if present then .mem block 0 else .null)
  let obj (present : Bool) : Obj := { bytes := #[.undef], kind := .heap, live := present }
  #[{ bytes := Array.replicate 48 .undef ++ (encodePtr (.mem 1 0)).toArray ++
        Array.replicate 8 .undef ++ (encodePtr (.fn "bzfree")).toArray ++
        (encodePtr .null).toArray, kind := .heap },
    { bytes := (encodePtr owner).toArray ++ Array.replicate (3152 - 8) .undef ++
        (workspace tt 2).toArray ++ (workspace ll16 3).toArray ++ (workspace ll4 4).toArray,
      kind := .heap },
    obj tt, obj ll16, obj ll4]

/-- Observe the return code and memory after the lift runs from a heap-backed stream. -/
private def run (m : Mem) : Option (BitVec 32 × Mem) :=
  ((lifted env 11 (.mem 0 0)).run m).toOption.map fun (code, after) => (code.val, after)

/-- Check the exact final memory, including the stream's null state pointer. -/
private def closes (tt ll16 ll4 : Bool) : Bool :=
  let before := memory (.mem 0 0) tt ll16 ll4
  let after := (memory (.mem 0 0) false false false).modify 0 fun obj =>
    { obj with bytes := writeBytes obj.bytes 48 (encodePtr .null) }
  -- The workspace slots retain their original bytes in the dead state.
  let after := after.set! 1 { before[1]! with live := false }
  run before == some (0, after)

/-- The input has exactly zero free stack bytes. -/
example : Mem.stackUse (memory (.mem 0 0) false true false) = env.stack := by decide

-- Immediately after init, fast mode, and small mode with either or both workspaces.
#guard closes false false false
#guard closes true false false
#guard closes false true false
#guard closes false false true
#guard closes false true true

/-- A stream with no state returns the same parameter error as an owner mismatch. -/
private def rejects (m : Mem) : Bool :=
  run m == some (BitVec.ofInt 32 (-2), m)

#guard rejects ((memory (.mem 0 0) false false false).modify 0 fun obj =>
  { obj with bytes := writeBytes obj.bytes 48 (encodePtr .null) })
#guard rejects (memory (.mem 2 0) true false false)
#guard ((lifted env 4 .null).run #[]).toOption.map (fun (code, after) => (code.val, after)) ==
  some (BitVec.ofInt 32 (-2), #[])

end Bzip2.Bridge.Fn.BZ2_bzDecompressEnd.Example
