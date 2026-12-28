import fn.BZ2_bzread.Stack

/-!
# The 32-byte bound in a call of `BZ2_bzread`

The caller's `bzFile` has a zero `lastErr`, so the wrapper calls `BZ2_bzRead`
(`bzlib.c:1485`). A small model of that callee allocates one 16-byte stack slot,
sets `bzerr` to `BZ_OK`, and returns one byte. The wrapper itself has a 16-byte
slot. With 32 bytes the call returns one; with 16, the callee stops on the stack.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzread.Example

open Bzip2.Bridge

def mem : Mem :=
  #[{ kind := .heap, bytes := Array.replicate 5104 (.val 0) }]

def calleeEnv (room : Nat) : Env where
  glob _ := .null
  call _ _ := ub "unexpected nested call"
  arb _ := 0
  stack := room

def env (room : Nat) : Env where
  glob _ := .null
  call _ args :=
    match args with
    | [.ptr err, _, _, _] => frame do
        let _ ← alloca (calleeEnv room) 4
        store (Bits.ofBitVec (0 : BitVec 32)) err 4
        pure (.int 32 (Bits.ofBitVec (1 : BitVec 32)))
    | _ => ub "unexpected arguments"
  arb _ := 0
  stack := room

def run (room : Nat) : Except Stop (Bits 32 × Mem) :=
  (lifted (env room) 3 (.mem 0 0) .null (Bits.ofBitVec (1 : BitVec 32))).run mem

theorem room_exact : StackRoom (env 32) mem 32 ∧ ¬ StackRoom (env 16) mem 32 :=
  ⟨by decide, by decide⟩

#guard (match run 32 with
  | .ok (r, _) => r.val == (1 : BitVec 32)
  | .error _ => false)

#guard (match run 16 with
  | .error .stack => true
  | _ => false)

end Bzip2.Bridge.Fn.BZ2_bzread.Example
