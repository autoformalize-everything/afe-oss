import fn.makeMaps_d.Proof
import fn.makeMaps_d.Stack

/-!
# A call laid out as `BZ2_decompress` makes it

`BZ2_decompress` calls `makeMaps_d(s)` with `s` its `DState` (`decompress.c:282`). Here the
`DState` is at byte 8 of object 1, after eight other bytes; four bytes follow it. `inUse[i]` is
nonzero for `i` in `[3, 65, 100, 255]` (100 holds 7, not `True`: any nonzero byte counts) and zero
elsewhere; every other byte of the `DState`, `nInUse` and `seqToUnseq` included, is `undef`, as
in a block that `BZALLOC` has just returned. `hyps` shows that `Hyps` holds, `spec_after` applies
`makeMaps_d_returns`, and the `#guard`s run the lifted code: it writes `nInUse = 4` and
`seqToUnseq[0 ..< 4] = [3, 65, 100, 255]` and nothing else.

The stack bound of `makeMaps_d_stack` is 0 bytes, and the run returns with no stack at all
(`noStack`): the bound is tight.
-/

namespace Bzip2.Bridge.Fn.makeMaps_d.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.makeMaps_d

/-- The `inUse` bytes. -/
def u (i : Nat) : BitVec 8 :=
  if i = 3 ∨ i = 65 ∨ i = 255 then 1 else if i = 100 then 7 else 0

/-- Object 1: eight bytes, the `DState` (`undef` but for `inUse`), four bytes. -/
def obj : Obj where
  bytes := Array.replicate 8 (.val 9) ++ Array.replicate 3196 .undef ++
    Array.ofFn (n := 256) (fun i => .val (u i)) ++ Array.replicate 272 .undef ++
    Array.replicate 4 (.val 9)
  kind := .heap

/-- The memory: another object, then `obj`. -/
def mem : Mem := #[{ bytes := #[.val 5], kind := .global }, obj]

theorem obj_size : obj.bytes.size = 3736 := by simp [obj]

/-- Byte `A.size + i` of `A ++ Array.ofFn f ++ C` is `f i`. -/
theorem get_mid (A C : Array Byte) (f : Fin 256 → Byte) (i : Nat) (hi : i < 256) :
    (A ++ Array.ofFn f ++ C)[A.size + i]! = f ⟨i, hi⟩ := by
  rw [getElem!_pos _ _ (by simp; omega)]
  rw [Array.getElem_append_left (by simp; omega), Array.getElem_append_right (by omega)]
  simp

/-- The call meets the preconditions. -/
theorem hyps : Hyps mem 1 8 obj u where
  obj := rfl
  live := rfl
  writable := rfl
  align := by decide
  size := by rw [obj_size]; omega
  inUse := by
    intro i hi
    have e := get_mid (Array.replicate 8 (.val 9) ++ Array.replicate 3196 .undef)
      (Array.replicate 272 .undef ++ Array.replicate 4 (.val 9)) (fun i => .val (u i)) i hi
    simp only [Array.size_append, Array.size_replicate, ← Array.append_assoc] at e
    exact e

/-- What `makeMaps_d_returns` says of this call. -/
theorem spec_after (E : Env) (hroom : StackRoom E mem 0) :
    ∃ k, k ≤ fuelBound ∧ ∀ fuel,
      (lifted E (fuel + k) (.mem 1 (8 : Nat))).run mem = .ok ((), after mem 1 8 obj u) :=
  makeMaps_d_returns E hyps hroom

/-- An `Env` to run with (the function calls nothing), with no stack at all. -/
def noStack : Env where
  glob _ := .null
  call _ _ := ub "no call"
  arb _ := 0
  stack := 0

/-- The room is exactly 0 bytes: `stackUse mem + 0 = noStack.stack`. -/
theorem room : StackRoom noStack mem 0 ∧ Mem.stackUse mem = noStack.stack := ⟨by decide, rfl⟩

/-- What `makeMaps_d_stack` says of any run from `mem` in `noStack`. -/
theorem no_stop (args : List Val) (fuel : Nat) :
    (entry noStack fuel args).run mem ≠ .error .stack :=
  (makeMaps_d_stack noStack mem args fuel room.1).1

/-- The memory after running the lifted code on the call, with `fuelBound` fuel. -/
def run1 : Option Mem :=
  match (lifted noStack fuelBound (.mem 1 (8 : Nat))).run mem with
  | .ok ((), m') => some m'
  | .error _ => none

/-- The bytes of object 1 after the run. -/
def bytes1 : Array Byte := match run1 with
  | some m' => (m'[1]!).bytes
  | none => #[]

-- The run returns, with no stack, leaving the memory the theorems give.
#guard run1 == some (after mem 1 8 obj u)
-- `nInUse` (bytes 8 + 3192 on) is 4, little-endian.
#guard bytes1.extract 3200 3204 == #[.val 4, .val 0, .val 0, .val 0]
-- `seqToUnseq[0 ..< 4]` (bytes 8 + 3468 on) holds the indices in use, the rest is untouched.
#guard bytes1.extract 3476 3481 == #[.val 3, .val 65, .val 100, .val 255, .undef]
-- Nothing else changed.
#guard (List.range bytes1.size).all fun p =>
  (3200 ≤ p && p < 3204) || (3476 ≤ p && p < 3480) || bytes1[p]! == obj.bytes[p]!
-- With one block less than the run takes (1 + 4 * 4 + 3 * 252 + 2 = 775), it runs out of fuel.
#guard (lifted noStack 774 (.mem 1 (8 : Nat))).run mem matches .error .fuel
#guard (lifted noStack 775 (.mem 1 (8 : Nat))).run mem matches .ok _

end Bzip2.Bridge.Fn.makeMaps_d.Example
