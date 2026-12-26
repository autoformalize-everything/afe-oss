import fn.makeMaps_e.Proof
import fn.makeMaps_e.Stack

/-!
# A call laid out as `generateMTFValues` makes it

`generateMTFValues` calls `makeMaps_e(s)` with `s` its `EState` (`compress.c:154`). Here the
`EState` is at byte 8 of object 1, after eight other bytes; four bytes follow it. `inUse[i]` is
nonzero for `i` in `[3, 65, 100, 255]` (100 holds 7, not `True`: any nonzero byte counts) and zero
elsewhere; every other byte of the `EState`, `nInUse` and `unseqToSeq` included, is `undef`. `hyps`
shows that `Hyps` holds, `spec_after` applies `makeMaps_e_refines`, and the `#guard`s run the
lifted code: it writes `nInUse = 4` and `unseqToSeq[3, 65, 100, 255] = [0, 1, 2, 3]`, the Oracle's
`makeMaps` of the flags, and nothing else; the unused entries of `unseqToSeq` stay `undef`.

The stack bound of `makeMaps_e_stack` is 0 bytes, and the run returns with no stack at all
(`noStack`): the bound is tight.
-/

namespace Bzip2.Bridge.Fn.makeMaps_e.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.makeMaps_e
open Bzip2.Oracle.Compress.Mtf (makeMaps)

/-- The `inUse` bytes. -/
def u (i : Nat) : BitVec 8 :=
  if i = 3 ∨ i = 65 ∨ i = 255 then 1 else if i = 100 then 7 else 0

/-- Object 1: eight bytes, the `EState`'s first 640 bytes (`undef` but for `inUse`), four
bytes. -/
def obj : Obj where
  bytes := Array.replicate 8 (.val 9) ++ Array.replicate 128 .undef ++
    Array.ofFn (n := 256) (fun i => .val (u i)) ++ Array.replicate 256 .undef ++
    Array.replicate 4 (.val 9)
  kind := .heap

/-- The memory: another object, then `obj`. -/
def mem : Mem := #[{ bytes := #[.val 5], kind := .global }, obj]

theorem obj_size : obj.bytes.size = 652 := by simp [obj]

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
    have e := get_mid (Array.replicate 8 (.val 9) ++ Array.replicate 128 .undef)
      (Array.replicate 256 .undef ++ Array.replicate 4 (.val 9)) (fun i => .val (u i)) i hi
    simp only [Array.size_append, Array.size_replicate, ← Array.append_assoc] at e
    exact e

/-- What `makeMaps_e_refines` says of this call. -/
theorem spec_after (E : Env) (hroom : StackRoom E mem 0) :
    ∃ k, k ≤ fuelBound ∧ ∀ fuel,
      (lifted E (fuel + k) (.mem 1 (8 : Nat))).run mem = .ok ((), after mem 1 8 obj u) :=
  makeMaps_e_refines E mem 1 8 obj u hroom hyps

/-- An `Env` to run with (the function calls nothing), with no stack at all. -/
def noStack : Env where
  glob _ := .null
  call _ _ := ub "no call"
  arb _ := 0
  stack := 0

/-- The room is exactly 0 bytes: `stackUse mem + 0 = noStack.stack`. -/
theorem room : StackRoom noStack mem 0 ∧ Mem.stackUse mem = noStack.stack := ⟨by decide, rfl⟩

/-- What `makeMaps_e_stack` says of any run from `mem` in `noStack`. -/
theorem no_stop (args : List Val) (fuel : Nat) :
    (entry noStack fuel args).run mem ≠ .error .stack :=
  (makeMaps_e_stack noStack mem args fuel room.1).1

/-- The memory after running the lifted code on the call, with `fuelBound` fuel. -/
def run1 : Option Mem :=
  match (lifted noStack fuelBound (.mem 1 (8 : Nat))).run mem with
  | .ok ((), m') => some m'
  | .error _ => none

/-- The bytes of object 1 after the run. -/
def bytes1 : Array Byte := match run1 with
  | some m' => (m'[1]!).bytes
  | none => #[]

-- The Oracle: four bytes in use, numbered 0 to 3 in increasing order.
#guard (makeMaps (inUseOf u)).2 == 4
#guard [3, 65, 100, 255].map (fun i => (makeMaps (inUseOf u)).1[i]!) == [0, 1, 2, 3]
-- The run returns, with no stack, leaving the memory the theorems give.
#guard run1 == some (after mem 1 8 obj u)
-- `nInUse` (bytes 8 + 124 on) is 4, little-endian.
#guard bytes1.extract 132 136 == #[.val 4, .val 0, .val 0, .val 0]
-- `unseqToSeq[i]` (byte 8 + 384 + i) holds the Oracle's number of each `i` in use.
#guard [3, 65, 100, 255].map (fun i => bytes1[392 + i]!) == [.val 0, .val 1, .val 2, .val 3]
-- Nothing else changed: the unused entries of `unseqToSeq` are still `undef`.
#guard (List.range bytes1.size).all fun p =>
  (132 ≤ p && p < 136) || p == 395 || p == 457 || p == 492 || p == 647 ||
    bytes1[p]! == obj.bytes[p]!
#guard bytes1[392]! == .undef
-- With one block less than the run takes (1 + 4 * 4 + 3 * 252 + 2 = 775), it runs out of fuel.
#guard (lifted noStack 774 (.mem 1 (8 : Nat))).run mem matches .error .fuel
#guard (lifted noStack 775 (.mem 1 (8 : Nat))).run mem matches .ok _

end Bzip2.Bridge.Fn.makeMaps_e.Example
