import fn.unRLE_obuf_to_output_FAST.Lifted
import Bzip2.Bridge.Proofs.Stack

/-!
# `unRLE_obuf_to_output_FAST` needs no stack

`unRLE_obuf_to_output_FAST_stack` is the stack bound of `unRLE_obuf_to_output_FAST`
(`bridge/README.md`, "The stack"). From a memory with room for `0` bytes of stack objects
(`StackRoom E m 0`), on every input, undefined behaviour included, the run never stops with
`Stop.stack`, and when it returns the live stack objects are those it started with.
-/

namespace Bzip2.Bridge.Fn.unRLE_obuf_to_output_FAST

open Bzip2.Bridge

/-- Every block of `unRLE_obuf_to_output_FAST` is neutral: it makes no `alloca`, so from a memory
with room it never stops with `Stop.stack` and leaves the live stack objects as they were. -/
theorem step_neutral (E : Env) :
    ∀ l, StackNeutral E (fun _ => True) (step E l)
  | .bb .. => by unfold step bb; stack_neutral
  | .bb34 .. => by unfold step bb34; stack_neutral
  | .bb35 .. => by unfold step bb35; stack_neutral
  | .bb42 .. => by unfold step bb42; stack_neutral
  | .bb47 .. => by unfold step bb47; stack_neutral
  | .bb92 .. => by unfold step bb92; stack_neutral
  | .bb98 .. => by unfold step bb98; stack_neutral
  | .bb99 .. => by unfold step bb99; stack_neutral
  | .bb107 .. => by unfold step bb107; stack_neutral
  | .bb115 .. => by unfold step bb115; stack_neutral
  | .bb128 .. => by unfold step bb128; stack_neutral
  | .bb147 .. => by unfold step bb147; stack_neutral
  | .bb160 .. => by unfold step bb160; stack_neutral
  | .bb163 .. => by unfold step bb163; stack_neutral
  | .bb185 .. => by unfold step bb185; stack_neutral
  | .bb190 .. => by unfold step bb190; stack_neutral
  | .bb193 .. => by unfold step bb193; stack_neutral
  | .bb202 .. => by unfold step bb202; stack_neutral
  | .bb221 .. => by unfold step bb221; stack_neutral
  | .bb234 .. => by unfold step bb234; stack_neutral
  | .bb237 .. => by unfold step bb237; stack_neutral
  | .bb259 .. => by unfold step bb259; stack_neutral
  | .bb264 .. => by unfold step bb264; stack_neutral
  | .bb267 .. => by unfold step bb267; stack_neutral
  | .bb276 .. => by unfold step bb276; stack_neutral
  | .bb295 .. => by unfold step bb295; stack_neutral
  | .bb308 .. => by unfold step bb308; stack_neutral
  | .bb311 .. => by unfold step bb311; stack_neutral
  | .bb333 .. => by unfold step bb333; stack_neutral
  | .bb338 .. => by unfold step bb338; stack_neutral
  | .bb341 .. => by unfold step bb341; stack_neutral
  | .bb349 .. => by unfold step bb349; stack_neutral
  | .bb368 .. => by unfold step bb368; stack_neutral
  | .bb381 .. => by unfold step bb381; stack_neutral
  | .bb384 .. => by unfold step bb384; stack_neutral
  | .bb409 .. => by unfold step bb409; stack_neutral
  | .bb430 .. => by unfold step bb430; stack_neutral
  | .bb443 .. => by unfold step bb443; stack_neutral
  | .bb446 .. => by unfold step bb446; stack_neutral
  | .bb461 .. => by unfold step bb461; stack_neutral
  | .bb489 .. => by unfold step bb489; stack_neutral
  | .bb492 .. => by unfold step bb492; stack_neutral
  | .bb495 .. => by unfold step bb495; stack_neutral
  | .bb498 .. => by unfold step bb498; stack_neutral
  | .bb511 .. => by unfold step bb511; stack_neutral
  | .bb514 .. => by unfold step bb514; stack_neutral
  | .bb525 .. => by unfold step bb525; stack_neutral
  | .bb528 .. => by unfold step bb528; stack_neutral
  | .bb531 .. => by unfold step bb531; stack_neutral
  | .bb536 .. => by unfold step bb536; stack_neutral
  | .bb546 .. => by unfold step bb546; stack_neutral
  | .bb548 .. => by unfold step bb548; stack_neutral
  | .bb551 .. => by unfold step bb551; stack_neutral
  | .bb555 .. => by unfold step bb555; stack_neutral
  | .bb565 .. => by unfold step bb565; stack_neutral
  | .bb568 .. => by unfold step bb568; stack_neutral
  | .bb570 .. => by unfold step bb570; stack_neutral
  | .bb574 .. => by unfold step bb574; stack_neutral
  | .bb584 .. => by unfold step bb584; stack_neutral
  | .bb587 .. => by unfold step bb587; stack_neutral
  | .bb589 .. => by unfold step bb589; stack_neutral
  | .bb593 .. => by unfold step bb593; stack_neutral
  | .bb606 .. => by unfold step bb606; stack_neutral
  | .bb615 .. => by unfold step bb615; stack_neutral
  | .bb631 .. => by unfold step bb631; stack_neutral
  | .bb637 .. => by unfold step bb637; stack_neutral
  | .bb652 .. => by unfold step bb652; stack_neutral

/-- The blocks, run for `fuel` steps from the entry block: neutral. -/
theorem lifted_neutral (E : Env) (fuel : Nat) (arg : Ptr) :
    StackNeutral E (fun _ => True) (lifted E fuel arg) :=
  StackNeutral.stepRun_all (step E) (step_neutral E) fuel (.bb arg)

/-- `entry`, as `Env.call` runs it: neutral. -/
theorem entry_neutral (E : Env) (fuel : Nat) (args : List Val) :
    StackNeutral E (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  all_goals repeat' first | apply lifted_neutral | stack_neutral_step

/-- **`unRLE_obuf_to_output_FAST` needs no stack**: in any `Env`, from any memory `m` with
`StackRoom E m 0`, on any arguments and with any fuel, the run never stops with `Stop.stack`, and
when it returns the live stack objects take what they took in `m`. -/
theorem unRLE_obuf_to_output_FAST_stack (E : Env) (m : Mem) (args : List Val) (fuel : Nat) (hs :
    StackRoom E m 0) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackNeutral.bound (entry_neutral E fuel args) hs

end Bzip2.Bridge.Fn.unRLE_obuf_to_output_FAST
