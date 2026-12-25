import fn.bz_config_ok.Lifted
import Bzip2.Bridge.Proofs.Ops

/-!
# `bz_config_ok`, lifted from C, returns 1

`Bzip2.Bridge.Fn.bz_config_ok.lifted` is `bz_config_ok` (`bzlib.c:90-97`) as
`bridge/tools/lift_llvm.py` lifts it from Clang's LLVM IR. The C checks the sizes of three
types and returns 0 if any is not the one libbz2 expects (`bzlib.c:93-95`: `int` 4 bytes, `short`
2, `char` 1), and 1 otherwise (`bzlib.c:96`). Each `sizeof` comparison is an integer constant
expression, and Clang decides it when it compiles: on the target the lifter compiles for
(`x86_64-pc-linux-gnu`, Clang 14, where all three sizes are the expected ones) Clang's IR, even
before `opt`, is the one block `bb: ret i32 1` (the header of `Lifted.lean`). The lifted block is
`pure (.ret (Bits.ofBitVec (1 : BitVec 32)))`: no memory access, no arithmetic, no call.

* `bz_config_ok_returns`: in any `Env`, from any memory, with one block of fuel or more, the run
  returns the fully defined 32-bit 1 and leaves the memory as it was. So there is no undefined
  behaviour and the function returns, whatever the `Env` and the memory.
* `bz_config_ok_safe` (L1): the statement `bridge/AGENTS.md` gives for L1, from it.

`Spec.lean` says what a caller may assume of `E.call "bz_config_ok"`.

L1 is this function's highest level: no Oracle function corresponds to it
(`trial/oracle-map.tsv`: the Oracle takes the check as true), so there is no L2 statement to
prove.
-/

namespace Bzip2.Bridge.Fn.bz_config_ok

open Bzip2.Bridge

/-- **The run.** In any `Env`, from any memory `m`, with one block of fuel or more (the function
is one block): no undefined behaviour, the function returns 1, every bit of it defined, and the
memory is `m`, unchanged. -/
theorem bz_config_ok_returns (E : Env) (m : Mem) (_hstack : StackRoom E m 0) (fuel : Nat) :
    (lifted E (fuel + 1)).run m = .ok (Bits.ofBitVec (1 : BitVec 32), m) := by
  simp only [lifted, run_step_succ, step, bb, run_pure]

/-- **L1, safe**, in the form `bridge/AGENTS.md` gives: no undefined behaviour, and the function
returns, in any `Env` and from any memory, with `k = 1` block of fuel and any more. -/
theorem bz_config_ok_safe (E : Env) (m : Mem) (hstack : StackRoom E m 0) :
    ∃ k, ∀ fuel, ∃ r m', (lifted E (fuel + k)).run m = .ok (r, m') :=
  ⟨1, fun fuel => ⟨_, _, bz_config_ok_returns E m hstack fuel⟩⟩

end Bzip2.Bridge.Fn.bz_config_ok
