import fn.init_RL.Lifted
import fn.init_RL.State

/-!
# `init_RL`, lifted from C, writes its two fields and returns

`Bzip2.Bridge.Fn.init_RL.lifted` is `init_RL` (`bzlib.c:130-135`) as `bridge/tools/lift_llvm.py`
lifts it from Clang's LLVM IR: one block, `gep arg [92]`, a 32-bit store of 256 there with
`align 4` (`s->state_in_ch = 256`, `bzlib.c:133`), `gep arg [96]`, a 32-bit store of 0 there with
`align 8` (`s->state_in_len = 0`, `bzlib.c:134`), and `ret void`.

* `init_RL_returns`: in any `Env`, from a memory that meets `Hyps` (`State.lean`), with one block
  of fuel or more, the run returns and leaves exactly `after m sb so o`: the `EState`'s object
  with the two fields written, every other byte and object as it was.
* `init_RL_safe` (L1): the statement `bridge/AGENTS.md` gives for L1, from it.

`Spec.lean` says what a caller may assume of `E.call "init_RL"`. L1 is this function's highest
level: no Oracle function corresponds to it (`trial/oracle-map.tsv:13`).
-/

namespace Bzip2.Bridge.Fn.init_RL

open Bzip2.Bridge

/-- **The run.** In any `Env`, from a memory `m` in which `s = .mem sb so` meets `Hyps`, with one
block of fuel or more: no undefined behaviour, the function returns, and the memory is
`after m sb so o`, the two fields written and nothing else changed. -/
theorem init_RL_returns (E : Env) (m : Mem) (sb so : Nat) (o : Obj) (_hstack : StackRoom E m 0)
    (h : Hyps m sb so o) (fuel : Nat) :
    (lifted E (fuel + 1) (.mem sb (so : Int))).run m = .ok ((), after m sb so o) := by
  have hsz := h.size
  have hal := h.align
  have hlt := lt_size_of_get? h.obj
  -- the object after the first store, and the memory with it
  set o1 : Obj := { o with bytes := writeBytes o.bytes (so + 92) (encode 32 (256 : BitVec 32)) }
    with ho1
  have h1 : (m.set! sb o1)[sb]? = some o1 := by simp [Array.set!, hlt]
  have g1 : (gep (.mem sb (so : Int)) [92]).run m = .ok (.mem sb ((so + 92 : Nat) : Int), m) := by
    rw [run_gep h.obj h.live (by simp [inbounds]; omega)]
    simp
  have s1 : (store (Bits.ofBitVec (256 : BitVec 32)) (.mem sb ((so + 92 : Nat) : Int)) 4).run m =
      .ok ((), m.set! sb o1) := by
    rw [run_store h.obj h.live h.writable (by omega) (by simp; omega) (by omega),
      Int.toNat_natCast]
  have g2 : (gep (.mem sb (so : Int)) [96]).run (m.set! sb o1) =
      .ok (.mem sb ((so + 96 : Nat) : Int), m.set! sb o1) := by
    rw [run_gep h1 h.live (by simp [o1, inbounds, writeBytes_size]; omega)]
    simp
  have s2 : (store (Bits.ofBitVec (0 : BitVec 32)) (.mem sb ((so + 96 : Nat) : Int)) 8).run
      (m.set! sb o1) = .ok ((), after m sb so o) := by
    rw [run_store h1 h.live h.writable (by omega) (by simp [o1, writeBytes_size]; omega) (by omega),
      Int.toNat_natCast]
    simp [o1, after, newBytes, Array.set!]
  simp only [lifted, run_step_succ, step, bb, run_bind, g1, s1, g2, s2, run_pure]

/-- **L1, safe**, in the form `bridge/AGENTS.md` gives: no undefined behaviour, and the function
returns, in any `Env` and from any memory that meets `Hyps`, with `k = 1` block of fuel and any
more. -/
theorem init_RL_safe (E : Env) (m : Mem) (sb so : Nat) (o : Obj) (hstack : StackRoom E m 0)
    (h : Hyps m sb so o) :
    ∃ k, ∀ fuel, ∃ r m', (lifted E (fuel + k) (.mem sb (so : Int))).run m = .ok (r, m') :=
  ⟨1, fun fuel => ⟨_, _, init_RL_returns E m sb so o hstack h fuel⟩⟩

end Bzip2.Bridge.Fn.init_RL
