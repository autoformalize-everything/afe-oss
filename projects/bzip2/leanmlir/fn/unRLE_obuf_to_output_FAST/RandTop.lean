import unRLE_obuf_to_output_FAST.RandF

/-!
# `unRLE_obuf_to_output_FAST`: the call on any block

`rand_ends`: on a randomised block, the run from the entry (node 0) goes to the randomised loop
(node 1, `bzlib.c:540-587`), which is `smallLoop` (`rloop`), and ends as `Post` says for the
Oracle's `Output.run false o c.av`. With `plain_ends` (`FastTop`) this is the whole function:
`refines`.
-/

namespace Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST

open LeanMLIR Bzip2LeanMLIR.CFG
open Bzip2.Oracle Bzip2.Oracle.Decompress.Block
open Bzip2.Oracle.Stream.Decompress.Output (Regs smallLoop State Result)

set_option linter.unusedSimpArgs false

/-- The Oracle's `run` on a randomised block, by `smallLoop`'s result. -/
theorem run_rand {o : State} {avail : Nat} (ho : o.randomised = true) {r' : Regs} {b : Bool}
    (h : smallLoop o.tt true o.nblock (o.nblock + 4) (r0 o avail) = (r', b)) :
    Bzip2.Oracle.Stream.Decompress.Output.run false o avail =
      { state := o.save r', bytes := r'.out, avail := r'.avail, corrupt := b } := by
  simp only [r0] at h
  simp only [Bzip2.Oracle.Stream.Decompress.Output.run, ho, Bool.or_true, ↓reduceIte, h]

section
variable {env : Env} {c : Ctx} {rb : BitVec 8} {s0 s : GlobalState} {st : St}

/-- A randomised block: the run from node 0 ends as `Post` says for the Oracle's
`run false o c.av`. -/
theorem rand_ends {f0 : Fl} {o : State} (hc : c.Ok) (G : c.Good) (hM : M c rb s0 s f0)
    (hH : Holds c rb f0 o) (ho : o.randomised = true) (hK : RK c st) :
    Ends env 0 st s
      (Post c rb s0 f0 true (Bzip2.Oracle.Stream.Decompress.Output.run false o c.av)) := by
  have hrb : rb ≠ 0#8 := by rw [hH.rb, ho]; decide
  obtain ⟨hrn, hrp, hrn', hrp'⟩ := hH.rn ho
  refine e0 hc hM hK.s0 (fun _ => ?_) (fun h => absurd h hrb)
  have hFr : Fr c f0 (r0 o c.av) f0.lo f0.hi = f0 := by
    simp only [Fr, r0, ← hH.ch, ← hH.len, ← hrn, ← hrp, ← hH.tp, ← hH.k0, ← hH.used, ← hH.crc,
      ByteArray.size_empty, outp_zero, ← hH.next, ← hH.avail]
    rw [← hH.out]
  have hM1 : M c rb s0 s (Fr c f0 (r0 o c.av) f0.lo f0.hi) := by rw [hFr]; exact hM
  have hI : RI c (r0 o c.av) :=
    ⟨⟨by rw [hH.tt]; exact hH.tpLt, hrn', hrp'⟩, by rw [hH.nb]; exact hH.usedLe, hH.lenLt,
      by simp [r0]⟩
  refine rloop hc G (c.nb + 4) (r0 o c.av) st s f0.lo f0.hi (by omega) hI hM1 hK
    (fun st' s' lo' hi' h35 hM' => ?_)
  obtain ⟨⟨r', b⟩, hres⟩ : ∃ p, smallLoop c.tt true c.nb (c.nb + 4) (r0 o c.av) = p := ⟨_, rfl⟩
  have hrun := run_rand (avail := c.av) (r' := r') (b := b) ho
    (by rw [← hH.tt, ← hH.nb]; exact hres)
  rw [hres] at h35 hM'
  rw [hrun]
  refine e67 h35 (fun st'' h61 => e68 h61 ⟨rfl, ?_⟩)
  simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  exact ⟨lo', hi', hM'⟩

end

theorem init_63 (X : Env) (p : Pointer) :
    fn.init X (args p) 63 = X.global "BZ2_rNums" := rfl

/-- `unRLE_obuf_to_output_FAST` refines the Oracle's `Output.run false` (`small = false`): on
any block `o` that the memory holds (`Holds`), `sem X` returns (no UB, and it terminates:
`Fn.run` is UB on a run that does not return) with what `Post` says for
`Output.run false o avail_out`. -/
theorem refines (X : Env) (s : GlobalState) (c : Ctx) (rb : BitVec 8) (f0 : Fl) (o : State)
    (hc : c.Ok) (G : c.Good) (hM : M c rb s s f0) (hH : Holds c rb f0 o)
    (hT : X.global "BZ2_crc32Table" = PoisonOr.value c.pc)
    (hR : X.global "BZ2_rNums" = PoisonOr.value c.pr) :
    ∃ ret s', (sem X (args c.ps) : StateT GlobalState PoisonOr _) s = .value (ret, s') ∧
      Post c rb s f0 o.randomised
        (Bzip2.Oracle.Stream.Decompress.Output.run false o c.av) ret s' := by
  cases ho : o.randomised
  · exact sem_of_ends (plain_ends hc G hM hH ho (init_0 X c.ps) (by rw [init_62]; exact hT))
  · exact sem_of_ends (rand_ends hc G hM hH ho
      ⟨init_0 X c.ps, by rw [init_62]; exact hT, by rw [init_63]; exact hR⟩)

end Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST
