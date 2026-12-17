import BZ2_bz__AssertH__fail.Steps

/-!
# Every call of `BZ2_bz__AssertH__fail` is UB on this track

In C, `exit(3)` (`bzlib.c:84`) does not return: C11 7.22.4.4 ("The exit function cannot return
to its caller"), glibc declares it `__attribute__ ((__noreturn__))` (`/usr/include/stdlib.h:756`
in the image), and in clang's IR the call carries the attribute group `#9` (`ir.ll:22`), which
clang's full output defines as `{ noreturn nounwind }` (`ir.ll` leaves the definition out). So
the `unreachable` after it (`ir.ll:23`) is never executed.

The track's form has no call that does not return. An `Env` call is an `EffectM` computation
(`Bzip2LeanMLIR/CFG.lean:82-83`), and `EffectM` is `StateT GlobalState PoisonOr`: it gives back a
value and a memory, or it is UB (`poison`). The importer makes `exit` such a call (node 9,
`Program.lean:108`) and `unreachable` a jump to node `-1` (node 10; `tools/import_c.py:30`,
`1011-1012`), which names no node, so its step is UB (`Bzip2LeanMLIR/CFG.lean:144`). Whatever the
environment's `exit` does, the run is UB: if it returns, at node `-1`; if it is UB, there.

* `assertH_fail_ub`: for every environment `X` (every `fprintf`, `exit` and global address),
  every argument (even poison) and every memory `s`, `sem X args s = .poison`. Twelve steps are
  enough on every path (`uf0`), so `Fn.run_eq` gives `run`, which is then UB.
* `assertH_fail_not_safe`: so `AGENTS.md`'s L1 statement, `∃ r s', sem X args s = .value (r, s')`,
  is false for every `X`, `args` and `s`: no precondition other than a contradictory one makes it
  true, and L1 cannot be reached on this track (the results record's `blocked`).

`uf<k>` says that from node `k`, with any slots and memory, enough fuel ends in UB: by induction
backwards from node 10, one step at a time, whatever each call returns.
-/

namespace Bzip2LeanMLIR.Fn.BZ2_bz__AssertH__fail

open LeanMLIR Bzip2LeanMLIR.CFG

section
variable (env : Env)

/-- `n + 1` steps from `pc` are UB if the step at `pc` is UB, or goes on to a node from which `n`
steps are UB (no node of `fn` but node 11 returns, and the runs below never reach it). -/
theorem runFuel_poison {n pc : Nat} {st : St} {s : GlobalState}
    (h : ∀ r s', (fn.step env pc st : StateT GlobalState PoisonOr _) s = .value (r, s') →
      ∃ pc' st', r = .inl (pc', st') ∧
        (fn.runFuel env n pc' st' : StateT GlobalState PoisonOr _) s' = .poison) :
    (fn.runFuel env (n + 1) pc st : StateT GlobalState PoisonOr _) s = .poison := by
  rw [Fn.runFuel_succ, EffectM.bind_eq]
  rcases hs : (fn.step env pc st : StateT GlobalState PoisonOr _) s with _ | ⟨r, s'⟩
  · rfl
  · obtain ⟨pc', st', rfl, h'⟩ := h r s' hs
    exact h'

/-- A call node, whatever the call does: UB, or on to `next`, from which `n` steps are UB. -/
theorem call_poison {pc : Nat} {callee : String} {args res : List Nat} {next : Nat}
    (hpc : fn.nodes[pc]? = some (.call callee args res next)) (n : Nat)
    (hk : ∀ (st : St) (s : GlobalState),
      (fn.runFuel env n next st : StateT GlobalState PoisonOr _) s = .poison)
    (st : St) (s : GlobalState) :
    (fn.runFuel env (n + 1) pc st : StateT GlobalState PoisonOr _) s = .poison := by
  apply runFuel_poison
  intro r s' h
  rcases hc : (env.call callee (args.map (slotTy fn.tys)) (res.map (slotTy fn.tys))
      (pick st args) : StateT GlobalState PoisonOr _) s with _ | ⟨vs, s1⟩
  · rw [step_call_poison env hpc st s hc] at h; cases h
  · rw [step_call_value env hpc st s s1 vs hc] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (PoisonOr.value_inj.mp h)
    exact ⟨_, _, rfl, hk _ _⟩

/-- A node that loads from slot 9 (nodes 0 and 5), whatever the load does: UB, or on to `next`,
from which `n` steps are UB. -/
theorem load_poison {pc next : Nat} (upd : St → LLVM.IntW 64 → St) (n : Nat)
    (hstep : ∀ (st : St) (s : GlobalState),
      (fn.step env pc st : StateT GlobalState PoisonOr _) s =
        ((liftM (SLLVM.load (st 9) 64) : EffectM (LLVM.IntW 64)) s >>= fun x =>
          .value (.inl (next, upd st x.1), x.2)))
    (hk : ∀ (st : St) (s : GlobalState),
      (fn.runFuel env n next st : StateT GlobalState PoisonOr _) s = .poison)
    (st : St) (s : GlobalState) :
    (fn.runFuel env (n + 1) pc st : StateT GlobalState PoisonOr _) s = .poison := by
  apply runFuel_poison
  intro r s' h
  rw [hstep] at h
  rcases hl : ((liftM (SLLVM.load (st 9) 64) : EffectM (LLVM.IntW 64)) s) with _ | ⟨v, s1⟩
  · rw [hl] at h; cases h
  · rw [hl] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (PoisonOr.value_inj.mp h)
    exact ⟨_, _, rfl, hk _ _⟩

/-- Node `-1` (`4294967295`), where `unreachable` jumps: UB. -/
theorem uf_unreachable (n : Nat) (st : St) (s : GlobalState) :
    (fn.runFuel env (n + 1) 4294967295 st : StateT GlobalState PoisonOr _) s = .poison := by
  rw [Fn.runFuel_succ, EffectM.bind_eq, step_unreachable]
  rfl

theorem uf10 (n : Nat) (st : St) (s : GlobalState) :
    (fn.runFuel env (n + 2) 10 st : StateT GlobalState PoisonOr _) s = .poison :=
  runFuel_poison env fun r s' h => by
    rw [step10] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (PoisonOr.value_inj.mp h)
    exact ⟨_, _, rfl, uf_unreachable env n _ _⟩

/-- Node 9, `exit(3)`: whatever the environment's `exit` does, UB. -/
theorem uf9 (n : Nat) : ∀ (st : St) (s : GlobalState),
    (fn.runFuel env (n + 3) 9 st : StateT GlobalState PoisonOr _) s = .poison :=
  call_poison env nodes9 (n + 2) (uf10 env n)

theorem uf8 (n : Nat) (st : St) (s : GlobalState) :
    (fn.runFuel env (n + 4) 8 st : StateT GlobalState PoisonOr _) s = .poison :=
  runFuel_poison env fun r s' h => by
    rw [step8] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (PoisonOr.value_inj.mp h)
    exact ⟨_, _, rfl, uf9 env n _ _⟩

theorem uf7 (n : Nat) (st : St) (s : GlobalState) :
    (fn.runFuel env (n + 5) 7 st : StateT GlobalState PoisonOr _) s = .poison :=
  runFuel_poison env fun r s' h => by
    rw [step7] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (PoisonOr.value_inj.mp h)
    exact ⟨_, _, rfl, uf8 env n _ _⟩

theorem uf6 (n : Nat) : ∀ (st : St) (s : GlobalState),
    (fn.runFuel env (n + 6) 6 st : StateT GlobalState PoisonOr _) s = .poison :=
  call_poison env nodes6 (n + 5) (uf7 env n)

theorem uf5 (n : Nat) : ∀ (st : St) (s : GlobalState),
    (fn.runFuel env (n + 7) 5 st : StateT GlobalState PoisonOr _) s = .poison :=
  load_poison env (fun st v => Function.update st 3 (SLLVM.intToPtr v)) (n + 6) (step5 env)
    (uf6 env n)

theorem uf4 (n : Nat) (st : St) (s : GlobalState) :
    (fn.runFuel env (n + 8) 4 st : StateT GlobalState PoisonOr _) s = .poison := by
  apply runFuel_poison
  intro r s' h
  match h0 : (st 0 : LLVM.IntW 32) with
  | .poison => rw [step4_poison env st s h0] at h; cases h
  | .value e =>
    rw [step4_value env st s e h0] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (PoisonOr.value_inj.mp h)
    refine ⟨_, _, rfl, ?_⟩
    by_cases he : e = BitVec.ofInt 32 1007
    · simp only [he, ite_true]; exact uf5 env n _ _
    · simp only [he, ite_false]; exact uf8 env (n + 3) _ _

theorem uf3 (n : Nat) : ∀ (st : St) (s : GlobalState),
    (fn.runFuel env (n + 9) 3 st : StateT GlobalState PoisonOr _) s = .poison :=
  call_poison env nodes3 (n + 8) (uf4 env n)

theorem uf2 (n : Nat) (st : St) (s : GlobalState) :
    (fn.runFuel env (n + 10) 2 st : StateT GlobalState PoisonOr _) s = .poison :=
  runFuel_poison env fun r s' h => by
    rw [step2] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (PoisonOr.value_inj.mp h)
    exact ⟨_, _, rfl, uf3 env n _ _⟩

theorem uf1 (n : Nat) : ∀ (st : St) (s : GlobalState),
    (fn.runFuel env (n + 11) 1 st : StateT GlobalState PoisonOr _) s = .poison :=
  call_poison env nodes1 (n + 10) (uf2 env n)

/-- From the entry, with any slots and memory, 12 steps or more are UB. -/
theorem uf0 (n : Nat) : ∀ (st : St) (s : GlobalState),
    (fn.runFuel env (n + 12) 0 st : StateT GlobalState PoisonOr _) s = .poison :=
  load_poison env (fun st v => Function.update st 1 (SLLVM.intToPtr v)) (n + 11) (step0 env)
    (uf1 env n)

end

/-- **Every call of `BZ2_bz__AssertH__fail` is UB on this track.** For every environment `X`, every
argument list (`errcode`, even poison) and every memory `s`, the imported program run by the
track's semantics, `sem X = fn.run (env X)`, is UB: the `exit(3)` of `bzlib.c:84` is an `Env`
call, which either is UB or returns into the function, which then reaches `unreachable`; and any
UB before it only makes the run UB sooner. -/
theorem assertH_fail_ub (X : Env) (args : HVector TyDenote.toType fn.argTys) (s : GlobalState) :
    (sem X args : StateT GlobalState PoisonOr _) s = .poison := by
  have h12 := uf0 (env X) 0 (fn.init (env X) args) s
  rw [sem, Fn.run_eq (env X) fn args s 12 (by intro s' h; rw [h12] at h; cases h), h12]

/-- **`AGENTS.md`'s L1 statement is false for `BZ2_bz__AssertH__fail`**, for every environment,
argument list and memory: the function never returns without UB on this track. -/
theorem assertH_fail_not_safe (X : Env) (args : HVector TyDenote.toType fn.argTys)
    (s : GlobalState) :
    ¬ ∃ r s', (sem X args : StateT GlobalState PoisonOr _) s = .value (r, s') := by
  rintro ⟨r, s', h⟩
  rw [assertH_fail_ub] at h
  exact PoisonOr.poison_ne_value _ h

end Bzip2LeanMLIR.Fn.BZ2_bz__AssertH__fail
