import myfeof.Program

/-!
# Safety and termination of `myfeof`

The imported program tests the result of `fgetc` against EOF and calls `ungetc`
only on the other branch (`bzlib.c:906-912`). The hypotheses describe the two stdio
calls through the external environment, using the stream pointer passed by
`BZ2_bzRead` (`bzlib.c:1192`, `bzlib.c:1207`). They allow both EOF and read errors
to produce the sentinel. A failed pushback is allowed because the C discards the
result (`bzlib.c:910-911`).
-/

namespace Bzip2LeanMLIR.Fn.myfeof

open LeanMLIR Bzip2LeanMLIR.CFG

private theorem step_entry (X : Env) (st : State fn.tys) (s : GlobalState) :
    (fn.step X 0 st : StateT GlobalState PoisonOr _) s = .value (.inl (1, st), s) :=
  rfl

private theorem step_fgetc (X : Env) (st : State fn.tys) (s sRead : GlobalState)
    (c : BitVec 32)
    (h : (X.call "fgetc" [.ptr] [SLLVM.Ty.bitvec 32] (st 0 ::ₕ .nil) :
      StateT GlobalState PoisonOr _) s = .value (.value c ::ₕ .nil, sRead)) :
    (fn.step X 1 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (2, Function.update st 2 (.value c)), sRead) := by
  rw [Fn.step_call X fn (show fn.nodes[1]? = some (.call "fgetc" [0] [2] 2) from rfl)]
  simp only [EffectM.bind_eq, pick_cons, pick_nil]
  erw [h]
  rfl

private theorem step_test (X : Env) (st : State fn.tys) (s : GlobalState) (c : BitVec 32)
    (hc : st 2 = .value c) :
    (fn.step X 2 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if c = -1#32 then 6 else 3,
        Function.update st 1 (if c = -1#32 then .value 1 else st 1)), s) := by
  rw [Fn.step_code X fn (show fn.nodes[2]? = some (.code [2, 1] [1] node2) from rfl)]
  simp only [pick_cons, pick_nil, hc, node2, op, SLLVM.Op.select]; sllvm_denote
  by_cases heof : c = -1#32
  · simp only [ite_eq_left heof]
    rfl
  · simp only [ite_eq_right heof]
    rfl

private theorem step_before_ungetc (X : Env) (st : State fn.tys) (s : GlobalState) :
    (fn.step X 3 st : StateT GlobalState PoisonOr _) s = .value (.inl (4, st), s) :=
  rfl

private theorem step_ungetc (X : Env) (st : State fn.tys) (sRead sPush : GlobalState)
    (result : LLVM.IntW 32)
    (h : (X.call "ungetc" [SLLVM.Ty.bitvec 32, .ptr] [SLLVM.Ty.bitvec 32]
        (st 2 ::ₕ st 0 ::ₕ .nil) : StateT GlobalState PoisonOr _) sRead =
      .value (result ::ₕ .nil, sPush)) :
    (fn.step X 4 st : StateT GlobalState PoisonOr _) sRead =
      .value (.inl (5, Function.update st 3 result), sPush) := by
  rw [Fn.step_call X fn (show fn.nodes[4]? = some (.call "ungetc" [2, 0] [3] 5) from rfl)]
  simp only [EffectM.bind_eq, pick_cons, pick_nil]
  erw [h]
  rfl

private theorem step_after_ungetc (X : Env) (st : State fn.tys) (s : GlobalState) :
    (fn.step X 5 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (6, Function.update st 1 (.value 0)), s) :=
  rfl

private theorem step_join (X : Env) (st : State fn.tys) (s : GlobalState) :
    (fn.step X 6 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (7, Function.update st 4 (st 1)), s) :=
  rfl

private theorem step_ret (X : Env) (st : State fn.tys) (s : GlobalState) :
    (fn.step X 7 st : StateT GlobalState PoisonOr _) s = .value (.inr (st 4 ::ₕ .nil), s) :=
  rfl

private theorem run_from_join (X : Env) (st : State fn.tys) (s : GlobalState) (n : Nat) :
    (fn.runFuel X (n + 2) 6 st : StateT GlobalState PoisonOr _) s =
      .value (some (st 1 ::ₕ .nil), s) := by
  rw [Fn.runFuel_succ, EffectM.bind_eq, step_join]
  simp only [PoisonOr.value_bind]
  rw [Fn.runFuel_succ, EffectM.bind_eq, step_ret]
  simp only [PoisonOr.value_bind, EffectM.pure_eq, Function.update_self]

/-- Under the stdio call hypotheses, the imported `myfeof` returns safely. It returns
`1` with the state left by `fgetc` when it returns `-1`, and `0` with the state left
by `ungetc` otherwise. -/
theorem myfeof_safe (X : Env) (f : Pointer) (s sRead : GlobalState) (c : BitVec 32)
    (hGetc : (X.call "fgetc" [.ptr] [SLLVM.Ty.bitvec 32] (.value f ::ₕ .nil) :
      StateT GlobalState PoisonOr _) s = .value (.value c ::ₕ .nil, sRead))
    (hUngetc : c ≠ -1#32 → ∃ result sPush,
      (X.call "ungetc" [SLLVM.Ty.bitvec 32, .ptr] [SLLVM.Ty.bitvec 32]
        (.value c ::ₕ .value f ::ₕ .nil) : StateT GlobalState PoisonOr _) sRead =
          .value (result ::ₕ .nil, sPush)) :
    ∃ s', (sem X (.value f ::ₕ .nil) : StateT GlobalState PoisonOr _) s =
        .value (.value (if c = -1#32 then 1 else 0) ::ₕ .nil, s') ∧
      (c = -1#32 → s' = sRead) ∧
      (c ≠ -1#32 → ∃ result,
        (X.call "ungetc" [SLLVM.Ty.bitvec 32, .ptr] [SLLVM.Ty.bitvec 32]
          (.value c ::ₕ .value f ::ₕ .nil) : StateT GlobalState PoisonOr _) sRead =
            .value (result ::ₕ .nil, s')) := by
  let args : HVector TyDenote.toType fn.argTys := .value f ::ₕ .nil
  let initial := fn.init X args
  let afterRead := Function.update initial 2 (.value c)
  -- Eight steps suffice for either branch. The first two reach the test after `fgetc`.
  have hPrefix :
      (fn.runFuel X 8 0 initial : StateT GlobalState PoisonOr _) s =
        (fn.runFuel X 6 2 afterRead : StateT GlobalState PoisonOr _) sRead := by
    rw [Fn.runFuel_succ, EffectM.bind_eq, step_entry]
    simp only [PoisonOr.value_bind]
    rw [Fn.runFuel_succ, EffectM.bind_eq, step_fgetc X initial s sRead c hGetc]
    rfl
  have hRead : afterRead 2 = .value c := Function.update_self _ _ _
  by_cases heof : c = -1#32
  · refine ⟨sRead, Fn.run_of_runFuel X fn args s sRead 8 _ ?_, fun _ => rfl,
      fun h => (h heof).elim⟩
    rw [hPrefix, Fn.runFuel_succ, EffectM.bind_eq, step_test X afterRead sRead c hRead]
    simp only [ite_eq_left heof, PoisonOr.value_bind]
    rw [run_from_join X _ sRead 3, Function.update_self]
  · obtain ⟨result, sPush, hPush⟩ := hUngetc heof
    refine ⟨sPush, Fn.run_of_runFuel X fn args s sPush 8 _ ?_, fun h => (heof h).elim,
      fun _ => ⟨result, hPush⟩⟩
    let beforePush := Function.update afterRead 1 (afterRead 1)
    have hCall : (X.call "ungetc" [SLLVM.Ty.bitvec 32, .ptr] [SLLVM.Ty.bitvec 32]
        (beforePush 2 ::ₕ beforePush 0 ::ₕ .nil) : StateT GlobalState PoisonOr _) sRead =
      .value (result ::ₕ .nil, sPush) := by
      have hChar : beforePush 2 = .value c := rfl
      have hFile : beforePush 0 = .value f := rfl
      rw [hChar, hFile, hPush]
    rw [hPrefix, Fn.runFuel_succ, EffectM.bind_eq, step_test X afterRead sRead c hRead]
    simp only [ite_eq_right heof, PoisonOr.value_bind]
    rw [Fn.runFuel_succ, EffectM.bind_eq, step_before_ungetc]
    simp only [PoisonOr.value_bind]
    rw [Fn.runFuel_succ, EffectM.bind_eq, step_ungetc X beforePush sRead sPush result hCall]
    simp only [PoisonOr.value_bind]
    rw [Fn.runFuel_succ, EffectM.bind_eq, step_after_ungetc]
    simp only [PoisonOr.value_bind]
    rw [run_from_join X _ sPush 0, Function.update_self]

end Bzip2LeanMLIR.Fn.myfeof
