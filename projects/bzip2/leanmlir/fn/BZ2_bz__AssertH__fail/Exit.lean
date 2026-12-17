import BZ2_bz__AssertH__fail.Steps
import BZ2_bzlibVersion.Spec

/-!
# `BZ2_bz__AssertH__fail` reaches `exit(3)` with no UB on the way

`UB.lean` shows that every run is UB: if nothing before it is, the call `exit(3)` returns (or is
UB itself) and the function reaches `unreachable`. This module shows that, under hypotheses on
the environment, nothing before that call is UB: what L1 would say if the track could express
that `exit` does not return (the results record's `blocked`).

`assertH_fail_reaches_exit`: if `errcode` is a value `e` (not poison), the address of `stderr` is
a pointer `q` with 8 bytes readable in the memory `s` (`Readable s q 8`), and `fprintf` returns
without UB at both call sites' types and keeps those 8 bytes readable, then after `k` steps from
the entry (6, or 9 when `e = 1007`) with no UB the run is at node 9, the call
`exit(i32 noundef 3)` (`ir.ll:22`, `nodes9`), with 3 in its argument's slot 8: for every `m`,
`k + m` steps from the entry are `m` steps from there.

The path: node 0 loads `stderr` (`bzlib.c:43`, `ir.ll:10`; `load_readable`), node 1 calls
`BZ2_bzlibVersion` (`bzlib.c:53`), which returns with no UB and leaves the memory as it was
(`BZ2_bzlibVersion.callee_eq`, its proved spec), node 3 is the first `fprintf` (`bzlib.c:43-54`),
node 4 tests `errcode == 1007` (`bzlib.c:56`); if it holds, node 5 loads `stderr` again
(`bzlib.c:57`, `ir.ll:17`) and node 6 is the second `fprintf` (`bzlib.c:57-81`); node 8 sets the
argument of `exit` to 3 (`bzlib.c:84`).

Memory facts restated here: `run_liftM` and the `MemorySSAM` run lemmas are those of
`fn/BZ2_hbCreateDecodeTables/Mem.lean`, `fn/bsW/Mem.lean` and `fn/add_pair_to_block/Mem.lean`,
which this task may not import (they are not callees); `load_readable` is their `load_value`
without naming the bits. The results record lists them as follow-ups for the shared library.
-/

namespace Bzip2LeanMLIR.Fn.BZ2_bz__AssertH__fail

open LeanMLIR Bzip2LeanMLIR.CFG

/-! ### Memory -/

/-- `w` bytes from `q` lie in a block that is live in `s`. -/
def Readable (s : GlobalState) (q : Pointer) (w : Nat) : Prop :=
  ∃ n, ∃ B : BitVec (8 * n), s.mem.mem[q.id]? = some (.live ⟨n, B⟩) ∧ q.offset.toNat + w ≤ n

theorem run_liftM {α : Type} (x : MemorySSAM α) (s : GlobalState) :
    (liftM x : EffectM α) s =
      match x s.mem with
      | .poison => .poison
      | .value ⟨y, m⟩ => .value ⟨y, { s with mem := m }⟩ := by
  rcases s with ⟨alloc, mem⟩
  rfl

theorem run_bind_m {α β : Type} (x : MemorySSAM α) (f : α → MemorySSAM β) (m : MemoryState) :
    (x >>= f) m = (x m >>= fun p => f p.1 p.2) := rfl
theorem run_pure_m {α : Type} (a : α) (m : MemoryState) :
    (pure a : MemorySSAM α) m = .value (a, m) := rfl
theorem run_get_m (m : MemoryState) :
    (getThe MemoryState : MemorySSAM _) m = .value (m, m) := rfl
theorem run_throwUBIf_m (q : Prop) [Decidable q] (m : MemoryState) (hq : ¬ q) :
    (throwUBIf q : MemorySSAM Unit) m = .value ((), m) := by
  simp only [throwUBIf, hq, ite_false]; rfl

/-- A load of 64 bits at `q`, where 8 bytes are readable: no UB, some value, the memory
unchanged. -/
theorem load_readable (s : GlobalState) (q : Pointer) (h : Readable s q 8) :
    ∃ v, (liftM (SLLVM.load (.value q) 64) : EffectM (LLVM.IntW 64)) s = .value (.value v, s) := by
  obtain ⟨n, B, hb, hin⟩ := h
  refine ⟨B.extractLsb' (8 * q.offset.toNat) 64, ?_⟩
  rw [run_liftM]
  have hm : s.mem[q.id]? = some (.live ⟨n, B⟩) := hb
  simp only [SLLVM.load, SLLVM.getLiveBlockOrUB]
  simp only [run_bind_m, run_pure_m, run_get_m, PoisonOr.value_bind, PoisonOr.getOrUB, hm]
  rw [run_throwUBIf_m _ _ (by simp only [Pointer.offsetInBits, LiveBlock.lengthInBits]; omega)]
  simp only [PoisonOr.value_bind, Pointer.offsetInBits]

/-! ### Slots and environment -/

/-- Writing slots `l` leaves every other slot as it was. -/
theorem write_apply_of_not_mem {tys : List Ty} : ∀ (st : State tys) (l : List Nat)
    (vs : HVector TyDenote.toType (l.map (slotTy tys))) (i : Nat), i ∉ l → write st l vs i = st i
  | _, [], .nil, _, _ => rfl
  | st, j :: l, .cons x xs, i, h => by
    rw [write_cons, write_apply_of_not_mem _ l xs i (fun h' => h (List.mem_cons_of_mem _ h')),
      Function.update_of_ne (fun h' => h (by simp [h']))]

/-- `env X` binds `BZ2_bzlibVersion` to its imported program (`Program.lean:115-116`). -/
theorem env_call_bzlibVersion (X : Env) :
    (env X).call "BZ2_bzlibVersion" = BZ2_bzlibVersion.fn.callee (BZ2_bzlibVersion.env X) := by
  simp [env, Env.bind]

/-- `env X` leaves every other call (`fprintf`, `exit`) to `X`. -/
theorem env_call_other (X : Env) (name : String) (h : name ≠ "BZ2_bzlibVersion") :
    (env X).call name = X.call name := by
  simp [env, Env.bind, h]

/-- On entry, slot 0 is the argument `errcode`. -/
theorem init_slot0 (env : Env) (e : BitVec 32) :
    fn.init env ((PoisonOr.value e : LLVM.IntW 32) ::ₕ .nil) 0 =
      (PoisonOr.value e : LLVM.IntW 32) := rfl

/-- On entry, slot 9 is the address the environment gives `stderr`. -/
theorem init_slot9 (env : Env) (e : BitVec 32) :
    fn.init env ((PoisonOr.value e : LLVM.IntW 32) ::ₕ .nil) 9 =
      (env.global "stderr" : SLLVM.Ptr) := rfl

/-! ### The run up to `exit(3)` -/

/-- **`BZ2_bz__AssertH__fail` reaches `exit(3)` with no UB on the way.** If `errcode` is the value
`e`, `X.global "stderr"` is a pointer `q` with 8 bytes readable in `s`, and `X`'s `fprintf`, at
the types of the call `fprintf(stderr, fmt, errcode, BZ2_bzlibVersion())` (`bzlib.c:43-54`),
returns with no UB from any memory where those bytes are readable and keeps them readable, and
at the types of `fprintf(stderr, msg)` (`bzlib.c:57-81`) returns with no UB from any such memory,
then `k` steps from the entry (6, or 9 when `e = 1007`) have no UB and lead to node 9, the call
`exit(i32 noundef 3)` (`nodes9`, `ir.ll:22`), in a state whose slot 8, the call's argument, holds
3. -/
theorem assertH_fail_reaches_exit (X : Env) (q : Pointer)
    (hq : X.global "stderr" = (PoisonOr.value q : SLLVM.Ptr))
    (hpf4 : ∀ (vs : HVector TyDenote.toType
        [SLLVM.Ty.ptr, SLLVM.Ty.ptr, SLLVM.Ty.bitvec 32, SLLVM.Ty.ptr]) (s : GlobalState),
      Readable s q 8 → ∃ r s', (X.call "fprintf"
        [SLLVM.Ty.ptr, SLLVM.Ty.ptr, SLLVM.Ty.bitvec 32, SLLVM.Ty.ptr] [SLLVM.Ty.bitvec 32] vs :
          StateT GlobalState PoisonOr _) s = .value (r, s') ∧ Readable s' q 8)
    (hpf2 : ∀ (vs : HVector TyDenote.toType [SLLVM.Ty.ptr, SLLVM.Ty.ptr]) (s : GlobalState),
      Readable s q 8 → ∃ r s', (X.call "fprintf" [SLLVM.Ty.ptr, SLLVM.Ty.ptr]
        [SLLVM.Ty.bitvec 32] vs : StateT GlobalState PoisonOr _) s = .value (r, s'))
    (e : BitVec 32) (s : GlobalState) (hs : Readable s q 8) :
    ∃ (k : Nat) (st : St) (s' : GlobalState),
      st 8 = (PoisonOr.value (BitVec.ofInt 32 3) : LLVM.IntW 32) ∧
      ∀ m, (fn.runFuel (env X) (k + m) 0
          (fn.init (env X) ((PoisonOr.value e : LLVM.IntW 32) ::ₕ .nil)) :
            StateT GlobalState PoisonOr _) s =
        (fn.runFuel (env X) m 9 st : StateT GlobalState PoisonOr _) s' := by
  -- the slots on entry
  let st0 : St := fn.init (env X) ((PoisonOr.value e : LLVM.IntW 32) ::ₕ .nil)
  have h0 : st0 0 = (PoisonOr.value e : LLVM.IntW 32) := init_slot0 (env X) e
  have h9 : st0 9 = (PoisonOr.value q : SLLVM.Ptr) := (init_slot9 (env X) e).trans hq
  -- node 0: `%i = load ptr, ptr @stderr`
  obtain ⟨v, hv⟩ := load_readable s q hs
  let st1 : St := Function.update st0 1 (SLLVM.intToPtr (PoisonOr.value v))
  have e0 : (fn.step (env X) 0 st0 : StateT GlobalState PoisonOr _) s =
      .value (.inl (1, st1), s) := by
    rw [step0, h9, hv, PoisonOr.value_bind]
  -- node 1: `%i1 = call ptr @BZ2_bzlibVersion()`, by its spec
  let st2 : St := write st1 [2] ((X.global "bzlib.c:.str.5" : SLLVM.Ptr) ::ₕ .nil)
  have e1 : (fn.step (env X) 1 st1 : StateT GlobalState PoisonOr _) s =
      .value (.inl (2, st2), s) :=
    step_call_value (env X) nodes1 st1 s s _
      (by rw [env_call_bzlibVersion]; exact BZ2_bzlibVersion.callee_eq X _ s)
  -- node 2
  have e2 : (fn.step (env X) 2 st2 : StateT GlobalState PoisonOr _) s =
      .value (.inl (3, st2), s) := step2 (env X) st2 s
  -- node 3: the first `fprintf`
  obtain ⟨r, s1, hr, hs1⟩ := hpf4 (pick st2 [1, 6, 0, 2]) s hs
  let st3 : St := write st2 [4] r
  have e3 : (fn.step (env X) 3 st2 : StateT GlobalState PoisonOr _) s =
      .value (.inl (4, st3), s1) :=
    step_call_value (env X) nodes3 st2 s s1 r
      (by rw [env_call_other X "fprintf" (by decide)]; exact hr)
  have h30 : st3 0 = (PoisonOr.value e : LLVM.IntW 32) := by
    show write st2 [4] r 0 = _
    rw [write_apply_of_not_mem st2 [4] r 0 (by decide)]
    show write st1 [2] _ 0 = _
    rw [write_apply_of_not_mem st1 [2] _ 0 (by decide)]
    show Function.update st0 1 _ 0 = _
    rw [Function.update_of_ne (by decide), h0]
  have h39 : st3 9 = (PoisonOr.value q : SLLVM.Ptr) := by
    show write st2 [4] r 9 = _
    rw [write_apply_of_not_mem st2 [4] r 9 (by decide)]
    show write st1 [2] _ 9 = _
    rw [write_apply_of_not_mem st1 [2] _ 9 (by decide)]
    show Function.update st0 1 _ 9 = _
    rw [Function.update_of_ne (by decide), h9]
  -- node 4: `errcode == 1007`
  have e4 := step4_value (env X) st3 s1 e h30
  by_cases he : e = BitVec.ofInt 32 1007
  · simp only [he, ↓reduceIte] at e4
    -- node 5: `%i5 = load ptr, ptr @stderr`
    obtain ⟨v', hv'⟩ := load_readable s1 q hs1
    let st4 : St := Function.update st3 3 (SLLVM.intToPtr (PoisonOr.value v'))
    have e5 : (fn.step (env X) 5 st3 : StateT GlobalState PoisonOr _) s1 =
        .value (.inl (6, st4), s1) := by
      rw [step5, h39, hv', PoisonOr.value_bind]
    -- node 6: the second `fprintf`
    obtain ⟨r', s2, hr'⟩ := hpf2 (pick st4 [3, 7]) s1 hs1
    let st5 : St := write st4 [5] r'
    have e6 : (fn.step (env X) 6 st4 : StateT GlobalState PoisonOr _) s1 =
        .value (.inl (7, st5), s2) :=
      step_call_value (env X) nodes6 st4 s1 s2 r'
        (by rw [env_call_other X "fprintf" (by decide)]; exact hr')
    -- nodes 7 and 8: on to `bb7`, the argument 3
    have e7 := step7 (env X) st5 s2
    have e8 := step8 (env X) st5 s2
    refine ⟨9, Function.update st5 8 (PoisonOr.value (BitVec.ofInt 32 3) : LLVM.IntW 32), s2,
      Function.update_self _ _ _, fun m => ?_⟩
    rw [Nat.add_comm]
    exact (runFuel_step _ _ e0).trans <| (runFuel_step _ _ e1).trans <|
      (runFuel_step _ _ e2).trans <| (runFuel_step _ _ e3).trans <| (runFuel_step _ _ e4).trans <|
      (runFuel_step _ _ e5).trans <| (runFuel_step _ _ e6).trans <| (runFuel_step _ _ e7).trans <|
      runFuel_step _ _ e8
  · simp only [he, ↓reduceIte] at e4
    -- node 8: the argument 3
    have e8 := step8 (env X) st3 s1
    refine ⟨6, Function.update st3 8 (PoisonOr.value (BitVec.ofInt 32 3) : LLVM.IntW 32), s1,
      Function.update_self _ _ _, fun m => ?_⟩
    rw [Nat.add_comm]
    exact (runFuel_step _ _ e0).trans <| (runFuel_step _ _ e1).trans <|
      (runFuel_step _ _ e2).trans <| (runFuel_step _ _ e3).trans <| (runFuel_step _ _ e4).trans <|
      runFuel_step _ _ e8

/-! ### The hypotheses can hold

An environment and a memory that meet every hypothesis of `assertH_fail_reaches_exit`, so the
theorem is not vacuous: `stderr` at offset 0 of block 1, an 8-byte live block, and every call
returning default values with the memory unchanged. -/

namespace Example

/-- A value of every type: `dflt` (poison for integers and pointers). -/
def dflts : (l : List Ty) → HVector TyDenote.toType l
  | [] => .nil
  | t :: l => .cons (dflt t) (dflts l)

/-- `stderr` at block 1, offset 0; every call returns `dflts`, with the memory unchanged. -/
def X0 : Env where
  global := fun n =>
    if n = "stderr" then (PoisonOr.value ⟨⟨1⟩, 0⟩ : SLLVM.Ptr) else PoisonOr.poison
  call := fun _ _ rets _ => pure (dflts rets)
  callPtr := fun _ _ rets _ => pure (dflts rets)

/-- A memory where block 1 is live, 8 bytes long. -/
def s0 : GlobalState :=
  { alloc := ⟨2⟩, mem := { mem := (∅ : Std.HashMap BlockId Block).insert ⟨1⟩ (.live ⟨8, 0⟩) } }

theorem s0_readable : Readable s0 ⟨⟨1⟩, 0⟩ 8 :=
  ⟨8, 0, by simp [s0], by decide⟩

example (e : BitVec 32) : ∃ (k : Nat) (st : St) (s' : GlobalState),
      st 8 = (PoisonOr.value (BitVec.ofInt 32 3) : LLVM.IntW 32) ∧
      ∀ m, (fn.runFuel (env X0) (k + m) 0
          (fn.init (env X0) ((PoisonOr.value e : LLVM.IntW 32) ::ₕ .nil)) :
            StateT GlobalState PoisonOr _) s0 =
        (fn.runFuel (env X0) m 9 st : StateT GlobalState PoisonOr _) s' :=
  assertH_fail_reaches_exit X0 ⟨⟨1⟩, 0⟩ (by simp [X0])
    (fun _ s h => ⟨_, s, rfl, h⟩) (fun _ s _ => ⟨_, s, rfl⟩) e s0 s0_readable

end Example

end Bzip2LeanMLIR.Fn.BZ2_bz__AssertH__fail
