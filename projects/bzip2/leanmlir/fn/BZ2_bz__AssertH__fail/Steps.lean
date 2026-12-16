import BZ2_bz__AssertH__fail.Program

/-!
# `BZ2_bz__AssertH__fail`: one step of each node of the imported program

The C (`bzlib.c:41-85`) prints a message to `stderr` (`bzlib.c:43-54`), a second one when
`errcode == 1007` (`bzlib.c:56-82`), and calls `exit(3)` (`bzlib.c:84`). Its IR (`ir.ll:8-24`) has
three blocks, which the importer cut at each call into the nodes of `fn` (`Program.lean:99-110`):

* 0 (`bb`, `ir.ll:10`): `%i = load ptr, ptr @stderr` into slot 1; on to node 1;
* 1: `%i1 = call ptr @BZ2_bzlibVersion()` (`ir.ll:11`) into slot 2; on to node 2;
* 2: on to node 3;
* 3: `%i2 = call i32 (ptr, ptr, ...) @fprintf(%i, @.str, %arg, %i1)` (`ir.ll:12`): slots 1, 6
  (the address of `@.str`), 0 (`errcode`) and 2; on to node 4;
* 4: `%i3 = icmp eq i32 %arg, 1007; br i1 %i3, label %bb4, label %bb7` (`ir.ll:13-14`): on to
  node 5 if slot 0 is 1007, to node 8 if it is another value, UB if it is poison;
* 5 (`bb4`, `ir.ll:17`): `%i5 = load ptr, ptr @stderr` into slot 3; on to node 6;
* 6: `%i6 = call i32 (ptr, ptr, ...) @fprintf(%i5, @.str.1)` (`ir.ll:18`); on to node 7;
* 7: `br label %bb7` (`ir.ll:19`): on to node 8;
* 8 (`bb7`): slot 8 := 3, the argument of `exit`; on to node 9;
* 9: `call void @exit(i32 noundef 3)` (`ir.ll:22`); on to node 10;
* 10: `unreachable` (`ir.ll:23`): on to node `-1`, that is `4294967295` (`tools/import_c.py:30`,
  `1011-1012`), which names no node: `Fn.step` is `throwUB` there (`Bzip2LeanMLIR/CFG.lean:144`);
* 11: `ret`, which nothing reaches.

Slot 9 holds the address `Env.global "stderr"` from the start (`fn.globals`, `Program.lean:96`;
`Fn.init0`). The call nodes are stepped by `step_call_value`/`step_call_poison`, for any `Env`.
-/

namespace Bzip2LeanMLIR.Fn.BZ2_bz__AssertH__fail

open LeanMLIR Bzip2LeanMLIR.CFG

/-- The slots of `fn`. -/
abbrev St := State fn.tys

theorem nodes0 : fn.nodes[0]? = some (.code [9] [1] node0) := rfl
theorem nodes1 : fn.nodes[1]? = some (.call "BZ2_bzlibVersion" [] [2] 2) := rfl
theorem nodes2 : fn.nodes[2]? = some (.code [] [] node2) := rfl
theorem nodes3 : fn.nodes[3]? = some (.call "fprintf" [1, 6, 0, 2] [4] 4) := rfl
theorem nodes4 : fn.nodes[4]? = some (.code [0] [] node4) := rfl
theorem nodes5 : fn.nodes[5]? = some (.code [9] [3] node5) := rfl
theorem nodes6 : fn.nodes[6]? = some (.call "fprintf" [3, 7] [5] 7) := rfl
theorem nodes7 : fn.nodes[7]? = some (.code [] [] node7) := rfl
theorem nodes8 : fn.nodes[8]? = some (.code [] [8] node8) := rfl
theorem nodes9 : fn.nodes[9]? = some (.call "exit" [8] [] 10) := rfl
theorem nodes10 : fn.nodes[10]? = some (.code [] [] node10) := rfl
theorem nodes11 : fn.nodes[11]? = some .ret := rfl

/-- There are 12 nodes: an index from 12 on names none. -/
theorem nodes_ge {k : Nat} (h : 12 ≤ k) : fn.nodes[k]? = none := by
  simp only [fn, List.getElem?_eq_none_iff, List.length_cons, List.length_nil]
  omega

section
variable (env : Env)

/-! ### Call nodes -/

/-- A call node whose call returns `vs` in memory `s'`: the results go to the slots `res`, and the
run goes on to node `next`. -/
theorem step_call_value {pc : Nat} {callee : String} {args res : List Nat} {next : Nat}
    (hpc : fn.nodes[pc]? = some (.call callee args res next)) (st : St) (s s' : GlobalState)
    (vs : HVector TyDenote.toType (res.map (slotTy fn.tys)))
    (h : (env.call callee (args.map (slotTy fn.tys)) (res.map (slotTy fn.tys)) (pick st args) :
      StateT GlobalState PoisonOr _) s = .value (vs, s')) :
    (fn.step env pc st : StateT GlobalState PoisonOr _) s =
      .value (.inl (next, write st res vs), s') := by
  rw [Fn.step_call env fn hpc, EffectM.bind_eq, h]
  rfl

/-- A call node whose call is UB is UB. -/
theorem step_call_poison {pc : Nat} {callee : String} {args res : List Nat} {next : Nat}
    (hpc : fn.nodes[pc]? = some (.call callee args res next)) (st : St) (s : GlobalState)
    (h : (env.call callee (args.map (slotTy fn.tys)) (res.map (slotTy fn.tys)) (pick st args) :
      StateT GlobalState PoisonOr _) s = .poison) :
    (fn.step env pc st : StateT GlobalState PoisonOr _) s = .poison := by
  rw [Fn.step_call env fn hpc, EffectM.bind_eq, h]
  rfl

/-! ### Code nodes -/

/-- Node 0, `%i = load ptr, ptr @stderr` (`ir.ll:10`): 64 bits loaded from the address in slot 9,
read as a pointer into slot 1; UB if the load is. On to node 1. -/
theorem step0 (st : St) (s : GlobalState) :
    (fn.step env 0 st : StateT GlobalState PoisonOr _) s =
      ((liftM (SLLVM.load (st 9) 64) : EffectM (LLVM.IntW 64)) s >>= fun x =>
        .value (.inl (1, Function.update st 1 (SLLVM.intToPtr x.1)), x.2)) := by
  rw [Fn.step_code env fn nodes0]
  simp only [pick_cons, pick_nil]
  simp only [node0, op]; sllvm_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons, write_nil,
    EffectM.pure_eq, PoisonOr.value_bind]
  rfl

/-- Node 2: on to node 3, the first `fprintf`. -/
theorem step2 (st : St) (s : GlobalState) :
    (fn.step env 2 st : StateT GlobalState PoisonOr _) s = .value (.inl (3, st), s) := by
  rw [Fn.step_code env fn nodes2]
  simp only [pick_nil]
  simp only [node2, op]; sllvm_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value, write_nil,
    EffectM.pure_eq, PoisonOr.value_bind]
  rfl

/-- Node 4, `if (errcode == 1007)` (`bzlib.c:56`, `ir.ll:13-14`), with `errcode` poison: UB (a
branch on poison). -/
theorem step4_poison (st : St) (s : GlobalState) (h : st 0 = (PoisonOr.poison : LLVM.IntW 32)) :
    (fn.step env 4 st : StateT GlobalState PoisonOr _) s = .poison := by
  rw [Fn.step_code env fn nodes4]
  simp only [pick_cons, pick_nil]
  rw [h]
  simp only [node4, op]
  simp -failIfUnchanged only [SLLVM.Op.select, InstCombine.LLVM.Op.select]
  sllvm_denote
  rfl

/-- Node 4, `if (errcode == 1007)` (`bzlib.c:56`, `ir.ll:13-14`), with `errcode` the value `e`: on
to node 5 (`bb4`, the second message) if `e = 1007`, else to node 8 (`bb7`, `exit`). -/
theorem step4_value (st : St) (s : GlobalState) (e : BitVec 32)
    (h : st 0 = (PoisonOr.value e : LLVM.IntW 32)) :
    (fn.step env 4 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if e = BitVec.ofInt 32 1007 then 5 else 8, st), s) := by
  rw [Fn.step_code env fn nodes4]
  simp only [pick_cons, pick_nil]
  rw [h]
  simp only [node4, op]
  simp -failIfUnchanged only [SLLVM.Op.select, InstCombine.LLVM.Op.select]
  sllvm_denote
  by_cases he : e = BitVec.ofInt 32 1007
  · simp only [he, ite_true, hvector_head_cons, hvector_tail_cons, getOrUB_value, write_nil,
      EffectM.pure_eq, PoisonOr.value_bind]
    rfl
  · simp only [he, ite_false, hvector_head_cons, hvector_tail_cons, getOrUB_value, write_nil,
      EffectM.pure_eq, PoisonOr.value_bind]
    rfl

/-- Node 5, `%i5 = load ptr, ptr @stderr` (`ir.ll:17`): as node 0, into slot 3. On to node 6. -/
theorem step5 (st : St) (s : GlobalState) :
    (fn.step env 5 st : StateT GlobalState PoisonOr _) s =
      ((liftM (SLLVM.load (st 9) 64) : EffectM (LLVM.IntW 64)) s >>= fun x =>
        .value (.inl (6, Function.update st 3 (SLLVM.intToPtr x.1)), x.2)) := by
  rw [Fn.step_code env fn nodes5]
  simp only [pick_cons, pick_nil]
  simp only [node5, op]; sllvm_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons, write_nil,
    EffectM.pure_eq, PoisonOr.value_bind]
  rfl

/-- Node 7, `br label %bb7` (`ir.ll:19`): on to node 8. -/
theorem step7 (st : St) (s : GlobalState) :
    (fn.step env 7 st : StateT GlobalState PoisonOr _) s = .value (.inl (8, st), s) := by
  rw [Fn.step_code env fn nodes7]
  simp only [pick_nil]
  simp only [node7, op]; sllvm_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value, write_nil,
    EffectM.pure_eq, PoisonOr.value_bind]
  rfl

/-- Node 8, the start of `bb7`: slot 8, the argument of `exit`, becomes 3 (`bzlib.c:84`). On to
node 9, the call of `exit`. -/
theorem step8 (st : St) (s : GlobalState) :
    (fn.step env 8 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (9, Function.update st 8 (PoisonOr.value (BitVec.ofInt 32 3) : LLVM.IntW 32)),
        s) := by
  rw [Fn.step_code env fn nodes8]
  simp only [pick_nil]
  simp only [node8, op]; sllvm_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons, write_nil,
    EffectM.pure_eq, PoisonOr.value_bind]
  rfl

/-- Node 10, `unreachable` after `exit` (`ir.ll:23`): on to node `-1` as an unsigned index,
`4294967295`. -/
theorem step10 (st : St) (s : GlobalState) :
    (fn.step env 10 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (4294967295, st), s) := by
  rw [Fn.step_code env fn nodes10]
  simp only [pick_nil]
  simp only [node10, op]; sllvm_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value, write_nil,
    EffectM.pure_eq, PoisonOr.value_bind]
  rfl

/-- Node `4294967295` does not exist: its step is UB (`Fn.step`, `Bzip2LeanMLIR/CFG.lean:144`). -/
theorem step_unreachable (st : St) (s : GlobalState) :
    (fn.step env 4294967295 st : StateT GlobalState PoisonOr _) s = .poison := by
  simp only [Fn.step, nodes_ge (by norm_num : 12 ≤ 4294967295)]
  rfl

/-! ### Runs -/

/-- A step that goes on to node `pc'` in state `st'` and memory `s'`: `n + 1` steps from `pc` are
`n` steps from `pc'`. -/
theorem runFuel_step {pc pc' : Nat} {st st' : St} {s s' : GlobalState} (n : Nat)
    (h : (fn.step env pc st : StateT GlobalState PoisonOr _) s = .value (.inl (pc', st'), s')) :
    (fn.runFuel env (n + 1) pc st : StateT GlobalState PoisonOr _) s =
      (fn.runFuel env n pc' st' : StateT GlobalState PoisonOr _) s' := by
  rw [Fn.runFuel_succ, EffectM.bind_eq, h]
  rfl

end

end Bzip2LeanMLIR.Fn.BZ2_bz__AssertH__fail
