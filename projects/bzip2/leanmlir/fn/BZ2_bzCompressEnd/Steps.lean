import BZ2_bzCompressEnd.Memory

/-!
# Steps of `BZ2_bzCompressEnd` (`bzlib.c:468-484`)

The stream and state are held in slots 0 and 2, the return phi in slot 1. The three
array frees have the same control flow with different field offsets and callback slots.
-/

namespace Bzip2LeanMLIR.Fn.BZ2_bzCompressEnd

open LeanMLIR Bzip2LeanMLIR.CFG

/-- The slots of the imported graph. -/
abbrev St := State fn.tys

/-- One step continuing at a new program counter. -/
def Next (X : Env) (pc : Nat) (st : St) (s : GlobalState) (pc' : Nat) (st' : St)
    (t : GlobalState) : Prop :=
  (fn.step (env X) pc st : StateT GlobalState PoisonOr _) s =
    .value (.inl (pc', st'), t)

/-- Pointer equality for the three guards and the array tests. -/
def same (p q : Pointer) : Bool := p.id == q.id && p.offset == q.offset

theorem same_iff (p q : Pointer) : same p q = true ↔ p = q := by
  cases p
  cases q
  simp [same]

theorem compare_eq (p q : Pointer) :
    SLLVM.icmpPtr .eq (ptr p) (ptr q) = PoisonOr.value (BitVec.ofBool (same p q)) := rfl

theorem compare_ne (p q : Pointer) :
    SLLVM.icmpPtr .ne (ptr p) (ptr q) = PoisonOr.value (BitVec.ofBool (!same p q)) := rfl

theorem zero_ptr :
    SLLVM.intToPtr (.value (BitVec.ofInt 64 0)) = ptr nullPtr := rfl

/-- A defined 32-bit return code. -/
abbrev v32 (i : Int) : LLVM.IntW 32 := PoisonOr.value (BitVec.ofInt 32 i)

/-- Simplify an imported code node, unfolding the composition in `select` first. -/
local macro "end_denote" n:ident : tactic => `(tactic|(
  unfold $n
  simp only [op, SLLVM.Op.select, InstCombine.LLVM.Op.select,
    Function.comp_apply]
  sllvm_denote))

variable (X : Env) (st : St) (s : GlobalState) {p e q : Pointer}

/-- The null stream guard (`bzlib.c:471`). -/
theorem step0 (hp : st 0 = ptr p) :
    Next X 0 st s (if same p nullPtr then 18 else 1)
      (Function.update st 1 (if same p nullPtr then v32 (-2) else st 1)) s := by
  unfold Next
  rw [Fn.step_code _ fn (show fn.nodes[0]? = some (.code [0, 1] [1] node0) from rfl)]
  simp only [pick_cons, pick_nil, hp]
  end_denote node0
  simp only [zero_ptr, compare_eq]
  cases same p nullPtr <;> rfl

/-- Read and test the state pointer (`bzlib.c:472-473`). -/
theorem step1 (hp : st 0 = ptr p) (h : Field s p 48 e) :
    Next X 1 st s (if same e nullPtr then 18 else 2)
      (Function.update (Function.update st 1 (if same e nullPtr then v32 (-2) else st 1))
        2 (ptr e)) s := by
  obtain ⟨w, hl, hw⟩ := h.load
  norm_cast at hl
  unfold Next
  rw [Fn.step_code _ fn (show fn.nodes[1]? = some (.code [0, 1] [1, 2] node1) from rfl)]
  simp only [pick_cons, pick_nil, hp]
  end_denote node1
  simp only [hl, PoisonOr.value_bind, hw, zero_ptr, compare_eq]
  cases same e nullPtr <;> rfl

/-- Check the back pointer (`bzlib.c:474`). -/
theorem step2 (hp : st 0 = ptr p) (he : st 2 = ptr e) (h : Field s e 0 q) :
    Next X 2 st s (if same q p then 3 else 18)
      (Function.update st 1 (if same q p then st 1 else v32 (-2))) s := by
  obtain ⟨w, hl, hw⟩ := h.load_base
  unfold Next
  rw [Fn.step_code _ fn (show fn.nodes[2]? = some (.code [2, 0, 1] [1] node2) from rfl)]
  simp only [pick_cons, pick_nil, hp, he]
  end_denote node2
  simp only [hl, PoisonOr.value_bind, hw, compare_ne]
  cases same q p <;> rfl

/-- The four calls, indexed by preparation node, source of the pointer, and byte offset. -/
inductive FreeSite (p e : Pointer) : Nat → Pointer → Nat → Prop where
  | arr1 : FreeSite p e 4 e 24
  | arr2 : FreeSite p e 8 e 32
  | ftab : FreeSite p e 12 e 40
  | state : FreeSite p e 15 p 48

/-- Each optional free begins with a null test (`bzlib.c:476-478`). -/
inductive ArraySite : Nat → Nat → Prop where
  | arr1 : ArraySite 3 24
  | arr2 : ArraySite 7 32
  | ftab : ArraySite 11 40

variable {pc d : Nat}

/-- The test skips three nodes when the corresponding field holds null. -/
theorem step_test (i : ArraySite pc d) (he : st 2 = ptr e) (h : Field s e d q) :
    Next X pc st s (if same q nullPtr then pc + 4 else pc + 1) st s := by
  obtain ⟨w, hl, hw⟩ := h.load
  unfold Next
  cases i
  case' arr1 =>
    rw [Fn.step_code _ fn (show fn.nodes[3]? = some (.code [2] [] node3) from rfl)]
    simp only [pick_cons, pick_nil, he]
    end_denote node3
  case' arr2 =>
    rw [Fn.step_code _ fn (show fn.nodes[7]? = some (.code [2] [] node7) from rfl)]
    simp only [pick_cons, pick_nil, he]
    end_denote node7
  case' ftab =>
    rw [Fn.step_code _ fn (show fn.nodes[11]? = some (.code [2] [] node11) from rfl)]
    simp only [pick_cons, pick_nil, he]
    end_denote node11
  all_goals
    norm_cast at hl
    simp only [hl, PoisonOr.value_bind, hw, zero_ptr, compare_ne]
    cases same q nullPtr <;> rfl

/-- The unconditional branch after each array callback. -/
theorem step_join (i : ArraySite pc d) : Next X (pc + 3) st s (pc + 4) st s := by
  cases i <;> rfl

/-- The store of null and the success value of the return phi (`bzlib.c:481-483`). -/
theorem step17 (hp : st 0 = ptr p) (h : Field s p 48 e) :
    ∃ t, Next X 17 st s 18 (Function.update st 1 (v32 0)) t ∧
      Cleared s p t ∧ Field t p 48 nullPtr := by
  obtain ⟨t, ht, hc⟩ := h.clear
  refine ⟨t, ?_, hc⟩
  unfold Next
  rw [Fn.step_code _ fn (show fn.nodes[17]? = some (.code [0] [1] node17) from rfl)]
  simp only [pick_cons, pick_nil, hp, node17, op]
  sllvm_denote
  have hz : SLLVM.ptrToInt (ptr nullPtr) = .value (0#64) := rfl
  simp only [zero_ptr, hz, ht]
  rfl

variable {fp ctx base : Pointer} {pool : List BlockId}
  {Valid : GlobalState → Prop} {writes : FreeWrites}

/-- Reading the callback, context and argument, then calling `bzfree` with both arguments.
Slots 0 and 2 survive each pair of steps. -/
theorem step_free (i : FreeSite p e pc base d)
    (hp : st 0 = ptr p) (he : st 2 = ptr e) (hf : Field s p 64 fp)
    (hc : Field s p 72 ctx) (h : Field s base d q) (hX : FreeSpec X pool fp ctx Valid writes)
    (hv : Valid s) (ha : Allocation s pool q) :
    ∃ (st' : St) (t : GlobalState), Next X pc st s (pc + 1) st' s ∧
      Next X (pc + 1) st' s (pc + 2) st' t ∧
      st' 0 = ptr p ∧ st' 2 = ptr e ∧ Valid t ∧ FreeEffect writes s q t := by
  obtain ⟨_, lf, wf⟩ := hf.load
  obtain ⟨_, lc, wc⟩ := hc.load
  obtain ⟨_, lq, wq⟩ := h.load
  norm_cast at lf lc
  obtain ⟨t, call, ht, effect⟩ := hX.call s q hv ha
  have invoke (slots : St) (n : Nat) :
      ((do
        let vs ← X.callPtr (ptr fp) [.ptr, .ptr] [] (.cons (ptr ctx) (.cons (ptr q) .nil))
        pure (.inl (n, write slots [] vs))) :
          EffectM ((Nat × St) ⊕ HVector TyDenote.toType fn.retTys)) s =
        .value (.inl (n, slots), t) := by
    simp only [EffectM.bind_eq, call]
    rfl
  cases i
  case' arr1 =>
    let slots : St := Function.update (Function.update (Function.update st 5 (ptr fp))
      3 (ptr ctx)) 4 (ptr q)
    refine ⟨slots, t, ?_, invoke slots 6, hp, he, ht, effect⟩
    unfold Next
    rw [Fn.step_code _ fn
      (show fn.nodes[4]? = some (.code [0, 2] [5, 3, 4] node4) from rfl)]
    simp only [pick_cons, pick_nil, hp, he, node4, op]
  case' arr2 =>
    let slots : St := Function.update (Function.update (Function.update st 8 (ptr fp))
      6 (ptr ctx)) 7 (ptr q)
    refine ⟨slots, t, ?_, invoke slots 10, hp, he, ht, effect⟩
    unfold Next
    rw [Fn.step_code _ fn
      (show fn.nodes[8]? = some (.code [0, 2] [8, 6, 7] node8) from rfl)]
    simp only [pick_cons, pick_nil, hp, he, node8, op]
  case' ftab =>
    let slots : St := Function.update (Function.update (Function.update st 11 (ptr fp))
      9 (ptr ctx)) 10 (ptr q)
    refine ⟨slots, t, ?_, invoke slots 14, hp, he, ht, effect⟩
    unfold Next
    rw [Fn.step_code _ fn
      (show fn.nodes[12]? = some (.code [0, 2] [11, 9, 10] node12) from rfl)]
    simp only [pick_cons, pick_nil, hp, he, node12, op]
  case' state =>
    let slots : St := Function.update (Function.update (Function.update st 14 (ptr fp))
      12 (ptr ctx)) 13 (ptr q)
    refine ⟨slots, t, ?_, invoke slots 17, hp, he, ht, effect⟩
    unfold Next
    rw [Fn.step_code _ fn
      (show fn.nodes[15]? = some (.code [0] [14, 12, 13] node15) from rfl)]
    simp only [pick_cons, pick_nil, hp, node15, op]
  all_goals
    sllvm_denote
    norm_cast at lq
    simp only [lf, lc, lq, PoisonOr.value_bind, wf, wc, wq]
    rfl

/-- A terminating execution from one node with an exact result and final memory. -/
def Returns (X : Env) (pc : Nat) (st : St) (s : GlobalState) (rc : Int)
    (t : GlobalState) : Prop :=
  ∃ n, (fn.runFuel (env X) n pc st : StateT GlobalState PoisonOr _) s =
    .value (some (.cons (v32 rc) .nil), t)

/-- Follow a step by any terminating suffix. -/
theorem Next.returns {X : Env} {pc pc' : Nat} {st st' : St} {s s' t : GlobalState} {rc : Int}
    (h : Next X pc st s pc' st' s') (hr : Returns X pc' st' s' rc t) :
    Returns X pc st s rc t := by
  obtain ⟨n, hn⟩ := hr
  refine ⟨n + 1, ?_⟩
  rw [Fn.runFuel_succ]
  unfold Next at h
  simp only [EffectM.bind_eq, h, PoisonOr.value_bind]
  exact hn

/-- The return block copies the phi to slot 15 before returning. -/
theorem return_phi (rc : Int) (h : st 1 = v32 rc) : Returns X 18 st s rc s := by
  have h18 : Next X 18 st s 19 (Function.update st 15 (st 1)) s := by rfl
  apply h18.returns
  rw [h]
  exact ⟨1, rfl⟩

end Bzip2LeanMLIR.Fn.BZ2_bzCompressEnd
