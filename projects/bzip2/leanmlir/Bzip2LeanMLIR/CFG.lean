import SSA.Projects.SLLVM.Dialect
import SSA.Projects.SLLVM.Tactic
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Nat.Find

/-!
# Functions with control flow and calls, over SLLVM

Lean-MLIR's `Com` is one straight-line block, and SLLVM has no calls and no globals. A C
function, as clang's LLVM IR, is a control-flow graph of basic blocks with phis, calls, globals
and returns. `tools/import_c.py` turns each function into an `Fn`:

* a list of **slots** `tys`: the values that live across nodes (parameters, phis, values used in
  a node other than the one defining them, call arguments and results, global addresses, the
  return value);
* a list of **nodes**:
  - `code ins outs body`: an SLLVM `Com` that reads slots `ins` and returns the index of the next
    node followed by new values for slots `outs`. A basic block's straight-line instructions,
    its terminator (the next node chosen with `select`), and its successors' phi values all go
    into one `code` node;
  - `call f args res next` and `callPtr fp args res next`: a call of the function named `f`, or
    of the function pointer in slot `fp`, through the environment;
  - `ret`: return the value in slot `ret`.

Its meaning, `run env f args`, starts at node 0 and steps until a `ret`. A node index that is
poison (a branch on poison) or names no node (`unreachable`) is UB. A run that never returns is
also UB here: `run` takes the least fuel that makes `runFuel` finish, and is UB if none does. So a
proof that `run` gives a value proves termination too.

The environment `Env` gives the addresses of globals (string constants, tables, functions) and
the meaning of every call. `Fn.link` (see the importer's output) binds the callees that are in
the library to their imported programs; the rest (libc, `llvm.*` floating point) stay
parameters, so a theorem holds for every implementation of them that meets its hypotheses.
-/

namespace Bzip2LeanMLIR.CFG

open LeanMLIR

abbrev Ty := SLLVM.Ty

/-- An SLLVM expression: operation `o` on the variables `args` (typed de Bruijn indices into the
context, the most recent binding first). The importer writes every operation this way. -/
@[simp_denote]
def op {Γ : Ctxt SLLVM.Ty} (o : SLLVM.Op) (args : HVector Γ.Var (DialectSignature.sig o))
    (regs : HVector (fun t : Ctxt SLLVM.Ty × List SLLVM.Ty => Com SLLVM t.1 .impure t.2)
      (DialectSignature.regSig o) := by exact HVector.nil) :
    Expr SLLVM Γ .impure (DialectSignature.returnTypes o) :=
  Expr.mk o rfl (EffectKind.le_impure _) args regs

/-- Slot `i`'s type in `tys`; `i1` past the end. -/
def slotTy (tys : List Ty) (i : Nat) : Ty := tys.getD i (SLLVM.Ty.bitvec 1)

/-- The value of every slot. -/
abbrev State (tys : List Ty) := (i : Nat) → ⟦slotTy tys i⟧

/-- The value of a slot nothing has written: poison (`false`, `0` for the `scf` types). -/
def dflt : (t : Ty) → ⟦t⟧
  | .arith (InstCombine.LLVM.Ty.bitvec w) => (PoisonOr.poison : LLVM.IntW w)
  | .arith (.bitvec (.mvar i)) => i.elim0
  | .ptr => (PoisonOr.poison : SLLVM.Ptr)
  | .mem => (PoisonOr.poison : SLLVM.MemorySSAState)
  | .bool => (false : Bool)
  | .int => (0 : Int)
  | .nat => (0 : Nat)

/-- A pointer-typed value as a pointer; poison for other types. -/
def asPtr : (t : Ty) → ⟦t⟧ → SLLVM.Ptr
  | .ptr, p => p
  | _, _ => (PoisonOr.poison : SLLVM.Ptr)

/-- A global's address, if the slot is a pointer. -/
def globalVal (p : SLLVM.Ptr) : (t : Ty) → ⟦t⟧
  | .ptr => p
  | t => dflt t

/-- Everything a function's body refers to outside itself. -/
structure Env where
  /-- The address of a global: a table, a string constant, or a function. -/
  global : String → SLLVM.Ptr
  /-- A call by name, with the argument and result types at the call site. -/
  call : String → (args rets : List Ty) → HVector TyDenote.toType args →
    EffectM (HVector TyDenote.toType rets)
  /-- A call through a function pointer. -/
  callPtr : SLLVM.Ptr → (args rets : List Ty) → HVector TyDenote.toType args →
    EffectM (HVector TyDenote.toType rets)

/-- A node of a function's control-flow graph, over slots `tys`. -/
inductive Node (tys : List Ty) where
  /-- Straight-line SLLVM code: reads slots `ins` (variable `i` is slot `ins[i]`), returns the
  next node's index (as `i32`) and the new values of slots `outs`. -/
  | code (ins outs : List Nat)
      (body : Com SLLVM ⟨ins.map (slotTy tys)⟩ .impure
        (SLLVM.Ty.bitvec 32 :: outs.map (slotTy tys)))
  /-- Call `callee` on slots `args`, write its results to slots `res`, go to node `next`. -/
  | call (callee : String) (args res : List Nat) (next : Nat)
  /-- Call the function pointer in slot `fp` on slots `args`, write `res`, go to `next`. -/
  | callPtr (fp : Nat) (args res : List Nat) (next : Nat)
  /-- Return the function's result slots. -/
  | ret

/-- A function: slots, parameters (slot indices), globals (name and slot), result slots (empty
for `void`), and nodes; node 0 is the entry. -/
structure Fn where
  tys : List Ty
  params : List Nat
  globals : List (String × Nat)
  ret : List Nat
  nodes : List (Node tys)

/-- The values of slots `l`. -/
def pick {tys : List Ty} (st : State tys) : (l : List Nat) → HVector TyDenote.toType (l.map (slotTy tys))
  | [] => .nil
  | i :: l => .cons (st i) (pick st l)

/-- Write the values `vs` to slots `l`, in order. -/
def write {tys : List Ty} (st : State tys) :
    (l : List Nat) → HVector TyDenote.toType (l.map (slotTy tys)) → State tys
  | [], .nil => st
  | i :: l, .cons x xs => write (Function.update st i x) l xs

namespace Fn

variable (env : Env) (f : Fn)

/-- The types of the parameters and of the result. -/
abbrev argTys : List Ty := f.params.map (slotTy f.tys)
abbrev retTys : List Ty := f.ret.map (slotTy f.tys)

/-- Slot `i`'s value before the first node: a global's address, or `dflt`. -/
def init0 : State f.tys := fun i =>
  match f.globals.find? (fun g => g.2 == i) with
  | some (name, _) => globalVal (env.global name) (slotTy f.tys i)
  | none => dflt _

/-- The state on entry: the globals, then the arguments. -/
def init (args : HVector TyDenote.toType f.argTys) : State f.tys :=
  write (init0 env f) f.params args

/-- Run node `pc` on state `st`: the next node and state, or the result. -/
def step (pc : Nat) (st : State f.tys) :
    EffectM ((Nat × State f.tys) ⊕ HVector TyDenote.toType f.retTys) :=
  match f.nodes[pc]? with
  | none => throwUB
  | some (.code ins outs body) => do
      let r ← body.denote (Ctxt.Valuation.ofHVector (pick st ins))
      let pc' ← (r.head.getOrUB : EffectM _)
      return .inl (pc'.toNat, write st outs r.tail)
  | some (.call callee args res next) => do
      let vs ← env.call callee (args.map (slotTy f.tys)) (res.map (slotTy f.tys)) (pick st args)
      return .inl (next, write st res vs)
  | some (.callPtr fp args res next) => do
      let vs ← env.callPtr (asPtr _ (st fp)) (args.map (slotTy f.tys)) (res.map (slotTy f.tys))
        (pick st args)
      return .inl (next, write st res vs)
  | some .ret => return .inr (pick st f.ret)

/-- At most `n` steps from node `pc`: `some` result, or `none` when the fuel runs out. -/
def runFuel : Nat → Nat → State f.tys → EffectM (Option (HVector TyDenote.toType f.retTys))
  | 0, _, _ => pure none
  | n + 1, pc, st => do
      match ← step env f pc st with
      | .inl (pc', st') => runFuel n pc' st'
      | .inr r => pure (some r)

/-- `runFuel n` from the entry finishes (returns or is UB) on memory `s`. -/
def Finishes (args : HVector TyDenote.toType f.argTys) (s : GlobalState) (n : Nat) : Prop :=
  match (runFuel env f n 0 (init env f args) : StateT GlobalState PoisonOr _) s with
  | .value (none, _) => False
  | _ => True

/-- The least fuel that finishes. -/
noncomputable def fuel {args : HVector TyDenote.toType f.argTys} {s : GlobalState}
    (h : ∃ n, Finishes env f args s n) : Nat :=
  @Nat.find _ (Classical.decPred _) h

open Classical in
/-- The function's meaning: run with the least fuel that finishes; UB if no fuel does. -/
noncomputable def run (args : HVector TyDenote.toType f.argTys) :
    EffectM (HVector TyDenote.toType f.retTys) :=
  show StateT GlobalState PoisonOr _ from fun s =>
    if h : ∃ n, Finishes env f args s n then
      match (runFuel env f (fuel env f h) 0 (init env f args) : StateT GlobalState PoisonOr _) s with
      | .value (some r, s') => .value (r, s')
      | _ => .poison
    else .poison

/-- `run` with a fixed fuel bound: computable, for tests (`#eval`). Out of fuel is UB. -/
def runBounded (fuel : Nat) (args : HVector TyDenote.toType f.argTys) :
    EffectM (HVector TyDenote.toType f.retTys) := do
  match ← runFuel env f fuel 0 (init env f args) with
  | some r => pure r
  | none => throwUB

/-! ### Lemmas: one step -/

theorem step_code {pc : Nat} {st : State f.tys} {ins outs : List Nat} {body}
    (h : f.nodes[pc]? = some (.code ins outs body)) :
    step env f pc st = (do
      let r ← body.denote (Ctxt.Valuation.ofHVector (pick st ins))
      let pc' ← (r.head.getOrUB : EffectM _)
      return .inl (pc'.toNat, write st outs r.tail)) := by
  simp only [step, h]

theorem step_call {pc : Nat} {st : State f.tys} {callee args res next}
    (h : f.nodes[pc]? = some (.call callee args res next)) :
    step env f pc st = (do
      let vs ← env.call callee (args.map (slotTy f.tys)) (res.map (slotTy f.tys)) (pick st args)
      return .inl (next, write st res vs)) := by
  simp only [step, h]

theorem step_ret {pc : Nat} {st : State f.tys} (h : f.nodes[pc]? = some .ret) :
    step env f pc st = return .inr (pick st f.ret) := by
  simp only [step, h]

/-! ### Lemmas: `run` from one finishing `runFuel` -/

theorem runFuel_succ (n pc : Nat) (st : State f.tys) :
    runFuel env f (n + 1) pc st = (do
      match ← step env f pc st with
      | .inl (pc', st') => runFuel env f n pc' st'
      | .inr r => pure (some r)) := rfl

/-- More fuel does not change a run that finished. -/
theorem runFuel_mono (n : Nat) : ∀ (pc : Nat) (st : State f.tys) (s : GlobalState) (k : Nat),
    (∀ s', (runFuel env f n pc st : StateT GlobalState PoisonOr _) s ≠ .value (none, s')) →
    (runFuel env f (n + k) pc st : StateT GlobalState PoisonOr _) s =
      (runFuel env f n pc st : StateT GlobalState PoisonOr _) s := by
  induction n with
  | zero =>
    intro pc st s k h
    exact absurd rfl (h s)
  | succ n ih =>
    intro pc st s k h
    rw [show n + 1 + k = (n + k) + 1 by omega, runFuel_succ, runFuel_succ]
    rw [runFuel_succ] at h
    simp only [EffectM.bind_eq] at h ⊢
    rcases hs : (step env f pc st : StateT GlobalState PoisonOr _) s with _ | ⟨r, s1⟩
    · rfl
    · rw [hs] at h
      rcases r with ⟨pc', st'⟩ | r
      · exact ih pc' st' s1 k (by simpa using h)
      · rfl

/-- `run` is what any finishing `runFuel` gives. -/
theorem run_eq (args : HVector TyDenote.toType f.argTys) (s : GlobalState) (n : Nat)
    (hn : ∀ s', (runFuel env f n 0 (init env f args) : StateT GlobalState PoisonOr _) s ≠
      .value (none, s')) :
    (run env f args : StateT GlobalState PoisonOr _) s =
      match (runFuel env f n 0 (init env f args) : StateT GlobalState PoisonOr _) s with
      | .value (some r, s') => .value (r, s')
      | _ => .poison := by
  have hf : Finishes env f args s n := by
    unfold Finishes
    split
    · rename_i s' h; exact hn s' h
    · trivial
  have hex : ∃ m, Finishes env f args s m := ⟨n, hf⟩
  have hle : fuel env f hex ≤ n := @Nat.find_min' _ (Classical.decPred _) hex _ hf
  have hfm : ∀ s', (runFuel env f (fuel env f hex) 0 (init env f args) :
      StateT GlobalState PoisonOr _) s ≠ .value (none, s') := by
    intro s' h
    have this : Finishes env f args s (fuel env f hex) := @Nat.find_spec _ (Classical.decPred _) hex
    unfold Finishes at this
    rw [h] at this
    exact this
  have hmono := runFuel_mono env f (fuel env f hex) 0 (init env f args) s (n - fuel env f hex) hfm
  rw [show fuel env f hex + (n - fuel env f hex) = n by omega] at hmono
  simp only [run, show (∃ m, Finishes env f args s m) from hex, dite_true]
  rw [hmono]

/-- `run` returns `r` from `s` if some fuel returns `r`. -/
theorem run_of_runFuel (args : HVector TyDenote.toType f.argTys) (s s' : GlobalState) (n : Nat)
    (r : HVector TyDenote.toType f.retTys)
    (h : (runFuel env f n 0 (init env f args) : StateT GlobalState PoisonOr _) s =
      .value (some r, s')) :
    (run env f args : StateT GlobalState PoisonOr _) s = .value (r, s') := by
  rw [run_eq env f args s n (by intro s'' h'; rw [h] at h'; cases h'), h]

end Fn

/-! ### Simp lemmas for stepping through nodes -/

@[simp] theorem getOrUB_value {m} [Pure m] [HasUB m] {α} (x : α) :
    (PoisonOr.value x).getOrUB (m := m) = pure x := rfl
@[simp] theorem getOrUB_poison {m} [Pure m] [HasUB m] {α} :
    (PoisonOr.poison : PoisonOr α).getOrUB (m := m) = throwUB := rfl
@[simp] theorem hvector_head_cons {α} {A : α → Type} {a : α} {as : List α} (x : A a)
    (xs : HVector A as) : (HVector.cons x xs).head = x := rfl
@[simp] theorem hvector_tail_cons {α} {A : α → Type} {a : α} {as : List α} (x : A a)
    (xs : HVector A as) : (HVector.cons x xs).tail = xs := rfl
@[simp] theorem pick_nil {tys} (st : State tys) : pick st [] = .nil := rfl
@[simp] theorem pick_cons {tys} (st : State tys) (i : Nat) (l : List Nat) :
    pick st (i :: l) = .cons (st i) (pick st l) := rfl
@[simp] theorem write_nil {tys} (st : State tys) : write st [] .nil = st := rfl
@[simp] theorem write_cons {tys} (st : State tys) (i : Nat) (l : List Nat) (x) (xs) :
    write st (i :: l) (.cons x xs) = write (Function.update st i x) l xs := rfl

/-- Unfold the denotation of an imported node (a `Com` of `SLLVM`) into `EffectM` code: round
0's `unfold_denote`. `SLLVM.Op.icmp` is a composition upstream and simp's match reduction does not
see through it; effectful results come back as one-element `HVector`s. -/
macro "sllvm_denote" : tactic => `(tactic|(
  simp -failIfUnchanged only [SLLVM.Op.icmp, InstCombine.LLVM.Op.icmp, Function.comp_apply]
  simp_peephole
  simp -failIfUnchanged only [bind_map_left, map_bind, Ctxt.Valuation.ofHVector_cons,
    Ctxt.Valuation.ofHVector_nil]
  simp_sllvm))

/-! ### Linking: callees that are in the library -/

/-- A function as a callee: `run` when the call site's types are the function's, else UB. -/
noncomputable def Fn.callee (env : Env) (f : Fn) (args rets : List Ty)
    (vs : HVector TyDenote.toType args) : EffectM (HVector TyDenote.toType rets) :=
  if h : args = f.argTys ∧ rets = f.retTys then
    h.2 ▸ f.run env (h.1 ▸ vs)
  else throwUB

/-- `env`, with calls of `name` going to `impl`. -/
def Env.bind (env : Env) (name : String)
    (impl : (args rets : List Ty) → HVector TyDenote.toType args →
      EffectM (HVector TyDenote.toType rets)) : Env :=
  { env with call := fun n => if n = name then impl else env.call n }

end Bzip2LeanMLIR.CFG
