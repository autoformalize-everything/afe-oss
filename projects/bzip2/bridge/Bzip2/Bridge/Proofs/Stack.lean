import Bzip2.Bridge.Semantics
import Bzip2.Bridge.Proofs.Ops
import Bzip2.Bridge.Proofs.Layout

/-!
# The stack as a resource: what the lifted code does with it

`Mem.stackUse m` adds up what the live stack objects of `m` take (`Semantics.lean`, "The stack as a
resource"). This file proves the facts the `<f>_stack` theorems of the functions are built from:

* what a new stack object, the return of a frame and a store do to `stackUse`
  (`Mem.stackUse_push_stack`, `Mem.stackSize_killStack`, `Mem.stackSize_modify`), and that
  `stackUse` depends on nothing but which objects are live stack objects and their sizes
  (`Mem.stackUse_congr`);
* `StackNeutral E Q x`: the run of `x`, from a memory with room (`StackRoom E m 0`), never stops
  with `Stop.stack` and leaves the live stack objects as they were (and its result satisfies `Q`).
  It is closed under the monad's operations (`StackNeutral.bind`, `.pure`, `.ite`, ...), holds for
  every operation of `Semantics.lean` that is not an `alloca` (`StackNeutral.load`, ...), and for
  `Step.run` over blocks that have it (`StackNeutral.stepRun`). A block of lifted code that
  contains no `alloca` and no call is neutral, which the tactic `stack_neutral` proves (and
  `stack_neutral_calls hc` handles calls with zero bounds).
* `Env.CallsFit E B` lists a bound per callee. `Env.CallFits.of_stack` derives each library
  entry from its stack theorem. `StackWithin.call` uses it in a caller, and
  `StackGrows.bind_within` adds the caller's frame to the space needed by the calls.
* `alloca_legal`: an `alloca` within the room puts its object at the address of `E.stackPlace`, and
  that address is one C allows whenever `Placement.Room` holds.
-/

namespace Bzip2.Bridge

/-! ## What the live stack objects take -/

theorem Mem.stackSize_of_ge {m : Mem} {b : Nat} (h : m.size ≤ b) : Mem.stackSize m b = none := by
  simp [Mem.stackSize, Array.getElem?_eq_none h]

theorem Mem.stackSize_push (m : Mem) (o : Obj) (b : Nat) :
    Mem.stackSize (m.push o) b =
      if b = m.size then (if o.live = true ∧ o.kind = .stack then some o.bytes.size else none)
      else Mem.stackSize m b := by
  unfold Mem.stackSize
  rw [Array.getElem?_push]
  by_cases hb : b = m.size
  · simp [hb]
  · simp [hb]

theorem Mem.stackUse_eq_range (m : Mem) (N : Nat) (hN : m.size ≤ N) :
    Mem.stackUse m =
      ((List.range N).map fun b => ((Mem.stackSize m b).map Mem.reserve).getD 0).sum := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [List.range_add, List.map_append, List.sum_append]
  have h0 : (((List.range d).map (m.size + ·)).map
      fun b => ((Mem.stackSize m b).map Mem.reserve).getD 0).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨_, ⟨c, _, rfl⟩, rfl⟩ := hx
    simp [Mem.stackSize_of_ge (Nat.le_add_right m.size c)]
  rw [h0, Nat.add_zero]
  rfl

/-- `stackUse` depends only on which objects are live stack objects, and their sizes. -/
theorem Mem.stackUse_congr {m m' : Mem} (h : ∀ b, Mem.stackSize m' b = Mem.stackSize m b) :
    Mem.stackUse m' = Mem.stackUse m := by
  rw [Mem.stackUse_eq_range m' (max m.size m'.size) (le_max_right _ _),
    Mem.stackUse_eq_range m (max m.size m'.size) (le_max_left _ _)]
  simp only [h]

/-- **A new stack object takes what the layout reserves for it.** -/
theorem Mem.stackUse_push_stack (m : Mem) (o : Obj) (hl : o.live = true) (hk : o.kind = .stack) :
    Mem.stackUse (m.push o) = Mem.stackUse m + Mem.reserve o.bytes.size := by
  rw [Mem.stackUse_eq_range (m.push o) (m.size + 1) (by simp), List.range_succ, List.map_append,
    List.sum_append]
  have hmap : ((List.range m.size).map fun b =>
      ((Mem.stackSize (m.push o) b).map Mem.reserve).getD 0) =
      ((List.range m.size).map fun b => ((Mem.stackSize m b).map Mem.reserve).getD 0) := by
    apply List.map_congr_left
    intro b hb
    have hb' : b < m.size := List.mem_range.mp hb
    simp [Mem.stackSize_push, Nat.ne_of_lt hb']
  rw [hmap]
  simp [Mem.stackSize_push, hl, hk, Mem.stackUse]

/-- **The return of a frame kills the stack objects numbered `n` or more** and no other. -/
theorem Mem.stackSize_killStack (n : Nat) (m : Mem) (b : Nat) :
    Mem.stackSize (killStack n m) b = if b < n then Mem.stackSize m b else none := by
  unfold Mem.stackSize killStack
  rw [Array.getElem?_mapIdx]
  cases hb : m[b]? with
  | none => simp
  | some o =>
    by_cases h : b < n
    · simp [h, Nat.not_le.mpr h]
    · have hnb : n ≤ b := Nat.le_of_not_lt h
      by_cases hk : o.kind = .stack
      · simp [h, hk, hnb]
      · simp [h, hk, hnb]

/-- A store changes the bytes of an object and nothing the stack's accounting looks at. -/
theorem Mem.stackSize_modify (m : Mem) (b : Nat) (f : Obj → Obj)
    (hf : ∀ o, (f o).live = o.live ∧ (f o).kind = o.kind ∧ (f o).bytes.size = o.bytes.size)
    (c : Nat) : Mem.stackSize (m.modify b f) c = Mem.stackSize m c := by
  unfold Mem.stackSize
  rw [Array.getElem?_modify]
  by_cases hbc : b = c
  · subst hbc
    cases hm : m[b]? with
    | none => simp
    | some o => obtain ⟨h1, h2, h3⟩ := hf o; simp [h1, h2, h3]
  · simp [hbc]

/-! ## Operations that use no stack of their own -/

/-- **`x` is stack-neutral** (with result in `Q`): from a memory with room (`StackRoom E m 0`) its
run never stops with `Stop.stack`, and where it returns, the live stack objects are the ones it
started with (the same objects, the same sizes). So it neither needs nor gives back stack: the
blocks of lifted code that contain no `alloca` and no call have it, in every `Env`. -/
def StackNeutral (E : Env) {α : Type} (Q : α → Prop) (x : M α) : Prop :=
  ∀ m, StackRoom E m 0 → x.run m ≠ .error .stack ∧
    ∀ r m', x.run m = .ok (r, m') → Q r ∧ Mem.Same m m'

theorem Mem.Same.refl (m : Mem) : Mem.Same m m := ⟨Nat.le_refl _, fun _ => rfl⟩

theorem Mem.Same.trans {m m1 m2 : Mem} (h1 : Mem.Same m m1) (h2 : Mem.Same m1 m2) :
    Mem.Same m m2 := ⟨Nat.le_trans h1.1 h2.1, fun b => (h2.2 b).trans (h1.2 b)⟩

theorem Mem.Same.stackUse {m m' : Mem} (h : Mem.Same m m') : Mem.stackUse m' = Mem.stackUse m :=
  Mem.stackUse_congr h.2

/-- Memories with the same live stack objects have the same room. -/
theorem StackRoom.of_same {E : Env} {m m' : Mem} {X : Nat} (h : StackRoom E m X)
    (hv : Mem.Same m m') : StackRoom E m' X := by
  unfold StackRoom at *
  rw [hv.stackUse]
  exact h

namespace StackNeutral

variable {E : Env} {α β : Type} {P : α → Prop} {Q : β → Prop}

theorem pure {a : α} (h : P a) : StackNeutral E P (Pure.pure a : M α) := by
  intro m _
  refine ⟨(by rw [run_pure]; intro h; cases h), fun r m' hr => ?_⟩
  rw [run_pure] at hr
  cases hr
  exact ⟨h, Mem.Same.refl _⟩

theorem mono {x : M α} (h : StackNeutral E P x) {Q' : α → Prop} (hPQ : ∀ a, P a → Q' a) :
    StackNeutral E Q' x := by
  intro m hm
  obtain ⟨h1, h2⟩ := h m hm
  exact ⟨h1, fun r m' hr => ⟨hPQ _ (h2 r m' hr).1, (h2 r m' hr).2⟩⟩

theorem bind {x : M α} {f : α → M β} (hx : StackNeutral E P x)
    (hf : ∀ a, P a → StackNeutral E Q (f a)) : StackNeutral E Q (x >>= f) := by
  intro m hm
  obtain ⟨hx1, hx2⟩ := hx m hm
  rw [run_bind]
  cases hxr : x.run m with
  | error e =>
    refine ⟨fun h => ?_, fun r m' h => by cases h⟩
    cases h
    exact hx1 hxr
  | ok p =>
    obtain ⟨a, m1⟩ := p
    obtain ⟨hPa, hv⟩ := hx2 a m1 hxr
    obtain ⟨h1, h2⟩ := hf a hPa m1 (hm.of_same hv)
    refine ⟨h1, fun r m' h => ?_⟩
    obtain ⟨hQ, hv2⟩ := h2 r m' h
    exact ⟨hQ, hv.trans hv2⟩

/-- `bind`, for a first part whose result is not looked at. -/
theorem bind' {x : M α} {f : α → M β} (hx : StackNeutral E (fun _ => True) x)
    (hf : ∀ a, StackNeutral E Q (f a)) : StackNeutral E Q (x >>= f) :=
  hx.bind fun a _ => hf a

theorem ite {c : Prop} [Decidable c] {x y : M α} (hx : StackNeutral E P x)
    (hy : StackNeutral E P y) : StackNeutral E P (if c then x else y) := by
  split
  · exact hx
  · exact hy

/-- Undefined behaviour is not running out of stack. -/
theorem ub (w : String) : StackNeutral E P (Bzip2.Bridge.ub w : M α) := by
  intro m _
  refine ⟨(by simp [run_ub]), fun r m' h => ?_⟩
  rw [run_ub] at h
  cases h

theorem throw_ub (w : String) : StackNeutral E P (throw (Stop.ub w) : M α) := ub w

/-- `exit` ends the run: a stop that is not `Stop.stack`, and it never returns. -/
theorem throw_exit (status : Int) : StackNeutral E P (throw (Stop.exit status) : M α) := by
  intro m _
  refine ⟨fun h => ?_, fun r m' h => ?_⟩
  · cases h
  · cases h

theorem get : StackNeutral E (fun _ => True) (get : M Mem) := by
  intro m _
  refine ⟨(by rw [run_get]; intro h; cases h), fun r m' h => ?_⟩
  rw [run_get] at h
  cases h
  exact ⟨trivial, Mem.Same.refl _⟩

/-- A store: the bytes of one object change, its size and liveness do not. -/
theorem modify_obj (b : Nat) (f : Obj → Obj)
    (hf : ∀ o, (f o).live = o.live ∧ (f o).kind = o.kind ∧ (f o).bytes.size = o.bytes.size) :
    StackNeutral E (fun _ => True)
      (modify fun m => m.modify b f : M Unit) := by
  intro m _
  have hr : (modify fun m => m.modify b f : M Unit).run m = .ok ((), m.modify b f) := rfl
  refine ⟨(by rw [hr]; intro h; cases h), fun r m' h => ?_⟩
  rw [hr] at h
  cases h
  exact ⟨trivial, by simp [Array.size_modify], fun c => Mem.stackSize_modify m b f hf c⟩

theorem throw_fuel : StackNeutral E P (throw .fuel : M α) := by
  intro m _
  refine ⟨(by intro h; cases h), fun r m' h => ?_⟩
  cases h

theorem dite {c : Prop} [Decidable c] {x : c → M α} {y : ¬c → M α}
    (hx : ∀ h, StackNeutral E P (x h)) (hy : ∀ h, StackNeutral E P (y h)) :
    StackNeutral E P (if h : c then x h else y h) := by
  split
  · exact hx _
  · exact hy _

/-- What a neutral `x` gives from a memory with room. -/
theorem apply {x : M α} (h : StackNeutral E P x) {m : Mem} (hm : StackRoom E m 0) :
    x.run m ≠ .error .stack ∧
      ∀ r m', x.run m = .ok (r, m') → P r ∧ Mem.Same m m' :=
  h m hm

/-- To show `x` neutral: from a memory with room (`StackRoom E m 0`), show what its run does. -/
theorem intro {x : M α}
    (h : ∀ m, StackRoom E m 0 → x.run m ≠ .error .stack ∧
      ∀ r m', x.run m = .ok (r, m') → P r ∧ Mem.Same m m') :
    StackNeutral E P x := h

attribute [irreducible] StackNeutral

/-- The strategy that proves a block neutral: take the monad's operations apart (`bind'`, `ite`,
`match`, `let`) down to the operations of `Semantics.lean`, whose lemmas (`defd_neutral`, ...)
are registered below. One step; `stack_neutral` repeats it. A proof for a function adds its own
lemmas with `repeat' first | apply foo | stack_neutral_step`. -/
syntax "stack_neutral_step" : tactic

macro_rules
  | `(tactic| stack_neutral_step) => `(tactic| split)

macro_rules
  | `(tactic| stack_neutral_step) => `(tactic| dsimp only)

macro_rules
  | `(tactic| stack_neutral_step) => `(tactic| with_reducible apply StackNeutral.dite)

macro_rules
  | `(tactic| stack_neutral_step) => `(tactic| with_reducible apply StackNeutral.ite)

macro_rules
  | `(tactic| stack_neutral_step) => `(tactic| with_reducible apply StackNeutral.bind')

macro_rules
  | `(tactic| stack_neutral_step) => `(tactic| with_reducible apply StackNeutral.ub)

macro_rules
  | `(tactic| stack_neutral_step) =>
    `(tactic| (with_reducible apply StackNeutral.pure
               first | trivial | (intro _ h; cases h <;> trivial)))

macro_rules
  | `(tactic| stack_neutral_step) => `(tactic| with_reducible exact StackNeutral.get)

macro_rules
  | `(tactic| stack_neutral_step) => `(tactic| intro _)

/-- Prove `StackNeutral E Q x` for `x` a `do` block of the operations of `Semantics.lean`. -/
macro "stack_neutral" : tactic => `(tactic| repeat' stack_neutral_step)

/-- Register the lemma `n` with `stack_neutral`. -/
local macro "register_neutral " n:ident : command =>
  `(macro_rules | `(tactic| stack_neutral_step) => `(tactic| with_reducible apply $n))

section Operations

variable {E : Env}

/-! ### Integers -/

theorem defd_neutral {w : Nat} (a : Bits w) (what : String) :
    StackNeutral E (fun _ => True) (a.defd what) := by
  unfold Bits.defd; stack_neutral

register_neutral defd_neutral

theorem branch_neutral (c : Bits 1) : StackNeutral E (fun _ => True) c.branch := by
  unfold Bits.branch; stack_neutral

register_neutral branch_neutral

theorem index_neutral {w : Nat} (a : Bits w) : StackNeutral E (fun _ => True) a.index := by
  unfold Bits.index; stack_neutral

register_neutral index_neutral

theorem switch_neutral {w : Nat} (a : Bits w) : StackNeutral E (fun _ => True) a.switch := by
  unfold Bits.switch; stack_neutral

register_neutral switch_neutral

theorem selectBits_neutral {w : Nat} (c : Bits 1) (a b : Bits w) :
    StackNeutral E (fun _ => True) (Bits.select c a b) := by
  unfold Bits.select; stack_neutral

register_neutral selectBits_neutral

theorem select_neutral {α : Type} (c : Bits 1) (a b : α) :
    StackNeutral E (fun _ => True) (select c a b) := by
  unfold select; stack_neutral

register_neutral select_neutral

theorem forcedOverflow_neutral {w : Nat} (op : String) (nsw nuw : Bool)
    (signed unsigned : BitVec w → BitVec w → Bool) (a b : Bits w) :
    StackNeutral E (fun _ => True) (forcedOverflow op nsw nuw signed unsigned a b) := by
  unfold forcedOverflow; stack_neutral

register_neutral forcedOverflow_neutral

theorem add_neutral {w : Nat} (nsw nuw : Bool) (a b : Bits w) :
    StackNeutral E (fun _ => True) (add nsw nuw a b) := by
  unfold add; stack_neutral

register_neutral add_neutral

theorem sub_neutral {w : Nat} (nsw nuw : Bool) (a b : Bits w) :
    StackNeutral E (fun _ => True) (sub nsw nuw a b) := by
  unfold sub; stack_neutral

register_neutral sub_neutral

theorem mul_neutral {w : Nat} (nsw nuw : Bool) (a b : Bits w) :
    StackNeutral E (fun _ => True) (mul nsw nuw a b) := by
  unfold mul; stack_neutral

register_neutral mul_neutral

theorem shl_neutral {w : Nat} (nsw nuw : Bool) (a b : Bits w) :
    StackNeutral E (fun _ => True) (shl nsw nuw a b) := by
  unfold shl; stack_neutral

register_neutral shl_neutral

theorem lshr_neutral {w : Nat} (a b : Bits w) : StackNeutral E (fun _ => True) (lshr a b) := by
  unfold lshr; stack_neutral

register_neutral lshr_neutral

theorem ashr_neutral {w : Nat} (a b : Bits w) : StackNeutral E (fun _ => True) (ashr a b) := by
  unfold ashr; stack_neutral

register_neutral ashr_neutral

theorem udiv_neutral {w : Nat} (a b : Bits w) : StackNeutral E (fun _ => True) (udiv a b) := by
  unfold udiv; stack_neutral

register_neutral udiv_neutral

theorem urem_neutral {w : Nat} (a b : Bits w) : StackNeutral E (fun _ => True) (urem a b) := by
  unfold urem; stack_neutral

register_neutral urem_neutral

theorem sdiv_neutral {w : Nat} (a b : Bits w) : StackNeutral E (fun _ => True) (sdiv a b) := by
  unfold sdiv; stack_neutral

register_neutral sdiv_neutral

theorem srem_neutral {w : Nat} (a b : Bits w) : StackNeutral E (fun _ => True) (srem a b) := by
  unfold srem; stack_neutral

register_neutral srem_neutral

theorem fp32_neutral (div : Bool) (op : Float32 → Float32 → Float32) (a b : Bits 32) :
    StackNeutral E (fun _ => True) (fp32 div op a b) := by
  unfold fp32; stack_neutral

register_neutral fp32_neutral

theorem fp64_neutral (div : Bool) (op : Float → Float → Float) (a b : Bits 64) :
    StackNeutral E (fun _ => True) (fp64 div op a b) := by
  unfold fp64; stack_neutral

register_neutral fp64_neutral

/-! ### Memory -/

theorem access_neutral (p : Ptr) (n align : Nat) :
    StackNeutral E (fun _ => True) (access p n align) := by
  unfold access; stack_neutral

register_neutral access_neutral

theorem asInteger_neutral (w : Nat) (bs : List Byte) :
    StackNeutral E (fun _ => True) (asInteger w bs) := by
  unfold asInteger; stack_neutral

register_neutral asInteger_neutral

theorem load_neutral (w : Nat) (p : Ptr) (align : Nat) :
    StackNeutral E (fun _ => True) (load w p align) := by
  unfold load; stack_neutral

register_neutral load_neutral

theorem loadByte_neutral (p : Ptr) (align : Nat) :
    StackNeutral E (fun _ => True) (loadByte p align) := by
  unfold loadByte; stack_neutral

register_neutral loadByte_neutral

theorem loadPtr_neutral (p : Ptr) (align : Nat) :
    StackNeutral E (fun _ => True) (loadPtr p align) := by
  unfold loadPtr; stack_neutral

register_neutral loadPtr_neutral

theorem writeBytes_size (a : Array Byte) (o : Nat) (bs : List Byte) :
    (writeBytes a o bs).size = a.size := by
  induction bs generalizing a o with
  | nil => rfl
  | cons b bs ih => simp [writeBytes, ih]

/-- A store of bytes: what `Array.modify` of an object with new bytes of the same number does. -/
theorem modifyBytes_neutral (b : Nat) (o : Nat) (bs : List Byte) :
    StackNeutral E (fun _ => True)
      (modify fun m => m.modify b fun obj => { obj with bytes := writeBytes obj.bytes o bs } :
        M Unit) := by
  apply StackNeutral.modify_obj
  intro obj
  exact ⟨rfl, rfl, writeBytes_size _ _ _⟩

register_neutral modifyBytes_neutral

theorem storeBytes_neutral (bs : List Byte) (p : Ptr) (align : Nat) :
    StackNeutral E (fun _ => True) (storeBytes bs p align) := by
  unfold storeBytes; stack_neutral

register_neutral storeBytes_neutral

theorem store_neutral {w : Nat} (v : Bits w) (p : Ptr) (align : Nat) :
    StackNeutral E (fun _ => True) (store v p align) := by
  unfold store; stack_neutral

register_neutral store_neutral

theorem storeByte_neutral (v : Byte) (p : Ptr) (align : Nat) :
    StackNeutral E (fun _ => True) (storeByte v p align) := by
  unfold storeByte; stack_neutral

register_neutral storeByte_neutral

theorem storePtr_neutral (q p : Ptr) (align : Nat) :
    StackNeutral E (fun _ => True) (storePtr q p align) := by
  unfold storePtr; stack_neutral

register_neutral storePtr_neutral

theorem gep_neutral (p : Ptr) (ds : List Int) : StackNeutral E (fun _ => True) (gep p ds) := by
  unfold gep; stack_neutral

register_neutral gep_neutral

theorem memset_neutral (p : Ptr) (v : Bits 8) (n : Bits 64) :
    StackNeutral E (fun _ => True) (memset p v n) := by
  unfold memset; stack_neutral

register_neutral memset_neutral

theorem memcpy_neutral (dst src : Ptr) (n : Bits 64) :
    StackNeutral E (fun _ => True) (memcpy dst src n) := by
  unfold memcpy; stack_neutral

register_neutral memcpy_neutral

/-! ### Pointers -/

theorem usable_neutral (p : Ptr) (what : String) :
    StackNeutral E (fun _ => True) (usable p what) := by
  unfold usable; stack_neutral

register_neutral usable_neutral

theorem cmpOperand_neutral (p : Ptr) : StackNeutral E (fun _ => True) (cmpOperand E p) := by
  unfold cmpOperand; stack_neutral

register_neutral cmpOperand_neutral

theorem ptrEq_neutral (a b : Ptr) : StackNeutral E (fun _ => True) (ptrEq E a b) := by
  unfold ptrEq; stack_neutral

register_neutral ptrEq_neutral

theorem ptrNe_neutral (a b : Ptr) : StackNeutral E (fun _ => True) (ptrNe E a b) := by
  unfold ptrNe; stack_neutral

register_neutral ptrNe_neutral

theorem ptrRel_neutral (f : Int → Int → Bool) (a b : Ptr) :
    StackNeutral E (fun _ => True) (ptrRel f a b) := by
  unfold ptrRel; stack_neutral

register_neutral ptrRel_neutral

theorem ptrLt_neutral (a b : Ptr) : StackNeutral E (fun _ => True) (ptrLt a b) :=
  ptrRel_neutral _ _ _

register_neutral ptrLt_neutral

theorem ptrLe_neutral (a b : Ptr) : StackNeutral E (fun _ => True) (ptrLe a b) :=
  ptrRel_neutral _ _ _

register_neutral ptrLe_neutral

theorem ptrtoint_neutral (w : Nat) (p : Ptr) :
    StackNeutral E (fun _ => True) (ptrtoint E w p) := by
  unfold ptrtoint; stack_neutral

register_neutral ptrtoint_neutral

theorem inttoptr_neutral {w : Nat} (a : Bits w) : StackNeutral E (fun _ => True) (inttoptr a) :=
  StackNeutral.pure trivial

register_neutral inttoptr_neutral

/-! ### Values of calls -/

theorem valAsInt_neutral (w : Nat) (v : Val) : StackNeutral E (fun _ => True) (v.asInt w) := by
  unfold Val.asInt; stack_neutral

register_neutral valAsInt_neutral

theorem valAsPtr_neutral (v : Val) : StackNeutral E (fun _ => True) v.asPtr := by
  unfold Val.asPtr; stack_neutral

register_neutral valAsPtr_neutral

theorem valCheck_neutral (what : String) (v : Val) :
    StackNeutral E (fun _ => True) (v.check what) := by
  unfold Val.check; stack_neutral

register_neutral valCheck_neutral

/-! ### Calls

A zero-byte bound makes a call neutral. For a positive bound use `StackWithin.call`. -/

theorem call_neutral {f : String} (h : E.CallFits f 0)
    (args : List Val) : StackNeutral E (fun _ => True) (E.call f args) := by
  refine StackNeutral.intro fun m hm => ?_
  obtain ⟨h1, h2⟩ := h args m hm
  exact ⟨h1, fun r m' hr => ⟨trivial, h2 r m' hr⟩⟩

theorem forM_neutral {γ : Type} (l : List γ) (g : γ → M Unit)
    (hg : ∀ a, StackNeutral E (fun _ => True) (g a)) :
    StackNeutral E (fun _ => True) (l.forM g) := by
  induction l with
  | nil => exact StackNeutral.pure trivial
  | cons a l ih =>
    exact StackNeutral.bind' (hg a) fun _ => ih

theorem callExt_neutral {f : String} (h : E.CallFits f 0)
    (args : List Val) : StackNeutral E (fun _ => True) (callExt E f args) := by
  unfold callExt
  refine StackNeutral.bind' (forM_neutral _ _ fun v => ?_) fun _ => call_neutral h args
  exact valCheck_neutral _ v

/-- A call through a function pointer: whatever function the pointer holds is one that fits. -/
theorem callInd_neutral (h : ∀ f, E.CallFits f 0) (p : Ptr)
    (args : List Val) : StackNeutral E (fun _ => True) (callInd E p args) := by
  unfold callInd
  split
  · exact callExt_neutral (h _) args
  all_goals exact StackNeutral.ub _

end Operations

/-! ### Blocks and fuel -/

variable {E : Env}

/-- **Blocks that are neutral make the run neutral.** `Lp` says which labels a run may be at: each
block that can be reached is neutral and jumps only to labels `Lp` says (`stack_neutral` proves it
for the blocks of a function with no `alloca` and no call; `Lp` is then everything). -/
theorem stepRun {L R : Type} (step : L → M (Step L R)) (Lp : L → Prop)
    (h : ∀ l, Lp l → StackNeutral E (fun s => ∀ l', s = .jump l' → Lp l') (step l)) :
    ∀ (fuel : Nat) (l : L), Lp l → StackNeutral E (fun _ => True) (Step.run step fuel l) := by
  intro fuel
  induction fuel with
  | zero => intro l _; unfold Step.run; exact throw_fuel
  | succ n ih =>
    intro l hl
    unfold Step.run
    refine StackNeutral.bind (h l hl) fun s hs => ?_
    cases s with
    | jump l' => exact ih l' (hs l' rfl)
    | ret r => exact StackNeutral.pure trivial

/-- `stepRun` for a function whose every block is neutral and may be jumped to. -/
theorem stepRun_all {L R : Type} (step : L → M (Step L R))
    (h : ∀ l, StackNeutral E (fun _ => True) (step l)) (fuel : Nat) (l : L) :
    StackNeutral E (fun _ => True) (Step.run step fuel l) :=
  stepRun step (fun _ => True) (fun l _ => (h l).mono fun _ _ _ _ => trivial) fuel l trivial

/-- **What `<f>_stack` says**, of a neutral run: no stop with `Stop.stack`, and the same `stackUse`
when it returns. -/
theorem bound {x : M α} (h : StackNeutral E (fun _ => True) x) {m : Mem} (hm : StackRoom E m 0) :
    x.run m ≠ .error .stack ∧
      ∀ r m', x.run m = .ok (r, m') → Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' := by
  obtain ⟨h1, h2⟩ := h.apply hm
  exact ⟨h1, fun r m' hr =>
    let same := (h2 r m' hr).2
    ⟨same.stackUse, same⟩⟩

end StackNeutral

/-- Prove a block neutral when its calls all have zero bounds. The wildcard covers
any target of `callInd`. -/
macro "stack_neutral_calls " hc:term : tactic =>
  `(tactic| repeat' first
    | (apply StackNeutral.callExt_neutral; exact $hc _ 0 (.inl (by decide)))
    | (apply StackNeutral.call_neutral; exact $hc _ 0 (.inl (by decide)))
    | exact StackNeutral.callInd_neutral (fun f => $hc f 0 (.inr (by decide))) _ _
    | stack_neutral_step)

/-! ### A function that allocates stack

`StackGrows E d extra P x` accounts separately for the frame's own `d` bytes and temporary
space for callees. Only the frame remains live until `frame` kills its objects. -/

section Grows

variable {E : Env} {α β : Type} {P : α → Prop} {Q : β → Prop}

/-- `x` grows the stack by `d` and may borrow `extra` bytes during the run. -/
def StackGrows (E : Env) (d extra : Nat) {α : Type} (P : α → Prop) (x : M α) : Prop :=
  ∀ m, StackRoom E m (d + extra) → x.run m ≠ .error .stack ∧
    ∀ r m', x.run m = .ok (r, m') → P r ∧ Mem.stackUse m' = Mem.stackUse m + d ∧
      m.size ≤ m'.size ∧ ∀ b, b < m.size → Mem.stackSize m' b = Mem.stackSize m b

theorem StackGrows.apply {d extra : Nat} {x : M α} (h : StackGrows E d extra P x)
    {m : Mem} (hm : StackRoom E m (d + extra)) :
    x.run m ≠ .error .stack ∧
      ∀ r m', x.run m = .ok (r, m') → P r ∧ Mem.stackUse m' = Mem.stackUse m + d ∧
        m.size ≤ m'.size ∧ ∀ b, b < m.size → Mem.stackSize m' b = Mem.stackSize m b :=
  h m hm

/-- **`x` stays within `d`**: from a memory with room for `d` bytes of stack objects, `x` never
stops with `Stop.stack`, and when it returns the memory goes on with the same live stack objects
(a frame that allocates `d` bytes of its own and gives them back). -/
def StackWithin (E : Env) (d : Nat) {α : Type} (P : α → Prop) (x : M α) : Prop :=
  ∀ m, StackRoom E m d → x.run m ≠ .error .stack ∧
    ∀ r m', x.run m = .ok (r, m') → P r ∧ Mem.Same m m'

theorem StackWithin.apply {d : Nat} {x : M α} (h : StackWithin E d P x) {m : Mem}
    (hm : StackRoom E m d) :
    x.run m ≠ .error .stack ∧ ∀ r m', x.run m = .ok (r, m') → P r ∧ Mem.Same m m' := h m hm

/-- The stop of a run that has run out of fuel is no stop of the stack's. -/
theorem StackGrows.throw_fuel {d extra : Nat} : StackGrows E d extra P (throw .fuel : M α) := by
  intro m _
  exact ⟨(by intro h; cases h), fun r m' h => by cases h⟩

/-- **`alloca` grows the stack by what the layout reserves for the object.** -/
theorem StackGrows.of_alloca (n : Nat) :
    StackGrows E (Mem.reserve n) 0 (fun _ => True) (alloca E n) := by
  intro m hm
  have hm' : Mem.stackUse m + Mem.reserve n ≤ E.stack := hm
  have hr := run_alloca E n m hm'
  rw [hr]
  refine ⟨(by intro h; cases h), fun r m' h => ?_⟩
  cases h
  refine ⟨trivial, ?_, by simp, fun b hb => ?_⟩
  · rw [Mem.stackUse_push_stack _ _ rfl rfl]
    simp
  · rw [Mem.stackSize_push]
    simp [Nat.ne_of_lt hb]

/-- An `alloca` followed by a run that grows the stack by `d` grows it by `d` and the reserve. -/
theorem StackGrows.alloca_bind {n d : Nat} {f : Ptr → M β} (hf : ∀ p, StackGrows E d 0 Q (f p)) :
    StackGrows E (Mem.reserve n + d) 0 Q (alloca E n >>= f) := by
  intro m hm
  have hm' : Mem.stackUse m + (Mem.reserve n + d) ≤ E.stack := hm
  have hm1 : Mem.stackUse m + Mem.reserve n ≤ E.stack := by omega
  rw [run_bind, run_alloca E n m hm1]
  simp only
  set m1 := m.push { bytes := Array.replicate n .undef, kind := .stack,
                     addr := some (E.stackPlace m n) } with hm1def
  have hu : Mem.stackUse m1 = Mem.stackUse m + Mem.reserve n := by
    rw [hm1def, Mem.stackUse_push_stack _ _ rfl rfl]
    simp
  have hs : StackRoom E m1 d := by
    unfold StackRoom
    omega
  obtain ⟨h1, h2⟩ := (hf (.mem m.size 0)).apply hs
  refine ⟨h1, fun r m' hr => ?_⟩
  obtain ⟨hQ, hu2, hsz, hv⟩ := h2 r m' hr
  refine ⟨hQ, by omega, by simp [hm1def] at hsz; omega, fun b hb => ?_⟩
  have hb1 : b < m1.size := by simp [hm1def]; omega
  rw [hv b hb1, hm1def, Mem.stackSize_push]
  simp [Nat.ne_of_lt hb]

/-- Allocate the caller's frame, then run its body with room for the largest callee.
Each call returns its borrowed space, so successive calls share the same `extra` bytes. -/
theorem StackGrows.bind_within {d extra : Nat} {x : M α} {f : α → M β}
    (hx : StackGrows E d 0 P x) (hf : ∀ a, P a → StackWithin E extra Q (f a)) :
    StackGrows E d extra Q (x >>= f) := by
  intro m hm
  obtain ⟨hx1, hx2⟩ := hx.apply (m := m) (by unfold StackRoom at *; omega)
  rw [run_bind]
  cases hxr : x.run m with
  | error e =>
    refine ⟨fun h => ?_, fun r m' h => by cases h⟩
    cases h
    exact hx1 hxr
  | ok p =>
    obtain ⟨a, m1⟩ := p
    obtain ⟨hPa, hu, hsz, hv⟩ := hx2 a m1 hxr
    have hs : StackRoom E m1 extra := by
      unfold StackRoom at *
      omega
    obtain ⟨h1, h2⟩ := (hf a hPa).apply hs
    refine ⟨h1, fun r m' h => ?_⟩
    obtain ⟨hQ, hsame⟩ := h2 r m' h
    refine ⟨hQ, by rw [hsame.stackUse]; exact hu, Nat.le_trans hsz hsame.1, fun b hb => ?_⟩
    rw [hsame.2 b]
    exact hv b hb

/-- **The return of a frame** gives the room back: if the body of a frame grows the stack by `d`,
the frame needs room for `d + extra`, and on return the
live stack objects are the ones it started with (the body's own objects are dead). -/
theorem StackGrows.of_frame {d extra : Nat} {x : M α}
    (hx : StackGrows E d extra (fun _ => True) x) :
    StackWithin E (d + extra) (fun _ => True) (frame x) := by
  intro m hm
  obtain ⟨h1, h2⟩ := hx.apply hm
  cases hxr : x.run m with
  | error e =>
    have : (frame x).run m = .error e := by
      unfold frame
      simp only [run_bind, run_get, hxr]
    rw [this]
    refine ⟨fun h => ?_, fun r m' h => by cases h⟩
    cases h
    exact h1 hxr
  | ok p =>
    obtain ⟨a, m1⟩ := p
    rw [run_frame x m a m1 hxr]
    refine ⟨(by intro h; cases h), fun r m' h => ?_⟩
    cases h
    obtain ⟨_, _, hsz, hv⟩ := h2 a m1 hxr
    refine ⟨trivial, Nat.le_trans hsz (by simp [killStack]), fun b => ?_⟩
    rw [Mem.stackSize_killStack]
    by_cases hb : b < m.size
    · simp [hb, hv b hb]
    · simp [hb, Mem.stackSize_of_ge (Nat.le_of_not_lt hb)]

namespace StackNeutral

/-- A neutral run grows the stack by nothing. -/
theorem grows {x : M α} (h : StackNeutral E P x) : StackGrows E 0 0 P x := by
  intro m hm
  have hm0 : StackRoom E m 0 := hm
  obtain ⟨h1, h2⟩ := h.apply hm0
  refine ⟨h1, fun r m' hr => ?_⟩
  obtain ⟨hQ, hs, hv⟩ := h2 r m' hr
  exact ⟨hQ, by rw [Nat.add_zero]; exact Mem.stackUse_congr hv, hs, fun b _ => hv b⟩

/-- A neutral run stays within any room. -/
theorem within (d : Nat) {x : M α} (h : StackNeutral E P x) : StackWithin E d P x := by
  intro m hm
  have hm0 : StackRoom E m 0 := by unfold StackRoom at *; omega
  exact h.apply hm0

end StackNeutral

/-- Two computations restoring the stack can use the same budget. -/
theorem StackWithin.bind {d : Nat} {x : M α} {f : α → M β} (hx : StackWithin E d P x)
    (hf : ∀ a, P a → StackWithin E d Q (f a)) : StackWithin E d Q (x >>= f) := by
  intro m hm
  obtain ⟨hx1, hx2⟩ := hx.apply hm
  rw [run_bind]
  cases hxr : x.run m with
  | error e =>
    refine ⟨fun h => ?_, fun r m' h => by cases h⟩
    cases h
    exact hx1 hxr
  | ok p =>
    obtain ⟨a, m1⟩ := p
    obtain ⟨hPa, hsame⟩ := hx2 a m1 hxr
    obtain ⟨h1, h2⟩ := (hf a hPa).apply (hm.of_same hsame)
    refine ⟨h1, fun r m' h => ?_⟩
    obtain ⟨hQ, hsame2⟩ := h2 r m' h
    exact ⟨hQ, hsame.trans hsame2⟩

theorem StackNeutral.bind_within {d : Nat} {x : M α} {f : α → M β} (hx : StackNeutral E P x)
    (hf : ∀ a, P a → StackWithin E d Q (f a)) : StackWithin E d Q (x >>= f) :=
  (hx.within d).bind hf

theorem StackWithin.bind_neutral {d : Nat} {x : M α} {f : α → M β} (hx : StackWithin E d P x)
    (hf : ∀ a, P a → StackNeutral E Q (f a)) : StackWithin E d Q (x >>= f) :=
  hx.bind fun a ha => (hf a ha).within d

/-- Use a callee's bound within a common budget for all call sites. -/
theorem StackWithin.call {f : String} {Y d : Nat} (h : E.CallFits f Y) (le : Y ≤ d)
    (args : List Val) : StackWithin E d (fun _ => True) (E.call f args) := by
  intro m hm
  obtain ⟨h1, h2⟩ := h args m (by unfold StackRoom at *; omega)
  exact ⟨h1, fun r m' hr => ⟨trivial, h2 r m' hr⟩⟩

/-- External argument checks are neutral. -/
theorem StackWithin.callExt {f : String} {Y d : Nat} (h : E.CallFits f Y) (le : Y ≤ d)
    (args : List Val) : StackWithin E d (fun _ => True) (Bzip2.Bridge.callExt E f args) := by
  unfold Bzip2.Bridge.callExt
  exact StackNeutral.bind_within
    (StackNeutral.forM_neutral _ _ fun v => StackNeutral.valCheck_neutral _ v)
    fun _ _ => StackWithin.call h le args

/-- An indirect call can choose any target. -/
theorem StackWithin.callInd {Y d : Nat} (h : ∀ f, E.CallFits f Y) (le : Y ≤ d)
    (p : Ptr) (args : List Val) :
    StackWithin E d (fun _ => True) (Bzip2.Bridge.callInd E p args) := by
  unfold Bzip2.Bridge.callInd
  split
  · exact StackWithin.callExt (h _) le args
  all_goals exact (StackNeutral.ub _).within d

/-- As in `StackNeutral.stepRun`, the loop invariant need only hold at reachable labels. -/
theorem StackWithin.stepRun {L R : Type} {d : Nat} (step : L → M (Step L R)) (Lp : L → Prop)
    (h : ∀ l, Lp l → StackWithin E d (fun s => ∀ l', s = .jump l' → Lp l') (step l)) :
    ∀ fuel l, Lp l → StackWithin E d (fun _ => True) (Step.run step fuel l) := by
  intro fuel
  induction fuel with
  | zero => intro l _; unfold Step.run; exact StackNeutral.throw_fuel.within d
  | succ n ih =>
    intro l hl
    unfold Step.run
    refine (h l hl).bind fun s hs => ?_
    cases s with
    | jump l' => exact ih l' (hs l' rfl)
    | ret r => exact (StackNeutral.pure trivial).within d

/-- **What `<f>_stack` says**, of a run that stays within its bound. -/
theorem StackWithin.bound {d : Nat} {x : M α} (h : StackWithin E d (fun _ => True) x) {m : Mem}
    (hm : StackRoom E m d) :
    x.run m ≠ .error .stack ∧
      ∀ r m', x.run m = .ok (r, m') → Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' := by
  obtain ⟨h1, h2⟩ := h.apply hm
  exact ⟨h1, fun r m' hr =>
    let same := (h2 r m' hr).2
    ⟨same.stackUse, same⟩⟩

end Grows

/-! ### Environments whose calls fit -/

/-- Neutrality depends on the `Env` only through its stack: an `Env` with the same `stack` has it
too. -/
theorem StackNeutral.of_stack_eq {E E' : Env} (h : E.stack = E'.stack) {α : Type} {P : α → Prop}
    {x : M α} (hx : StackNeutral E P x) : StackNeutral E' P x :=
  StackNeutral.intro fun m hm => hx.apply (by unfold StackRoom at *; rw [h]; exact hm)

/-- A lifted callee's `_stack` theorem discharges its entry in `E.CallsFit B`.
Linking changes the environment used for nested calls and fixes the fuel. The stack
budget is shared. The stronger `Mem.Same` conclusion lets the caller pop its own frame. -/
theorem Env.CallFits.of_stack {E F : Env} {name : String} {Y : Nat}
    {entry : Env → Nat → List Val → M Val} {fuel : Nat}
    (link : E.call name = entry F fuel) (budget : E.stack = F.stack)
    (bound : ∀ m args fuel, StackRoom F m Y →
      (entry F fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry F fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m') :
    E.CallFits name Y := by
  intro args m hm
  rw [link]
  obtain ⟨h1, h2⟩ := bound m args fuel (by unfold StackRoom at *; rwa [← budget])
  exact ⟨h1, fun r m' hr => (h2 r m' hr).2⟩

/-- Neutral calls fit any of the listed budgets. -/
theorem Env.CallsFit.of_neutral {E : Env} {B : List (String × Nat)}
    (h : ∀ f Y, (f, Y) ∈ B ∨ ("*", Y) ∈ B →
      ∀ args, StackNeutral E (fun _ => True) (E.call f args)) : E.CallsFit B :=
  fun f Y hf args _ hm =>
    let h' := ((h f Y hf args).within Y).apply hm
    ⟨h'.1, fun r m' hr => (h'.2 r m' hr).2⟩

/-- A stub that only returns a value or stops without exhausting the stack fits. -/
theorem Env.CallsFit.of_unchanged {E : Env} {B : List (String × Nat)}
    (hs : ∀ f Y, (f, Y) ∈ B ∨ ("*", Y) ∈ B →
      ∀ args m, (E.call f args).run m ≠ .error .stack)
    (hm : ∀ f Y, (f, Y) ∈ B ∨ ("*", Y) ∈ B →
      ∀ args m r m', (E.call f args).run m = .ok (r, m') → m' = m) :
    E.CallsFit B :=
  fun f Y hf args m _ =>
    ⟨hs f Y hf args m, fun r m' hr => hm f Y hf args m r m' hr ▸ Mem.Same.refl m⟩

/-! ## The address of a stack object -/

/-- **`alloca` within the room puts its object at a legal address, whatever the heap holds.** In an
`Env` whose stack placement meets `Placement.StackOk` (the default does, `Env.stackOk_default`), a
stack allocation that keeps `stackUse` within `E.stack`, in a memory with room, succeeds, and the
object it pushes carries the address the placement gave it, which meets what C guarantees among
the objects of `m` that are live (`Placement.Guarantee`). A dead object's address may be taken. -/
theorem alloca_legal (E : Env) (hP : Placement.StackOk E E.stackPlace) (m : Mem) (n : Nat)
    (hs : StackRoom E m (Mem.reserve n)) (hr : Placement.Room E m n) :
    (alloca E n).run m = .ok (.mem m.size 0,
        m.push { bytes := Array.replicate n .undef, kind := .stack,
                 addr := some (E.stackPlace m n) }) ∧
      E.addr (m.push { bytes := Array.replicate n .undef, kind := .stack,
                       addr := some (E.stackPlace m n) }) m.size = E.stackPlace m n ∧
      Placement.Guarantee E m n (E.stackPlace m n) :=
  ⟨run_alloca E n m hs,
    Env.addr_recorded (o := { bytes := Array.replicate n .undef, kind := .stack,
                              addr := some (E.stackPlace m n) }) (by simp) rfl,
    hP m n hs hr⟩

end Bzip2.Bridge
