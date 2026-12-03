import Bzip2.Oracle.Stream.Decompress.Parser

/-!
# Stream invariance: simulating the parser's code

The parser's code (`Bzip2.Oracle.Stream.Decompress.Parser`) is a program in the monad `M`, a
state and an exception. This module is the tool the proofs about its arms use: `Sim R Q x`
says that `x`, run on two states related by `R`, ends the same way and leaves two states related
by `R`, and that it ends in no exception outside `Q`. Taking for `R` "the second state is `f` of
the first" says that `x` commutes with `f` (`Sim.comm`); taking "the two states are equal and
satisfy `I`" says that `x` keeps the invariant `I` (`Sim.inv`). `Sim` is closed under the
monad's operations (`Sim.bind'`, `Sim.modify'`, ...), and the tactic `sim` takes a program apart
along them, leaving what it cannot prove of the steps that change the state.

The C code is `BZ2_decompress` (`decompress.c:106-647`); nothing of it is decided here.
-/

namespace Bzip2.Proofs.StreamInvariance.Resume.Sim

open Bzip2.Oracle.Stream.Decompress.Machine

/-! ### Running the monad -/

/-- Running `x >>= k`: `k` on what `x` returns, unless `x` ends the call. -/
theorem run_bind {α β : Type} (x : M α) (k : α → M β) (m : State) :
    (x >>= k).run.run m = match x.run.run m with
      | (.ok a, m') => (k a).run.run m'
      | (.error e, m') => (.error e, m') := by
  simp only [ExceptT.run_bind, StateT.run_bind]
  rcases x.run.run m with ⟨_ | a, m'⟩ <;> rfl

/-- Running `pure a`. -/
theorem run_pure {α : Type} (a : α) (m : State) : (pure a : M α).run.run m = (.ok a, m) := rfl

/-- Running `stop e`. -/
theorem run_stop {α : Type} (e : Ret) (m : State) :
    (stop e : M α).run.run m = (.error e, m) := rfl

/-- Running `modify g`. -/
theorem run_modify (g : State → State) (m : State) :
    (modify g : M Unit).run.run m = (.ok (), g m) := rfl

/-- Running `gets g`. -/
theorem run_gets {α : Type} (g : State → α) (m : State) :
    (gets g : M α).run.run m = (.ok (g m), m) := rfl

/-- Running `modifyGet g`. -/
theorem run_modifyGet {α : Type} (g : State → α × State) (m : State) :
    (modifyGet g : M α).run.run m = (.ok (g m).1, (g m).2) := rfl

/-! ### Simulation -/

/-- `x` run on states related by `R` ends the same way, in an exception satisfying `Q` or with a
value satisfying `A`, and leaves states related by `R`. -/
def Sim (R : State → State → Prop) (Q : Ret → Prop) {α : Type} (A : α → Prop) (x : M α) : Prop :=
  ∀ m₁ m₂ r m₁', R m₁ m₂ → x.run.run m₁ = (r, m₁') →
    (∀ e, r = .error e → Q e) ∧ (∀ a, r = .ok a → A a) ∧
      ∃ m₂', x.run.run m₂ = (r, m₂') ∧ R m₁' m₂'

/-- "The second state is `f` of the first." -/
def Img (f : State → State) (m₁ m₂ : State) : Prop := m₂ = f m₁

/-- "The two states are the same, and satisfy `I`." -/
def Same (I : State → Prop) (m₁ m₂ : State) : Prop := m₂ = m₁ ∧ I m₁

/-- No condition on a value. -/
def Any {α : Type} (_ : α) : Prop := True

namespace Sim

variable {R : State → State → Prop} {Q : Ret → Prop}

/-- `pure a`, with `a` satisfying `A`. -/
theorem pure' {α : Type} {A : α → Prop} (a : α) (ha : A a) : Sim R Q A (pure a : M α) := by
  intro m₁ m₂ r m₁' hR h
  cases h
  exact ⟨fun _ h => (nomatch h), fun _ h => by cases h; exact ha, m₂, rfl, hR⟩

/-- `stop e`, with `e` satisfying `Q`. -/
theorem stop' {α : Type} {A : α → Prop} (e : Ret) (he : Q e) : Sim R Q A (stop e : M α) := by
  intro m₁ m₂ r m₁' hR h
  cases h
  exact ⟨fun _ h => by cases h; exact he, fun _ h => (nomatch h), m₂, rfl, hR⟩

/-- `modify g`, with `g` keeping `R`. -/
theorem modify' (g : State → State) (hg : ∀ m₁ m₂, R m₁ m₂ → R (g m₁) (g m₂)) :
    Sim R Q Any (modify g : M Unit) := by
  intro m₁ m₂ r m₁' hR h
  cases h
  exact ⟨fun _ h => (nomatch h), fun _ _ => trivial, g m₂, rfl, hg _ _ hR⟩

/-- `gets g`, with `g` the same on states related by `R`. -/
theorem gets' {α : Type} (g : State → α) (hg : ∀ m₁ m₂, R m₁ m₂ → g m₁ = g m₂) :
    Sim R Q Any (gets g : M α) := by
  intro m₁ m₂ r m₁' hR h
  cases h
  exact ⟨fun _ h => (nomatch h), fun _ _ => trivial, m₂, by rw [run_gets, hg _ _ hR], hR⟩

/-- `modifyGet g`. -/
theorem modifyGet' {α : Type} (g : State → α × State)
    (hg : ∀ m₁ m₂, R m₁ m₂ → (g m₁).1 = (g m₂).1 ∧ R (g m₁).2 (g m₂).2) :
    Sim R Q Any (modifyGet g : M α) := by
  intro m₁ m₂ r m₁' hR h
  cases h
  obtain ⟨h1, h2⟩ := hg _ _ hR
  exact ⟨fun _ h => (nomatch h), fun _ _ => trivial, (g m₂).2, by rw [run_modifyGet, h1], h2⟩

/-- `x >>= k`. -/
theorem bind' {α β : Type} {A : β → Prop} {x : M α} {k : α → M β} (hx : Sim R Q Any x)
    (hk : ∀ a, Sim R Q A (k a)) : Sim R Q A (x >>= k) := by
  intro m₁ m₂ r m₁' hR h
  rw [run_bind] at h ⊢
  rcases hx1 : x.run.run m₁ with ⟨e | a, mx⟩ <;> rw [hx1] at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    obtain ⟨hQ, -, m₂', h₂, hR'⟩ := hx _ _ _ _ hR hx1
    exact ⟨fun e' he => hQ e' (by cases he; rfl), fun _ h => (nomatch h), m₂', by rw [h₂], hR'⟩
  · obtain ⟨-, -, mx₂, h₂, hR'⟩ := hx _ _ _ _ hR hx1
    rw [h₂]
    exact hk a _ _ _ _ hR' h

/-- `if c then x else y`. -/
theorem ite' {α : Type} {A : α → Prop} {c : Prop} [Decidable c] {x y : M α}
    (hx : Sim R Q A x) (hy : Sim R Q A y) : Sim R Q A (if c then x else y) := by
  split
  · exact hx
  · exact hy

/-- `modify g`, with `g` commuting with `f`. -/
theorem modify_img {f : State → State} (g : State → State) (hg : ∀ m, g (f m) = f (g m)) :
    Sim (Img f) Q Any (modify g : M Unit) :=
  modify' g fun m₁ _ h => by rw [Img] at h ⊢; rw [h, hg]

/-- `gets g`, with `g` not seeing `f`. -/
theorem gets_img {f : State → State} {α : Type} (g : State → α) (hg : ∀ m, g (f m) = g m) :
    Sim (Img f) Q Any (gets g : M α) :=
  gets' g fun m₁ _ h => by rw [Img] at h; rw [h, hg]

/-- `modifyGet g`, with `g` commuting with `f`. -/
theorem modifyGet_img {f : State → State} {α : Type} (g : State → α × State)
    (hg : ∀ m, (g (f m)).1 = (g m).1 ∧ (g (f m)).2 = f (g m).2) :
    Sim (Img f) Q Any (modifyGet g : M α) :=
  modifyGet' g fun m₁ _ h => by
    rw [Img] at h ⊢; rw [h]; exact ⟨(hg m₁).1.symm, (hg m₁).2⟩

/-- `modify g`, with `g` keeping `I`. -/
theorem modify_same {I : State → Prop} (g : State → State) (hg : ∀ m, I m → I (g m)) :
    Sim (Same I) Q Any (modify g : M Unit) :=
  modify' g fun _ _ h => ⟨by rw [h.1], hg _ h.2⟩

/-- `gets g`. -/
theorem gets_same {I : State → Prop} {α : Type} (g : State → α) :
    Sim (Same I) Q Any (gets g : M α) :=
  gets' g fun _ _ h => by rw [h.1]

/-- `modifyGet g`, with `g` keeping `I`. -/
theorem modifyGet_same {I : State → Prop} {α : Type} (g : State → α × State)
    (hg : ∀ m, I m → I (g m).2) : Sim (Same I) Q Any (modifyGet g : M α) :=
  modifyGet' g fun _ _ h => by rw [h.1]; exact ⟨rfl, rfl, hg _ (h.1 ▸ h.2)⟩

/-- What `Sim (Img f)` says: `x` commutes with `f`. -/
theorem comm {f : State → State} {α : Type} {A : α → Prop} {x : M α} (h : Sim (Img f) Q A x)
    {m : State} {r : Except Ret α} {m' : State} (hx : x.run.run m = (r, m')) :
    x.run.run (f m) = (r, f m') := by
  obtain ⟨-, -, m₂, h₂, rfl⟩ := h m (f m) r m' rfl hx
  exact h₂

/-- What `Sim (Same I)` says: `x` keeps `I`, its exceptions satisfy `Q` and its values `A`. -/
theorem inv {I : State → Prop} {α : Type} {A : α → Prop} {x : M α} (h : Sim (Same I) Q A x)
    {m : State} (hm : I m) {r : Except Ret α} {m' : State} (hx : x.run.run m = (r, m')) :
    I m' ∧ (∀ e, r = .error e → Q e) ∧ ∀ a, r = .ok a → A a := by
  obtain ⟨hQ, hA, m₂, -, -, hI⟩ := h m m r m' ⟨rfl, hm⟩ hx
  exact ⟨hI, hQ, hA⟩

end Sim

/-- One step of `sim`, on a goal `Sim R Q A x`: the closure lemma of the first operation of `x`,
with the side condition proved if it is by `rfl` or `decide`, else left. -/
macro "sim_step" : tactic => `(tactic| (show Sim _ _ _ _; first
  | (apply Sim.pure'; first | trivial | decide)
  | (apply Sim.stop'; first | exact id | trivial)
  | (apply Sim.modify_img; intro _; rfl)
  | (apply Sim.gets_img; intro _; rfl)
  | (apply Sim.modifyGet_img; intro _; exact ⟨rfl, rfl⟩)
  | (apply Sim.modify_same; exact fun _ h => h)
  | apply Sim.gets_same
  | (apply Sim.modifyGet_same; exact fun _ h => h)
  | apply Sim.pure'
  | apply Sim.stop'
  | apply Sim.modify_img
  | apply Sim.modify_same
  | apply Sim.modify'
  | apply Sim.modifyGet'
  | apply Sim.ite'
  | refine Sim.bind' ?_ (fun _ => ?_)
  | split
  | (dsimp only)))

/-- Takes a program apart along `Sim`'s closure lemmas, proving the side conditions of the steps
that do not touch what the relation is about; the others are left. -/
macro "sim" : tactic => `(tactic| repeat' sim_step)

end Bzip2.Proofs.StreamInvariance.Resume.Sim
