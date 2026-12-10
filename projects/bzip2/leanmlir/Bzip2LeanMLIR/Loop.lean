import SSA.Projects.Scf.ScfFunctor

/-!
# `scf.for` as a recursive loop

`Scf`'s `for`/`forN` denote as `Nat.iterate` of `LoopBody.counterDecorator` on pairs of an index
and a *monadic action*: iteration `k + 1` is the action of iteration `k` bound to the body.
`iterate_counterDecorator` turns that into `loopM`, a loop that runs the body `k` times from
index `i`, which is what induction on the trip count wants.
-/

namespace Bzip2LeanMLIR

open ScfFunctor

/-- Run `f` at indices `i, i + 1, …`, `k` times, threading `v`. -/
def loopM {m : Type → Type} [Monad m] {α : Type} (f : Int → α → m α) : Int → Nat → α → m α
  | _, 0, v => pure v
  | i, k + 1, v => f i v >>= loopM f (i + 1) k

theorem loopM_zero {m : Type → Type} [Monad m] {α : Type} (f : Int → α → m α) (i : Int) (v : α) :
    loopM f i 0 v = pure v := rfl

theorem loopM_succ {m : Type → Type} [Monad m] {α : Type} (f : Int → α → m α) (i : Int) (k : Nat)
    (v : α) : loopM f i (k + 1) v = f i v >>= loopM f (i + 1) k := rfl

theorem iterate_counterDecorator {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (g : Int → α → m α) (k : Nat) (i : Int) (x : m α) :
    (Nat.iterate (Scf.LoopBody.counterDecorator 1 (fun i v => v >>= g i)) k (i, x)).2 =
      x >>= loopM g i k := by
  induction k generalizing i x with
  | zero => simp [Nat.iterate, loopM]
  | succ k ih =>
    simp only [Nat.iterate, Scf.LoopBody.counterDecorator]
    rw [ih]
    simp [loopM, bind_assoc]

/-- `iterate_counterDecorator` for a body given in any form equal to `fun i v => v >>= g i`. -/
theorem iterate_counterDecorator' {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (F : Int → m α → m α) (g : Int → α → m α) (hF : ∀ i x, F i x = x >>= g i) (k : Nat) (i : Int)
    (x : m α) :
    (Nat.iterate (Scf.LoopBody.counterDecorator 1 F) k (i, x)).2 = x >>= loopM g i k := by
  have : F = fun i v => v >>= g i := funext fun i => funext fun x => hF i x
  subst this
  exact iterate_counterDecorator g k i x

end Bzip2LeanMLIR
