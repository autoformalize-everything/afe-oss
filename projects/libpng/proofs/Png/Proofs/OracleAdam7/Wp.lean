import Png.Oracle.State

/-!
# Proofs: reasoning about the oracle's monad

The oracle's functions run in `M I = ExceptT Failure (StateM (PngStruct I))` (`Png.Oracle.State`).
This module gives the rules for proving what such a function does without unfolding the monad:
`Runs m s Q` says that `m`, run on the state `s`, ends without an error (`png_error` does not
happen) and its result and final state satisfy `Q`. It plays the part of a weakest precondition
(`Std.Do`'s `wp`) for this monad, written out so that the proofs need no more than `simp only`:
the project does not use `mvcgen`, which this toolchain (Lean 4.36) deprecates in favour of
the experimental `vcgen`, and a deprecation warning fails the `style` stage.

* `Runs.pure_iff`, `Runs.bind_iff`, `Runs.get_iff`, `Runs.modify_iff`, `Runs.ite_iff` say what
  `pure`, `>>=`, `get`, `modify` and `if` do. They are `iff`s, so that `simp only` evaluates a
  `do` block to a statement about the states.
* `Runs.forIn_list` is the rule for a `for` loop that may `break`: an invariant that each round
  keeps (`yield`) or ends the loop with (`done`).
* `Runs.mono` weakens the postcondition; `Runs.state_of` reads the final state of `run` off it.

The rules hold for every `I` (the zlib the stream runs on) and for every `PngStruct`: nothing is
assumed of the state beyond what a proof states in `Q`.
-/

namespace Png.Proofs.OracleAdam7.Wp

open Png.Oracle.State

variable {I : Png.Oracle.Zlib.Impl}

/-- `Runs m s Q`: running `m` on the state `s` ends without an error, in a result and a final
state that satisfy `Q`. -/
def Runs {α : Type} (m : M I α) (s : PngStruct I) (Q : α → PngStruct I → Prop) : Prop :=
  ∃ a s', run m s = (.ok a, s') ∧ Q a s'

/-- What `run` of a bind does: `m` first, then the continuation on the state `m` ended in, an
error ending the whole run. -/
theorem run_bind {α β : Type} (m : M I α) (f : α → M I β) (s : PngStruct I) :
    run (m >>= f) s =
      match run m s with
      | (r, s') => match r with
        | .ok a => run (f a) s'
        | .error e => (.error e, s') := by
  rcases hm : run m s with ⟨r, s'⟩
  cases r <;> simp only [run] at hm ⊢ <;> simp [ExceptT.run_bind, StateT.run_bind, hm] <;> rfl

/-- `pure a` ends in `a`, without a change of state. -/
theorem Runs.pure_iff {α : Type} (a : α) (s : PngStruct I) (Q : α → PngStruct I → Prop) :
    Runs (pure a : M I α) s Q ↔ Q a s := by
  constructor
  · rintro ⟨b, s', h, hq⟩
    have h' : (Except.ok b, s') = (Except.ok a, s) := h.symm.trans rfl
    simp only [Prod.mk.injEq, Except.ok.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact hq
  · intro hq
    exact ⟨a, s, rfl, hq⟩

/-- `m >>= f` ends normally exactly when `m` does and `f` then does, from the state `m` ended
in. -/
theorem Runs.bind_iff {α β : Type} (m : M I α) (f : α → M I β) (s : PngStruct I)
    (Q : β → PngStruct I → Prop) :
    Runs (m >>= f) s Q ↔ Runs m s (fun a s' => Runs (f a) s' Q) := by
  constructor
  · rintro ⟨b, s'', h, hq⟩
    rw [run_bind] at h
    rcases hm : run m s with ⟨r, s'⟩
    rw [hm] at h
    cases r with
    | error e => simp at h
    | ok a => exact ⟨a, s', hm, b, s'', h, hq⟩
  · rintro ⟨a, s', hm, b, s'', h, hq⟩
    refine ⟨b, s'', ?_, hq⟩
    rw [run_bind, hm]
    exact h

/-- `get` ends in the state it started in, unchanged. -/
theorem Runs.get_iff (s : PngStruct I) (Q : PngStruct I → PngStruct I → Prop) :
    Runs (get : M I (PngStruct I)) s Q ↔ Q s s := by
  constructor
  · rintro ⟨a, s', h, hq⟩
    have h' : (Except.ok a, s') = (Except.ok s, s) := h.symm.trans rfl
    simp only [Prod.mk.injEq, Except.ok.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact hq
  · intro hq
    exact ⟨s, s, rfl, hq⟩

/-- `modify g` ends in the state `g s`. -/
theorem Runs.modify_iff (g : PngStruct I → PngStruct I) (s : PngStruct I)
    (Q : PUnit → PngStruct I → Prop) :
    Runs (modify g : M I PUnit) s Q ↔ Q ⟨⟩ (g s) := by
  constructor
  · rintro ⟨a, s', h, hq⟩
    have h' : (Except.ok a, s') = (Except.ok PUnit.unit, g s) := h.symm.trans rfl
    have hs : s' = g s := (Prod.mk.inj h').2
    subst hs
    exact hq
  · intro hq
    exact ⟨⟨⟩, g s, rfl, hq⟩

/-- An `if` runs the branch the condition picks. -/
theorem Runs.ite_iff {α : Type} (c : Prop) [Decidable c] (a b : M I α) (s : PngStruct I)
    (Q : α → PngStruct I → Prop) :
    Runs (if c then a else b) s Q ↔ if c then Runs a s Q else Runs b s Q := by
  by_cases hc : c <;> simp [hc]

/-- A weaker postcondition holds too. -/
theorem Runs.mono {α : Type} {m : M I α} {s : PngStruct I} {Q Q' : α → PngStruct I → Prop}
    (h : Runs m s Q) (hQ : ∀ a s', Q a s' → Q' a s') : Runs m s Q' := by
  obtain ⟨a, s', h1, h2⟩ := h
  exact ⟨a, s', h1, hQ a s' h2⟩

/-- What a run that is known to end ends in: the final state of `run m s` satisfies `P`, when every
state `m` can end in does. -/
theorem Runs.state_of {α : Type} {m : M I α} {s : PngStruct I} {P : PngStruct I → Prop}
    (h : Runs m s (fun _ s' => P s')) : P (run m s).2 := by
  obtain ⟨a, s', hr, hp⟩ := h
  rw [hr]
  exact hp

/-- A `for` loop over a list, whose body may `break` (`ForInStep.done`): `Inv l b s` holds when
the items `l` are left, the loop's variable is `b` and the state is `s`; each round that has an
item `a` left either `yield`s to a state with `Inv` for the rest of the list, or ends the loop in
a state with `Done`; and a loop that runs out of items is `Done` too. Then the loop ends
normally in a state with `Done`, from every state with `Inv` of the whole list. -/
theorem Runs.forIn_list {α β : Type} (f : α → β → M I (ForInStep β))
    (Inv : List α → β → PngStruct I → Prop) (Done : β → PngStruct I → Prop)
    (hstep : ∀ a l b s, Inv (a :: l) b s → Runs (f a b) s (fun r s' => match r with
        | .yield b' => Inv l b' s'
        | .done b' => Done b' s'))
    (hend : ∀ b s, Inv [] b s → Done b s) :
    ∀ (l : List α) (b : β) (s : PngStruct I), Inv l b s → Runs (forIn l b f) s Done := by
  intro l
  induction l with
  | nil =>
    intro b s h
    rw [List.forIn_nil, Runs.pure_iff]
    exact hend b s h
  | cons a l ih =>
    intro b s h
    rw [List.forIn_cons, Runs.bind_iff]
    refine (hstep a l b s h).mono ?_
    intro r s' hr
    cases r with
    | done b' => exact (Runs.pure_iff b' s' Done).2 hr
    | yield b' => exact ih b' s' hr

end Png.Proofs.OracleAdam7.Wp
