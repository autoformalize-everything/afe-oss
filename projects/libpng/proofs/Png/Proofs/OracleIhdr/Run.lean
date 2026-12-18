import Png.Oracle.State

/-!
# Proofs: running a chain of libpng's tests in the oracle's monad

The oracle's `checkIHDR` (`Png.Oracle.Ihdr`) mirrors `png_check_IHDR` (`png.c:1960-2122`): a chain
of tests, each of which, when it fails, gives a `png_warning` and sets the flag `error`, and at the
end one `png_error` if the flag is set. The oracle runs in the monad `M I`, which is
`ExceptT Failure (StateM (PngStruct I))` (`Png.Oracle.State`). Lean compiles a `do` block with a
mutable flag and `if`s to nested continuations, the join points `__do_jp`, which take the flag.
This module gives what the proof of `Png.Proofs.OracleIhdr.Check` needs to follow that chain one
test at a time, without unfolding the monad and without the exponential growth that unfolding
every join point causes:

* `run_get_bind`, `run_warning_bind` and `run_ite` say what `run` does to `get`, `warning` and
  `if`;
* `Reads W H s`: the fields of the read struct that the tests read, which no `png_warning` changes
  (a warning only adds an event): the user limits `W` and `H` (`png.c:2012`, `png.c:2034`) and
  the `PNG_HAVE_PNG_SIGNATURE` bit of `mode` (`png.c:2089`, `png.c:2097`, `png.c:2105`);
* `Cont W H K G`: the continuation `K`, run on a state that `Reads W H` with the flag `e`, ends
  without an error exactly when `e` is clear and `G` holds;
* `Cont.base`, `Cont.stage`, `Cont.stage_width` and `Cont.stage_height`: the end of the chain
  (`png.c:2120-2121`), and a test in front of a continuation, the test on `width` and `height`
  against the user limits (`png.c:2012`, `png.c:2034`) being the ones that read the state.

The statements hold for every zlib `Png.Oracle.Zlib.Impl` and every state that `Reads W H`: the
tests do not touch the stream.
-/

namespace Png.Proofs.OracleIhdr.Run

open Png.Oracle.State

variable {I : Png.Oracle.Zlib.Impl}

/-- `get >>= f` runs `f` on the state it started in. -/
theorem run_get_bind {α : Type} (f : PngStruct I → M I α) (s : PngStruct I) :
    run (get >>= f) s = run (f s) s :=
  rfl

/-- `warning msg >>= f` adds the warning to the events and then runs `f`. -/
theorem run_warning_bind {α : Type} (msg : String) (f : Unit → M I α) (s : PngStruct I) :
    run (warning msg >>= f) s = run (f ()) { s with events := s.events.push (.warning msg) } :=
  rfl

/-- An `if` runs the branch the condition picks. -/
theorem run_ite {α : Type} (c : Prop) [Decidable c] (a b : M I α) (s : PngStruct I) :
    run (if c then a else b) s = if c then run a s else run b s := by
  by_cases hc : c <;> simp only [hc, ite_true, ite_false]

/-- The fields of the read struct that the header tests read: the user limits `W` and `H`
(`png_struct`'s `user_width_max` and `user_height_max`) and no `PNG_HAVE_PNG_SIGNATURE` in
`mode`. A warning changes the events only, so it keeps them. -/
def Reads (W H : UInt32) (s : PngStruct I) : Prop :=
  s.userWidthMax = W ∧ s.userHeightMax = H ∧ s.mode &&& Mode.havePngSignature = 0

/-- `Cont W H K G`: from every state that `Reads W H`, the continuation `K` with the flag `e` ends
without an error exactly when the flag is clear and `G` holds. -/
def Cont (W H : UInt32) (K : Unit → Bool → M I Unit) (G : Prop) : Prop :=
  ∀ (e : Bool) (s : PngStruct I), Reads W H s →
    ((run (K () e) s).1 = .ok () ↔ (e = false ∧ G))

/-- The end of the chain, `if (error == 1) png_error(...)` (`png.c:2120-2121`): an error exactly
when the flag is set, whatever the state. -/
theorem Cont.base (W H : UInt32) (msg : String) :
    Cont W H (fun _ e => if e = true then (error msg : M I Unit) else pure ()) True := by
  intro e s _
  cases e
  · exact ⟨fun _ => ⟨rfl, trivial⟩, fun _ => rfl⟩
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' : (Except.error ⟨msg⟩ : Except Failure Unit) = .ok () := h
      cases h'
    · cases h.1

/-- A test in front of a continuation `K`: when `c` holds, a warning and `K` with the flag set,
else `K` with the flag as it was, the shape of `if (c) { png_warning(...); error = 1; }`
(`png.c:1969-1973`, for one). The continuation ends normally when the flag is clear and `G` holds
and the test does not fire. -/
theorem Cont.stage {W H : UInt32} {c : Prop} {dc : Decidable c} {msg : String}
    {K : Unit → Bool → M I Unit} {G : Prop} (hK : Cont W H K G) :
    Cont W H (fun _ e => @ite _ c dc (do warning msg; K () true) (K () e)) (¬ c ∧ G) := by
  intro e s hs
  simp only [run_ite]
  by_cases hc : c
  · simp only [hc, ite_true, not_true_eq_false, false_and, and_false, iff_false]
    rw [run_warning_bind]
    intro h
    have hs' : Reads W H { s with events := s.events.push (.warning msg) } := hs
    have := (hK true _ hs').1 h
    simp only [Bool.true_eq_false, false_and] at this
  · simp only [hc, ite_false, not_false_eq_true, true_and]
    exact hK e s hs

/-- A test of the width against the user limit (`png.c:2012`), which reads `user_width_max` from
the state first. -/
theorem Cont.stage_width {W H : UInt32} {w : UInt32} {msg : String}
    {K : Unit → Bool → M I Unit} {G : Prop} (hK : Cont W H K G) :
    Cont W H (fun _ e => do
      let st ← get
      if w > st.userWidthMax then do warning msg; K () true else K () e) (¬ w > W ∧ G) := by
  intro e s hs
  simp only [run_get_bind, hs.1]
  exact Cont.stage (c := w > W) hK e s hs

/-- A test of the height against the user limit (`png.c:2034`), which reads `user_height_max` from
the state first. -/
theorem Cont.stage_height {W H : UInt32} {h : UInt32} {msg : String}
    {K : Unit → Bool → M I Unit} {G : Prop} (hK : Cont W H K G) :
    Cont W H (fun _ e => do
      let st ← get
      if h > st.userHeightMax then do warning msg; K () true else K () e) (¬ h > H ∧ G) := by
  intro e s hs
  simp only [run_get_bind, hs.2.1]
  exact Cont.stage (c := h > H) hK e s hs

end Png.Proofs.OracleIhdr.Run
