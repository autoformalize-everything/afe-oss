import Bzip2.Bridge.Lifted.Library

/-!
# Transporting entry specifications through the library dispatcher

The dispatcher uses the predecessor depth both as entry fuel and as the depth of the
callee environment. The stack budget, global addresses and stack placement come from
the same base at every depth. Calls to external names also agree with the base at
positive depth.
-/

namespace Bzip2.Bridge.Linked

open Library (link)

theorem link_stack (base : Env) (n : Nat) : (link base n).stack = base.stack := by
  cases n <;> rfl

theorem link_glob (base : Env) (n : Nat) : (link base n).glob = base.glob := by
  cases n <;> rfl

theorem link_stackPlace (base : Env) (n : Nat) : (link base n).stackPlace = base.stackPlace := by
  cases n <;> rfl

theorem link_addrBase (base : Env) (n : Nat) : (link base n).addrBase = base.addrBase := by
  cases n <;> rfl

theorem link_arb (base : Env) (n : Nat) : (link base n).arb = base.arb := by
  cases n <;> rfl

theorem link_quirks (base : Env) (n : Nat) : (link base n).quirks = base.quirks := by
  cases n <;> rfl

/-- An external name is passed to the base environment at positive depth. -/
theorem call_link_succ (base : Env) (fuel : Nat) (f : String)
    (h : ∀ E k args, Library.call E k f args = none) :
    (link base (fuel + 1)).call f = base.call f := by
  funext args
  simp only [link, h, Option.getD_none]

/-- A specification that refers to an external call can use it at either positive depth. -/
theorem call_link_eq (base : Env) {m n : Nat} (hm : 0 < m) (hn : 0 < n) (f : String)
    (h : ∀ E k args, Library.call E k f args = none) :
    (link base m).call f = (link base n).call f := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact (call_link_succ base i f h).trans (call_link_succ base j f h).symm

/-- Argument checks are the same as in the base for a name outside the dispatcher. -/
theorem callExt_link_succ (base : Env) (fuel : Nat) (f : String)
    (h : ∀ E k args, Library.call E k f args = none) (args : List Val) :
    callExt (link base (fuel + 1)) f args = callExt base f args := by
  simp only [callExt, link, h, Option.getD_none]

/-- Lift an entry proof once it has been stated in the successor environment. -/
theorem linked_of_entry {base : Env} {f : String} {entry : Env → Nat → List Val → M Val}
    {bound : Nat}
    (dispatch : ∀ E fuel args, Library.call E fuel f args = some (entry E fuel args))
    (spec : Env → (List Val → M Val) → Prop)
    (entry_spec : ∀ fuel, bound ≤ fuel →
      spec (link base (fuel + 1)) (entry (link base fuel) fuel))
    (n : Nat) (hn : bound + 1 ≤ n) : spec (link base n) ((link base n).call f) := by
  cases n with
  | zero => omega
  | succ fuel =>
    have hcall : (link base (fuel + 1)).call f = entry (link base fuel) fuel := by
      funext args
      change (Library.call (link base fuel) fuel f args).getD (base.call f args) = _
      rw [dispatch]
      rfl
    rw [hcall]
    exact entry_spec fuel (Nat.le_of_succ_le_succ hn)

end Bzip2.Bridge.Linked
