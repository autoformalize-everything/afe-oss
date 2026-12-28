import fn.BZ2_bzread.Ended
import fn.BZ2_bzRead.Callees
import fn.BZ2_bzRead.Contract

/-!
# The wrapper's local error word

Before calling `BZ2_bzRead`, `BZ2_bzread` pushes its four-byte `bzerr` slot
(`bzlib.c:1483-1485`). The callee's precondition needs that slot to be a live,
writable word outside the C library's footprint.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzread

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_decompress (Reg)

/-- Allocating `bzerr` leaves every pointer usable by the caller usable for
`BZ2_bzRead`, including a null buffer on the parameter-error path. -/
theorem pushed_usable (E : Env) (m : Mem) (p : Ptr) (hp : Usable m p) :
    Usable (m.push (slot E m)) p := by
  cases p with
  | mem b o =>
    obtain ⟨x, hx, hl⟩ := hp
    have hb : b < m.size := (Array.getElem?_eq_some_iff.mp hx).1
    exact ⟨x, by rw [Array.getElem?_push, ite_eq_right (by omega), hx], hl⟩
  | null | fn => trivial
  | noprov | invalid => exact hp

/-- An existing writable output region stays available to the callee after
the wrapper allocates its private error word. -/
theorem pushed_reg (E : Env) (m : Mem) (b o n : Nat) (hr : Reg m b o n) :
    Reg (m.push (slot E m)) b o n := by
  obtain ⟨x, hx, hl, hw, hn⟩ := hr
  have hb : b < m.size := (Array.getElem?_eq_some_iff.mp hx).1
  exact ⟨x, by rw [Array.getElem?_push, ite_eq_right (by omega), hx], hl, hw, hn⟩

/-- The fresh local slot leaves the malloc placement of an existing handle
unchanged, as required by the callee's `Given.placed` clause. -/
theorem pushed_placed (E : Env) (m : Mem) (b : Nat)
    (hp : BZ2_bzRead.Placed b m) :
    BZ2_bzRead.Placed b (m.push (slot E m)) := by
  obtain ⟨x, ad, hx, ha, hzero, hbound⟩ := hp
  have hb : b < m.size := (Array.getElem?_eq_some_iff.mp hx).1
  refine ⟨x, ad, ?_, ha, hzero, hbound⟩
  rw [Array.getElem?_push, ite_eq_right (by omega), hx]

/-- Pushing the wrapper's slot preserves stdio readiness and gives the callee
its private, writable error word. -/
theorem pushed_slot (E : Env) (L : Bzip2.Bridge.Stdio.Lib) (m : Mem)
    (hc : BZ2_bzRead.Callees E L) (ready : L.Ready m) :
    L.Ready (m.push (slot E m)) ∧
      Reg (m.push (slot E m)) m.size 0 4 ∧
      (∀ k, ¬ L.Own (m.push (slot E m)) m.size k) := by
  obtain ⟨ready', own, _, _⟩ :=
    hc.frame ready (Bzip2.Bridge.Stdio.AgreeOn.push (R := L.Own m) m (slot E m))
  refine ⟨ready', ?_, ?_⟩
  · exact ⟨slot E m, by simp, rfl, rfl, by simp [slot]⟩
  · intro k h
    rw [own] at h
    exact Nat.lt_irrefl _ (hc.own_lt ready h)

/-- The fresh slot discharges the `Given.err` clause of `BZ2_bzRead.Pre`
when the handle's private region excludes this new stack object. -/
theorem pushed_error_pre (E : Env) (L : Bzip2.Bridge.Stdio.Lib) (m : Mem)
    (a : BZ2_bzRead.Args) (hc : BZ2_bzRead.Callees E L) (ready : L.Ready m)
    (herr : a.err = some (m.size, 0))
    (hmine : ∀ k, k < 4 → ¬ a.mine m.size k) :
    ∀ b o, a.err = some (b, o) →
      Reg (m.push (slot E m)) b o 4 ∧ o % 4 = 0 ∧
        ∀ k, o ≤ k → k < o + 4 →
          ¬ L.Own (m.push (slot E m)) b k ∧ ¬ a.mine b k := by
  intro b o he
  have hp : (m.size, 0) = (b, o) := Option.some.inj (herr.symm.trans he)
  cases Prod.mk.inj hp with
  | intro hb ho =>
    subst b
    subst o
    obtain ⟨_, reg, apart⟩ := pushed_slot E L m hc ready
    refine ⟨reg, by decide, ?_⟩
    intro k _ hk
    exact ⟨apart k, hmine k hk⟩

end Bzip2.Bridge.Fn.BZ2_bzread
