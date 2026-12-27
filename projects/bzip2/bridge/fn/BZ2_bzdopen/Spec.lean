import fn.BZ2_bzdopen.Proof

/-!
# What a caller may assume of `BZ2_bzdopen`

`BZ2_bzdopen (fd, mode)` (`bzlib.c:1472-1477`) is the Oracle's `Stdio.bzdopen`, for every
descriptor and every mode, a null one included.

* `BZ2_bzdopen_refines` (L3): from `Pre`, in an environment that meets the contract of C's stdio and
  in which `bzopen_or_bzdopen` meets its own `Spec`, the lifted function returns after its one
  block, with what `Post` says of the Oracle's answer.
* `BZ2_bzdopen_safe` (L1): it has no undefined behaviour and it returns.
* `Spec`, `entry_spec`: the same for `E.call`. The inner function's `Spec` is for mode strings of at
  most `n` bytes, for any `n`, and so is this one.

`Pre` and `Post` are in `Proof.lean`.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzdopen

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Contract)
open Bzip2.Bridge.Fn.bzopen_or_bzdopen (text Callees)
open Bzip2.Oracle.Stdio (bzdopen)

/-- **`BZ2_bzdopen` refines the Oracle's `bzdopen`**, on every return. -/
theorem BZ2_bzdopen_refines (E : Env) (L : Lib) (hc : Contract E L)
    (ok : Mem → Nat → Bool) (place : Mem → Nat → Nat)
    (heap : BZ2_bzWriteOpen.Heap E ok fun m n => some (place m n)) (n : Nat)
    (callee : bzopen_or_bzdopen.Spec n E (E.call "bzopen_or_bzdopen")) (m : Mem) (a : Args)
    (hn : (a.mode.getD []).length ≤ n) (hs : StackRoom E m 5040) (pre : Pre E L ok place m a) :
    ∃ p m', (∀ fuel, (lifted E (fuel + 1) (Bits.ofBitVec a.fd) a.modePtr).run m = .ok (p, m')) ∧
      Post E L m a (bzdopen a.host (a.mode.map text) a.alloc) p m' :=
  run_lifted callee (.of_contract hc) heap m a hn hs pre

/-- No undefined behaviour, and termination, on every call that meets `Pre`. -/
theorem BZ2_bzdopen_safe (E : Env) (L : Lib) (hc : Contract E L)
    (ok : Mem → Nat → Bool) (place : Mem → Nat → Nat)
    (heap : BZ2_bzWriteOpen.Heap E ok fun m n => some (place m n)) (n : Nat)
    (callee : bzopen_or_bzdopen.Spec n E (E.call "bzopen_or_bzdopen")) (m : Mem) (a : Args)
    (hn : (a.mode.getD []).length ≤ n) (hs : StackRoom E m 5040) (pre : Pre E L ok place m a) :
    ∃ k, ∀ fuel, ∃ p m',
      (lifted E (fuel + k) (Bits.ofBitVec a.fd) a.modePtr).run m = .ok (p, m') :=
  let ⟨p, m', run, _⟩ := BZ2_bzdopen_refines E L hc ok place heap n callee m a hn hs pre
  ⟨1, fun fuel => ⟨p, m', run fuel⟩⟩

/-- What a caller may assume of `E.call "BZ2_bzdopen"` for mode strings of at most `n` bytes, with a
C library that meets the clauses `bzopen_or_bzdopen` uses and an allocator that meets `Heap`. -/
def Spec (n : Nat) (E : Env) (call : List Val → M Val) : Prop :=
  ∀ (L : Lib) (ok : Mem → Nat → Bool) (place : Mem → Nat → Nat), Callees E L →
    BZ2_bzWriteOpen.Heap E ok (fun m n => some (place m n)) →
    ∀ (m : Mem) (a : Args), (a.mode.getD []).length ≤ n → StackRoom E m 5040 →
      Pre E L ok place m a →
      ∃ (p : Ptr) (m' : Mem), (call a.vals).run m = .ok (.ptr p, m') ∧
        Post E L m a (bzdopen a.host (a.mode.map text) a.alloc) p m'

/-- **`entry` meets `Spec n`** with one block of fuel or more, given `bzopen_or_bzdopen`'s for the
same `n`. -/
theorem entry_spec (E : Env) (n : Nat)
    (callee : bzopen_or_bzdopen.Spec n E (E.call "bzopen_or_bzdopen")) (fuel : Nat)
    (hfuel : 1 ≤ fuel) : Spec n E (entry E fuel) := by
  intro L ok place hc heap m a hn hs pre
  obtain ⟨p, m', run, post⟩ := run_lifted callee hc heap m a hn hs pre
  have e := run (fuel - 1)
  rw [Nat.sub_add_cancel hfuel] at e
  refine ⟨p, m', ?_, post⟩
  simp only [entry, Args.vals, Val.asPtr, Val.asInt, ↓reduceDIte, pure_bind, run_bind, e, run_pure]

end Bzip2.Bridge.Fn.BZ2_bzdopen
