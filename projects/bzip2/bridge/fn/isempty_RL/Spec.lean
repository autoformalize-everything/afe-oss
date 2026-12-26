import fn.isempty_RL.Proof

/-!
# Caller specification for `isempty_RL`

Both `handle_compress` (`bzlib.c:374`, `bzlib.c:379`) and `BZ2_bzCompress`
(`bzlib.c:447`, `bzlib.c:458`) pass the compressor state pointer.
-/

namespace Bzip2.Bridge.Fn.isempty_RL

open Bzip2.Bridge Bzip2.Oracle.Stream.Compress

def Pre (args : List Val) (m : Mem) : Prop :=
  ∃ (b off : Nat) (obj : Obj) (s : State), args = [.ptr (.mem b off)] ∧ Hyps m b off obj s

/-- The caller can use its own Oracle state even when other states agree on the fields read. -/
def Post (args : List Val) (m : Mem) (r : Val) (m' : Mem) : Prop :=
  m' = m ∧ ∀ (b off : Nat) (obj : Obj) (s : State),
    args = [.ptr (.mem b off)] → Hyps m b off obj s →
    r = .int 8 (if s.rlEmpty then 1 else 0)

def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ args m, StackRoom E m 0 → Pre args m →
    ∃ r m', (call args).run m = .ok (r, m') ∧ Post args m r m'

theorem entry_run (E : Env) {m : Mem} {b off : Nat} {obj : Obj} {s : State}
    (hs : StackRoom E m 0) (h : Hyps m b off obj s) (fuel : Nat) :
    (entry E (fuel + 4) [.ptr (.mem b off)]).run m =
      .ok (.int 8 (if s.rlEmpty then 1 else 0), m) := by
  simp only [entry, Val.asPtr, pure_bind, run_bind, isempty_RL_refines E hs h, run_pure]

theorem entry_spec (E : Env) (fuel : Nat) (hfuel : 4 ≤ fuel) : Spec E (entry E fuel) := by
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 4 := ⟨fuel - 4, by omega⟩
  rintro args m hs ⟨b, off, obj, s, rfl, h⟩
  refine ⟨_, _, entry_run E hs h n, rfl, ?_⟩
  intro b' off' obj' s' hargs h'
  have e := entry_run E hs h' n
  rw [← hargs, entry_run E hs h n] at e
  exact (Prod.mk.inj (Except.ok.inj e)).1

end Bzip2.Bridge.Fn.isempty_RL
