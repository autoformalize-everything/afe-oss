import Bzip2.Bridge.Semantics
import Mathlib.Tactic

/-!
# The C bridge: what each operation does when it has no undefined behaviour

One `run` lemma per operation of `Bzip2.Bridge.Semantics`, under the conditions that rule out
UB: these are what the refinement proofs of lifted functions rewrite with.
-/

namespace Bzip2.Bridge

theorem run_pure {α : Type} (a : α) (m : Mem) : (pure a : M α).run m = .ok (a, m) := rfl

theorem run_bind {α β : Type} (x : M α) (f : α → M β) (m : Mem) :
    (x >>= f).run m = (match x.run m with
      | .ok (a, m') => (f a).run m'
      | .error e => .error e) := by
  show (x m >>= fun p => f p.1 p.2) =
    (match x m with | .ok (a, m') => f a m' | .error e => .error e)
  rcases x m with e | ⟨a, m'⟩ <;> rfl

theorem run_region {bits : Nat} {p : Ptr} {m : Mem} {r : Region} (h : m[p.blk]? = some r)
    (hb : r.bits = bits) : (region bits p).run m = .ok (r, m) := by
  simp [region, h, hb, StateT.run, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.pure, Except.pure, bind, StateT.bind, Except.bind]

theorem run_gep {bits : Nat} {p : Ptr} {k : BitVec 64} {m : Mem} {r : Region}
    (h : m[p.blk]? = some r) (hb : r.bits = bits)
    (hin : 0 ≤ p.idx + k.toInt ∧ p.idx + k.toInt ≤ r.data.size) :
    (gep bits p k).run m = .ok ({ p with idx := p.idx + k.toInt }, m) := by
  unfold gep
  rw [run_bind, run_region h hb]
  simp only [hin, and_self, ↓reduceIte]
  rfl

theorem run_load {bits : Nat} {p : Ptr} {m : Mem} {r : Region} (h : m[p.blk]? = some r)
    (hb : r.bits = bits) (hin : 0 ≤ p.idx ∧ p.idx < r.data.size) :
    (load bits p).run m = .ok (BitVec.ofNat bits r.data[p.idx.toNat]!, m) := by
  unfold load
  rw [run_bind, run_region h hb]
  simp only [hin, and_self, ↓reduceIte]
  rfl

theorem run_store {bits : Nat} {v : BitVec bits} {p : Ptr} {m : Mem} {r : Region}
    (h : m[p.blk]? = some r) (hb : r.bits = bits) (hin : 0 ≤ p.idx ∧ p.idx < r.data.size) :
    (store v p).run m =
      .ok ((), m.set! p.blk { r with data := r.data.set! p.idx.toNat v.toNat }) := by
  unfold store
  rw [run_bind, run_region h hb]
  simp only [hin, and_self, ↓reduceIte]
  rfl

theorem run_add_nsw {w : Nat} {a b : BitVec w} {m : Mem} (h : ¬ BitVec.saddOverflow a b) :
    (add true false a b).run m = .ok (a + b, m) := by
  simp [add, h]
  rfl

theorem run_shl {w : Nat} {a b : BitVec w} {m : Mem} (h : b.toNat < w) :
    (shl false false a b).run m = .ok (a <<< b.toNat, m) := by
  simp [shl, show ¬ w ≤ b.toNat by omega]
  rfl

end Bzip2.Bridge
