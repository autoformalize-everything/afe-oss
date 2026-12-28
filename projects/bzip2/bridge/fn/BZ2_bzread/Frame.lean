import fn.BZ2_bzread.Ended
import fn.BZ2_bzRead.Callees

/-!
# Returning the wrapper's stack frame

The callee returns with the same live stack objects it received. Thus
killStack can change only the wrapper's word, even if the callee made new
heap objects or left dead stack objects. In particular all streams survive.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzread

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Region AgreeOn Shape)

variable {E : Env} {L : Lib} {m mid : Mem} {W V : Region}

theorem kill_other (same : Mem.Same (m.push (slot E m)) mid) {b : Nat} (ne : b ≠ m.size) :
    (killStack m.size mid)[b]? = mid[b]? := by
  rw [killStack, Array.getElem?_mapIdx]
  cases get : mid[b]? with
  | none => rfl
  | some o =>
    simp only [Option.map_some]
    split
    · rename_i h
      have eq := same.2 b
      rw [Mem.stackSize_push, ite_eq_right ne, Mem.stackSize_of_ge h.1] at eq
      have dead : o.live = false := by
        simpa [Mem.stackSize, get, h.2] using eq
      simp [← dead]
    · rfl

theorem returned_stack (same : Mem.Same (m.push (slot E m)) mid) :
    Mem.Same m (killStack m.size mid) := by
  have le := same.1
  rw [Array.size_push] at le
  refine ⟨by simp only [killStack, Array.size_mapIdx]; omega, fun b => ?_⟩
  rw [Mem.stackSize_killStack, same.2, Mem.stackSize_push]
  by_cases lt : b < m.size
  · rw [ite_eq_left lt, ite_eq_right (Nat.ne_of_lt lt)]
  · rw [ite_eq_right lt, Mem.stackSize_of_ge (Nat.le_of_not_lt lt)]

/-- Keep the exact effect of leaving the frame and the information needed
to transport the callee's handle and file back to the caller. -/
structure Returned (L : Lib) (n : Nat) (mid out : Mem) : Prop where
  memory : out = killStack n mid
  other : ∀ b, b ≠ n → out[b]? = mid[b]?
  own : L.Own out = L.Own mid
  holds : ∀ d f F, L.Holds d f F mid → L.Holds d f F out

/-- Hide the write to bzerr from the frame seen by the caller. -/
theorem return_step (hc : BZ2_bzRead.Callees E L) (ready : L.Ready m)
    (s : L.Step W (m.push (slot E m)) mid)
    (writes : ∀ b i, b < m.size → W b i → V b i) :
    Returned L m.size mid (killStack m.size mid) ∧
    L.Step V m (killStack m.size mid) ∧
    (∀ d f F, L.Holds d f F m → L.Holds d f F (m.push (slot E m))) := by
  obtain ⟨_, own, holds, std⟩ := hc.frame ready (AgreeOn.push (R := L.Own m) m (slot E m))
  have agree : AgreeOn (L.Own mid) mid (killStack m.size mid) := by
    refine ⟨by simp [killStack], fun b i o get ho => ?_⟩
    have ne : b ≠ m.size := by
      rcases s.own b i ho with old | new
      · rw [own] at old
        exact Nat.ne_of_lt (hc.own_lt ready old)
      · rw [Array.size_push] at new
        omega
    exact ⟨o, (kill_other s.stack ne).trans get, Shape.refl _, rfl⟩
  obtain ⟨r, own', holds', std'⟩ := hc.frame s.ready agree
  have same := returned_stack s.stack
  refine ⟨⟨rfl, fun _ => kill_other s.stack, own', holds'⟩,
    ⟨r, same.1, ?_, ?_, same, fun d f h => std' d f (s.std d f (std d f h))⟩, holds⟩
  · intro b i x get free
    have lt := Stdio.lt_size get
    have ne := Nat.ne_of_lt lt
    obtain ⟨y, hy, sh, eq⟩ := s.keeps b i x
      (by rw [Array.getElem?_push, ite_eq_right ne, get]) (by rwa [own])
    exact ⟨y, (kill_other s.stack ne).trans hy, sh, fun n => eq fun w => n (writes b i lt w)⟩
  · intro b i ho
    rw [own'] at ho
    rcases s.own b i ho with old | new
    · exact Or.inl (own ▸ old)
    · rw [Array.size_push] at new
      exact Or.inr (by omega)

/-- On the early return no caller byte or stream changes. -/
theorem ended_step (hc : BZ2_bzRead.Callees E L) (ready : L.Ready m) :
    L.Step Region.none m (killStack m.size (m.push (slot E m))) ∧
    ∀ d f F, L.Holds d f F m → L.Holds d f F (killStack m.size (m.push (slot E m))) := by
  have same := returned_stack (E := E) (m := m) (mid := m.push (slot E m))
    ⟨le_rfl, fun _ => rfl⟩
  have old : ∀ (b : Nat) (x : Obj), m[b]? = some x →
      (killStack m.size (m.push (slot E m)))[b]? = some x := by
    intro b x get
    have lt := Stdio.lt_size get
    simp [killStack, Array.getElem?_mapIdx, Array.getElem?_push, Nat.ne_of_lt lt,
      Nat.not_le.mpr lt, get]
  obtain ⟨r, own, holds, std⟩ := hc.frame ready
    (show AgreeOn (L.Own m) m (killStack m.size (m.push (slot E m))) from
      ⟨same.1, fun b _ x get _ => ⟨x, old b x get, Shape.refl _, rfl⟩⟩)
  exact ⟨⟨r, same.1, fun b _ x get _ => ⟨x, old b x get, Shape.refl _, fun _ => rfl⟩,
    fun _ _ h => Or.inl (own ▸ h), same, std⟩, holds⟩

end Bzip2.Bridge.Fn.BZ2_bzread
