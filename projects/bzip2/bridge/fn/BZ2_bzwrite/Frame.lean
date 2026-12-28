import Bzip2.Bridge.Stdio

/-! # The lifetime of the local error code (bzlib.c:1497-1505)

The callee restores the live stack and may grow the C library's footprint by new
objects. Only the local integer changes liveness when the wrapper returns.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzwrite

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (AgreeOn Region)

def slot (E : Env) (m : Mem) : Obj :=
  { bytes := Array.replicate 4 .undef, kind := .stack, addr := some (E.stackPlace m 4) }

def inside (E : Env) (m : Mem) : Mem := m.push (slot E m)

variable {E : Env} {m t : Mem}

theorem inside_slot : (inside E m)[m.size]? = some (slot E m) := by
  simp [inside]

theorem inside_old {b : Nat} (hb : b < m.size) : (inside E m)[b]? = m[b]? := by
  rw [inside, Array.getElem?_push, ite_neg (Nat.ne_of_lt hb)]

theorem inside_usable {p : Ptr} (h : Usable m p) : Usable (inside E m) p := by
  cases p with
  | mem b i =>
    obtain ⟨o, ho, hl⟩ := h
    exact ⟨o, (inside_old (Stdio.lt_size ho)).trans ho, hl⟩
  | null | fn => trivial
  | noprov | invalid => exact h

theorem inside_room (hs : StackRoom E m 5328) : StackRoom E (inside E m) 5312 := by
  unfold StackRoom at *
  rw [inside, Mem.stackUse_push_stack _ _ rfl rfl]
  simp only [slot, Array.size_replicate, show Mem.reserve 4 = 16 from rfl]
  omega

/-- Later stack objects have already died, even if the callee allocated many of them. -/
theorem pop_other (hs : Mem.Same (inside E m) t) {b : Nat} (hb : b ≠ m.size) :
    (killStack m.size t)[b]? = t[b]? := by
  rw [killStack, Array.getElem?_mapIdx]
  cases ho : t[b]? with
  | none => rfl
  | some o =>
    by_cases hk : m.size ≤ b ∧ o.kind = .stack
    · have h : (inside E m).size ≤ b := by simp only [inside, Array.size_push]; omega
      have he := (hs.2 b).trans (Mem.stackSize_of_ge h)
      have hd : o.live = false := by
        simpa [Mem.stackSize, ho, hk.2] using he
      simp only [Option.map_some, ite_pos hk, ← hd]
    · simp [hk]

theorem pop_agree (hs : Mem.Same (inside E m) t) {R : Region}
    (ha : ∀ i, ¬ R m.size i) : AgreeOn R t (killStack m.size t) where
  size_le := by simp [killStack]
  bytes := by
    intro b i o ho hr
    have hn : b ≠ m.size := by rintro rfl; exact ha i hr
    exact ⟨o, (pop_other hs hn).trans ho, .refl _, rfl⟩

theorem pop_same (hs : Mem.Same (inside E m) t) : Mem.Same m (killStack m.size t) := by
  refine ⟨?_, fun b => ?_⟩
  · have := hs.1
    simp only [inside, Array.size_push, killStack, Array.size_mapIdx] at *
    omega
  rw [Mem.stackSize_killStack, hs.2, inside, Mem.stackSize_push]
  by_cases hb : b < m.size
  · simp [hb, hb.ne]
  · simp [hb, Mem.stackSize_of_ge (Nat.le_of_not_lt hb)]

end Bzip2.Bridge.Fn.BZ2_bzwrite
