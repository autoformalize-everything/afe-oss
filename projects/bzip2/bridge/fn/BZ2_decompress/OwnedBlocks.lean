import fn.BZ2_decompress.RunCall

/-! Ownership facts for block arrays that precede a parser call. The allocator's
predicate depends on the containing object's metadata, never on its mutable bytes. -/

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge

/-- A block array occupies a live writable region, and its containing object meets
the allocator's metadata predicate. `owns := fun _ _ _ _ _ => True` covers arenas. -/
def OwnedRegion (owns : Nat → Nat → Kind → Nat → Option Nat → Prop)
    (m : Mem) (b o n : Nat) : Prop :=
  ∃ obj, m[b]? = some obj ∧ obj.live = true ∧ obj.writable = true ∧
    o + n ≤ obj.bytes.size ∧ owns b o obj.kind obj.bytes.size obj.addr

/-- Byte writes and allocations preserve an existing owned region. -/
theorem OwnedRegion.preserves {owns W m m' b o n}
    (h : OwnedRegion owns m b o n) (F : Preserves W m m') :
    OwnedRegion owns m' b o n := by
  obtain ⟨obj, hb, hl, hw, hs, ho⟩ := h
  obtain ⟨obj', hb', hl', hw', hk', hs', ha', _⟩ := F b obj hb
  refine ⟨obj', hb', hl'.trans hl, hw'.trans hw, by omega, ?_⟩
  simpa only [hk', hs', ha'] using ho

/-- Killing stack slots created by a call leaves every region that existed on entry alone. -/
theorem OwnedRegion.killStack_old {owns} {m m' : Mem} {b o n : Nat}
    (h : OwnedRegion owns m' b o n) (old : b < m.size) :
    OwnedRegion owns (killStack m.size m') b o n := by
  obtain ⟨obj, hb, hl, hw, hs, ho⟩ := h
  refine ⟨obj, ?_, hl, hw, hs, ho⟩
  simp only [killStack, Array.getElem?_mapIdx, hb, Option.map_some]
  simp [Nat.not_le.mpr old]

/-- On every return of the lifted parser, including errors, an array already present
on entry retains its live region and allocator metadata. -/
theorem CallPost.owned_old {owns L g s m p r m' b o n}
    (h : CallPost L g s m p r m') (a : OwnedRegion owns m b o n) :
    OwnedRegion owns m' b o n := by
  obtain ⟨_, L', x, m2, m3, hm', _, _, _, _, hp, _, _, _⟩ := h
  subst m'
  have old : b < m.size := by
    obtain ⟨obj, hb, _⟩ := a
    by_contra hn
    have he : m[b]? = none := Array.getElem?_eq_none (by omega)
    rw [hb] at he
    cases he
  exact (a.preserves hp).killStack_old old

end Bzip2.Bridge.Fn.BZ2_decompress
