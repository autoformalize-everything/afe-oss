import fn.BZ2_decompress.RunCall

/-! Ownership facts for block arrays before and after a parser call. The allocator's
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

/-- A live object created after the parser's local `pos` cannot be a stack object:
the call returns with exactly the live stack objects it had when `pos` was pushed.
Thus ending the local frame leaves an owned region in that object live. -/
theorem OwnedRegion.killStack_new {owns} {m m' : Mem} {b o n addr : Nat}
    (h : OwnedRegion owns m' b o n)
    (same : Mem.Same (m.push (posObj addr)) m')
    (fresh : m.size + 1 ≤ b) :
    OwnedRegion owns (killStack m.size m') b o n := by
  obtain ⟨obj, hb, hl, hw, hs, ho⟩ := h
  have absent : Mem.stackSize (m.push (posObj addr)) b = none := by
    unfold Mem.stackSize
    have beyond : (m.push (posObj addr))[b]? = none :=
      Array.getElem?_eq_none (by simp only [Array.size_push]; omega)
    rw [beyond]
  have notStack : obj.kind ≠ .stack := by
    intro hk
    have eq := same.2 b
    rw [absent] at eq
    simp only [Mem.stackSize, hb, hl, hk, true_and, ↓reduceIte] at eq
    cases eq
  refine ⟨obj, ?_, hl, hw, hs, ho⟩
  simp only [killStack, Array.getElem?_mapIdx, hb, Option.map_some]
  simp [notStack]

/-- The ownership fact at the parser's exit also holds after its local frame dies,
for every workspace object other than the temporary `pos` object. -/
theorem CallPost.owned_exit {owns L g s m p r m' b o n}
    (h : CallPost L g s m p r m')
    (owned : ∀ m3, (∃ L' x m2, m' = killStack m.size m3 ∧
      Result L' g s.pc x p.1 p.2 m2 m3) → OwnedRegion owns m3 b o n)
    (notPos : b ≠ m.size) : OwnedRegion owns m' b o n := by
  obtain ⟨_, L', x, m2, m3, hm', ⟨_, addr, same⟩, _, _, _, _, _, _, hr⟩ := h
  subst m'
  have a := owned m3 ⟨L', x, m2, rfl, hr⟩
  rcases Nat.lt_or_ge b m.size with old | fresh
  · exact a.killStack_old old
  · exact a.killStack_new same (by omega)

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

/-- A normal parser return with any block array present has a positive block capacity.
This uses the returned parser invariant, so the error cases require a separate argument. -/
theorem Result.positive_capacity_of_present {L g pc x r s' m2 m3}
    (h : Result L g pc x r s' m2 m3)
    (normal : r = .needInput ∨ r = .streamEnd ∨ ∃ o, r = .block o)
    (present : s'.hasTt = true ∨ s'.hasLl16 = true ∨ s'.hasLl4 = true) :
    0 < cap s' := by
  rcases normal with rfl | rfl | ⟨o, rfl⟩
  · obtain ⟨_, _, _, _, _, hi, _, _⟩ := h
    have hpc : 4 ≤ idx s'.pc := by
      by_contra hn
      obtain ⟨ht, h16, h4⟩ := hi.noArrays (by omega)
      rcases present with hp | hp | hp <;> simp [ht, h16, h4] at hp
    have hl := (hi.level hpc).1
    unfold cap
    omega
  · obtain ⟨_, _, _, _, _, hi, _, _⟩ := h
    have hl := (hi.level (by decide : 4 ≤ idx .ccrc4)).1
    unfold cap
    omega
  · obtain ⟨s1, hs', _, _, _, _, _, _, _, _, _, _, hi, _⟩ := h
    have hl := (hi.level (by decide : 4 ≤ idx .blkhdr1)).1
    subst s'
    change 1 ≤ s1.blockSize100k at hl
    change 0 < 100000 * s1.blockSize100k
    omega

/-- With no arena bytes, a placed array must be in an object created after the
input memory. This also covers an array left by a failed later allocation. -/
theorem Placed.fresh_of_empty_heap {L : Layout} {m : Mem} {b o n : Nat}
    (h : Placed L m b o n) (hn : 0 < n)
    (empty : ∀ b k, ¬ L.heap b k) : m.size ≤ b := by
  rcases h with h | h
  · exact h
  · exact False.elim (empty b o (h o (Nat.le_refl _) (by omega)))

/-- On an early parser call with an allocator that uses no arena, each workspace
present at the return is in a fresh object, including on error returns. -/
theorem CallPost.fresh_workspaces {L g s m p r m'}
    (h : CallPost L g s m p r m') (early : idx s.pc ≤ 3)
    (empty : ∀ b k, ¬ L.heap b k) (positive : 0 < cap p.2) :
    ∃ (L' : Layout), (p.2.hasTt = true → m.size ≤ L'.tb) ∧
      (p.2.hasLl16 = true → m.size ≤ L'.tb) ∧
      (p.2.hasLl4 = true → m.size ≤ L'.lb) := by
  obtain ⟨_, L', _, _, _, _, _, _, work, _⟩ := h
  obtain ⟨_, tt, ll16, ll4⟩ := work early
  refine ⟨L', ?_, ?_, ?_⟩
  · intro has
    exact (tt has).fresh_of_empty_heap (by omega) empty
  · intro has
    exact (ll16 has).fresh_of_empty_heap (by omega) empty
  · intro has
    exact (ll4 has).fresh_of_empty_heap (by omega) empty

/-- The stream object exists before the temporary six-byte `pos` object is pushed.
The stream's 80-byte region cannot be that temporary object. -/
theorem Between.stream_old {L g pc x s m} (h : Between L g pc x s m) :
    L.sb < m.size := by
  obtain ⟨obj, hb, _, _, hs⟩ := (h.rep 0).core.sreg
  have lt : L.sb < (m.push (posObj 0)).size := by
    by_contra hn
    have hn' : (m.push (posObj 0))[L.sb]? = none := Array.getElem?_eq_none (by omega)
    rw [hb] at hn'
    cases hn'
  have near : L.sb ≤ m.size := by simpa using lt
  by_contra hn
  have eq : L.sb = m.size := by omega
  rw [eq] at hb
  simp at hb
  subst obj
  simp [posObj] at hs

/-- On an early call with a non-arena allocator, every present workspace is in
an object other than the pre-existing `DState` and stream objects. This includes
the first array when a later allocation fails. -/
theorem CallPost.fresh_workspaces_apart_state {L g s m p r m'}
    (h : CallPost L g s m p r m') (early : idx s.pc ≤ 3)
    (empty : ∀ b k, ¬ L.heap b k) (positive : 0 < cap p.2)
    (db : L.db < m.size) (sb : L.sb < m.size) :
    ∃ (L' : Layout) (x : Locals) (m2 m3 : Mem),
      m' = killStack m.size m3 ∧ Workspaces L L' m p.2 ∧
      Result L' g s.pc x p.1 p.2 m2 m3 ∧
      (p.2.hasTt = true → L'.tb ≠ L.db ∧ L'.tb ≠ L.sb) ∧
      (p.2.hasLl16 = true → L'.tb ≠ L.db ∧ L'.tb ≠ L.sb) ∧
      (p.2.hasLl4 = true → L'.lb ≠ L.db ∧ L'.lb ≠ L.sb) := by
  obtain ⟨_, L', x, m2, m3, hm', _, _, hw, _, _, _, _, hr⟩ := h
  have work := hw early
  refine ⟨L', x, m2, m3, hm', work, hr, ?_, ?_, ?_⟩
  · intro has
    have fresh := (work.2.1 has).fresh_of_empty_heap (by omega) empty
    exact ⟨by omega, by omega⟩
  · intro has
    have fresh := (work.2.2.1 has).fresh_of_empty_heap (by omega) empty
    exact ⟨by omega, by omega⟩
  · intro has
    have fresh := (work.2.2.2 has).fresh_of_empty_heap (by omega) empty
    exact ⟨by omega, by omega⟩

end Bzip2.Bridge.Fn.BZ2_decompress
