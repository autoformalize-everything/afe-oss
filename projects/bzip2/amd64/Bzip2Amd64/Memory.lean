import X86Demo.ProofInfra.Proofs.Adequate

/-!
# Stores seen through linear addresses

A store changes physical bytes. These lemmas say what it does at every linear
address when the written addresses have no alias (`Sole`), which asks nothing
about the rest of the address space.
-/

namespace Bzip2Amd64
open X86 X86.User

/-- The byte at `la` has no other linear address. -/
def Sole (space : AddressSpace) (la : Nat) : Prop :=
  ∀ kind kind' la' a, space.lookup kind la = some a → space.lookup kind' la' = some a → la' = la

/-- `len` bytes from `la` on are mapped, and the thread may use them for `kind`. -/
def Mapped (space : AddressSpace) (rights : Footprint) (kind : AccessKind) (la len : Nat) : Prop :=
  ∀ k < len, ∃ a, space.lookup kind (la + k) = some a ∧ rights.allows kind a

variable {space : AddressSpace} {f : Footprint} {m : Contents} {kind : AccessKind}
  {la w : Nat} {bytes new old : List Byte}

/-- The byte at any linear address after a store to addresses with no alias. -/
theorem get_store (mapped : ∀ k < bytes.length, ∃ a, space.lookup .write (w + k) = some a)
    (sole : ∀ k < bytes.length, Sole space (w + k)) {x : Nat} {a : PAddr}
    (found : space.lookup kind x = some a) :
    (space.store m w bytes).get a =
      if w ≤ x ∧ x < w + bytes.length then bytes[x - w]?.getD 0#8 else m.get a := by
  induction bytes generalizing m w with
  | nil =>
    rw [ite_eq_right (by simp only [List.length_nil]; omega)]
    rfl
  | cons b bytes ih =>
    obtain ⟨p, first⟩ := mapped 0 (by simp)
    rw [Nat.add_zero] at first
    rw [AddressSpace.store_cons first]
    have shift : ∀ k, w + 1 + k = w + (k + 1) := fun k => by omega
    rw [ih (w := w + 1)
      (fun k h => shift k ▸ mapped (k + 1) (by simpa using h))
      (fun k h => shift k ▸ sole (k + 1) (by simpa using h))]
    have set : (m.write [(p, b)]).get a = if a = p then b else m.get a := m.get_set' p a b
    by_cases here : x = w
    · subst x
      have same : a = p := AddressSpace.address_unique found first
      rw [ite_eq_right (by omega), ite_eq_left (by simp), set, ite_eq_left same, Nat.sub_self]
      rfl
    · have other : a ≠ p := by
        intro same
        subst a
        have h := sole 0 (by simp) .write kind x p (by rwa [Nat.add_zero]) found
        omega
      rw [set, ite_eq_right other]
      by_cases later : w + 1 ≤ x ∧ x < w + 1 + bytes.length
      · rw [ite_eq_left later, ite_eq_left (by simp only [List.length_cons]; omega),
          show x - w = (x - (w + 1)) + 1 by omega, List.getElem?_cons_succ]
      · rw [ite_eq_right later, ite_eq_right (by simp only [List.length_cons]; omega)]

/-- A store leaves bytes at other linear addresses as they were. -/
theorem PointsTo.store_apart (held : PointsTo space f m kind la bytes)
    (mapped : ∀ k < new.length, ∃ a, space.lookup .write (w + k) = some a)
    (sole : ∀ k < new.length, Sole space (w + k))
    (apart : la + bytes.length ≤ w ∨ w + new.length ≤ la) :
    PointsTo space f (space.store m w new) kind la bytes :=
  held.congr fun k a within found _ => by
    rw [get_store mapped sole found, ite_eq_right (by omega)]

/-- A store of as many bytes as were there replaces them. -/
theorem PointsTo.store_same (held : PointsTo space f m kind la old)
    (room : PointsTo space f m .write la old)
    (sole : ∀ k < new.length, Sole space (la + k)) (size : new.length = old.length) :
    PointsTo space f (space.store m la new) kind la new := by
  refine ⟨fun k b found => ?_⟩
  obtain ⟨within, value⟩ := List.getElem?_eq_some_iff.1 found
  obtain ⟨a, mapped, allowed⟩ := held.at (k := k) (by omega)
  refine ⟨a, mapped, ?_, allowed⟩
  have writable : ∀ j < new.length, ∃ a, space.lookup .write (la + j) = some a := fun j h =>
    have ⟨p, mapped, _⟩ := room.at (k := j) (by omega)
    ⟨p, mapped⟩
  rw [get_store writable sole mapped, ite_eq_left (by omega), Nat.add_sub_cancel_left, found]
  rfl

theorem PointsTo.mapped (held : PointsTo space f m kind la bytes) :
    Mapped space f kind la bytes.length :=
  fun _ within => held.at within

/-- Mapped bytes hold something. -/
theorem Mapped.pointsTo {len : Nat} (mapped : Mapped space f kind la len) (m : Contents) :
    PointsTo space f m kind la
      ((List.range len).map fun k => (space.lookup kind (la + k)).elim 0#8 m.get) := by
  refine ⟨fun k b found => ?_⟩
  obtain ⟨within, value⟩ := List.getElem?_eq_some_iff.1 found
  rw [List.length_map, List.length_range] at within
  obtain ⟨a, at_a, allowed⟩ := mapped k within
  refine ⟨a, at_a, ?_, allowed⟩
  rw [← value, List.getElem_map, List.getElem_range, at_a]
  rfl

/-- Bytes held for writing can be read where reading is allowed too. -/
theorem PointsTo.read_of_write (held : PointsTo space f m .write la bytes)
    (read : Mapped space f .read la bytes.length) : PointsTo space f m .read la bytes := by
  refine ⟨fun k b found => ?_⟩
  obtain ⟨within, _⟩ := List.getElem?_eq_some_iff.1 found
  obtain ⟨a, at_write, value, _⟩ := held.byte k b found
  obtain ⟨a', at_read, allowed⟩ := read k within
  obtain rfl := AddressSpace.address_unique at_read at_write
  exact ⟨a', at_read, value, allowed⟩

end Bzip2Amd64
