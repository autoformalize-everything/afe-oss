import fn.BZ2_decompress.StateMem

/-!
# `BZ2_decompress`: regions of the objects an allocator returns

`OwnedRegion owns m b o n`: the `n` bytes from `o` of object `b` are in a live, writable object of
`m`, and that object, with the offset `o`, meets `owns`, what the caller's allocator says of the
objects it returns. `owns` takes the block, the offset, and the object's kind, size and address: all
of an `Obj` but its bytes (which the parser writes), `live` and `writable` (which `OwnedRegion` says
itself). So a frame keeps it (`OwnedRegion.preserves`). `fun _ _ _ _ _ => True` says nothing, for
an allocator with an arena (`OwnedRegion.of_reg`).
-/

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge

/-- The `n` bytes from `o` of object `b` are in a live, writable object, which meets `owns`. -/
def OwnedRegion (owns : Nat → Nat → Kind → Nat → Option Nat → Prop)
    (m : Mem) (b o n : Nat) : Prop :=
  ∃ obj, m[b]? = some obj ∧ obj.live = true ∧ obj.writable = true ∧
    o + n ≤ obj.bytes.size ∧ owns b o obj.kind obj.bytes.size obj.addr

theorem OwnedRegion.reg {owns m b o n} (h : OwnedRegion owns m b o n) : Reg m b o n := by
  obtain ⟨obj, hb, hl, hw, hs, _⟩ := h
  exact ⟨obj, hb, hl, hw, hs⟩

/-- When the allocator says nothing, a live writable region is enough. -/
theorem OwnedRegion.of_reg {owns m b o n} (h : Reg m b o n)
    (all : ∀ b o k z a, owns b o k z a) : OwnedRegion owns m b o n := by
  obtain ⟨obj, hb, hl, hw, hs⟩ := h
  exact ⟨obj, hb, hl, hw, hs, all _ _ _ _ _⟩

/-- Writes and allocations keep it. -/
theorem OwnedRegion.preserves {owns W m m' b o n}
    (h : OwnedRegion owns m b o n) (F : Preserves W m m') :
    OwnedRegion owns m' b o n := by
  obtain ⟨obj, hb, hl, hw, hs, ho⟩ := h
  obtain ⟨obj', hb', hl', hw', hk', hs', ha', _⟩ := F b obj hb
  refine ⟨obj', hb', hl'.trans hl, hw'.trans hw, by omega, ?_⟩
  simpa only [hk', hs', ha'] using ho

end Bzip2.Bridge.Fn.BZ2_decompress
