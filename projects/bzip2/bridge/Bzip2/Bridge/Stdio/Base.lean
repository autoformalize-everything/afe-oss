import Bzip2.Bridge.Stdio.Meets
import Bzip2.Bridge.Linked.BZ2_compressBlock
import fn.BZ2_decompress.State
import fn.BZ2_bzReadClose.Contract
import fn.BZ2_bzWriteClose64.End

/-! # A single C library for the linked file functions -/

namespace Bzip2.Bridge.Stdio

/-- Keep the default stack placement whenever the object fits. The compressor
asks for a bound even on memories outside `Placement.Room`. -/
def stackPlace : Placement := fun m n =>
  let a := Placement.reuse 4096 m n
  if a + n < 2 ^ 64 then a else 4096

/-- Use the default bump allocator and the stdio model. Diagnostic output
returns zero without changing the modeled memory. -/
def base : Env := { Model.env with
  stackPlace := stackPlace
  call := fun f args =>
    if f = "fprintf" then pure (.int 32 (0 : BitVec 32))
    else Libc.extAt (Placement.fresh 4096) Model.call f args 4096 }

theorem base_contract : Contract base Model.lib := by
  refine Meets.contract.congr (E' := base) rfl ?_
  intro f hf args
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem base_stack : Placement.StackOk base base.stackPlace := by
  intro m n _ room
  have ok := Placement.reuse_ok base m n room
  change Placement.Guarantee base m n (stackPlace m n)
  change Placement.Guarantee base m n (Placement.reuse 4096 m n) at ok
  simpa only [stackPlace, ok.fits, ↓reduceIte] using ok

/-- The same environment supplies every external hypothesis, including both
close contracts and the compressor's unconditional placement bound. -/
theorem base_meets :
    Contract base Model.lib ∧
    Fn.BZ2_bzWriteOpen.Heap base
      (fun m n => Placement.valid 4096 m n (Placement.fresh 4096 m n))
      (fun m n => some (Placement.fresh 4096 m n)) ∧
    Fn.BZ2_bzReadClose.Frees base ∧ Fn.BZ2_bzWriteClose64.Free base ∧
    Fn.BZ2_decompress.Fprintf base ∧ Linked.BZ2_compressBlock.MtfFits base ∧
    Placement.StackOk base base.stackPlace := by
  have heap := Fn.BZ2_bzWriteOpen.heap_extAt (E := base) (base := 4096)
    (place := Placement.fresh 4096) (other := Model.call) (by
      intro f args hf
      rcases hf with rfl | rfl <;> rfl)
  refine ⟨base_contract, heap, heap.free, heap.free, ?_, ?_, base_stack⟩
  · intro args m _
    exact ⟨0, rfl⟩
  · intro m
    change stackPlace m 256 + 256 < 2 ^ 64
    simp only [stackPlace]
    split <;> omega

end Bzip2.Bridge.Stdio
