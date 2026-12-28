import fn.BZ2_compressBlock.Writes

/-! The caller-facing contract for the four high-byte-first calls to `bsW`. -/

namespace Bzip2.Bridge.Fn.bsPutUInt32

/-- The contract already used by `BZ2_compressBlock` at its `bsPutUInt32` call sites. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  BZ2_compressBlock.PutUInt32 E call

/-- One block of fuel is enough when the linked `bsW` meets its specification. -/
theorem entry_spec (E : Env) (hc : bsW.Spec E (E.call "bsW")) (fuel : Nat)
    (hf : 1 ≤ fuel) : Spec E (entry E fuel) :=
  BZ2_compressBlock.putUInt32_entry E hc fuel hf

end Bzip2.Bridge.Fn.bsPutUInt32
