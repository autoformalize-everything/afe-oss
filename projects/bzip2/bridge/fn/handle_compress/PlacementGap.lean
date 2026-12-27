import Bzip2.Bridge.Proofs.Layout

/-! A witness for the placement premise in the conditional `handle_compress` proof. -/

namespace Bzip2.Bridge.Fn.handle_compress

open Bzip2.Bridge

/-- A live heap object can leave enough stack capacity while the default placement has no
64-bit address for `yy`. The object's own one-past address is in range. Thus `StackRoom` alone
cannot supply `Setting.fits` for an arbitrary caller memory. -/
theorem reuse_fits_counterexample :
    let m : Mem := #[{ bytes := #[.undef], kind := .heap, addr := some (2 ^ 64 - 128) }]
    Mem.stackUse m = 0 ∧
      Mem.addrOf 4096 m 0 + 1 < 2 ^ 64 ∧
      2 ^ 64 ≤ Placement.reuse 4096 m 256 + 256 := by
  decide +kernel

end Bzip2.Bridge.Fn.handle_compress
