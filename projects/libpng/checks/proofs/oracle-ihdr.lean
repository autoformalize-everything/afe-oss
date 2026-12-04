import Png.Proofs.OracleIhdr

/-! What task `libpng/proofs/oracle-ihdr` proves: libpng's IHDR check is the standard's, plus the limits. -/

open Png.Oracle.Zlib (stored)
open Png.Proofs.OracleIhdr

#check (ihdrBytes : UInt32 → UInt32 → UInt8 → UInt8 → UInt8 → UInt8 → UInt8 → List UInt8)

example (w h : UInt32) (bd ct il cm fm : UInt8) :
    (Png.Oracle.State.run (Png.Oracle.Ihdr.checkIHDR w h bd ct il cm fm : Png.Oracle.State.M stored Unit)
        (Png.Oracle.State.PngStruct.init stored {})).1.toOption.isSome = true ↔
      ((Png.Spec.Header.parse (ihdrBytes w h bd ct cm fm il)).isSome = true ∧
        w ≤ 1000000 ∧ h ≤ 1000000) :=
  check_ihdr_ok_iff_spec w h bd ct il cm fm
