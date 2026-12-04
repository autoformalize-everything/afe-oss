import Png.Proofs.OracleAdam7

/-! What task `libpng/proofs/oracle-adam7` proves: libpng's stepping through the passes is the spec's. -/

open Png.Proofs.OracleAdam7

#check (visited : Nat → Nat → List (Nat × Nat))

example (w h : Nat) (hw : 0 < w) (hw' : w < 2 ^ 31) (hh : 0 < h) (hh' : h < 2 ^ 31) :
    visited w h = (List.range 7).flatMap fun p =>
      if Png.Spec.Adam7.passWidth w p = 0 ∨ Png.Spec.Adam7.passHeight h p = 0 then []
      else (List.range (Png.Spec.Adam7.passHeight h p)).map fun r => (p, r) :=
  visited_eq_spec w h hw hw' hh hh'
