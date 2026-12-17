import Png.Proofs.OracleFilter

/-! What task `libpng/proofs/oracle-filter` proves: libpng's filter routines, as mirrored, are the spec's. -/

open Png.Proofs.OracleFilter

example (ri : Png.Oracle.State.RowInfo) (row prev : ByteArray) (ft : UInt8) (hft : ft.toNat ≤ 4)
    (hrow : row.size = ri.rowbytes.toNat) (hprev : prev.size = row.size)
    (hbpp : (ri.pixelDepth.toNat + 7) / 8 ≤ row.size) (hpix : 0 < ri.pixelDepth.toNat) :
    Png.Spec.Filter.unfilterRow ((ri.pixelDepth.toNat + 7) / 8) ft prev.toList row.toList =
      some (Png.Oracle.Filter.readFilterRow ri row prev ft).toList :=
  read_filter_row_eq_spec ri row prev ft hft hrow hprev hbpp hpix
