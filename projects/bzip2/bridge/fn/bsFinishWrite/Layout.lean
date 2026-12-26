import fn.bsW.Layout

namespace Bzip2.Bridge.Fn.bsFinishWrite

open Bzip2.Bridge
open Bzip2.Bridge.Fn.bsW (cur zbk topByte)

/-- The number of bytes emitted by `while (bsLive > 0)`. -/
def emitted (live : Nat) : Nat := (live + 7) / 8

/-- The writer's usual memory invariant, with room for the final partial byte. The `bsW.Hyps`
component uses the harmless dummy write `(1, 0)` solely to reuse its layout lemmas. -/
structure Hyps (m : Mem) (sb so zb zo : Nat) (os oz : Obj) (Z : List UInt8)
    (buff : BitVec 32) (live : Nat) : Prop where
  layout : bsW.Hyps m sb so zb zo os oz Z buff live 1 0
  room : zo + Z.length + emitted live ≤ oz.bytes.size
  count : Z.length + emitted live < 2 ^ 31

section
variable {m : Mem} {sb so zb zo : Nat} {os oz : Obj} {Z : List UInt8}
  {buff : BitVec 32} {live : Nat}

/-- Address of a final output byte, including the partial byte. -/
theorem gep_z (h : Hyps m sb so zb zo os oz Z buff live) (j : Nat)
    (hj : j ≤ Z.length + emitted live) (nz bb bl : BitVec 32) (d : List UInt8) :
    (gep (.mem zb zo) [((BitVec.ofNat 32 j).signExtend 64).toInt]).run
        (cur m sb so os zb oz nz bb bl (zbk oz.bytes zo Z.length d)) =
      .ok (.mem zb ((zo + j : Nat) : Int),
        cur m sb so os zb oz nz bb bl (zbk oz.bytes zo Z.length d)) := by
  have hr := h.room
  have hc := h.count
  rw [run_gep (bsW.cur_zb h.layout nz bb bl (zbk oz.bytes zo Z.length d))
    h.layout.z_live (by simp [inbounds, bsW.toInt_signExtend_ofNat32 j (by omega)]; omega)]
  simp [bsW.toInt_signExtend_ofNat32 j (by omega)]

/-- Store the next whole or padded byte to `zbits`. -/
theorem store_z (h : Hyps m sb so zb zo os oz Z buff live) (d : List UInt8)
    (hd : Z.length ≤ d.length) (hd' : d.length < Z.length + emitted live) (x : BitVec 32)
    (nz bb bl : BitVec 32) :
    (store (Bits.ofBitVec ((x >>> 24).setWidth 8)) (.mem zb ((zo + d.length : Nat) : Int)) 1).run
        (cur m sb so os zb oz nz bb bl (zbk oz.bytes zo Z.length d)) =
      .ok ((), cur m sb so os zb oz nz bb bl (zbk oz.bytes zo Z.length (d ++ [topByte x]))) := by
  have hr := h.room
  rw [run_store (bsW.cur_zb h.layout nz bb bl (zbk oz.bytes zo Z.length d))
    h.layout.z_live h.layout.z_writable (by omega) (by simp; omega) (by omega),
    bsW.cur_set_zb nz bb bl _ _ (zbk oz.bytes zo Z.length (d ++ [topByte x]))]
  simp only [show ((zo + d.length : Nat) : Int).toNat = zo + d.length by omega, bsW.encode8]
  rw [← bsW.write_zbk (topByte x) hd]
  rfl

end

end Bzip2.Bridge.Fn.bsFinishWrite
