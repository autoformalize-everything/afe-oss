import fn.bsFinishWrite.Layout
import fn.bsW.Writer

/-!
# `bsFinishWrite`'s bytes as the Oracle's `BitWriter.finish`

The C (`compress.c:48-53`) moves the top byte of `bsBuff` to `zbits[numZ]` while `bsLive > 0`:
`emitted live = ceil(live / 8)` bytes, the last one padded with the zero bits below the live
ones. The Oracle's `BitWriter.finish` (`oracle/Bzip2/Oracle/BitIO.lean:122-125`) returns `buf`
followed, when `nbits ≠ 0`, by the pending bits padded with zeros to a byte. Of the C's writer
`(Z, buff, live)` (`bsW.writer`, the abstraction of `trial/oracle-map.tsv`), the two give the
same bytes (`finish_writer`), when `live ≤ 32` and the bits of `buff` below its top `live` bits
are zero (`buff_low`, the writer's invariant).

The proof compares the Spec's bits (`Bzip2.Spec.Format.bits`), which determine a byte list
(`bsW.bits_inj`): the C's bytes hold the top `8 * emitted live` bits of `buff`
(`bsW.topBytes_bits`), which are the `live` live bits followed by zeros (`finish_bits`); the
project's `Bzip2.Proofs.Compress.Writer.bits_finish` says the Oracle's bytes hold the writer's
view, which is the same `live` bits (`bsW.view_writer`), followed by the same zeros.
-/

namespace Bzip2.Bridge.Fn.bsFinishWrite

open Bzip2.Oracle.BitIO Bzip2.Proofs.Compress.Writer Bzip2.Proofs.Huffman.Tables
open Bzip2.Bridge.Fn.bsW (topBytes writer)

theorem emitted_le (live : Nat) (h : live ≤ 32) : emitted live ≤ 4 := by
  unfold emitted
  omega

/-- The padding: `8 * emitted live` is `live` and then `(8 - live % 8) % 8` bits. -/
theorem eight_emitted (live : Nat) : 8 * emitted live = live + (8 - live % 8) % 8 := by
  unfold emitted
  omega

/-- The bytes the C emits, in the Spec's bit order: the bytes `Z` it had, then the `live` live
bits of `buff`, then zero bits up to a whole byte. -/
theorem finish_bits (Z : List UInt8) (buff : BitVec 32) (live : Nat) (hl : live ≤ 32)
    (hlow : buff.toNat % 2 ^ (32 - live) = 0) :
    Bzip2.Spec.Format.bits (Z ++ topBytes buff (emitted live)) =
      Bzip2.Spec.Format.bits Z ++ written live (buff.toNat / 2 ^ (32 - live)) ++
        List.replicate ((8 - live % 8) % 8) false := by
  have he := emitted_le live hl
  have hp := eight_emitted live
  have hk := bsW.topBytes_bits 0 (emitted live) buff (by omega)
  rw [show written 0 (buff.toNat / 2 ^ (32 - 8 * emitted live - 0)) = [] from rfl,
    List.append_nil, Nat.add_zero, Nat.sub_zero] at hk
  rw [bsW.bits_append, hk, List.append_assoc, hp, written_add]
  congr 2
  · rw [Nat.div_div_eq_div_mul, ← Nat.pow_add,
      show 32 - (live + (8 - live % 8) % 8) + (8 - live % 8) % 8 = 32 - live by omega]
  · rw [← written_zero]
    apply bsW.written_congr
    intro i hi
    rw [bsW.testBit_div, Nat.zero_testBit]
    exact bsW.low_zero hlow _ (by omega)

/-- **The C's final bytes are the Oracle's `finish`.** For the C's writer `(Z, buff, live)` with
`live ≤ 32` and the bits of `buff` below its top `live` zero, the bytes of
`Oracle.BitIO.BitWriter.finish` of its Oracle writer are `Z` followed by the `emitted live` top
bytes of `buff`, the bytes `bsFinishWrite` appends to `zbits` (`compress.c:48-53`). -/
theorem finish_writer (Z : List UInt8) (buff : BitVec 32) (live : Nat) (hl : live ≤ 32)
    (hlow : buff.toNat % 2 ^ (32 - live) = 0) :
    (writer Z buff live).finish.data.toList = Z ++ topBytes buff (emitted live) := by
  apply bsW.bits_inj
  rw [bits_finish _ (bsW.wf_writer Z buff live), bsW.view_writer _ _ _ hl, bsW.nbits_writer,
    finish_bits Z buff live hl hlow]
  rfl

end Bzip2.Bridge.Fn.bsFinishWrite
