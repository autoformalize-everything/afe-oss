import Bzip2.Proofs.Bwt.Forward
import Bzip2.Proofs.Bwt.Links
import Bzip2.Proofs.Bwt.RoundTrip

/-!
# The Burrows-Wheeler transform: the oracle meets the specification

The headline statements of the BWT proofs. The proofs are in the modules under
`Bzip2.Proofs.Bwt`:

* `Bzip2.Proofs.Bwt.Slots`: the spec's rows `slot` and links `next` are inverse permutations,
  in stable byte order.
* `Bzip2.Proofs.Bwt.Links`: the oracle's `cftab`, `links` and walk (`decompress.c:500-572`,
  `BZ_GET_FAST`) on the table that `Symbols.decode` builds.
* `Bzip2.Proofs.Bwt.Rotations`: the spec's sorted rotations are the one sorted arrangement of
  the rotations.
* `Bzip2.Proofs.Bwt.RoundTrip`: the spec's inverse undoes the spec's transform
  (`Spec.Bwt.InverseCorrect`).
* `Bzip2.Proofs.Bwt.Loops`, `Bzip2.Proofs.Bwt.CountingSort`, `Bzip2.Proofs.Bwt.Prefixes`:
  loop invariants, stable counting sort and class assignment, cyclic prefixes of rotations.
* `Bzip2.Proofs.Bwt.Sort`: the oracle's prefix-doubling sort orders the rotations.
* `Bzip2.Proofs.Bwt.Forward`: the oracle's root, last column and `origPtr`.

`decode_eq_spec`: the oracle's inverse (`inverse`: what `Block.output` does before
randomisation and RLE1) computes the spec's `decodeBwt` on a valid `origPtr`, and fails with
the error of `decompress.c:497-498` on any other. It is stated for the block `Symbols.decode`
returns for a last column `L` (`Rle.Symbols.blockOf L`), so that its `cftab` checks
(`decompress.c:502-522`) pass; a block of the decoder has at most 900000 bytes
(`decompress.c:358`), below the `2 ^ 24` the 24-bit links need.

`decode_bwt`: the spec's inverse after the spec's transform gives the block back, for every
`origPtr` at which the sorted rotations hold the block.

`bwt_eq_spec`: the oracle's forward transform (`Compress.Bwt.bwt`) gives the spec's last
column `Spec.Bwt.bwt`, and on a nonempty block an `origPtr` that points at the block
(`Spec.Bwt.IsOrigPtr`). On a periodic block several rows hold the block; the oracle takes the
first, which may differ from the C library's choice (`Compress.Bwt`'s module doc).

`inverse_forward`: hence the oracle's inverse after the oracle's forward transform is the
identity on every block the decoder accepts: nonempty (an empty block has no valid `origPtr`,
`decompress.c:497-498`) and shorter than `2 ^ 24` bytes.

Choices: `inverse` returns the bytes as a list, as `Rle.Output.walkFrom` does, so that
`Rle.Output.output_eq` takes them on to RLE1 decoding.
-/

namespace Bzip2.Proofs.Bwt

open Bzip2 Bzip2.Oracle Bzip2.Oracle.Decompress.Block Bzip2.Proofs.Bwt.Links

/-- The oracle's inverse transform of the block `b` with origin pointer `origPtr`: what
`Block.output` does before randomisation and RLE1. It checks `origPtr < nblock`
(`decompress.c:497-498`), builds `cftab` (`decompress.c:500-522`) and the links
(`decompress.c:566-570`), and takes `nblock` steps of the walk from `tt[origPtr] >> 8`
(`decompress.c:572`, `BZ_GET_FAST`). -/
def inverse (b : Decompress.Symbols.Block) (origPtr : Nat) : Except Error (List UInt8) := do
  let nblock := b.tt.size
  if origPtr ≥ nblock then throw (.data "Block: origPtr not below nblock")
  let c ← cftab b.unzftab nblock
  return Rle.Output.walkFrom (links b.tt c) false origPtr nblock

/-- With `origPtr` below `nblock` and `cftab` built, `inverse` is the walk. -/
theorem inverse_of_lt (b : Decompress.Symbols.Block) (origPtr : Nat) (c : Array Nat)
    (hp : origPtr < b.tt.size) (hc : cftab b.unzftab b.tt.size = .ok c) :
    inverse b origPtr = .ok (Rle.Output.walkFrom (links b.tt c) false origPtr b.tt.size) := by
  have hnp : ¬ origPtr ≥ b.tt.size := by omega
  simp only [inverse, hnp, ↓reduceIte, hc]
  rfl

/-- `inverse` rejects an `origPtr` that is not below `nblock` (`decompress.c:497-498`). -/
theorem inverse_of_ge (b : Decompress.Symbols.Block) (origPtr : Nat)
    (hp : b.tt.size ≤ origPtr) :
    inverse b origPtr = .error (.data "Block: origPtr not below nblock") := by
  have hnp : origPtr ≥ b.tt.size := hp
  simp only [inverse, hnp, ↓reduceIte]
  rfl

/-- The oracle's inverse computes the spec's inverse on valid inputs and fails exactly on
invalid ones: on the block that `Symbols.decode` builds from the last column `L`, it gives
`Spec.Bwt.decodeBwt L origPtr` when `origPtr` passes the decoder's check
(`Spec.Bwt.ValidInput`), and the error of `decompress.c:497-498` when it does not. -/
theorem decode_eq_spec (L : List UInt8) (origPtr : Nat) (hL : L.length < 2 ^ 24) :
    (Spec.Bwt.ValidInput L origPtr →
      inverse (Rle.Symbols.blockOf L) origPtr = .ok (Spec.Bwt.decodeBwt L origPtr)) ∧
    (¬ Spec.Bwt.ValidInput L origPtr →
      inverse (Rle.Symbols.blockOf L) origPtr =
        .error (.data "Block: origPtr not below nblock")) := by
  have hsize : (Rle.Symbols.blockOf L).tt.size = L.length := by
    simp [Rle.Symbols.blockOf]
  constructor
  · intro hp
    have hc : cftab (Rle.Symbols.blockOf L).unzftab (Rle.Symbols.blockOf L).tt.size =
        .ok (cumArr L) := by
      have hu : (Rle.Symbols.blockOf L).unzftab = Rle.Symbols.unzOf L := by
        simp only [Rle.Symbols.blockOf]
      rw [hsize, hu]
      exact cftab_blockOf L (by omega)
    rw [inverse_of_lt _ _ _ (by rw [hsize]; exact hp) hc, hsize,
      walkFrom_blockOf L origPtr hL hp]
  · intro hp
    exact inverse_of_ge _ _ (by rw [hsize]; exact Nat.le_of_not_lt hp)

/-- `Block.output` rejects an `origPtr` that is not below `nblock` before it builds the inverse
table (`decompress.c:497-498`). -/
theorem output_invalid_origPtr (h : Decompress.Header.Header) (b : Decompress.Symbols.Block)
    (hp : b.tt.size ≤ h.origPtr) :
    output h b = .error (.data "Block: origPtr not below nblock") := by
  simp [output, hp]
  rfl

/-- The spec's inverse after the spec's transform is the identity on every block, at every
`origPtr` that points at the block; that pointer passes the decoder's check. -/
theorem decode_bwt (b : List UInt8) (p : Nat) (hp : Spec.Bwt.IsOrigPtr b p) :
    Spec.Bwt.ValidInput (Spec.Bwt.bwt b) p ∧ Spec.Bwt.decodeBwt (Spec.Bwt.bwt b) p = b :=
  RoundTrip.inverse_correct b p hp

/-- The oracle's inverse after the spec's transform gives the block back. -/
theorem inverse_bwt (b : List UInt8) (p : Nat) (hp : Spec.Bwt.IsOrigPtr b p)
    (hb : b.length < 2 ^ 24) :
    inverse (Rle.Symbols.blockOf (Spec.Bwt.bwt b)) p = .ok b := by
  have hlen := Rotations.length_bwt b
  rw [(decode_eq_spec _ p (by omega)).1 (decode_bwt b p hp).1, (decode_bwt b p hp).2]

/-- The oracle's forward transform is the spec's: its last column is `Spec.Bwt.bwt` of the
block, and on a nonempty block its `origPtr` points at the block in the spec's sorted
rotations. -/
theorem bwt_eq_spec (block : ByteArray) :
    (Compress.Bwt.bwt block).1.data.toList = Spec.Bwt.bwt block.data.toList ∧
      (0 < block.size → Spec.Bwt.IsOrigPtr block.data.toList (Compress.Bwt.bwt block).2) :=
  Forward.bwt_eq_spec block

/-- The oracle's inverse after the oracle's forward transform is the identity on every nonempty
block of fewer than `2 ^ 24` bytes. -/
theorem inverse_forward (block : ByteArray) (hn : 0 < block.size)
    (hlen : block.size < 2 ^ 24) :
    inverse (Rle.Symbols.blockOf (Compress.Bwt.bwt block).1.data.toList)
      (Compress.Bwt.bwt block).2 = .ok block.data.toList := by
  obtain ⟨h1, h2⟩ := bwt_eq_spec block
  rw [h1]
  exact inverse_bwt _ _ (h2 hn) (by simpa using hlen)

end Bzip2.Proofs.Bwt
