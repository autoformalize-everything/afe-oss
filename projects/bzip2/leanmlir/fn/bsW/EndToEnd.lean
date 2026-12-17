import bsW.Refines

/-!
# `bsW` appends the `n` bits of `v` to the Spec's bit stream (L4)

`bsW_refines` (L2) chained with the project's `Oracle ⊑ Spec` theorem for the bit writer,
`Bzip2.Proofs.Compress.Writer.writeBits_spec`: the Oracle's `writeBits n v` appends the low `n`
bits of `v`, most significant first (`written n v`), to the bits a well-formed writer holds
(`view`: its bytes in the Spec's bit order `Bzip2.Spec.Format.bits`, then its pending bits).

So the imported function, on the C's state, appends the `n` bits of `v` to the bit stream that
state holds: `zbits[0..numZ)`, each byte most significant bit first as the Spec reads bytes
(`Bzip2.Spec.Format.bits`), followed by the top `bsLive` bits of `bsBuff`.
-/

namespace Bzip2LeanMLIR.Fn.bsW

open LeanMLIR Bzip2LeanMLIR.CFG Bzip2.Proofs.Compress.Writer Bzip2.Proofs.Huffman.Tables

/-- **End to end.** With the hypotheses of `bsW_refines`, the imported function returns without
UB, changes only `zbits[numZ..numZ + bsLive / 8)` and the fields `numZ`, `bsBuff` and `bsLive`,
keeps the writer's invariants, leaves a state whose Oracle writer is `writeBits n v` of the old
one's (`bsW_refines`), and so leaves the bits of `zbits[0..numZ)` (in the Spec's bit order,
`Bzip2.Spec.Format.bits`) followed by the top `bsLive` bits of `bsBuff` equal to those it started
with, followed by the low `n` bits of `v`, most significant first. -/
theorem bsW_spec (X : Env) (s : GlobalState) (p zb : Pointer) (Z : List UInt8)
    (buff : BitVec 32) (live n : Nat) (v : UInt32)
    (hF : Fields s p zb Z.length buff live) (hZ : Bytes s zb Z)
    (hp : p.offset.toNat + 648 ≤ 2 ^ 64) (hzb : zb.id.id < 2 ^ 24)
    (hzo : zb.offset.toNat < 2 ^ 40)
    (hroom : Live s zb (Z.length + live / 8)) (hnz : Z.length + live / 8 < 2 ^ 31)
    (hA : Apart p zb (Z.length + live / 8))
    (hl : live ≤ 32) (hlow : buff.toNat % 2 ^ (32 - live) = 0)
    (hn1 : 1 ≤ live % 8 + n) (hn : live % 8 + n ≤ 32) (hv : v.toNat < 2 ^ n) :
    ∃ s' Z' buff' live',
      (sem X (args p n v) : StateT GlobalState PoisonOr _) s = .value (.nil, s') ∧
      Fields s' p zb Z'.length buff' live' ∧ Bytes s' zb Z' ∧
      live' ≤ 32 ∧ buff'.toNat % 2 ^ (32 - live') = 0 ∧
      Frame s s' (Written p zb Z.length (live / 8)) ∧
      writer Z' buff' live' = (writer Z buff live).writeBits n v ∧
      Bzip2.Spec.Format.bits Z' ++ written live' (buff'.toNat / 2 ^ (32 - live')) =
        Bzip2.Spec.Format.bits Z ++ written live (buff.toNat / 2 ^ (32 - live)) ++
          written n v.toNat := by
  obtain ⟨s', Z', buff', live', hrun, hF', hZ', hl', hlow', hW, hw, -, -⟩ :=
    bsW_refines X s p zb Z buff live n v hF hZ hp hzb hzo hroom hnz hA hl hlow hn1 hn hv
  refine ⟨s', Z', buff', live', hrun, hF', hZ', hl', hlow', hW, hw, ?_⟩
  have hspec := (writeBits_spec (writer Z buff live) (wf_writer Z buff live) n (by omega) v).2
  rw [← hw, view_writer _ _ _ hl', view_writer _ _ _ hl] at hspec
  exact hspec

end Bzip2LeanMLIR.Fn.bsW
