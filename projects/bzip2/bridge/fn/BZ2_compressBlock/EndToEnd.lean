import fn.BZ2_compressBlock.Proof
import Bzip2.Proofs.StreamInvariance.Closing

/-! # `BZ2_compressBlock` and the bits of the stream

`BZ2_compressBlock_spec` chains `BZ2_compressBlock_refines` with the Oracle's
`Bzip2.Proofs.StreamInvariance.Closing.closeBlock_spec`: what the call leaves in `zbits` and in the
bit buffer is, as the Spec reads bytes (`Bzip2.Spec.Format.bits`), the bits pending at the call
followed by those the closing appends: the stream header at the first block, the block, and the
trailer and the padding at the last.
-/

namespace Bzip2.Bridge.Fn.BZ2_compressBlock

open Bzip2.Bridge
open Bzip2.Oracle.Stream.Compress (State)
open Bzip2.Oracle.Stream.Compress.Block (closeBlock)
open Bzip2.Proofs.Compress.Writer (view WF)
open Bzip2.Proofs.StreamInvariance.Closing (appended)
open Bzip2.Proofs.StreamInvariance.BlockBits (GoodW)

/-- **`BZ2_compressBlock` against the Spec's bits.** `hgood` is what the block's bytes and CRC
meet when they come from `add_pair_to_block`. -/
theorem BZ2_compressBlock_spec (E : Env)
    (hsort : BZ2_blockSort.Spec E (E.call "BZ2_blockSort"))
    (hinit : BZ2_bsInitWrite.Spec E (E.call "BZ2_bsInitWrite"))
    (hputc : bsPutUChar.Spec E (E.call "bsPutUChar"))
    (hputu : PutUInt32 E (E.call "bsPutUInt32"))
    (hbsw : bsW.Spec E (E.call "bsW"))
    (hmtf : generateMTFValues.Spec E (E.call "generateMTFValues"))
    (hsend : sendMTFValues.Spec E (E.call "sendMTFValues"))
    (hfin : bsFinishWrite.Spec E (E.call "bsFinishWrite")) (L : Layout) (s : State) (m : Mem)
    (os ob : Obj) (r : Rep E.glob L s m os ob) (h : Inv s) (hi : s.outputting = false)
    (hs : StackRoom E m 5312) (g : Caller E L m) (v : BitVec 8)
    (hgood : 0 < s.rl.block.size → GoodW s.workFactor s.level s.rl.toBlock) :
    ∃ c, c = closeBlock s.level s.workFactor s.blockNo s.combinedCRC s.bits s.rl (v != 0) ∧
      ∃ k ≤ 13, ∃ m', (∃ os' ob', Leaves E.glob L s (v != 0) c m' os' ob') ∧ Frame L m m' ∧
        Changed L s c.zbits.size m m' ∧ (SortDead E (E.call "BZ2_blockSort") → Grown m m') ∧
        (∀ fuel, (lifted E (fuel + k) L.state.ptr (Bits.ofBitVec v)).run m = .ok ((), m')) ∧
        (v = 0 → WF c.bits ∧ Bzip2.Spec.Format.bits c.zbits.data.toList ++ view c.bits =
          view s.bits ++ appended s.workFactor s.level s.blockNo c.combinedCRC s.rl false) ∧
        (v ≠ 0 → ∃ pad, pad < 8 ∧ Bzip2.Spec.Format.bits c.zbits.data.toList =
          view s.bits ++ appended s.workFactor s.level s.blockNo c.combinedCRC s.rl true ++
            List.replicate pad false) := by
  obtain ⟨k, hk, m', cl, f, ch, gr, e⟩ := BZ2_compressBlock_refines E hsort hinit hputc hputu hbsw hmtf
    hsend hfin L s m os ob r h hi hs g v
  have sp := Bzip2.Proofs.StreamInvariance.Closing.closeBlock_spec s.level s.workFactor s.blockNo
    h.level s.combinedCRC s.bits h.wf s.rl (v != 0) hgood
  refine ⟨_, rfl, k, hk, m', cl, f, ch, gr, e, fun hv => sp.2.1 (by simp [hv]), fun hv => ?_⟩
  exact (sp.2.2 (by simpa using hv)).2

end Bzip2.Bridge.Fn.BZ2_compressBlock
