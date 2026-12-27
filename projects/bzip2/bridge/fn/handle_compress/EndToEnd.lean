import fn.handle_compress.Proof
import Bzip2.Proofs.StreamInvariance.Roundtrip.Handle

/-!
# `handle_compress` and the compressed stream

`handle_compress_spec` chains `handle_compress_refines` with the Oracle's `handle_spec`
(`proofs/Bzip2/Proofs/StreamInvariance/Roundtrip/Handle.lean`). `Written` is the invariant of a
stream across calls: what has been handed out, what waits in `zbits` and in the bit buffer are, as
the Spec reads bytes, the bits of the blocks closed so far, and those blocks and the open one hold
the input taken. A call keeps it. When a finish is done, as `BZ2_bzCompress` tests it
(`bzlib.c:458-459`), the bytes handed out since `BZ2_bzCompressInit` are a valid compression, by the
Spec, of all the input since then.
-/

namespace Bzip2.Bridge.Fn.handle_compress

open Bzip2.Bridge
open Bzip2.Oracle.Stream.Compress (State Mode)
open Bzip2.Bridge.Fn.BZ2_compressBlock (Layout SortDead)
open Bzip2.Proofs.StreamInvariance.Roundtrip.Inv (SInv pend cur flatten_of_fin goodW_of_rInv
  rlEmpty_eq sInv_init)
open Bzip2.Proofs.StreamInvariance.Roundtrip.Handle (handle_spec)
open Bzip2.Proofs.StreamInvariance.BlockBits (reads_readStreamW)

/-- The stream so far: it has taken the bytes `P` and handed out the bytes `O`. -/
def Written (s : State) (P O : List UInt8) : Prop :=
  ∃ bs fin, SInv s.workFactor s.level s bs P O fin

/-- A new stream (`BZ2_bzCompressInit`) has taken and handed out nothing. -/
theorem written_new (lv wf : Nat) (hl : 1 ≤ lv ∧ lv ≤ 9) :
    Written { level := lv, workFactor := wf } [] [] := ⟨[], false, sInv_init lv wf hl⟩

/-- The Spec's reading of a finished stream that is all handed out. -/
theorem valid_of_fin {wf lv : Nat} {s : State} {bs : List Bzip2.Oracle.Compress.Blocks.Block}
    {P O : List UInt8} (h : SInv wf lv s bs P O true) (hpend : pend s = []) :
    Bzip2.Spec.Format.ValidCompression lv P O := by
  obtain ⟨-, hout, -, hrl, -, pad, hpad, hbits⟩ := h.bitsFin rfl
  rw [hpend, List.append_nil] at hbits
  have hcur : cur s = s.rl.next := by simp [cur, hout]
  have hrle := h.rle
  rw [hcur] at hrle
  have hflat := flatten_of_fin lv bs s.rl.next P hrle rfl (by
    rw [rlEmpty_eq, hcur] at hrl
    exact hrl)
  have hr := reads_readStreamW wf lv h.levelOk bs (goodW_of_rInv wf lv h.levelOk bs _ P hrle) pad
    hpad
  rw [← hbits, hflat] at hr
  exact ⟨h.levelOk.1, h.levelOk.2, hr⟩

/-- What the Oracle's call does to the stream. -/
theorem written_step {s : State} {P O : List UInt8} (hw : Written s P O) (hm : s.mode ≠ .idle)
    (input : ByteArray) (availOut : Nat)
    (haie : s.mode ≠ .running → s.availInExpect = input.size)
    (hnf : s.outputting = false →
      s.rl.block.size < Bzip2.Oracle.Compress.Blocks.nblockMax s.level)
    {r : Bool × Nat × ByteArray × State} (hr : r = s.handleCompress input availOut) :
    Written r.2.2.2 (P ++ input.data.toList.take r.2.1) (O ++ r.2.2.1.data.toList) ∧
      (s.mode = .finishing → r.2.2.2.availInExpect = 0 → r.2.2.2.rlEmpty = true →
        r.2.2.2.zbits.size ≤ r.2.2.2.stateOutPos →
        Bzip2.Spec.Format.ValidCompression s.level (P ++ input.data.toList)
          (O ++ r.2.2.1.data.toList)) := by
  obtain ⟨bs, fin, h⟩ := hw
  have hs := handle_spec h hm input availOut haie hnf
  rw [← hr] at hs
  obtain ⟨hl, he⟩ := hs
  obtain ⟨⟨bs', fin', h'⟩, hused, hmode, ha, -⟩ := hl
  dsimp only at h' hused hmode ha
  refine ⟨⟨bs', fin', by rw [h'.level, h'.workFactor]; exact h'⟩, fun hf h1 h2 h3 => ?_⟩
  have hout : r.2.2.2.outputting = true :=
    (he (by rw [hmode, hf]; decide) h1 h2 h3).mpr (by rw [hmode, hf])
  have hfin : fin' = true := by
    cases fin' with
    | true => rfl
    | false =>
      have := (h'.flushing hout h2 rfl).1
      rw [hmode, hf] at this
      exact absurd this (by decide)
  subst hfin
  have hu : r.2.1 = input.size := by
    have := ha (by rw [hf]; decide)
    omega
  have hv := valid_of_fin h' (List.drop_eq_nil_of_le (by
    rw [Bzip2.Proofs.Rle.Split.length_data]; exact h3))
  rwa [hu, List.take_of_length_le (by rw [Bzip2.Proofs.Rle.Split.length_data])] at hv

/-- **`handle_compress` against the Spec**, under `SortDead`. `P` and `O` are the bytes the
stream has taken and handed out before the call. After it, they have grown by the bytes consumed and the output. If the
stream is finishing and the finish is done (`bzlib.c:458-459`), then the bytes handed out are
one complete stream that decodes, by the Spec, to all the input. -/
theorem handle_compress_spec (E : Env)
    (hout : copy_output_until_stop.Spec E (E.call "copy_output_until_stop"))
    (hempty : isempty_RL.Spec E (E.call "isempty_RL"))
    (hprep : prepare_new_block.Spec E (E.call "prepare_new_block"))
    (hin : copy_input_until_stop.Spec E (E.call "copy_input_until_stop"))
    (hflush : flush_RL.Spec E (E.call "flush_RL"))
    (hclose : BZ2_compressBlock.Spec E (E.call "BZ2_compressBlock"))
    (hdead : SortDead E (E.call "BZ2_blockSort"))
    (L : Layout) (B : Buffers) (s : State) (input : ByteArray) (availOut : Nat) (m : Mem)
    (hs : StackRoom E m 5312) (h : Hyps E L B s input availOut m) (P O : List UInt8)
    (hw : Written s P O) (haie : s.mode ≠ .running → s.availInExpect = input.size) :
    ∃ r, r = s.handleCompress input availOut ∧ ∃ k ≤ 28 * input.size + 30, ∃ m',
      Left E L B s input availOut r m m' ∧
      (∀ fuel, (lifted E (fuel + k) L.stream.ptr).run m =
        .ok (Bits.ofBitVec (if r.1 then 1 else 0), m')) ∧
      Written r.2.2.2 (P ++ input.data.toList.take r.2.1) (O ++ r.2.2.1.data.toList) ∧
      (s.mode = .finishing → r.2.2.2.availInExpect = 0 → r.2.2.2.rlEmpty = true →
        r.2.2.2.zbits.size ≤ r.2.2.2.stateOutPos →
        Bzip2.Spec.Format.ValidCompression s.level (P ++ input.data.toList)
          (O ++ r.2.2.1.data.toList)) := by
  obtain ⟨k, hk, m', l, e⟩ := handle_compress_refines E hout hempty hprep hin hflush hclose hdead
    L B s input availOut m hs h
  have w := written_step hw h.mode input availOut haie h.room rfl
  exact ⟨_, rfl, k, hk, m', l, e, w.1, w.2⟩

end Bzip2.Bridge.Fn.handle_compress
