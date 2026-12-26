import fn.add_pair_to_block.Spec
import fn.bsW.Spec
import Bzip2.Oracle.Stream.Compress
import Bzip2.Proofs.Rle.SplitFacts

/-! # Bounds at a block boundary -/

namespace Bzip2.Bridge.Fn.BZ2_compressBlock

open Bzip2.Oracle.Stream.Compress (State)
open Bzip2.Oracle.Compress.Blocks (nblockMax addPairToBlock)
open Bzip2.Proofs.Compress.Writer (WF view)
open Bzip2.Proofs.Rle

/-- Bytes allocated for the block and compressed output together
(`bzlib.c:176-179`, `bzlib_private.h:186-189`). -/
def capacity (level : Nat) := 4 * (100000 * level + 34)

/-- The input loop tests before each byte (`bzlib.c:298`, `bzlib.c:314`), so the
last pair of at most five bytes can overshoot by four. When that happens
the next run has length one (`bzlib.c:264-280`). Allow that extra byte for
`flush_RL`, which can run even on a full block (`bzlib.c:384-391`). -/
structure Inv (s : State) : Prop where
  level : 1 ≤ s.level ∧ s.level ≤ 9
  factor : 1 ≤ s.workFactor ∧ s.workFactor ≤ 250
  number : 1 ≤ s.blockNo ∧ s.blockNo < 2 ^ 31
  expect : s.availInExpect < 2 ^ 32
  size : s.rl.block.size ≤ nblockMax s.level + 5
  run : s.rl.ch = none ↔ s.rl.len = 0
  len : s.rl.len ≤ 255
  flags : s.rl.inUse.size = 256
  used : ∀ x : UInt8, s.rl.inUse[x.toNat]! = true ↔ x ∈ s.rl.block.data.toList
  wf : WF s.bits
  pending : s.bits.bitLen ≤ 32
  first : s.outputting = false → s.blockNo = 1 → s.bits = {}
  pos : s.stateOutPos ≤ s.zbits.size
  input : s.outputting = false → s.zbits = .empty

variable {s : State} {c : UInt8}

theorem Inv.blockSize (h : Inv s) : s.rl.block.size + 14 ≤ 100000 * s.level := by
  have := h.level
  have hs := h.size
  unfold nblockMax at hs
  omega

theorem Inv.len_pos (h : Inv s) (hc : s.rl.ch = some c) : 1 ≤ s.rl.len := by
  have hn := h.run
  rw [hc] at hn
  simp at hn
  omega

/-- Room for one pair. This holds before each input byte, and still
holds for the pending run when copying stops at the block limit. -/
def PairRoom (max : Nat) (rl : Bzip2.Oracle.Compress.Blocks.State) : Prop :=
  rl.block.size < max ∨ (rl.block.size ≤ max + 4 ∧ rl.len = 1)

theorem pairRoom_addChar (s : Bzip2.Oracle.Compress.Blocks.State) (b : UInt8)
    {max : Nat} (h : s.block.size < max) :
    PairRoom max (Bzip2.Oracle.Compress.Blocks.addCharToBlock s b) := by
  unfold Bzip2.Oracle.Compress.Blocks.addCharToBlock
  split
  · exact Or.inl h
  · refine Or.inr ⟨?_, rfl⟩
    dsimp only
    cases hc : s.ch with
    | none => rw [Split.addPairToBlock_none _ hc]; omega
    | some c =>
      rw [add_pair_to_block.apb_size s c hc]
      unfold add_pair_to_block.runBytes
      split <;> omega

/-- At either call site, appending the pair preserves the invariant before
the caller resets the run fields (`bzlib.c:254-255`, `bzlib.c:277-280`). -/
theorem Inv.addPair (h : Inv s) (hc : s.rl.ch = some c)
    (hs : PairRoom (nblockMax s.level) s.rl) :
    Inv { s with rl := addPairToBlock s.rl } := by
  obtain ⟨ch, len⟩ := Split.addPairToBlock_ch s.rl
  refine { h with
    size := ?_, run := ?_, len := ?_, flags := ?_, used := ?_ }
  · dsimp only
    rw [add_pair_to_block.apb_size _ _ hc]
    unfold PairRoom at hs
    unfold add_pair_to_block.runBytes
    split <;> omega
  · dsimp only
    rw [ch, len]
    exact h.run
  · dsimp only
    rw [len]
    exact h.len
  · dsimp only
    rw [(Split.addPairToBlock_crc_inUse _ _ hc).2]
    split <;> simp [h.flags]
  · intro x
    dsimp only
    rw [add_pair_to_block.apb_inUse _ _ hc h.flags _ x.toNat_lt,
      Split.addPairToBlock_block _ _ hc, List.mem_append,
      SplitFacts.mem_pair _ _ _ (h.len_pos hc) h.len]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      UInt8.toNat_inj, h.used]
    tauto

theorem view_length (w : Bzip2.Oracle.BitIO.BitWriter) : (view w).length = w.bitLen := by
  simp only [view, List.length_append, bsW.length_bits, Array.length_toList,
    bsW.length_written, Bzip2.Oracle.BitIO.BitWriter.bitLen, Nat.mul_comm 8]
  rfl

theorem writer_length (Z : List UInt8) (buff : BitVec 32) (live : Nat) :
    (bsW.writer Z buff live).bitLen = 8 * Z.length + live := by
  rw [← view_length]
  simp only [view, bsW.toList_buf, List.length_append, bsW.length_bits,
    bsW.length_topBytes, bsW.length_written, bsW.nbits_writer]
  omega

end Bzip2.Bridge.Fn.BZ2_compressBlock
