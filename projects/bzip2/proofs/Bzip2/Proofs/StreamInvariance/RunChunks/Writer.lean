import Bzip2.Proofs.Compress.Writer

/-!
# Stream invariance, `BZ_RUN` then `BZ_FINISH`: writers with bytes already handed out

The resumable compressor writes a stream into the bit buffer `s->bsBuff` and moves the whole
bytes out to `zbits` (`bsNEEDW`, `compress.c:58-67`, in `bsW`, `compress.c:73-78`); the one-shot
writer (`Bzip2.Oracle.Compress.Stream`) keeps every byte in one `BitWriter`. `shift p w` is the
writer `w` with the bytes `p` before its own: the one-shot writer, when `p` are the bytes the
stream has already handed out and `w` the stream's bit buffer.

A function that appends a fixed list of bits to every well-formed writer (`Writer.Writes`) does
not look at the bytes before the pending bits, so it commutes with `shift` (`Writes.shift`): a
well-formed writer is determined by its bits (`view_inj`). `finish` commutes with `shift` too
(`finish_shift`).

There is no C code here beyond the citations above.
-/

namespace Bzip2.Proofs.StreamInvariance.RunChunks.Writer

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Proofs.Compress.Writer Bzip2.Proofs.Huffman.Tables

/-- The writer `w` with the bytes `p` before its own. -/
def shift (p : ByteArray) (w : BitWriter) : BitWriter := { w with buf := p ++ w.buf }

/-- No bytes before: the writer itself. -/
theorem shift_empty (w : BitWriter) : shift .empty w = w := by
  simp [shift]

/-- Bytes before bytes. -/
theorem shift_shift (p q : ByteArray) (w : BitWriter) :
    shift p (shift q w) = shift (p ++ q) w := by
  simp [shift, ByteArray.append_assoc]

/-- The bits of a shifted writer: those of the bytes before, then its own. -/
theorem view_shift (p : ByteArray) (w : BitWriter) :
    view (shift p w) = Spec.Format.bits p.data.toList ++ view w := by
  simp [view, shift, Spec.Format.bits, List.flatMap_append]

/-- Shifting keeps a writer well formed. -/
theorem wf_shift (p : ByteArray) (w : BitWriter) (h : WF w) : WF (shift p w) := h

/-- `written n x` has `n` bits. -/
theorem length_written (n x : Nat) : (written n x).length = n := by
  simp [written]

/-- The bits of a byte list: 8 a byte. -/
theorem length_bits (l : List UInt8) : (Spec.Format.bits l).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [Spec.Format.bits, List.flatMap_cons, List.length_append] at ih ⊢
    rw [ih]
    simp [Spec.Format.byteBits]
    omega

/-- A number below `2 ^ n` is determined by its low `n` bits. -/
theorem written_inj (n x y : Nat) (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (h : written n x = written n y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have hl : n - 1 - i < (written n x).length := by rw [length_written]; omega
    have e := congrArg (fun l => l[n - 1 - i]?) h
    simp only [written, List.getElem?_map] at e
    have hn : n - 1 - (n - 1 - i) = i := by omega
    simpa [show n - 1 - i < n by omega, hn] using e
  · rw [Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega)
      (by omega))), Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hy
      (Nat.pow_le_pow_right (by omega) (by omega)))]

/-- A byte is determined by its bits. -/
theorem byteBits_inj (a b : UInt8) (h : Spec.Format.byteBits a = Spec.Format.byteBits b) :
    a = b := by
  have e : written 8 a.toNat = written 8 b.toNat := h
  exact UInt8.toNat_inj.1 (written_inj 8 _ _ a.toNat_lt b.toNat_lt e)

/-- Byte lists are determined by their bits. -/
theorem bits_inj : ∀ (l l' : List UInt8), Spec.Format.bits l = Spec.Format.bits l' → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by
    have := congrArg List.length h
    simp [length_bits] at this
  | _ :: _, [], h => by
    have := congrArg List.length h
    simp [length_bits] at this
  | a :: l, b :: l', h => by
    simp only [Spec.Format.bits, List.flatMap_cons] at h
    have hl : (Spec.Format.byteBits a).length = (Spec.Format.byteBits b).length := by
      simp [Spec.Format.byteBits]
    obtain ⟨h1, h2⟩ := List.append_inj h hl
    rw [byteBits_inj a b h1, bits_inj l l' h2]

/-- A well-formed writer is determined by its bits. -/
theorem view_inj (w w' : BitWriter) (hw : WF w) (hw' : WF w') (h : view w = view w') :
    w = w' := by
  have hlen := congrArg List.length h
  simp only [view, List.length_append, length_bits, length_written, Array.length_toList,
    ByteArray.size_data] at hlen
  have hn : w.nbits = w'.nbits := by have := hw.1; have := hw'.1; omega
  have hs : (Spec.Format.bits w.buf.data.toList).length =
      (Spec.Format.bits w'.buf.data.toList).length := by
    simp only [length_bits, Array.length_toList, ByteArray.size_data]
    omega
  obtain ⟨h1, h2⟩ := List.append_inj h hs
  have hbuf : w.buf = w'.buf := ByteArray.ext (Array.toList_inj.1 (bits_inj _ _ h1))
  rw [hn] at h2
  have hacc : w.acc = w'.acc :=
    UInt64.toNat_inj.1 (written_inj _ _ _ (hn ▸ hw.2) hw'.2 h2)
  cases w
  cases w'
  simp_all

/-- A function that appends fixed bits to every well-formed writer does not look at the bytes
before: it commutes with `shift`. -/
theorem Writes.shift {f : BitWriter → BitWriter} {bits : List Bool} (hf : Writes f bits)
    (p : ByteArray) (w : BitWriter) (hw : WF w) :
    f (Writer.shift p w) = Writer.shift p (f w) := by
  obtain ⟨hw1, hv1⟩ := hf (Writer.shift p w) (wf_shift p w hw)
  obtain ⟨hw2, hv2⟩ := hf w hw
  apply view_inj _ _ hw1 (wf_shift p _ hw2)
  rw [hv1, view_shift, view_shift, hv2, List.append_assoc]

/-- `finish` hands out the bytes before as they are. -/
theorem finish_shift (p : ByteArray) (w : BitWriter) :
    (Writer.shift p w).finish = p ++ w.finish := by
  unfold BitWriter.finish Writer.shift
  split
  · rfl
  · apply ByteArray.ext
    simp [ByteArray.push, ByteArray.data_append, Array.push_append]

end Bzip2.Proofs.StreamInvariance.RunChunks.Writer
