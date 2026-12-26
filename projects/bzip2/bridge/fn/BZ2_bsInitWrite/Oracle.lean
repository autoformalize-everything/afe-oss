import fn.BZ2_bsInitWrite.Proof

/-! The two stores yield the Oracle's empty writer when `numZ` is zero. -/

namespace Bzip2.Bridge.Fn.BZ2_bsInitWrite

open Bzip2.Bridge

private theorem bytes_size (a : Array Byte) (p q : Nat) :
    (writeBytes (writeBytes a p (encode 32 (0 : BitVec 32))) q
      (encode 32 (0 : BitVec 32))).size = a.size := by
  simp [bsW.writeBytes_size]

private theorem read_unchanged (a : Array Byte) (p q n : Nat) (hp : p + n ≤ a.size)
    (hdis : p + n ≤ q ∨ q + 4 ≤ p) :
    readBytes (writeBytes a q (encode 32 (0 : BitVec 32))) p n = readBytes a p n := by
  apply bsW.readBytes_congr _ _ _ _ (by simp [bsW.writeBytes_size]; omega) hp
  intro i hi
  rw [bsW.writeBytes_get! _ _ _ _ (by omega), bsW.encode32_length]
  rw [ite_neg (by rcases hdis with hd | hd <;> omega)]

private theorem read_zero (a : Array Byte) (p : Nat) (hp : p + 4 ≤ a.size) :
    readBytes (writeBytes a p (encode 32 (0 : BitVec 32))) p 4 =
      encode 32 (0 : BitVec 32) := by
  apply (bsW.readBytes_four_eq _ _ _ (by simp [bsW.writeBytes_size]; omega)).mpr
  intro k hk
  rw [bsW.writeBytes_get! _ _ _ _ (by omega), bsW.encode32_length,
    ite_pos (by omega), show p + k - p = k by omega]
  exact bsW.encode32_get! (0 : BitVec 32) k hk

private theorem after_s {m : Mem} {sb so : Nat} {os : Obj}
    (h : Writable m sb so os) :
    (after m sb so os)[sb]? = some { os with bytes :=
      (writeBytes (writeBytes os.bytes (so + 644) (encode 32 (0 : BitVec 32)))
        (so + 640) (encode 32 (0 : BitVec 32))) } := by
  have hb := bsW.lt_size_of_get? h.object_at
  simp [after, Array.set!, hb]

private theorem after_z {m : Mem} {sb so zb : Nat} {os oz : Obj}
    (h : m[zb]? = some oz) (hne : zb ≠ sb) :
    (after m sb so os)[zb]? = some oz := by
  simp [after, Array.set!, Ne.symm hne, h]

/-- The final memory has zero accumulated bytes and zero pending bits, as `bsW`'s
memory-to-Oracle representation states. The old buffer and live count may be undefined. -/
theorem after_holds_empty {m : Mem} {sb so zb zo : Nat} {os oz : Obj}
    (h : EmptySource m sb so zb zo os oz) :
    bsW.Holds (after m sb so os) sb so zb zo [] (0 : BitVec 32) 0 := by
  let B := writeBytes os.bytes (so + 644) (encode 32 (0 : BitVec 32))
  let C := writeBytes B (so + 640) (encode 32 (0 : BitVec 32))
  have hsize : C.size = os.bytes.size := by simp [C, B, bsW.writeBytes_size]
  have hptr : readBytes C (so + 80) 8 = encodePtr (.mem zb zo) := by
    rw [show C = writeBytes B (so + 640) (encode 32 (0 : BitVec 32)) from rfl,
      read_unchanged _ _ _ _ (by simp [B, bsW.writeBytes_size]; have := h.state.fits; omega)
        (Or.inl (by omega)),
      show B = writeBytes os.bytes (so + 644) (encode 32 (0 : BitVec 32)) from rfl,
      read_unchanged _ _ _ _ (by have := h.state.fits; omega) (Or.inl (by omega))]
    exact h.zbits_ptr
  have hnz : readBytes C (so + 116) 4 = encode 32 (0 : BitVec 32) := by
    rw [show C = writeBytes B (so + 640) (encode 32 (0 : BitVec 32)) from rfl,
      read_unchanged _ _ _ _ (by simp [B, bsW.writeBytes_size]; have := h.state.fits; omega)
        (Or.inl (by omega)),
      show B = writeBytes os.bytes (so + 644) (encode 32 (0 : BitVec 32)) from rfl,
      read_unchanged _ _ _ _ (by have := h.state.fits; omega) (Or.inl (by omega))]
    exact h.numZ_zero
  have hbuff : readBytes C (so + 640) 4 = encode 32 (0 : BitVec 32) := by
    exact read_zero B (so + 640) (by simp [B, bsW.writeBytes_size]; have := h.state.fits; omega)
  have hlive : readBytes C (so + 644) 4 = encode 32 (0 : BitVec 32) := by
    rw [show C = writeBytes B (so + 640) (encode 32 (0 : BitVec 32)) from rfl,
      read_unchanged _ _ _ _ (by simp [B, bsW.writeBytes_size]; have := h.state.fits; omega)
        (Or.inr (by omega)),
      show B = writeBytes os.bytes (so + 644) (encode 32 (0 : BitVec 32)) from rfl]
    exact read_zero os.bytes (so + 644) h.state.fits
  have hz : BitVec.ofNat 32 0 = (0 : BitVec 32) := rfl
  refine ⟨⟨{ os with bytes := C }, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨oz, ?_, ?_, ?_⟩⟩
  · exact after_s h.state
  · simpa [hsize] using h.state.fits
  · simpa only [Obj.bytes] using hptr
  · simpa only [Obj.bytes, List.length_nil, hz] using hnz
  · simpa only [Obj.bytes] using hbuff
  · simpa only [Obj.bytes, hz] using hlive
  · exact after_z h.z_obj h.separate
  · simpa using h.z_fits
  · intro i hi; simp at hi

/-- L2 and L3: the lifted initializer returns with the exact two stores, and their
representation is the Oracle's `BitWriter.empty`. There are no library callees. -/
theorem bsInitWrite_refines (E : Env) (m : Mem) (sb so zb zo : Nat) (os oz : Obj)
    (hs : StackRoom E m 0) (h : EmptySource m sb so zb zo os oz) :
    ∃ k, ∀ fuel,
      (lifted E (fuel + k) (.mem sb (so : Int))).run m = .ok ((), after m sb so os) ∧
      bsW.Holds (after m sb so os) sb so zb zo [] (0 : BitVec 32) 0 ∧
      bsW.writer [] (0 : BitVec 32) 0 = Bzip2.Oracle.BitIO.BitWriter.empty := by
  refine ⟨1, fun fuel => ⟨bsInitWrite_returns E m sb so os hs h.state fuel,
    after_holds_empty h, ?_⟩⟩
  rfl

/-- L4: the initialized C writer represents the empty Oracle writer, whose view is
the Spec's empty bit sequence. -/
theorem bsInitWrite_correct (E : Env) (m : Mem) (sb so zb zo : Nat) (os oz : Obj)
    (hs : StackRoom E m 0) (h : EmptySource m sb so zb zo os oz) :
    ∃ k, ∀ fuel,
      (lifted E (fuel + k) (.mem sb (so : Int))).run m = .ok ((), after m sb so os) ∧
      bsW.Holds (after m sb so os) sb so zb zo [] (0 : BitVec 32) 0 ∧
      bsW.writer [] (0 : BitVec 32) 0 = Bzip2.Oracle.BitIO.BitWriter.empty ∧
      Bzip2.Proofs.Compress.Writer.view (bsW.writer [] (0 : BitVec 32) 0) =
        Bzip2.Spec.Format.bits [] := by
  obtain ⟨k, hk⟩ := bsInitWrite_refines E m sb so zb zo os oz hs h
  refine ⟨k, fun fuel => ?_⟩
  obtain ⟨hrun, hholds, hempty⟩ := hk fuel
  refine ⟨hrun, hholds, hempty, ?_⟩
  rw [hempty, Bzip2.Proofs.Compress.Writer.view_empty]
  rfl

end Bzip2.Bridge.Fn.BZ2_bsInitWrite
