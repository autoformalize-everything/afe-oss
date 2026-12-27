import fn.BZ2_bzReadOpen.Handle

/-!
# A read handle, over a store to its `lastErr`

`ReadAt.frame` of `BZ2_bzReadOpen` carries a handle over changes outside its bytes. `BZ_SETERR`
(`bzlib.c:886-890`) also writes bytes 5096 to 5099 of the `bzFile`, its `lastErr`:
`closeAt_lastErr` and `readAt_lastErr` carry it over that, to the handle with the new code.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzReadGetUnused

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib)
open Bzip2.Oracle.Stdio (File Code)
open Bzip2.Bridge.Fn.BZ2_decompress (At Bytes Layout Ghost PState Frame)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (OState)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen (CloseAt ReadAt Mine codeBits)

variable {L : Lib} {hb : Nat} {f : Ptr} {W : Nat → Nat → Prop} {m m' : Mem}

/-- `lastErr` is not among the bytes that the decompressor keeps. -/
theorem lastErr_not_kept {Y : Layout} {p : PState} {F : File} {c : Code}
    (h : CloseAt L hb f Y p F c m) {k : Nat} (h1 : 5096 ≤ k) :
    ¬ BZ2_bzDecompress.Kept Y p hb k := by
  intro kept
  have sb := h.place.sb
  have s := h.place.s
  have db := h.distinct.state
  have ar := h.distinct.arrays hb k
  unfold BZ2_bzDecompress.Kept BZ2_bzDecompress.Held Bytes at kept
  unfold BZ2_bzDecompress.Arrays Bytes at ar
  rcases kept with (k1 | k1 | k1) | k1 | k1
  · omega
  · omega
  · exact (ar (by tauto)).2 sb.symm
  · omega
  · omega

/-- **A handle that can be closed, with a new `lastErr`.** -/
theorem closeAt_lastErr {Y : Layout} {p : PState} {F : File} {c c' : Code}
    (h : CloseAt L hb f Y p F c m) (G : Frame W m m')
    (hW : ∀ b k, W b k → ¬ Mine hb Y p b k ∨ (b = hb ∧ 5096 ≤ k ∧ k < 5100))
    (own : L.Own m' = L.Own m) (file : L.Holds .read f F m')
    (last : At m' hb 5096 (encode 32 (codeBits c'))) : CloseAt L hb f Y p F c' m' := by
  have keep : ∀ {o bs}, At m hb o bs → o + bs.length ≤ 5096 ∨ 5100 ≤ o → At m' hb o bs :=
    fun ha far => G.at_ ha fun k k1 k2 w => by
      rcases hW _ _ w with n | n
      · exact n (Or.inl rfl)
      · omega
  obtain ⟨o, ho, hl, hw, hk, hs⟩ := h.object
  obtain ⟨o', h2, l2, w2, k2, s2, _⟩ := G.obj hb o ho
  exact
    { place := h.place
      object := ⟨o', h2, l2.trans hl, w2.trans hw, k2.trans hk, s2.trans hs⟩
      handle := keep h.handle (by simp)
      file := file
      opened := h.opened
      writing := keep h.writing (by simp)
      lastErr := last
      initialised := keep h.initialised (by simp)
      stream := h.stream.frame G.growing fun b k w c => by
        rcases hW _ _ w with n | ⟨rfl, n, _⟩
        · exact n (BZ2_bzReadOpen.mine_of_kept h.place c.1)
        · exact lastErr_not_kept h n c.1
      bzfree := keep h.bzfree (by simp)
      opaque_ := keep h.opaque_ (by simp)
      state := BZ2_bzReadOpen.HeapObject.frame h.state G.growing
      distinct := h.distinct
      apart := fun b k c => by rw [own]; exact h.apart b k c }

/-- **A read handle, with a new `lastErr`.** -/
theorem readAt_lastErr {v : BitVec 32} {Y : Layout} {g : Ghost} {s : OState}
    {h : Oracle.Stdio.Handle} {c' : Code} (r : ReadAt L hb f v Y g s h m) (G : Frame W m m')
    (hW : ∀ b k, W b k → ¬ Mine hb Y s.parser b k ∨ (b = hb ∧ 5096 ≤ k ∧ k < 5100))
    (own : L.Own m' = L.Own m) (file : L.Holds .read f h.file m')
    (last : At m' hb 5096 (encode 32 (codeBits c'))) :
    ReadAt L hb f v Y g s { h with lastErr := c' } m' := by
  have keep : ∀ {o bs}, At m hb o bs → o + bs.length ≤ 5096 → At m' hb o bs :=
    fun ha far => G.at_ ha fun k k1 k2 w => by
      rcases hW _ _ w with n | n
      · exact n (Or.inl rfl)
      · omega
  obtain ⟨off, n, h1, h2, h3, h4, h5, h6⟩ := r.unread
  unfold Bzip2.Oracle.Stdio.maxUnused at h2
  exact
    { strm := r.strm
      live := r.live
      close := closeAt_lastErr r.close G hW own file last
      stream := r.stream.frame G.growing fun b k w c => by
        rcases hW _ _ w with n | ⟨rfl, n, _⟩
        · exact n (BZ2_bzReadOpen.mine_of_kept r.close.place c)
        · exact lastErr_not_kept r.close n c
      parser := r.parser
      verbosity := r.verbosity
      unread := ⟨off, n, h1, h2, keep h3 (by simp),
        keep h4 (by simp), keep h5 (by simp),
        fun k (hk : k < h.unused.size) =>
          keep (h6 k hk) (by simp only [List.length_singleton]; omega)⟩
      credit := r.credit }

end Bzip2.Bridge.Fn.BZ2_bzReadGetUnused
