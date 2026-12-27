import fn.BZ2_bzRead.Callees
import fn.BZ2_bzReadOpen.Memory

/-!
# `BZ2_bzRead`: a read handle over the steps of the loop

Every change of memory in `BZ2_bzRead` is a `Lib.Step W` of `Bzip2/Bridge/Stdio.lean`: outside the C
library's bytes only `W` changes. The library's own calls are given as one; `step_of_growing` makes
one of a store or a call of `BZ2_bzDecompress`.

* `step_at'`, `step_reg'`: what a step keeps.
* `Free`: the bytes of the `bzFile` that `BZ2_bzRead` writes itself (`buf`, `bufN`, `next_in`,
  `avail_in`, `next_out`, `avail_out`, `lastErr`). None is among what the decompressor keeps.
* `close_update`, `read_update`: the handle after a step that writes only `Free` bytes of it.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzRead

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Region AgreeOn)
open Bzip2.Oracle.Stdio (File Code maxUnused)
open Bzip2.Bridge.Fn.BZ2_decompress (At Reg Bytes Layout Ghost PState Frame GrowingFrame
  enc32_length encodePtr_length cap)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (OState Object Carried Arrays Kept Held credit object_s
  object_d object_tt object_ll16 object_ll4 HeapObject)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen (CloseAt ReadAt Mine Unread Place codeBits)
open Bzip2.Proofs.StreamInvariance.Resume (ParserOk)

/-! ## Steps -/

/-- A change outside the C library's bytes leaves these as they are. -/
theorem agree_of_growing {L : Lib} {W : Region} {m m' : Mem}
    (apart : ∀ b k, b < m.size → W b k → ¬ L.Own m b k) (G : GrowingFrame W m m') :
    AgreeOn (L.Own m) m m' := by
  refine ⟨G.same.1, fun b i o hb ho => ?_⟩
  obtain ⟨o', h2, l2, w2, k2, s2, a2, e2⟩ := G.obj b o hb
  exact ⟨o', h2, ⟨s2, k2, l2, w2, a2⟩, e2 i fun w => apart b i (Stdio.lt_size hb) w ho⟩

/-- A change outside the C library's bytes is a step, and the library's streams hold what they
held. -/
theorem step_of_growing {E : Env} {L : Lib} (hc : Callees E L) {W : Region} {m m' : Mem}
    (ready : L.Ready m) (apart : ∀ b k, b < m.size → W b k → ¬ L.Own m b k)
    (G : GrowingFrame W m m') :
    L.Step W m m' ∧ L.Own m' = L.Own m ∧ ∀ d f F, L.Holds d f F m → L.Holds d f F m' := by
  obtain ⟨r, own, holds, std⟩ := hc.frame ready (agree_of_growing apart G)
  refine ⟨⟨r, G.same.1, fun b i o hb _ => ?_, fun b i ho => Or.inl (own ▸ ho), G.same, std⟩, own,
    holds⟩
  obtain ⟨o', h2, l2, w2, k2, s2, a2, e2⟩ := G.obj b o hb
  exact ⟨o', h2, ⟨s2, k2, l2, w2, a2⟩, fun nw => e2 i nw⟩

section
variable {L : Lib} {W : Region} {m m' : Mem}

theorem step_at' (h : L.Step W m m') {b o : Nat} {bs : List Byte} (ha : At m b o bs)
    (hne : 0 < bs.length) (own : ∀ k, o ≤ k → k < o + bs.length → ¬ L.Own m b k)
    (free : ∀ k, o ≤ k → k < o + bs.length → ¬ W b k) : At m' b o bs := by
  obtain ⟨x, hx, hs, he⟩ := ha
  obtain ⟨y, hy, sh, -⟩ := h.keeps b o x hx (own o (Nat.le_refl _) (by omega))
  refine ⟨y, hy, by rw [sh.size]; exact hs, fun k hk => ?_⟩
  obtain ⟨z, hz, -, e⟩ := h.keeps b (o + k) x hx (own _ (by omega) (by omega))
  rw [hy, Option.some.injEq] at hz
  subst hz
  exact (e (free _ (by omega) (by omega))).trans (he k hk)

theorem step_object (h : L.Step W m m') {b k : Nat} {x : Obj} (hx : m[b]? = some x)
    (own : ¬ L.Own m b k) : ∃ y, m'[b]? = some y ∧ y.live = x.live ∧ y.writable = x.writable ∧
      y.kind = x.kind ∧ y.bytes.size = x.bytes.size ∧ y.addr = x.addr ∧
      ∀ i, ¬ L.Own m b i → ¬ W b i → y.bytes[i]? = x.bytes[i]? := by
  obtain ⟨y, hy, sh, -⟩ := h.keeps b k x hx own
  refine ⟨y, hy, sh.live, sh.writable, sh.kind, sh.size, sh.addr, fun i o w => ?_⟩
  obtain ⟨z, hz, -, e⟩ := h.keeps b i x hx o
  rw [hy, Option.some.injEq] at hz
  subst hz
  exact e w

theorem step_reg' (h : L.Step W m m') {b o n : Nat} (hr : Reg m b o n) (hn : 0 < n)
    (own : ∀ k, o ≤ k → k < o + n → ¬ L.Own m b k) : Reg m' b o n := by
  obtain ⟨x, hx, hl, hw, hs⟩ := hr
  obtain ⟨y, hy, l, w, -, s, -⟩ := step_object h hx (own o (Nat.le_refl _) (by omega))
  exact ⟨y, hy, l.trans hl, w.trans hw, by omega⟩

end

/-! ## The handle -/

/-- The bytes of the `bzFile` that `BZ2_bzRead` and `fread` write: `buf` and `bufN` (8 to 5011),
`next_in` and `avail_in` (5016 to 5027), `next_out` and `avail_out` (5040 to 5051), and `lastErr`
(5096 to 5099). -/
def Free (hb : Nat) : Region := fun b k =>
  b = hb ∧ (8 ≤ k ∧ k < 5012 ∨ 5016 ≤ k ∧ k < 5028 ∨ 5040 ≤ k ∧ k < 5052 ∨ 5096 ≤ k ∧ k < 5100)

section
variable {L : Lib} {hb : Nat} {f : Ptr} {Y : Layout} {p : PState} {F F' : File} {c c' : Code}
  {W : Region} {m m' : Mem}

/-- Each object of the handle has a byte that is the handle's. -/
theorem mine_of_object (h : CloseAt L hb f Y p F c m) {b : Nat} (o : Object Y p b) :
    ∃ k, Mine hb Y p b k := by
  have big : p.hasTt = true ∨ p.hasLl16 = true ∨ p.hasLl4 = true → 100000 ≤ cap p := fun e => by
    have := h.distinct.shape.level e
    unfold cap
    omega
  rcases o with rfl | rfl | ⟨e | e, rfl⟩ | ⟨e, rfl⟩
  · exact ⟨0, Or.inl h.place.sb⟩
  · exact ⟨0, Or.inr (Or.inl rfl)⟩
  · have := big (Or.inl e)
    exact ⟨Y.t, Or.inr (Or.inr (Or.inl ⟨e, rfl, Nat.le_refl _, by omega⟩))⟩
  · have := big (Or.inr (Or.inl e))
    exact ⟨Y.t, Or.inr (Or.inr (Or.inr (Or.inl ⟨e, rfl, Nat.le_refl _, by omega⟩)))⟩
  · have := big (Or.inr (Or.inr e))
    exact ⟨Y.l, Or.inr (Or.inr (Or.inr (Or.inr ⟨e, rfl, Nat.le_refl _, by omega⟩)))⟩

/-- A step of the C library, or any other, carries the handle's objects. -/
theorem carried (h : CloseAt L hb f Y p F c m) (S : L.Step W m m') :
    Carried (Object Y p) (fun b k => W b k ∨ L.Own m b k) m m' := by
  intro b x o hx
  obtain ⟨k, hk⟩ := mine_of_object h o
  obtain ⟨y, hy, l, w, kd, s, a, e⟩ := step_object S hx (h.apart b k hk)
  exact ⟨y, hy, l, w, kd, s, a, fun i n => e i (fun c => n (Or.inr c)) fun c => n (Or.inl c)⟩

/-- What the decompressor keeps between two calls is not `Free`. -/
theorem kept_not_free (h : CloseAt L hb f Y p F c m) {b k : Nat} (hk : Kept Y p b k) :
    ¬ Free hb b k := by
  rintro ⟨rfl, r⟩
  have pl := h.place
  have ne : b ≠ Y.db := fun e => h.distinct.state (e.symm.trans pl.sb.symm)
  unfold Kept Held Bytes at hk
  rw [pl.s] at hk
  have arr : ¬ Arrays Y p b k := fun a => (h.distinct.arrays b k a).2 pl.sb.symm
  unfold Arrays Bytes at arr
  rcases hk with (hk | hk | hk) | hk | hk
  · exact ne hk.1
  · omega
  · exact arr hk
  · omega
  · omega

/-- A field of the `bzFile` that is not among the bytes a step writes. -/
theorem field_kept (h : CloseAt L hb f Y p F c m) (S : L.Step W m m') {o : Nat} {bs : List Byte}
    (ha : At m hb o bs) (hne : 0 < bs.length)
    (free : ∀ k, o ≤ k → k < o + bs.length → ¬ W hb k) : At m' hb o bs :=
  step_at' S ha hne (fun _ _ _ => h.apart _ _ (Or.inl rfl)) free

theorem lt_of_object (h : CloseAt L hb f Y p F c m) {b : Nat} (o : Object Y p b) : b < m.size :=
  h.stream.lt o

/-- A byte of the handle is in one of its objects. -/
theorem object_of_mine (h : CloseAt L hb f Y p F c m) {b k : Nat} (o : Mine hb Y p b k) :
    Object Y p b := by
  rcases o with rfl | rfl | ⟨e, rfl, -⟩ | ⟨e, rfl, -⟩ | ⟨e, rfl, -⟩
  · exact BZ2_bzReadOpen.object_hb h.place
  · exact object_d
  · exact object_tt e
  · exact object_ll16 e
  · exact object_ll4 e

/-- **What `BZ2_bzReadClose` needs, after a step that writes only `Free` bytes of the handle.** -/
theorem close_update (h : CloseAt L hb f Y p F c m)
    (S : L.Step W m m') (hW : ∀ b k, W b k → Mine hb Y p b k → Free hb b k)
    (file : L.Holds .read f F' m') (opened : F'.closed = false)
    (lastErr : At m' hb 5096 (encode 32 (codeBits c'))) : CloseAt L hb f Y p F' c' m' := by
  have C := carried h S
  have keep : ∀ {o : Nat} {bs : List Byte}, At m hb o bs → 0 < bs.length →
      (o + bs.length ≤ 8 ∨ 5012 ≤ o ∧ o + bs.length ≤ 5016 ∨ 5052 ≤ o ∧ o + bs.length ≤ 5096 ∨
        5100 ≤ o) → At m' hb o bs := fun ha hne hr =>
    field_kept h S ha hne fun k k1 k2 w => by
      have := (hW _ _ w (Or.inl rfl)).2
      omega
  obtain ⟨o, ho, hl, hw, hk, hs⟩ := h.object
  obtain ⟨o', h2, l2, w2, k2, s2, -⟩ := C hb o (BZ2_bzReadOpen.object_hb h.place) ho
  exact
    { place := h.place
      object := ⟨o', h2, l2.trans hl, w2.trans hw, k2.trans hk, s2.trans hs⟩
      handle := keep h.handle (by rw [encodePtr_length]; omega) (by rw [encodePtr_length]; omega)
      file := file
      opened := opened
      writing := keep h.writing (by simp) (by simp)
      lastErr := lastErr
      initialised := keep h.initialised (by simp) (by simp)
      stream := h.stream.carry C fun b k w c => by
        rcases w with w | w
        · exact kept_not_free h c (hW b k w (BZ2_bzReadOpen.mine_of_kept h.place c))
        · exact h.apart b k (BZ2_bzReadOpen.mine_of_kept h.place c) w
      bzfree := keep h.bzfree (by rw [encodePtr_length]; omega) (by rw [encodePtr_length]; omega)
      opaque_ := keep h.opaque_ (by rw [encodePtr_length]; omega)
        (by rw [encodePtr_length]; omega)
      state := BZ2_bzReadOpen.HeapObject.carry h.state C object_d
      distinct := h.distinct
      apart := fun b k c => S.apart (lt_of_object h (object_of_mine h c)) (h.apart b k c) }

/-- **A read handle, after a step that writes only `Free` bytes of it**: the unread input, the file
and the last code are given anew. -/
theorem read_update {v : BitVec 32} {g : Ghost}
    {s : OState} {h : Oracle.Stdio.Handle} {u : ByteArray} (r : ReadAt L hb f v Y g s h m)
    (S : L.Step W m m') (hW : ∀ b k, W b k → Mine hb Y s.parser b k → Free hb b k)
    (file : L.Holds .read f F' m') (opened : F'.closed = false)
    (lastErr : At m' hb 5096 (encode 32 (codeBits c'))) (unread : Unread hb u m')
    (cr : credit g.currBlockNo s + 8 * u.size ≤ 32 + 8 * (maxUnused + F'.pos)) :
    ReadAt L hb f v Y g s { h with file := F', unused := u, lastErr := c' } m' :=
  { strm := r.strm
    live := r.live
    close := close_update r.close S hW file opened lastErr
    stream := r.stream.carry (carried r.close S) (fun b k w c => by
        rcases w with w | w
        · exact kept_not_free r.close c (hW b k w (BZ2_bzReadOpen.mine_of_kept r.close.place c))
        · exact r.close.apart b k (BZ2_bzReadOpen.mine_of_kept r.close.place c) w)
      (r.close.place.context ▸ usable_null m')
    parser := r.parser
    verbosity := r.verbosity
    unread := unread
    credit := cr }

/-- The unread input, over a step that writes none of it. -/
theorem unread_step {u : ByteArray} (h : Unread hb u m)
    (S : L.Step W m m') (own : ∀ k, ¬ L.Own m hb k)
    (free : ∀ k, 8 ≤ k → k < 5028 → ¬ W hb k) : Unread hb u m' := by
  obtain ⟨off, n, h1, h2, h3, h4, h5, h6⟩ := h
  have : maxUnused = 5000 := rfl
  have keep : ∀ {o : Nat} {bs : List Byte}, At m hb o bs → 0 < bs.length → 8 ≤ o →
      o + bs.length ≤ 5028 → At m' hb o bs := fun ha hne h0 h1 =>
    step_at' S ha hne (fun k _ _ => own k) fun k k1 k2 => free k (by omega) (by omega)
  exact ⟨off, n, h1, h2,
    keep h3 (by rw [enc32_length]; omega) (by omega) (by rw [enc32_length]; omega),
    keep h4 (by rw [encodePtr_length]; omega) (by omega) (by rw [encodePtr_length]; omega),
    keep h5 (by rw [enc32_length]; omega) (by omega) (by rw [enc32_length]),
    fun k hk => keep (h6 k hk) (by simp) (by omega) (by simp; omega)⟩

end

end Bzip2.Bridge.Fn.BZ2_bzRead
