import fn.BZ2_bzReadOpen.Contract

/-!
# `BZ2_bzReadOpen`: stores, allocations and the C library

* `run_store'`, `run_setErr`: a field store and `BZ_SETERR`'s store to `*bzerror`.
* `growing_push`, `growing_free`: a new heap object and the end of a new one, as frames.
* `stream_step`: what the function does after `ferror` is a `Lib.Step` that keeps every stream,
  from the frame alone: it changes `*bzerror` and new objects only.
* `putList_frame`, `initialized_writes`: the bytes that `BZ2_bzDecompressInit` writes.
* `readPtr_of_at`: a pointer slot, as `BZ2_bzDecompressInit`'s `Spec` reads it.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzReadOpen

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Region AgreeOn)
open Bzip2.Bridge.Fn.BZ2_decompress (At Reg Bytes Frame GrowingFrame Preserves frame_put at_put
  run_storeBytes' enc32_length encodePtr_length putList initWrites)
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)
open Bzip2.Bridge.Fn.BZ2_bzDecompressInit (Address readPtr initialized initialState)

theorem encode_length (w : Nat) (v : BitVec w) : (encode w v).length = w / 8 := by simp [encode]

/-- A store of a defined integer into a region. -/
theorem run_store' {m : Mem} {b o n k : Nat} {z : Int} (h : Reg m b o n) {w : Nat} (v : BitVec w)
    {a : Nat} (hz : z = (k : Int)) (h0 : o ≤ k) (h1 : k + w / 8 ≤ o + n) (ha : k % a = 0) :
    (store (Bits.ofBitVec v) (.mem b z) a).run m = .ok ((), putBytes m b k (encode w v)) := by
  unfold store
  rw [bytes_ofBitVec]
  exact run_storeBytes' h hz h0 (by rw [encode_length]; exact h1) ha

/-- The bytes that the function may change: `*bzerror` and objects made since there were `n`. -/
def Writes (e : Option (Nat × Nat)) (n : Nat) : Nat → Nat → Prop := fun b k =>
  errBytes e b k ∨ n ≤ b

/-- `bzerror` points to an `int`, if it is not null, in an object among the first `n`. -/
def ErrOk (e : Option (Nat × Nat)) (n : Nat) (m : Mem) : Prop :=
  ∀ b o, e = some (b, o) → Reg m b o 4 ∧ o % 4 = 0 ∧ b < n

theorem ErrOk.frame {e : Option (Nat × Nat)} {n : Nat} {m m' : Mem} {W : Nat → Nat → Prop}
    (h : ErrOk e n m) (G : GrowingFrame W m m') : ErrOk e n m' := fun b o he =>
  let ⟨r, al, lt⟩ := h b o he
  ⟨G.reg r, al, lt⟩

theorem ErrOk.usable {e : Option (Nat × Nat)} {n : Nat} {m : Mem} (h : ErrOk e n m) :
    Usable m (errPtr e) := by
  rcases e with _ | ⟨b, o⟩
  · exact usable_null m
  · obtain ⟨⟨x, hx, hl, _⟩, _⟩ := h b o rfl
    exact usable_mem hx hl

/-- `BZ_SETERR` changes `*bzerror` only, and leaves the code there. -/
theorem setErr_frame (m : Mem) (e : Option (Nat × Nat)) (v : BitVec 32) :
    Frame (errBytes e) m (setErr m e v) := by
  rcases e with _ | ⟨b, o⟩
  · exact Frame.refl _ m
  · have := frame_put m b o (encode 32 v)
    rw [enc32_length] at this
    exact this

theorem setErr_at {e : Option (Nat × Nat)} {n : Nat} {m : Mem} (h : ErrOk e n m) (v : BitVec 32)
    (b o : Nat) (he : e = some (b, o)) : At (setErr m e v) b o (encode 32 v) := by
  subst he
  exact at_put (h b o rfl).1 (by rw [enc32_length])

/-- The store to `*bzerror`. -/
theorem run_setErr {b o n : Nat} {m : Mem} (h : ErrOk (some (b, o)) n m) (v : BitVec 32) :
    (store (Bits.ofBitVec v) (errPtr (some (b, o))) 4).run m =
      .ok ((), setErr m (some (b, o)) v) := by
  obtain ⟨r, al, _⟩ := h b o rfl
  exact run_store' r v rfl (Nat.le_refl _) (Nat.le_refl _) al

/-! ## New objects -/

theorem Same_of_get {m m' : Mem} (le : m.size ≤ m'.size)
    (h : ∀ b, b < m.size → m'[b]? = m[b]?)
    (new : ∀ b o, m.size ≤ b → m'[b]? = some o → o.kind ≠ .stack) : Mem.Same m m' := by
  refine ⟨le, fun b => ?_⟩
  rcases Nat.lt_or_ge b m.size with c | c
  · unfold Mem.stackSize
    rw [h b c]
  · rw [Mem.stackSize_of_ge c]
    unfold Mem.stackSize
    cases hb : m'[b]? with
    | none => rfl
    | some o => simp [new b o c hb]

theorem preserves_of_get {W : Nat → Nat → Prop} {m m' : Mem}
    (h : ∀ b, b < m.size → m'[b]? = m[b]?) : Preserves W m m' := fun b o hb =>
  ⟨o, (h b (Array.getElem?_eq_some_iff.mp hb).1).trans hb, rfl, rfl, rfl, rfl, rfl,
    fun _ _ => rfl⟩

/-- A new object that is not a stack object. -/
theorem growing_push (W : Nat → Nat → Prop) (m : Mem) (x : Obj) (hx : x.kind ≠ .stack) :
    GrowingFrame W m (m.push x) := by
  have old : ∀ b, b < m.size → (m.push x)[b]? = m[b]? := fun b hb => by
    rw [Array.getElem?_push, ite_eq_right (by omega)]
  refine ⟨Same_of_get (by simp) old fun b o hb ho => ?_, preserves_of_get old⟩
  rw [Array.getElem?_push] at ho
  split at ho
  · cases ho
    exact hx
  · rw [Array.getElem?_eq_none hb] at ho
    cases ho

/-- The end of an object that is new since `m`. -/
theorem growing_free {W : Nat → Nat → Prop} {m m' : Mem} (G : GrowingFrame W m m') {b : Nat}
    {x : Obj} (hb : m'[b]? = some x) (hk : x.kind = .heap) (new : m.size ≤ b) :
    GrowingFrame W m (m'.set! b { x with live := false }) := by
  have lt := (Array.getElem?_eq_some_iff.mp hb).1
  have get := Stdio.getElem?_set! m' { x with live := false } lt
  refine ⟨G.same.trans ⟨by simp, fun c => ?_⟩, fun c o hc => ?_⟩
  · unfold Mem.stackSize
    rw [get]
    by_cases e : c = b
    · subst e
      rw [ite_eq_left rfl, hb]
      simp [hk]
    · rw [ite_eq_right e]
  · obtain ⟨o', h2, r⟩ := G.obj c o hc
    have := (Array.getElem?_eq_some_iff.mp hc).1
    exact ⟨o', by rw [get, ite_eq_right (by omega), h2], r⟩

/-! ## The C library -/

/-- **A change of `*bzerror` and of new objects only** is a step of the kind the contract speaks of,
and every stream holds what it held. -/
theorem stream_step {E : Env} {L : Lib} (hc : Callees E L) {e : Option (Nat × Nat)} {m m' : Mem}
    (ready : L.Ready m) (apart : ∀ b k, errBytes e b k → ¬ L.Own m b k)
    (G : GrowingFrame (Writes e m.size) m m') :
    L.Step (errBytes e) m m' ∧ L.Own m' = L.Own m ∧
      ∀ d f F, L.Holds d f F m → L.Holds d f F m' := by
  have agree : AgreeOn (L.Own m) m m' := by
    refine ⟨G.same.1, fun b i o hb ho => ?_⟩
    obtain ⟨o', h2, l2, w2, k2, s2, a2, e2⟩ := G.obj b o hb
    refine ⟨o', h2, ⟨s2, k2, l2, w2, a2⟩, e2 i fun w => ?_⟩
    have := (Array.getElem?_eq_some_iff.mp hb).1
    rcases w with w | w
    · exact apart b i w ho
    · omega
  obtain ⟨r, own, holds, std⟩ := hc.frame ready agree
  refine ⟨⟨r, G.same.1, fun b i o hb _ => ?_, fun b i ho => Or.inl (own ▸ ho), G.same, std⟩, own,
    holds⟩
  obtain ⟨o', h2, l2, w2, k2, s2, a2, e2⟩ := G.obj b o hb
  refine ⟨o', h2, ⟨s2, k2, l2, w2, a2⟩, fun nw => e2 i fun w => ?_⟩
  have := (Array.getElem?_eq_some_iff.mp hb).1
  rcases w with w | w
  · exact nw w
  · omega

/-- What a call of the C library that writes nothing of the caller's leaves of a range outside the
footprint. -/
theorem step_at {L : Lib} {m m' : Mem} (h : L.Step Region.none m m') {b o : Nat} {bs : List Byte}
    (ha : At m b o bs) (hne : 0 < bs.length)
    (own : ∀ k, o ≤ k → k < o + bs.length → ¬ L.Own m b k) :
    At m' b o bs := by
  obtain ⟨x, hx, hs, he⟩ := ha
  obtain ⟨y, hy, sh, -⟩ := h.keeps b o x hx (own o (Nat.le_refl _) (by omega))
  refine ⟨y, hy, by rw [sh.size]; exact hs, fun k hk => ?_⟩
  obtain ⟨z, hz, -, e⟩ := h.keeps b (o + k) x hx (own _ (by omega) (by omega))
  rw [hy, Option.some.injEq] at hz
  subst hz
  exact (e id).trans (he k hk)

theorem step_reg {L : Lib} {m m' : Mem} (h : L.Step Region.none m m') {b o n : Nat}
    (hr : Reg m b o n) (hn : 0 < n) (own : ∀ k, o ≤ k → k < o + n → ¬ L.Own m b k) :
    Reg m' b o n := by
  obtain ⟨x, hx, hl, hw, hs⟩ := hr
  obtain ⟨y, hy, sh, -⟩ := h.keeps b o x hx (own o (Nat.le_refl _) (by omega))
  exact ⟨y, hy, sh.live.trans hl, sh.writable.trans hw, by rw [sh.size]; exact hs⟩

/-! ## The initializer -/

theorem readPtr_of_at {m : Mem} {b s i : Nat} {p : Ptr} (h : At m b (s + i) (encodePtr p)) :
    readPtr m ⟨b, s⟩ i = some p := by
  obtain ⟨x, hx, _, hr⟩ := h.bytes
  rw [encodePtr_length] at hr
  simp only [readPtr, hx, Option.bind_some, hr]
  simp [encodePtr, decodePtr, List.range_succ]

theorem putList_frame {W : Nat → Nat → Prop} (l : List (Nat × Nat × List Byte)) : ∀ (m : Mem),
    (∀ p ∈ l, ∀ k, p.2.1 ≤ k → k < p.2.1 + p.2.2.length → W p.1 k) → Frame W m (putList l m) := by
  induction l with
  | nil => exact fun m _ => Frame.refl _ m
  | cons p l ih =>
    intro m h
    exact ((frame_put m p.1 p.2.1 p.2.2).mono fun b k c => by
      obtain ⟨rfl, c1, c2⟩ := c
      exact h p (List.mem_cons_self ..) k c1 c2).trans
        (ih _ fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- `BZ2_bzDecompressInit` writes the `DState` and the stream up to `bzalloc`. -/
theorem initialized_writes (m : Mem) (s d : Address) (v : BitVec 32) (small : Bool) :
    Frame (fun b k => Bytes d.block d.offset 64144 b k ∨ Bytes s.block s.offset 56 b k) m
      (initialized m s d v (initialState small)) := by
  rw [BZ2_decompress.initialized_eq]
  refine putList_frame _ m fun p hp k h1 h2 => ?_
  simp only [initWrites, List.mem_cons, List.not_mem_nil, or_false] at hp
  unfold Bytes
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  all_goals
    dsimp only at h1 h2 ⊢
    simp only [encodePtr_length, encode_length] at h2
    first
      | exact Or.inl ⟨rfl, by omega, by omega⟩
      | exact Or.inr ⟨rfl, by omega, by omega⟩

end Bzip2.Bridge.Fn.BZ2_bzReadOpen
