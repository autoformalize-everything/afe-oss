import fn.BZ2_hbCreateDecodeTables.Spec
import Bzip2.Bridge.Proofs.Stack

/-!
# Byte-level memory facts for `BZ2_decompress`

The arm proofs touch a few bytes of one large object. `At m b o bs` says what object `b` holds from
byte `o`, `Reg m b o n` that `n` bytes from `o` are there to be read and written, and
`Frame W m m'` that `m'` differs from `m` at most on the bytes `W`. The load, store and
`getelementptr` lemmas are stated on these, so that a memory never has to be written out.

Nothing here is about bzip2: these belong in the shared library (a follow-up).
-/

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables
  (putBytes putBytes_get? writeBytes_size writeBytes_get!)

/-- Object `b` of `m` holds the bytes `bs` from byte `o` on. -/
def At (m : Mem) (b o : Nat) (bs : List Byte) : Prop :=
  ∃ obj, m[b]? = some obj ∧ o + bs.length ≤ obj.bytes.size ∧
    ∀ k, k < bs.length → obj.bytes[o + k]? = bs[k]?

/-- The `n` bytes from `o` of object `b` are in a live, writable object. -/
def Reg (m : Mem) (b o n : Nat) : Prop :=
  ∃ obj, m[b]? = some obj ∧ obj.live = true ∧ obj.writable = true ∧ o + n ≤ obj.bytes.size

/-- Old objects keep their metadata and all bytes outside `W`. -/
def Preserves (W : Nat → Nat → Prop) (m m' : Mem) : Prop :=
  ∀ b obj, m[b]? = some obj → ∃ obj', m'[b]? = some obj' ∧ obj'.live = obj.live ∧
    obj'.writable = obj.writable ∧ obj'.kind = obj.kind ∧ obj'.bytes.size = obj.bytes.size ∧
    obj'.addr = obj.addr ∧ ∀ k, ¬ W b k → obj'.bytes[k]? = obj.bytes[k]?

/-- A frame with no allocations. -/
structure Frame (W : Nat → Nat → Prop) (m m' : Mem) : Prop where
  size : m'.size = m.size
  obj : Preserves W m m'

/-- A frame through allocations. New objects are allowed, with no new live stack objects. -/
structure GrowingFrame (W : Nat → Nat → Prop) (m m' : Mem) : Prop where
  same : Mem.Same m m'
  obj : Preserves W m m'

/-- The `n` bytes from `o` of object `b`, as a set of bytes. -/
def Bytes (b o n : Nat) : Nat → Nat → Prop := fun b' k => b' = b ∧ o ≤ k ∧ k < o + n

/-- The two ranges share no byte. -/
def Disj (b o n b' o' n' : Nat) : Prop := b ≠ b' ∨ o + n ≤ o' ∨ o' + n' ≤ o

theorem Frame.refl (W : Nat → Nat → Prop) (m : Mem) : Frame W m m :=
  ⟨rfl, fun _ obj h => ⟨obj, h, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩⟩

theorem Preserves.trans {W m₁ m₂ m₃}
    (h : Preserves W m₁ m₂) (h' : Preserves W m₂ m₃) : Preserves W m₁ m₃ := by
  intro b obj hb
  obtain ⟨o₂, h2, l2, w2, k2, s2, a2, e2⟩ := h b obj hb
  obtain ⟨o₃, h3, l3, w3, k3, s3, a3, e3⟩ := h' b o₂ h2
  exact ⟨o₃, h3, l3.trans l2, w3.trans w2, k3.trans k2, s3.trans s2, a3.trans a2,
    fun k hk => (e3 k hk).trans (e2 k hk)⟩

/-- An unrelated pre-existing object survives byte for byte, including its recorded
address. This applies to both kinds of frame. -/
theorem Preserves.unchanged {W m m' b obj} (h : Preserves W m m') (hb : m[b]? = some obj)
    (outside : ∀ k, ¬ W b k) : m'[b]? = some obj := by
  obtain ⟨obj', hb', hl, hw, hk, _, ha, he⟩ := h b obj hb
  have eq : obj'.bytes = obj.bytes := Array.ext_getElem? fun k => he k (outside k)
  cases obj
  cases obj'
  simp only at eq hl hw hk ha
  subst_vars
  exact hb'

namespace Frame

theorem trans {W m₁ m₂ m₃} (h : Frame W m₁ m₂) (h' : Frame W m₂ m₃) : Frame W m₁ m₃ :=
  ⟨h'.size.trans h.size, h.obj.trans h'.obj⟩

theorem mono {W W' m m'} (h : Frame W m m') (hw : ∀ b k, W b k → W' b k) : Frame W' m m' := by
  refine ⟨h.size, fun b obj hb => ?_⟩
  obtain ⟨o', h2, l2, w2, k2, s2, a2, e2⟩ := h.obj b obj hb
  exact ⟨o', h2, l2, w2, k2, s2, a2, fun k hk => e2 k fun c => hk (hw b k c)⟩

theorem same {W m m'} (h : Frame W m m') : Mem.Same m m' := by
  refine ⟨le_of_eq h.size.symm, fun b => ?_⟩
  unfold Mem.stackSize
  cases hb : m[b]? with
  | none =>
    have : m'[b]? = none := by
      rw [Array.getElem?_eq_none_iff] at hb ⊢
      have := h.size
      omega
    rw [this]
  | some obj =>
    obtain ⟨o', h2, l2, _, k2, s2, _⟩ := h.obj b obj hb
    simp only [h2, l2, k2, s2]

theorem stackRoom {W m m' E n} (h : Frame W m m') (hr : StackRoom E m n) : StackRoom E m' n :=
  hr.of_same h.same

theorem at_ {W m m' b o bs} (h : Frame W m m') (ha : At m b o bs)
    (hd : ∀ k, o ≤ k → k < o + bs.length → ¬ W b k) : At m' b o bs := by
  obtain ⟨obj, hb, hs, he⟩ := ha
  obtain ⟨o', h2, _, _, _, s2, _, e2⟩ := h.obj b obj hb
  refine ⟨o', h2, by omega, fun k hk => ?_⟩
  rw [e2 _ (hd _ (by omega) (by omega))]
  exact he k hk

theorem reg {W m m' b o n} (h : Frame W m m') (hr : Reg m b o n) : Reg m' b o n := by
  obtain ⟨obj, hb, hl, hw, hs⟩ := hr
  obtain ⟨o', h2, l2, w2, _, s2, _⟩ := h.obj b obj hb
  exact ⟨o', h2, l2.trans hl, w2.trans hw, by omega⟩

theorem usable {W m m' p} (h : Frame W m m') (hu : Usable m p) : Usable m' p := by
  cases p with
  | mem b o =>
    obtain ⟨obj, hb, hl⟩ := hu
    obtain ⟨o', h2, l2, _⟩ := h.obj b obj hb
    exact ⟨o', h2, l2.trans hl⟩
  | null | fn => trivial
  | noprov | invalid => exact hu

theorem growing {W m m'} (h : Frame W m m') : GrowingFrame W m m' :=
  ⟨h.same, h.obj⟩

end Frame

theorem GrowingFrame.trans {W m₁ m₂ m₃} (h : GrowingFrame W m₁ m₂)
    (h' : GrowingFrame W m₂ m₃) : GrowingFrame W m₁ m₃ :=
  ⟨h.same.trans h'.same, h.obj.trans h'.obj⟩

namespace GrowingFrame

theorem mono {W W' m m'} (h : GrowingFrame W m m') (hw : ∀ b k, W b k → W' b k) :
    GrowingFrame W' m m' := by
  refine ⟨h.same, fun b obj hb => ?_⟩
  obtain ⟨o', h2, l2, w2, k2, s2, a2, e2⟩ := h.obj b obj hb
  exact ⟨o', h2, l2, w2, k2, s2, a2, fun k hk => e2 k fun c => hk (hw b k c)⟩

theorem at_ {W m m' b o bs} (h : GrowingFrame W m m') (ha : At m b o bs)
    (hd : ∀ k, o ≤ k → k < o + bs.length → ¬ W b k) : At m' b o bs := by
  obtain ⟨obj, hb, hs, he⟩ := ha
  obtain ⟨o', h2, _, _, _, s2, _, e2⟩ := h.obj b obj hb
  refine ⟨o', h2, by omega, fun k hk => ?_⟩
  rw [e2 _ (hd _ (by omega) (by omega))]
  exact he k hk

theorem reg {W m m' b o n} (h : GrowingFrame W m m') (hr : Reg m b o n) :
    Reg m' b o n := by
  obtain ⟨obj, hb, hl, hw, hs⟩ := hr
  obtain ⟨o', h2, l2, w2, _, s2, _⟩ := h.obj b obj hb
  exact ⟨o', h2, l2.trans hl, w2.trans hw, by omega⟩

theorem usable {W m m' p} (h : GrowingFrame W m m') (hu : Usable m p) :
    Usable m' p := by
  cases p with
  | mem b o =>
    obtain ⟨obj, hb, hl⟩ := hu
    obtain ⟨o', h2, l2, _⟩ := h.obj b obj hb
    exact ⟨o', h2, l2.trans hl⟩
  | null | fn => trivial
  | noprov | invalid => exact hu

end GrowingFrame

theorem frame_put (m : Mem) (b o : Nat) (bs : List Byte) :
    Frame (Bytes b o bs.length) m (putBytes m b o bs) := by
  refine ⟨by simp [putBytes], fun b' obj hb => ?_⟩
  rw [putBytes_get?, hb]
  by_cases e : b' = b
  · refine ⟨_, rfl, ?_⟩
    simp only [e, ↓reduceIte, writeBytes_size, true_and]
    intro k hk
    by_cases hks : k < obj.bytes.size
    · have h1 : k < (writeBytes obj.bytes o bs).size := by rwa [writeBytes_size]
      have := writeBytes_get! obj.bytes o bs k hks
      rw [ite_eq_right (fun c => hk ⟨rfl, c⟩), getElem!_pos (writeBytes obj.bytes o bs) k h1,
        getElem!_pos obj.bytes k hks] at this
      rw [Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem hks, this]
    · rw [Array.getElem?_eq_none (by rw [writeBytes_size]; omega),
        Array.getElem?_eq_none (by omega)]
  · exact ⟨obj, by simp [e]⟩

theorem at_put {m b o n bs} (h : Reg m b o n) (hn : bs.length ≤ n) :
    At (putBytes m b o bs) b o bs := by
  obtain ⟨obj, hb, _, _, hs⟩ := h
  refine ⟨{ obj with bytes := writeBytes obj.bytes o bs }, ?_, ?_, fun k hk => ?_⟩
  · simp [putBytes_get?, hb]
  · simp only [writeBytes_size]; omega
  · have h1 : o + k < obj.bytes.size := by omega
    have h2 : o + k < (writeBytes obj.bytes o bs).size := by rwa [writeBytes_size]
    have := writeBytes_get! obj.bytes o bs (o + k) h1
    rw [ite_eq_left (by omega), getElem!_pos (writeBytes obj.bytes o bs) (o + k) h2,
      show o + k - o = k by omega, getElem!_pos bs k hk] at this
    simp only [Array.getElem?_eq_getElem h2, List.getElem?_eq_getElem hk, this]

/-- Part of a range. -/
theorem Reg.sub {m b o n o' n'} (h : Reg m b o n) (h1 : o ≤ o') (h2 : o' + n' ≤ o + n) :
    Reg m b o' n' := by
  obtain ⟨obj, hb, hl, hw, hs⟩ := h
  exact ⟨obj, hb, hl, hw, by omega⟩

theorem At.bytes {m b o bs} (h : At m b o bs) :
    ∃ obj, m[b]? = some obj ∧ o + bs.length ≤ obj.bytes.size ∧
      readBytes obj.bytes o bs.length = bs := by
  obtain ⟨obj, hb, hs, he⟩ := h
  refine ⟨obj, hb, hs, ?_⟩
  apply List.ext_getElem?
  intro k
  by_cases hk : k < bs.length
  · rw [← he k hk]
    simp only [readBytes, Array.getElem?_toList, Array.getElem?_extract]
    rw [ite_eq_left (by omega)]
  · rw [List.getElem?_eq_none (l := bs) (by omega), List.getElem?_eq_none]
    simp only [readBytes, Array.length_toList, Array.size_extract]
    omega

/-- The bytes of a pointer slot, without decoding them. -/
def slotBytes (m : Mem) (b o : Nat) : List Byte :=
  (m[b]?.map fun obj => readBytes obj.bytes o 8).getD []

theorem At.slotBytes_eq {m b o bs} (h : At m b o bs) (len : bs.length = 8) :
    slotBytes m b o = bs := by
  obtain ⟨obj, hb, _, hr⟩ := h.bytes
  rw [len] at hr
  simp [slotBytes, hb, hr]

theorem Reg.slotBytes_at {m b o} (h : Reg m b o 8) :
    At m b o (slotBytes m b o) ∧ (slotBytes m b o).length = 8 := by
  obtain ⟨obj, hb, _, _, hs⟩ := h
  have eq : slotBytes m b o = readBytes obj.bytes o 8 := by simp [slotBytes, hb]
  have len : (slotBytes m b o).length = 8 := eq ▸ readBytes_length _ _ _ hs
  refine ⟨⟨obj, hb, by omega, fun k hk => ?_⟩, len⟩
  rw [eq]
  simp only [readBytes, Array.getElem?_toList, Array.getElem?_extract]
  rw [ite_eq_left (by omega)]

/-- Bytes that may be loaded as integers. Undefined bits are allowed. -/
def IntBytes (m : Mem) (b o n : Nat) : Prop :=
  ∀ i < n, ∃ v : Byte, At m b (o + i) [v] ∧ v.bits.isSome

theorem IntBytes.frame {m b o n W m'} (h : IntBytes m b o n) (F : GrowingFrame W m m')
    (apart : ∀ k, o ≤ k → k < o + n → ¬ W b k) : IntBytes m' b o n := by
  intro i hi
  obtain ⟨v, hv, ok⟩ := h i hi
  refine ⟨v, F.at_ hv ?_, ok⟩
  intro k lo hi'
  simp only [List.length_singleton] at hi'
  exact apart k (by omega) (by omega)

/-- An integer load from such a region succeeds, possibly with a partial mask. -/
theorem IntBytes.load8 {m b o n} (h : IntBytes m b o n) (r : Reg m b o n) {i : Nat}
    (hi : i < n) : ∃ v, (load 8 (.mem b (o + i : Nat)) 1).run m = .ok (v, m) := by
  obtain ⟨x, hx, ok⟩ := h i hi
  obtain ⟨obj, hb, hl, _, hs⟩ := r
  obtain ⟨obj', hb', _, hr⟩ := hx.bytes
  rw [hb, Option.some.injEq] at hb'
  subst obj'
  obtain ⟨⟨v, d⟩, hv⟩ := Option.isSome_iff_exists.mp ok
  have ha := run_access (o := ((o + i : Nat) : Int)) (align := 1) (n := 1) hb hl
    (by omega) (by omega) (by simp)
  rw [Int.toNat_natCast] at ha
  simp only [List.length_singleton] at hr
  refine ⟨⟨v, d, addressTag [x]⟩, run_load_bits ha ?_⟩
  change Bits.decode 8 (readBytes obj.bytes (o + i) 1) = _
  rw [hr]
  simp [Bits.decode, decodeNat2, hv]

/-! ## Operations -/

section

variable {m : Mem} {b o n k : Nat} {z : Int}

theorem run_gep1 (h : Reg m b o n) (d : Int) (h0 : 0 ≤ z) (h1 : z ≤ o + n) (h2 : 0 ≤ z + d)
    (h3 : z + d ≤ o + n) : (gep (.mem b z) [d]).run m = .ok (.mem b (z + d), m) := by
  obtain ⟨obj, hb, hl, _, hs⟩ := h
  have := run_gep (o := z) (ds := [d]) hb hl (by
    simp only [inbounds, decide_eq_true_eq, Bool.and_eq_true]
    omega)
  simpa using this

theorem run_gep0 (h : Reg m b o n) (h0 : 0 ≤ z) (h1 : z ≤ o + n) :
    (gep (.mem b z) []).run m = .ok (.mem b z, m) := by
  obtain ⟨obj, hb, hl, _, hs⟩ := h
  have := run_gep (o := z) (ds := []) hb hl (by
    simp only [inbounds, decide_eq_true_eq]
    omega)
  simpa using this

theorem run_load32 (h : Reg m b o n) {v : BitVec 32} {a : Nat} (hz : z = (k : Int))
    (hat : At m b k (encode 32 v)) (ha : k % a = 0) :
    (load 32 (.mem b z) a).run m = .ok (Bits.ofBitVec v, m) := by
  obtain ⟨obj, hb, hl, _, _⟩ := h
  obtain ⟨obj', hb', hs, hr⟩ := hat.bytes
  rw [hb, Option.some.injEq] at hb'
  subst hb' hz
  have hlen : (encode 32 v).length = 4 := by simp [encode]
  rw [hlen] at hs hr
  refine run_load hb hl (Int.natCast_nonneg _) (by omega) (by omega) ?_
  rw [Int.toNat_natCast, hr]
  exact Fn.BZ2_hbCreateDecodeTables.decode_encode32 v

theorem run_load8 (h : Reg m b o n) {v : BitVec 8} (hz : z = (k : Int))
    (hat : At m b k [.val v]) : (load 8 (.mem b z) 1).run m = .ok (Bits.ofBitVec v, m) := by
  obtain ⟨obj, hb, hl, _, _⟩ := h
  obtain ⟨obj', hb', hs, hr⟩ := hat.bytes
  rw [hb, Option.some.injEq] at hb'
  subst hb' hz
  simp only [List.length_singleton] at hs hr
  refine run_load hb hl (Int.natCast_nonneg _) (by omega) (by omega) ?_
  rw [Int.toNat_natCast, hr]
  exact Fn.BZ2_hbCreateDecodeTables.decode8_val v

theorem run_loadPtr' (h : Reg m b o n) {p : Ptr} (hz : z = (k : Int))
    (hat : At m b k (encodePtr p)) (ha : k % 8 = 0) :
    (loadPtr (.mem b z) 8).run m = .ok (p, m) := by
  obtain ⟨obj, hb, hl, _, _⟩ := h
  obtain ⟨obj', hb', hs, hr⟩ := hat.bytes
  rw [hb, Option.some.injEq] at hb'
  subst hb' hz
  have hlen : (encodePtr p).length = 8 := by simp [encodePtr]
  rw [hlen] at hs hr
  refine run_loadPtr hb hl (Int.natCast_nonneg _) (by omega) (by omega) ?_
  rw [Int.toNat_natCast, hr]
  simp [encodePtr, decodePtr, List.range_succ]

theorem run_storeBytes' (h : Reg m b o n) {bs : List Byte} {a : Nat} (hz : z = (k : Int))
    (h0 : o ≤ k) (h1 : k + bs.length ≤ o + n) (ha : k % a = 0) :
    (storeBytes bs (.mem b z) a).run m = .ok ((), putBytes m b k bs) := by
  obtain ⟨obj, hb, hl, hw, hs⟩ := h
  subst hz
  rw [run_storeBytes hb hl hw (Int.natCast_nonneg _) (by omega) (by omega), Int.toNat_natCast,
    Fn.BZ2_hbCreateDecodeTables.set!_eq_putBytes hb]

theorem run_store32 (h : Reg m b o n) {v : BitVec 32} {a : Nat} (hz : z = (k : Int))
    (h0 : o ≤ k) (h1 : k + 4 ≤ o + n) (ha : k % a = 0) :
    (store (Bits.ofBitVec v) (.mem b z) a).run m = .ok ((), putBytes m b k (encode 32 v)) := by
  unfold store
  rw [bytes_ofBitVec]
  exact run_storeBytes' h hz h0 (by simpa [encode] using h1) ha

theorem run_store8 (h : Reg m b o n) {v : BitVec 8} (hz : z = (k : Int))
    (h0 : o ≤ k) (h1 : k + 1 ≤ o + n) :
    (store (Bits.ofBitVec v) (.mem b z) 1).run m = .ok ((), putBytes m b k [.val v]) := by
  have e : encode 8 v = [.val v] := by
    simp [encode, List.range_succ]
  unfold store
  rw [bytes_ofBitVec, e]
  exact run_storeBytes' h hz h0 h1 (Nat.mod_one _)

theorem run_storePtr' (h : Reg m b o n) {p : Ptr} (hz : z = (k : Int))
    (h0 : o ≤ k) (h1 : k + 8 ≤ o + n) (ha : k % 8 = 0) :
    (storePtr p (.mem b z) 8).run m = .ok ((), putBytes m b k (encodePtr p)) := by
  unfold storePtr
  exact run_storeBytes' h hz h0 (by simpa [encodePtr] using h1) ha

end

theorem At.put {m b o bs b' o' bs'} (h : At m b o bs)
    (hd : Disj b o bs.length b' o' bs'.length) : At (putBytes m b' o' bs') b o bs :=
  (frame_put m b' o' bs').at_ h fun k h1 h2 c => by
    obtain ⟨c1, c2, c3⟩ := c
    unfold Disj at hd
    omega

theorem Reg.put {m b o n b' o' bs'} (h : Reg m b o n) : Reg (putBytes m b' o' bs') b o n :=
  (frame_put m b' o' bs').reg h

theorem enc32_length (v : BitVec 32) : (encode 32 v).length = 4 := by simp [encode]

theorem encodePtr_length (p : Ptr) : (encodePtr p).length = 8 := by simp [encodePtr]

/-- A write inside `W`, as a step of a frame. -/
theorem Frame.put {W m₀ m b o bs} (h : Frame W m₀ m) (hw : ∀ k, o ≤ k → k < o + bs.length → W b k) :
    Frame W m₀ (putBytes m b o bs) :=
  h.trans ((frame_put m b o bs).mono fun b' k c => by
    obtain ⟨rfl, c2, c3⟩ := c
    exact hw k c2 c3)

theorem At.put_eq {m m' b o bs b' o' bs'} (h : At m b o bs) (e : m' = putBytes m b' o' bs')
    (hd : Disj b o bs.length b' o' bs'.length) : At m' b o bs := e ▸ h.put hd

theorem Frame.put_eq {W m₀ m m' b o bs} (h : Frame W m₀ m) (e : m' = putBytes m b o bs)
    (hw : ∀ k, o ≤ k → k < o + bs.length → W b k) : Frame W m₀ m' := e ▸ h.put hw

theorem at_put_eq {m m' b o n bs} (e : m' = putBytes m b o bs) (h : Reg m b o n)
    (hn : bs.length ≤ n) : At m' b o bs := e ▸ at_put h hn

/-- A write, as a frame, with what it leaves. -/
theorem put_frame {m b o n} (bs : List Byte) (h : Reg m b o n) (hn : bs.length ≤ n) :
    Frame (Bytes b o bs.length) m (putBytes m b o bs) ∧ At (putBytes m b o bs) b o bs :=
  ⟨frame_put m b o bs, at_put h hn⟩

end Bzip2.Bridge.Fn.BZ2_decompress
