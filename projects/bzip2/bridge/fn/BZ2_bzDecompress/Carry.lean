import fn.BZ2_bzDecompress.BetweenState

/-!
# `BZ2_bzDecompress`: the relation between two calls reads only the decompressor's objects

`Handle.frame` (`BetweenState.lean`) carries the relation over a frame, in which every object of
the memory keeps its size and kind. A caller between two calls may do more to objects that are not
the decompressor's: C's `fread` may do anything to the C library's own (`Lib.Step` of
`Bzip2/Bridge/Stdio.lean` says nothing of an object that is the library's as a whole). Here only the
objects of the decompressor (`Object`, `Renew.lean`) have to keep theirs:

* `Carried O W m m'`: each object of `O` keeps its size, kind, address, liveness and all its bytes
  outside `W`; nothing is said of the others.
* `Handle.carry`: `Handle.frame` for `Carried`, given that `opaque` may still be used.
  `Closeable.carry` is the same for what `BZ2_bzDecompressEnd` reads.
* `Handle.congr`: the relation in a memory where the decompressor's objects are the same.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzDecompress

open Bzip2.Bridge
open Bzip2.Oracle
open Bzip2.Oracle.Stream.Decompress
open Bzip2.Bridge.Fn.BZ2_decompress (Layout Ghost PState At Reg GrowingFrame Blocks OwnedRegion
  IntBytes idx cap Nib)

/-- The objects of `O` keep all but their bytes in `W`. -/
def Carried (O : Nat → Prop) (W : Nat → Nat → Prop) (m m' : Mem) : Prop :=
  ∀ b x, O b → m[b]? = some x → ∃ x', m'[b]? = some x' ∧ x'.live = x.live ∧
    x'.writable = x.writable ∧ x'.kind = x.kind ∧ x'.bytes.size = x.bytes.size ∧
    x'.addr = x.addr ∧ ∀ k, ¬ W b k → x'.bytes[k]? = x.bytes[k]?

section
variable {O : Nat → Prop} {W : Nat → Nat → Prop} {m m' : Mem}

/-- A frame carries every object. -/
theorem Carried.of_frame (F : GrowingFrame W m m') : Carried O W m m' := fun b x _ h => F.obj b x h

theorem Carried.at_ {b o : Nat} {bs : List Byte} (C : Carried O W m m') (hb : O b)
    (h : At m b o bs) (apart : ∀ k, o ≤ k → k < o + bs.length → ¬ W b k) : At m' b o bs := by
  obtain ⟨x, hx, le, e⟩ := h
  obtain ⟨x', hx', -, -, -, sz, -, e'⟩ := C b x hb hx
  exact ⟨x', hx', by omega, fun k hk => (e' _ (apart _ (by omega) (by omega))).trans (e k hk)⟩

theorem Carried.reg {b o n : Nat} (C : Carried O W m m') (hb : O b) (h : Reg m b o n) :
    Reg m' b o n := by
  obtain ⟨x, hx, l, w, le⟩ := h
  obtain ⟨x', hx', l', w', -, sz, -⟩ := C b x hb hx
  exact ⟨x', hx', l'.trans l, w'.trans w, by omega⟩

theorem Carried.mono {O' : Nat → Prop} {W' : Nat → Nat → Prop} (C : Carried O W m m')
    (hO : ∀ b, O' b → O b) (hW : ∀ b k, W b k → W' b k) : Carried O' W' m m' := fun b x hb hx =>
  let ⟨x', h1, h2, h3, h4, h5, h6, h7⟩ := C b x (hO b hb) hx
  ⟨x', h1, h2, h3, h4, h5, h6, fun k nw => h7 k fun w => nw (hW b k w)⟩

open Classical in
/-- `m` with the objects of `O` as they are in `m'`. -/
noncomputable def graft (O : Nat → Prop) (m m' : Mem) : Mem :=
  Array.ofFn fun i : Fin m.size => if O i.val then (m'[i.val]?).getD m[i] else m[i]

/-- From `m` to the graft is a frame. -/
theorem graft_frame (C : Carried O W m m') : GrowingFrame W m (graft O m m') ∧
    ∀ b, O b → b < m.size → (graft O m m')[b]? = m'[b]? := by
  classical
  have get : ∀ b (h : b < m.size), (graft O m m')[b]? =
      some (if O b then (m'[b]?).getD m[b] else m[b]) := by
    intro b h
    unfold graft
    rw [Array.getElem?_ofFn]
    simp [h]
  have obj : BZ2_decompress.Preserves W m (graft O m m') := by
    intro b x hx
    obtain ⟨lt, ex⟩ := Array.getElem?_eq_some_iff.mp hx
    rw [get b lt]
    by_cases c : O b
    · obtain ⟨x', hx', h⟩ := C b x c hx
      exact ⟨x', by rw [ite_eq_left c, hx', Option.getD_some], h⟩
    · exact ⟨x, by rw [ite_eq_right c, ex], rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  refine ⟨⟨⟨by simp [graft], fun b => ?_⟩, obj⟩, fun b hb lt => ?_⟩
  · unfold Mem.stackSize
    rcases Nat.lt_or_ge b m.size with lt | ge
    · obtain ⟨x', hx', l, -, k, sz, -⟩ := obj b m[b] (Array.getElem?_eq_getElem lt)
      rw [hx', Array.getElem?_eq_getElem lt]
      simp only [l, k, sz]
    · rw [Array.getElem?_eq_none ge, Array.getElem?_eq_none (by simp [graft]; exact ge)]
  · obtain ⟨x', hx', -⟩ := C b m[b] hb (Array.getElem?_eq_getElem lt)
    rw [get b lt, ite_eq_left hb, hx', Option.getD_some]

end

/-! ## Memories in which the decompressor's objects are the same -/

section congr
variable {L : Layout} {g : Ghost} {p : PState} {m m' : Mem}

/-- The objects are the same. -/
def Same (L : Layout) (p : PState) (m m' : Mem) : Prop := ∀ b, Object L p b → m'[b]? = m[b]?

theorem Same.at_ (S : Same L p m m') {b o : Nat} {bs : List Byte} (hb : Object L p b)
    (h : At m b o bs) : At m' b o bs := by
  unfold At at h ⊢
  rwa [S b hb]

theorem Same.reg (S : Same L p m m') {b o n : Nat} (hb : Object L p b) (h : Reg m b o n) :
    Reg m' b o n := by
  unfold Reg at h ⊢
  rwa [S b hb]

theorem Same.owned (S : Same L p m m') {b o n : Nat} (hb : Object L p b)
    (h : OwnedRegion L.owns m b o n) : OwnedRegion L.owns m' b o n := by
  unfold OwnedRegion at h ⊢
  rwa [S b hb]

theorem Same.ints (S : Same L p m m') {b o n : Nat} (hb : Object L p b) (h : IntBytes m b o n) :
    IntBytes m' b o n := fun i hi =>
  let ⟨v, hv, ok⟩ := h i hi
  ⟨v, S.at_ hb hv, ok⟩

theorem object_s : Object L p L.sb := Or.inl rfl
theorem object_d : Object L p L.db := Or.inr (Or.inl rfl)
theorem object_tt (e : p.hasTt = true) : Object L p L.tb := Or.inr (Or.inr (Or.inl ⟨Or.inl e, rfl⟩))
theorem object_ll16 (e : p.hasLl16 = true) : Object L p L.tb :=
  Or.inr (Or.inr (Or.inl ⟨Or.inr e, rfl⟩))
theorem object_ll4 (e : p.hasLl4 = true) : Object L p L.lb := Or.inr (Or.inr (Or.inr ⟨e, rfl⟩))

theorem Closeable.congr (h : Closeable L p m) (S : Same L p m m') : Closeable L p m' :=
  { dreg := S.reg object_d h.dreg
    sreg := S.reg object_s h.sreg
    dalign := h.dalign
    salign := h.salign
    ds := h.ds
    strm := S.at_ object_d h.strm
    slot := S.at_ object_s h.slot
    tt := S.at_ object_d h.tt
    ll16 := S.at_ object_d h.ll16
    ll4 := S.at_ object_d h.ll4
    blocks :=
      { tt := fun e => S.owned (object_tt e) (h.blocks.tt e)
        ll16 := fun e => S.owned (object_ll16 e) (h.blocks.ll16 e)
        ll4 := fun e => S.owned (object_ll4 e) (h.blocks.ll4 e)
        apart := h.blocks.apart } }

theorem Base.congr (h : Base L g p m) (S : Same L p m m') (ctx : Usable m' L.context) :
    Base L g p m' :=
  { toCloseable := h.toCloseable.congr S
    talign := h.talign
    verbosity := S.at_ object_d h.verbosity
    small := S.at_ object_d h.small
    totalIn := let ⟨lo, hi, a, b⟩ := h.totalIn; ⟨lo, hi, S.at_ object_s a, S.at_ object_s b⟩
    totalOut := let ⟨lo, hi, a, b⟩ := h.totalOut; ⟨lo, hi, S.at_ object_s a, S.at_ object_s b⟩
    ttArr := fun e => ⟨S.reg (object_tt e) (h.ttArr e).reg, (h.ttArr e).d, (h.ttArr e).s⟩
    llArr := fun e => ⟨S.reg (object_ll16 e) (h.llArr e).reg, (h.llArr e).d, (h.llArr e).s⟩
    ll4Arr := fun e => ⟨S.reg (object_ll4 e) (h.ll4Arr e).reg, (h.ll4Arr e).d, (h.ll4Arr e).s⟩
    llApart := h.llApart
    heapD := h.heapD
    heapS := h.heapS
    context := ctx }

theorem Tables.congr {small : Bool} {mo o : Output.State} (h : Tables L small mo o m)
    (S : Same L p m m') (mode : p.hasTt = !small ∧ p.hasLl16 = small ∧ p.hasLl4 = small) :
    Tables L small mo o m' := by
  unfold Tables at h ⊢
  cases small with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h mode ⊢
    obtain ⟨e, tab, links⟩ := h
    exact ⟨e, fun j hj => S.at_ (object_tt mode.1) (tab j hj), links⟩
  | true =>
    simp only [↓reduceIte] at h mode ⊢
    obtain ⟨blk, q, rel, hq, hL, hnb, tab, cft, orig⟩ := h
    refine ⟨blk, q, rel, hq, hL, hnb, ?_, fun j hj => S.at_ object_d (cft j hj),
      S.at_ object_d orig⟩
    exact
      { lo := fun z hz => S.at_ (object_ll16 mode.2.1) (tab.lo z hz)
        int := S.ints (object_ll4 mode.2.2) tab.int
        hi := fun z hz =>
          let ⟨y, hy, n⟩ := tab.hi z hz
          ⟨y, S.at_ (object_ll4 mode.2.2) hy, n⟩
        lt := tab.lt }

/-- **The relation reads only the decompressor's objects.** -/
theorem Handle.congr {s : OState} (h : Handle L g s m) (S : Same L s.parser m m')
    (ctx : Usable m' L.context) : Handle L g s m' := by
  unfold Handle at h ⊢
  cases hst : s.stage with
  | parsing =>
    simp only [hst] at h ⊢
    obtain ⟨x, r⟩ := h.resume
    exact
      { base := h.base.congr S ctx
        state := S.at_ object_d h.state
        combined := h.combined
        inv := h.inv
        resume := ⟨x, ((r.input ByteArray.empty 0 0 {}).keep h.inv.toInvCommon
          (fun b o bs hb ha _ => S.at_ hb ha) (fun _ => ctx)
          (fun e => S.ints (object_ll4 (p := s.parser) e) (r.ll4Bits e))).input s.parser.inp
            s.parser.pos s.parser.inEnd s.parser.alloc⟩ }
  | output =>
    simp only [hst] at h ⊢
    obtain ⟨x, r⟩ := h.resume
    obtain ⟨mo, tab, walk⟩ := h.block
    exact
      { base := h.base.congr S ctx
        state := S.at_ object_d h.state
        combined := h.combined
        inv := h.inv
        resume := ⟨x, r.keep_blkhdr1 rfl (fun o bs ha _ _ => S.at_ object_d ha)
          (S.at_ object_d r.combinedCRC) fun e => S.ints (object_ll4 (p := s.parser) e)
            (r.ll4Bits e)⟩
        block := ⟨mo, tab.congr S h.mode, walk.keep fun q bs ha _ _ => S.at_ object_d ha⟩ }
  | idle =>
    simp only [hst] at h ⊢
    exact { base := h.base.congr S ctx, state := S.at_ object_d h.state }
  | halted status =>
    simp only [hst] at h ⊢
    exact h.congr S

end congr

/-! ## Over what is done elsewhere -/

section
variable {L : Layout} {g : Ghost} {p : PState} {m m' : Mem} {W : Nat → Nat → Prop}

/-- The decompressor's objects are in the memory. -/
theorem Closeable.lt (h : Closeable L p m) {b : Nat} (hb : Object L p b) : b < m.size := by
  rcases hb with rfl | rfl | ⟨e | e, rfl⟩ | ⟨e, rfl⟩
  · exact Reg.lt h.sreg
  · exact Reg.lt h.dreg
  · exact Reg.lt (h.blocks.tt e).reg
  · exact Reg.lt (h.blocks.ll16 e).reg
  · exact Reg.lt (h.blocks.ll4 e).reg

theorem Closeable.carry (h : Closeable L p m) (C : Carried (Object L p) W m m')
    (hW : ∀ b k, W b k → ¬ Kept L p b k) : Closeable L p m' := by
  obtain ⟨F, S⟩ := graft_frame C
  exact (h.frame F fun b k w c => hW b k w c.1).congr fun b hb => (S b hb (h.lt hb)).symm

/-- **`Handle.frame` when only the decompressor's objects are known to be carried.** -/
theorem Handle.carry {s : OState} (h : Handle L g s m) (C : Carried (Object L s.parser) W m m')
    (hW : ∀ b k, W b k → ¬ Kept L s.parser b k) (ctx : Usable m' L.context) :
    Handle L g s m' := by
  obtain ⟨F, S⟩ := graft_frame C
  exact (h.frame F hW).congr (fun b hb => (S b hb (h.closeable.lt hb)).symm) ctx

end

end Bzip2.Bridge.Fn.BZ2_bzDecompress
