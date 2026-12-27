import fn.BZ2_compressBlock.State
import fn.bsPutUChar.Spec
import fn.bsPutUInt32.Proof
import fn.bsFinishWrite.Spec
import Bzip2.Bridge.Proofs.Stack

/-! # The writer calls of `BZ2_compressBlock`

The header, the block's magic, CRC and pointer, and the trailer are written by calls of
`bsPutUChar`, `bsPutUInt32` and `bsW` (`compress.c:624-627`, `632-650`, `659-662`). Each theorem
here is one call from a memory that holds the bit writer `w` (`At`): it returns, the memory then
holds the Oracle's next writer, and `Wrote` says what it left alone.

`bsPutUInt32` has no `Spec` of its own yet. `PutUInt32` is what is assumed of it here, and
`putUInt32_entry` proves it of the lifted function from `bsPutUInt32.run_chain`.
-/

namespace Bzip2.Bridge.Fn.BZ2_compressBlock

open Bzip2.Bridge
open Bzip2.Oracle.Stream.Compress (State)
open Bzip2.Oracle.BitIO (BitWriter)
open Bzip2.Proofs.Compress.Writer (WF view Writes)

/-- `s->numZ` is `n`, a non-negative `Int32`. -/
def Count (L : Layout) (a : Array Byte) (n : Nat) : Prop :=
  n < 2 ^ 31 ∧ readBytes a (L.state.offset + 116) 4 = encode 32 (BitVec.ofNat 32 n)

theorem Count.unique {L : Layout} {a : Array Byte} {n n' : Nat} (h : Count L a n)
    (h' : Count L a n') : n = n' := by
  have e := congrArg (decode 32) (h.2.symm.trans h'.2)
  rw [bsW.decode_encode32, bsW.decode_encode32] at e
  have := congrArg BitVec.toNat (Option.some.inj e)
  have h1 := h.1
  have h2 := h'.1
  simp only [BitVec.toNat_ofNat] at this
  omega

/-- `numZ` only grows, and the bytes of `arr2` from the new `zbits[numZ]` on are as they were. -/
def Tail (L : Layout) (s : State) (m m' : Mem) : Prop :=
  ∀ os ob n, m[L.state.block]? = some os → m[L.arr2.block]? = some ob → Count L os.bytes n →
    ∃ os' ob' n', m'[L.state.block]? = some os' ∧ m'[L.arr2.block]? = some ob' ∧
      Count L os'.bytes n' ∧ n ≤ n' ∧ ∀ i, L.z s + n' ≤ i → ob'.bytes[i]! = ob.bytes[i]!

theorem Tail.trans {L : Layout} {s : State} {m m1 m2 : Mem} (h : Tail L s m m1)
    (h' : Tail L s m1 m2) : Tail L s m m2 := by
  intro os ob n e1 e2 c
  obtain ⟨os1, ob1, n1, f1, f2, c1, l1, k1⟩ := h os ob n e1 e2 c
  obtain ⟨os2, ob2, n2, g1, g2, c2, l2, k2⟩ := h' os1 ob1 n1 f1 f2 c1
  exact ⟨os2, ob2, n2, g1, g2, c2, l1.trans l2,
    fun i hi => (k2 i hi).trans (k1 i (by omega))⟩

/-- What writing bits leaves alone: every object but the state and `arr2`, in the state every
byte but those of `numZ`, `bsBuff` and `bsLive`, and in `arr2` every byte before `zbits` and from
the new `zbits[numZ]` on. -/
structure Wrote (L : Layout) (s : State) (m m' : Mem) : Prop where
  size : m'.size = m.size
  other : ∀ b, b ≠ L.state.block → b ≠ L.arr2.block → m'[b]? = m[b]?
  state : ∀ o, m[L.state.block]? = some o → ∃ a : Array Byte,
    m'[L.state.block]? = some { o with bytes := a } ∧ a.size = o.bytes.size ∧
    ∀ i, ¬ (L.state.offset + 116 ≤ i ∧ i < L.state.offset + 120) →
      ¬ (L.state.offset + 640 ≤ i ∧ i < L.state.offset + 648) → a[i]! = o.bytes[i]!
  block : ∀ o, m[L.arr2.block]? = some o → ∃ a : Array Byte,
    m'[L.arr2.block]? = some { o with bytes := a } ∧ a.size = o.bytes.size ∧
    ∀ i < L.z s, a[i]! = o.bytes[i]!
  tail : Tail L s m m'

theorem Wrote.trans {L : Layout} {s : State} {m m1 m2 : Mem} (h : Wrote L s m m1)
    (h' : Wrote L s m1 m2) : Wrote L s m m2 where
  size := h'.size.trans h.size
  other b h1 h2 := (h'.other b h1 h2).trans (h.other b h1 h2)
  state o ho := by
    obtain ⟨a, ha, hs, hk⟩ := h.state o ho
    obtain ⟨a', ha', hs', hk'⟩ := h'.state _ ha
    exact ⟨a', ha', hs'.trans hs, fun i h1 h2 => (hk' i h1 h2).trans (hk i h1 h2)⟩
  block o ho := by
    obtain ⟨a, ha, hs, hk⟩ := h.block o ho
    obtain ⟨a', ha', hs', hk'⟩ := h'.block _ ha
    exact ⟨a', ha', hs'.trans hs, fun i hi => (hk' i hi).trans (hk i hi)⟩
  tail := h.tail.trans h'.tail

theorem Wrote.refl (L : Layout) (s : State) (m : Mem) : Wrote L s m m where
  size := rfl
  other _ _ _ := rfl
  state o ho := ⟨o.bytes, ho, rfl, fun _ _ _ => rfl⟩
  block o ho := ⟨o.bytes, ho, rfl, fun _ _ => rfl⟩
  tail os ob n e1 e2 c := ⟨os, ob, n, e1, e2, c, le_rfl, fun _ _ => rfl⟩

/-- An update of the bytes of one object keeps the live stack objects. -/
theorem same_of_bytes {m m' : Mem} (hsz : m.size ≤ m'.size)
    (hold : ∀ (b : Nat) (o : Obj), m[b]? = some o → ∃ a : Array Byte, m'[b]? = some { o with bytes := a } ∧
      a.size = o.bytes.size)
    (hnew : ∀ b, m.size ≤ b → Mem.stackSize m' b = none) : Mem.Same m m' := by
  refine ⟨hsz, fun b => ?_⟩
  by_cases hb : b < m.size
  · obtain ⟨a, ha, hs⟩ := hold b m[b] (Array.getElem?_eq_getElem hb)
    unfold Mem.stackSize
    rw [ha, Array.getElem?_eq_getElem hb]
    simp only [hs]
  · rw [hnew b (by omega), Mem.stackSize_of_ge (by omega)]

theorem Wrote.old {L : Layout} {s : State} {m m' : Mem} (h : Wrote L s m m') (b : Nat) (o : Obj)
    (ho : m[b]? = some o) :
    ∃ a : Array Byte, m'[b]? = some { o with bytes := a } ∧ a.size = o.bytes.size := by
  by_cases h1 : b = L.state.block
  · subst h1
    obtain ⟨a, ha, hs, -⟩ := h.state o ho
    exact ⟨a, ha, hs⟩
  · by_cases h2 : b = L.arr2.block
    · subst h2
      obtain ⟨a, ha, hs, -⟩ := h.block o ho
      exact ⟨a, ha, hs⟩
    · exact ⟨o.bytes, (h.other b h1 h2).trans ho, rfl⟩

theorem Wrote.same {L : Layout} {s : State} {m m' : Mem} (h : Wrote L s m m') : Mem.Same m m' :=
  same_of_bytes h.size.ge h.old fun b hb => Mem.stackSize_of_ge (by rw [h.size]; exact hb)

/-- The memory holds the bit writer `w` while the block `s` is closed, with the whole bytes before
its last `k` bits in `zbits`, or none if nothing has been written yet (`k = 0`). -/
def At (E : Env) (L : Layout) (s : State) (m : Mem) (w : BitWriter) (k : Nat) : Prop :=
  StackRoom E m 5312 ∧ ∃ os ob Z buff live,
    Rep E.glob L s m os ob (.writing w Z buff live) ∧
      Z.length = if k = 0 then 0 else (w.bitLen - k) / 8

theorem At.wf {E : Env} {L : Layout} {s : State} {m : Mem} {w : BitWriter} {k : Nat}
    (h : At E L s m w k) : WF w := by
  obtain ⟨-, os, ob, Z, buff, live, r, -⟩ := h
  have x : Writing L s os.bytes ob.bytes w Z buff live := r.contents
  rw [← x.writer]
  exact bsW.wf_writer _ _ _

/-- One call that writes: it returns `void`, the memory then holds `w'`, and the rest is as
`Wrote` says. -/
def Writes1 (E : Env) (L : Layout) (s : State) (f : String) (args : List Val) (m : Mem)
    (w' : BitWriter) (k : Nat) : Prop :=
  ∃ m', (E.call f args).run m = .ok (.void, m') ∧ At E L s m' w' k ∧ Wrote L s m m'

section
variable {E : Env} {L : Layout} {s : State} {m : Mem} {os ob : Obj} {w : BitWriter}
  {Z : List UInt8} {buff : BitVec 32} {live n : Nat} {v : UInt32}

theorem wrote_after (hyp : bsW.Hyps m L.state.block L.state.offset L.arr2.block (L.z s) os ob Z
    buff live n v) :
    Wrote L s m (bsW.after m L.state.block L.state.offset L.arr2.block (L.z s) os ob Z buff
      live n v) where
  size := by simp [bsW.after]
  other b h1 h2 := bsW.after_ne h1 h2
  state o ho := by
    rw [hyp.s_obj] at ho
    cases ho
    refine ⟨_, bsW.after_sb hyp, by simp, fun i h1 h2 => ?_⟩
    by_cases hi : i < os.bytes.size
    · rw [bsW.est_get! hi, bsW.estByte, ite_neg h1, ite_neg (by omega), ite_neg (by omega)]
    · rw [getElem!_neg _ i (by simpa using hi), getElem!_neg _ i hi]
  block o ho := by
    rw [hyp.z_obj] at ho
    cases ho
    refine ⟨_, bsW.after_zb hyp, by simp, fun i h1 => ?_⟩
    by_cases hi : i < ob.bytes.size
    · rw [bsW.zbk_get! hi, bsW.zbkByte, ite_neg (by omega)]
    · rw [getElem!_neg _ i (by simpa using hi), getElem!_neg _ i hi]
  tail o1 o2 n' e1 e2 c := by
    rw [hyp.s_obj] at e1
    rw [hyp.z_obj] at e2
    cases e1
    cases e2
    have hlen : (bsW.newZ Z buff live).length = Z.length + live / 8 := by
      simp [bsW.newZ, bsW.length_topBytes]
    have hlt := hyp.numZ_lt
    have hn : n' = Z.length := c.unique ⟨by omega, hyp.numZ_bytes⟩
    refine ⟨_, _, (bsW.newZ Z buff live).length, bsW.after_sb hyp, bsW.after_zb hyp,
      ⟨by omega, bsW.readBytes_est_nz hyp.s_size⟩, by omega, fun i h1 => ?_⟩
    by_cases hi : i < ob.bytes.size
    · rw [bsW.zbk_get! hi, bsW.zbkByte, ite_neg (by omega)]
    · rw [getElem!_neg _ i (by simpa using hi), getElem!_neg _ i hi]

theorem released (Z : List UInt8) (buff buff' : BitVec 32) (live n : Nat) :
    (bsW.newZ Z buff live).length =
      ((bsW.writer (bsW.newZ Z buff live) buff' (live % 8 + n)).bitLen - n) / 8 := by
  rw [writer_length]
  omega

/-- The memory of one `bsW`, as `At`. -/
theorem at_after (r : Rep E.glob L s m os ob (.writing w Z buff live)) (h : Inv s) {last : Bool}
    (hp : view w <+: view (closingWriter s last)) (hn : 1 ≤ n) (hn' : n ≤ 25)
    (hv : v.toNat < 2 ^ n) (hs : StackRoom E m 5312) :
    let m' := bsW.after m L.state.block L.state.offset L.arr2.block (L.z s) os ob Z buff live n v
    At E L s m' (w.writeBits n v) n ∧ Wrote L s m m' := by
  intro m'
  have hyp := r.bsW_hyps h hp (by omega) (by omega) hv
  have r' := r.bsW_after h hp (n := n) (v := v) (by omega) (by omega) hv
  have hw := wrote_after hyp
  refine ⟨⟨hs.of_same hw.same, _, _, _, _, _, r', ?_⟩, hw⟩
  have x : Writing L s os.bytes ob.bytes w Z buff live := r.contents
  rw [← x.writer, ← bsW.writer_after hyp, ite_neg (by omega)]
  exact released _ _ _ _ _

/-- `bsW (s, n, v)` (`compress.c:648`, `650`). -/
theorem bsW_call (hc : bsW.Spec E (E.call "bsW")) {k : Nat} (a : At E L s m w k) (h : Inv s)
    {last : Bool} (hp : view w <+: view (closingWriter s last)) (hn : 1 ≤ n) (hn' : n ≤ 25)
    (hv : v.toNat < 2 ^ n) :
    Writes1 E L s "bsW" (bsW.callArgs L.state.block L.state.offset n v) m (w.writeBits n v) n := by
  obtain ⟨hs, os, ob, Z, buff, live, r, -⟩ := a
  have hyp := r.bsW_hyps h hp (by omega) (by omega) hv
  obtain ⟨x, m', hrun, post⟩ := hc _ m (by unfold StackRoom at *; omega)
    ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, hyp⟩
  obtain ⟨rfl, rfl⟩ := post _ _ _ _ _ _ _ _ _ _ _ rfl hyp
  exact ⟨_, hrun, at_after r h hp hn hn' hv hs⟩

/-- `bsPutUChar (s, c)` (`compress.c:624-627`, `632-634`, `659-661`). -/
theorem putUChar_call (hc : bsPutUChar.Spec E (E.call "bsPutUChar")) {k : Nat}
    (a : At E L s m w k) (h : Inv s) {last : Bool}
    (hp : view w <+: view (closingWriter s last)) (c : UInt8) :
    Writes1 E L s "bsPutUChar" (bsPutUChar.callArgs L.state.block L.state.offset c) m
      (w.writeByte c) 8 := by
  obtain ⟨hs, os, ob, Z, buff, live, r, -⟩ := a
  have hv : c.toUInt32.toNat < 2 ^ 8 := by rw [UInt8.toNat_toUInt32]; exact c.toNat_lt
  have hyp := r.bsW_hyps h hp (n := 8) (by omega) (by omega) hv
  obtain ⟨x, m', hrun, post⟩ := hc _ m (by unfold StackRoom at *; omega)
    ⟨_, _, _, _, _, _, _, _, _, _, rfl, hyp⟩
  obtain ⟨rfl, rfl⟩ := post _ _ _ _ _ _ _ _ _ _ rfl hyp
  exact ⟨_, hrun, at_after r h hp (by omega) (by omega) hv hs⟩

end

theorem prefix_byte {w : BitWriter} (hw : WF w) (c : UInt8) :
    view w <+: view (w.writeByte c) :=
  ⟨_, ((Bzip2.Proofs.Compress.Writer.writes_writeByte c) w hw).2.symm⟩

theorem prefix_bits {w : BitWriter} (hw : WF w) {n : Nat} (hn : n ≤ 32) (v : UInt32) :
    view w <+: view (w.writeBits n v) :=
  ⟨_, ((Bzip2.Proofs.Compress.Writer.writes_writeBits n hn v) w hw).2.symm⟩

theorem prefix_uint {w : BitWriter} (hw : WF w) (v : UInt32) :
    view w <+: view (Bzip2.Oracle.Compress.Stream.writeUInt32 w v) :=
  ⟨_, ((Bzip2.Proofs.Compress.Writer.writes_writeUInt32 v) w hw).2.symm⟩

theorem wf_byte {w : BitWriter} (hw : WF w) (c : UInt8) : WF (w.writeByte c) :=
  ((Bzip2.Proofs.Compress.Writer.writes_writeByte c) w hw).1

section
variable {E : Env} {L : Layout} {s : State} {m : Mem} {w : BitWriter}

/-- Two calls of `bsPutUChar` in a row. -/
theorem put2 (hc : bsPutUChar.Spec E (E.call "bsPutUChar")) {k : Nat} (a : At E L s m w k)
    (h : Inv s) {last : Bool} (c1 c2 : UInt8)
    (hp : view ((w.writeByte c1).writeByte c2) <+: view (closingWriter s last)) :
    ∃ m1 m2,
      (E.call "bsPutUChar" (bsPutUChar.callArgs L.state.block L.state.offset c1)).run m =
        .ok (.void, m1) ∧
      (E.call "bsPutUChar" (bsPutUChar.callArgs L.state.block L.state.offset c2)).run m1 =
        .ok (.void, m2) ∧
      At E L s m2 ((w.writeByte c1).writeByte c2) 8 ∧ Wrote L s m m2 := by
  have p1 := (prefix_byte (wf_byte a.wf c1) c2).trans hp
  obtain ⟨m1, r1, a1, k1⟩ := putUChar_call hc a h ((prefix_byte a.wf c1).trans p1) c1
  obtain ⟨m2, r2, a2, k2⟩ := putUChar_call hc a1 h p1 c2
  exact ⟨m1, m2, r1, r2, a2, k1.trans k2⟩

/-- Six calls of `bsPutUChar` in a row: the block's magic (`compress.c:632-634`) and the
trailer's (`compress.c:659-661`). -/
theorem put6 (hc : bsPutUChar.Spec E (E.call "bsPutUChar")) {k : Nat} (a : At E L s m w k)
    (h : Inv s) {last : Bool} (c1 c2 c3 c4 c5 c6 : UInt8)
    (hp : view (Bzip2.Oracle.Compress.Stream.writeBytes w #[c1, c2, c3, c4, c5, c6]) <+:
      view (closingWriter s last)) :
    ∃ m1 m2 m3 m4 m5 m6,
      (E.call "bsPutUChar" (bsPutUChar.callArgs L.state.block L.state.offset c1)).run m =
        .ok (.void, m1) ∧
      (E.call "bsPutUChar" (bsPutUChar.callArgs L.state.block L.state.offset c2)).run m1 =
        .ok (.void, m2) ∧
      (E.call "bsPutUChar" (bsPutUChar.callArgs L.state.block L.state.offset c3)).run m2 =
        .ok (.void, m3) ∧
      (E.call "bsPutUChar" (bsPutUChar.callArgs L.state.block L.state.offset c4)).run m3 =
        .ok (.void, m4) ∧
      (E.call "bsPutUChar" (bsPutUChar.callArgs L.state.block L.state.offset c5)).run m4 =
        .ok (.void, m5) ∧
      (E.call "bsPutUChar" (bsPutUChar.callArgs L.state.block L.state.offset c6)).run m5 =
        .ok (.void, m6) ∧
      At E L s m6 (Bzip2.Oracle.Compress.Stream.writeBytes w #[c1, c2, c3, c4, c5, c6]) 8 ∧
      Wrote L s m m6 := by
  have e : Bzip2.Oracle.Compress.Stream.writeBytes w #[c1, c2, c3, c4, c5, c6] =
      (((((w.writeByte c1).writeByte c2).writeByte c3).writeByte c4).writeByte c5).writeByte c6 := by
    simp [Bzip2.Oracle.Compress.Stream.writeBytes]
  rw [e] at hp ⊢
  have wf := a.wf
  have w2 := wf_byte (wf_byte wf c1) c2
  have w4 := wf_byte (wf_byte w2 c3) c4
  have p4 := ((prefix_byte w4 c5).trans (prefix_byte (wf_byte w4 c5) c6)).trans hp
  have p2 := ((prefix_byte w2 c3).trans (prefix_byte (wf_byte w2 c3) c4)).trans p4
  obtain ⟨m1, m2, r1, r2, a2, k2⟩ := put2 hc a h c1 c2 p2
  obtain ⟨m3, m4, r3, r4, a4, k4⟩ := put2 hc a2 h c3 c4 p4
  obtain ⟨m5, m6, r5, r6, a6, k6⟩ := put2 hc a4 h c5 c6 hp
  exact ⟨m1, m2, m3, m4, m5, m6, r1, r2, r3, r4, r5, r6, a6, (k2.trans k4).trans k6⟩

end

/-! ## `bsPutUInt32` -/

/-- What is assumed of `E.call "bsPutUInt32"`: from a writer state in which each of its four
`bsW` calls meets `bsW.Hyps` (`bsPutUInt32.Chain`), it returns `void` and leaves the memory of
those four calls. `bsPutUInt32.run_chain` proves this of the lifted function (`putUInt32_entry`);
its directory exports no `Spec`. -/
def PutUInt32 (E : Env) (call : List Val → M Val) : Prop :=
  ∀ (t : bsPutUInt32.State) (u : UInt32), StackRoom E t.m 0 → bsPutUInt32.Chain t u →
    (call [.ptr (.mem t.sb t.so), .int 32 u.toBitVec]).run t.m =
      .ok (.void, (bsPutUInt32.next (bsPutUInt32.next (bsPutUInt32.next (bsPutUInt32.next t
        (bsPutUInt32.byte u 24)) (bsPutUInt32.byte u 16)) (bsPutUInt32.byte u 8))
        (bsPutUInt32.byte u 0)).m)

/-- The lifted `bsPutUInt32` meets `PutUInt32`, with one block of fuel or more, wherever `bsW`
meets its `Spec`. -/
theorem putUInt32_entry (E : Env) (hc : bsW.Spec E (E.call "bsW")) (fuel : Nat)
    (hf : 1 ≤ fuel) : PutUInt32 E (bsPutUInt32.entry E fuel) := by
  intro t u hs h
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
  have e := bsPutUInt32.run_chain E hc t u hs h n
  simp only [bsPutUInt32.entry, Val.asPtr, Val.asInt, dite_true, pure_bind, run_bind, e, run_pure]

/-- The lifted byte of `bsPutUInt32` is the Oracle's (`writeUInt32`). -/
theorem byte_eq (u : UInt32) (k : Nat) (hk : k < 32) :
    bsPutUInt32.byte u k = (u >>> k.toUInt32).toUInt8.toUInt32 := by
  apply UInt32.toNat_inj.mp
  have h1 : k.toUInt32.toNat = k := by simp; omega
  rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, h1,
    Nat.mod_eq_of_lt hk]
  unfold bsPutUInt32.byte
  rw [UInt32.toNat_ofBitVec, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, show (255 : BitVec 64).toNat = 2 ^ 8 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  have := u.toBitVec.isLt
  rw [show u.toBitVec.toNat = u.toNat from rfl] at *
  have : u.toNat >>> k ≤ u.toNat := Nat.shiftRight_le _ _
  omega

section
variable {E : Env} {L : Layout} {s : State} {m : Mem} {w : BitWriter}

/-- The writer state `t` of `bsPutUInt32`'s proof is the one of the state relation. -/
structure InState (E : Env) (L : Layout) (s : State) (w : BitWriter) (t : bsPutUInt32.State) :
    Prop where
  sb : t.sb = L.state.block
  so : t.so = L.state.offset
  zb : t.zb = L.arr2.block
  zo : t.zo = L.z s
  rep : Rep E.glob L s t.m t.os t.oz (.writing w t.Z t.buff t.live)

theorem next_in {t : bsPutUInt32.State} {v : UInt32} (i : InState E L s w t) (h : Inv s)
    {last : Bool} (hp : view w <+: view (closingWriter s last)) (hv : v.toNat < 2 ^ 8)
    (hs : StackRoom E t.m 5312) :
    bsW.Hyps t.m t.sb t.so t.zb t.zo t.os t.oz t.Z t.buff t.live 8 v ∧
      InState E L s (w.writeBits 8 v) (bsPutUInt32.next t v) ∧
      At E L s (bsPutUInt32.next t v).m (w.writeBits 8 v) 8 ∧
      Wrote L s t.m (bsPutUInt32.next t v).m := by
  obtain ⟨m, sb, so, zb, zo, os, oz, Z, buff, live⟩ := t
  obtain ⟨h1, h2, h3, h4, r⟩ := i
  dsimp only at h1 h2 h3 h4 r hs
  subst h1 h2 h3 h4
  have a := at_after r h hp (n := 8) (by omega) (by omega) hv hs
  exact ⟨r.bsW_hyps h hp (by omega) (by omega) hv,
    ⟨rfl, rfl, rfl, rfl, r.bsW_after h hp (by omega) (by omega) hv⟩, a.1, a.2⟩

/-- `bsPutUInt32 (s, u)` (`compress.c:637`, `662`). -/
theorem putUInt32_call (hc : PutUInt32 E (E.call "bsPutUInt32")) {k : Nat}
    (a : At E L s m w k) (h : Inv s) {last : Bool} (u : UInt32)
    (hp : view (Bzip2.Oracle.Compress.Stream.writeUInt32 w u) <+: view (closingWriter s last)) :
    Writes1 E L s "bsPutUInt32" [.ptr (.mem L.state.block L.state.offset), .int 32 u.toBitVec] m
      (Bzip2.Oracle.Compress.Stream.writeUInt32 w u) 8 := by
  have hw := a.wf
  obtain ⟨hs, os, ob, Z, buff, live, r, -⟩ := a
  have hv (k : Nat) := bsPutUInt32.byte_lt u k
  have e : Bzip2.Oracle.Compress.Stream.writeUInt32 w u =
      (((w.writeBits 8 (bsPutUInt32.byte u 24)).writeBits 8 (bsPutUInt32.byte u 16)).writeBits 8
        (bsPutUInt32.byte u 8)).writeBits 8 (bsPutUInt32.byte u 0) := by
    rw [byte_eq u 24 (by omega), byte_eq u 16 (by omega), byte_eq u 8 (by omega),
      byte_eq u 0 (by omega)]
    have h0 : u >>> (0 : Nat).toUInt32 = u := by
      apply UInt32.toNat_inj.mp; simp
    rw [h0]
    rfl
  rw [e] at hp ⊢
  have wf (w : BitWriter) (hw : WF w) (v : UInt32) : WF (w.writeBits 8 v) :=
    ((Bzip2.Proofs.Compress.Writer.writes_writeBits 8 (by omega) v) w hw).1
  have w1 := wf _ hw (bsPutUInt32.byte u 24)
  have w2 := wf _ w1 (bsPutUInt32.byte u 16)
  have w3 := wf _ w2 (bsPutUInt32.byte u 8)
  have p3 := (prefix_bits w3 (n := 8) (by omega) (bsPutUInt32.byte u 0)).trans hp
  have p2 := (prefix_bits w2 (n := 8) (by omega) (bsPutUInt32.byte u 8)).trans p3
  have p1 := (prefix_bits w1 (n := 8) (by omega) (bsPutUInt32.byte u 16)).trans p2
  have p0 := (prefix_bits hw (n := 8) (by omega) (bsPutUInt32.byte u 24)).trans p1
  obtain ⟨h0, i1, a1, k1⟩ := next_in (t := ⟨m, L.state.block, L.state.offset, L.arr2.block, L.z s,
    os, ob, Z, buff, live⟩) ⟨rfl, rfl, rfl, rfl, r⟩ h p0 (hv 24) hs
  obtain ⟨h1, i2, a2, k2⟩ := next_in i1 h p1 (hv 16) a1.1
  obtain ⟨h2, i3, a3, k3⟩ := next_in i2 h p2 (hv 8) a2.1
  obtain ⟨h3, -, a4, k4⟩ := next_in i3 h p3 (hv 0) a3.1
  have hrun := hc _ u (by unfold StackRoom at *; dsimp only; omega) ⟨h0, h1, h2, h3⟩
  exact ⟨_, hrun, a4, ((k1.trans k2).trans k3).trans k4⟩

end

end Bzip2.Bridge.Fn.BZ2_compressBlock
