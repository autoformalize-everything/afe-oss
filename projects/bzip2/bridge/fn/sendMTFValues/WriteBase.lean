import fn.sendMTFValues.StateMap

/-!
# `sendMTFValues`, the writing section: what its loops share

* `Goes E K l m l' P`: from `(l, m)` the run reaches `l'` within `K` blocks, in a memory that
  meets `P`;
* `Out c m1 bits last m`: in `m` the bit writer has appended `bits` to the writer of the call,
  and `m` differs from `m1` only in what `bsW` writes. `last` is the width of the last `bsW`
  call, which fixes how many whole bytes have left the buffer (`live` is `last` plus less than 8);
* `Out.emit`: a call of `bsW` through `bsW.Spec`;
* the reads of the call's memory from an `Out` memory.

Nothing here names a block of `sendMTFValues`.
-/

namespace Bzip2.Bridge.Fn.sendMTFValues

open Bzip2.Bridge
open Bzip2.Oracle.BitIO
open Bzip2.Proofs.Compress.Writer (view WF writes_writeBits)
open Bzip2.Proofs.Huffman.Tables (written)

/-! ## Runs within a bound -/

/-- From label `l` in memory `m` the run reaches label `l'` within `K` blocks, in a memory that
meets `P`. -/
def Goes (E : Env) (K : Nat) (l : Label) (m : Mem) (l' : Label) (P : Mem → Prop) : Prop :=
  ∃ k ≤ K, ∃ m', Reach E k l m l' m' ∧ P m'

theorem Goes.done {E : Env} {K : Nat} {l : Label} {m : Mem} {P : Mem → Prop} (h : P m) :
    Goes E K l m l P :=
  ⟨0, Nat.zero_le _, m, Reach.refl _ _ _, h⟩

/-- One block, then the rest. -/
theorem Goes.block {E : Env} {K : Nat} {l l' l'' : Label} {m m' : Mem} {P : Mem → Prop}
    (h : (step E l).run m = .ok (.jump l', m')) (r : Goes E K l' m' l'' P) :
    Goes E (K + 1) l m l'' P := by
  obtain ⟨k, hk, m2, r, p⟩ := r
  exact ⟨1 + k, by omega, m2, (Reach.block h).trans r, p⟩

theorem Goes.trans {E : Env} {K1 K2 : Nat} {l l1 l2 : Label} {m : Mem} {P Q : Mem → Prop}
    (h1 : Goes E K1 l m l1 P) (h2 : ∀ m1, P m1 → Goes E K2 l1 m1 l2 Q) :
    Goes E (K1 + K2) l m l2 Q := by
  obtain ⟨k1, hk1, m1, r1, p⟩ := h1
  obtain ⟨k2, hk2, m2, r2, q⟩ := h2 m1 p
  exact ⟨k1 + k2, by omega, m2, r1.trans r2, q⟩

theorem Goes.mono {E : Env} {K K' : Nat} {l l' : Label} {m : Mem} {P : Mem → Prop}
    (h : Goes E K l m l' P) (hK : K ≤ K') : Goes E K' l m l' P := by
  obtain ⟨k, hk, m2, r, p⟩ := h
  exact ⟨k, le_trans hk hK, m2, r, p⟩

/-! ## The writer's state -/

/-- The bits of the writer of the call, as the section finds it. -/
def view0 (c : Call) : List Bool := view (bsW.writer c.Z c.buff c.live)

/-- In `m` the bit writer has appended `bits` to the writer of the call, the last call of `bsW`
(if `last = some n`) was one of width `n`, and `m` is `m1` but for what `bsW` writes. -/
structure Out (c : Call) (m1 : Mem) (bits : List Bool) (last : Option Nat) (m : Mem) : Prop where
  frame : Unchanged (bsWWrites c c.Z) m1 m
  writer : ∃ Z buff live, Writing m c Z buff live ∧
    view (bsW.writer Z buff live) = view0 c ++ bits ∧
    8 * Z.length + live = 8 * c.Z.length + c.live + bits.length ∧
    c.Z.length ≤ Z.length ∧ ∀ n, last = some n → n ≤ live ∧ live < n + 8

/-- What the loops need of the memory the writing of the bits starts from: the call's facts. -/
abbrev Start (E : Env) (c : Call) (st : Nat) (m1 : Mem) : Prop := AtCut E c st m1 ∧ Coded m1 c

theorem Out.start {E : Env} {c : Call} {st : Nat} {m1 : Mem} (h : Start E c st m1) :
    Out c m1 [] none m1 :=
  ⟨Unchanged.refl _ _, c.Z, c.buff, c.live, h.1.writing, by simp [view0], by simp, le_rfl,
    by simp⟩

/-- The number of live bits `bsW (s, n, v)` leaves (`compress.c:60-77`): the `live % 8` bits of
the partial byte and the `n` new ones. `call_bsW` gives only the total of bits, so this reads
`bsLive` from the memory `bsW.Spec` names. -/
private theorem call_live {E : Env} (hb : bsW.Spec E (E.call "bsW")) {c : Call} {m m' : Mem}
    {Z Z' : List UInt8} {buff buff' : BitVec 32} {live live' n v : Nat}
    (w : Writing m c Z buff live) (hs : StackRoom E m 0) (hn : 1 ≤ n) (hn' : n ≤ 24)
    (hv : v < 2 ^ n)
    (hroom : c.zo + Z.length + live / 8 ≤ (bytesOf m c.zb).size ∧ Z.length + live / 8 < 2 ^ 31)
    (hrun : (E.call "bsW" [.ptr (.mem c.sb c.so), .int 32 (BitVec.ofNat 32 n),
        .int 32 (BitVec.ofNat 32 v)]).run m = .ok (.void, m'))
    (w' : Writing m' c Z' buff' live') : live' = live % 8 + n := by
  obtain ⟨os, hos, osl, osw, ossz⟩ := w.s_obj
  obtain ⟨oz, hoz, ozl, ozw, -⟩ := w.z_obj
  obtain ⟨⟨os', hos', -, hptr, hnz, hbb, hbl⟩, ⟨oz', hoz', -, hz⟩⟩ := w.holds
  rw [hos] at hos'
  rw [hoz] at hoz'
  cases Option.some.inj hos'
  cases Option.some.inj hoz'
  have hv32 : (UInt32.ofNat v).toNat = v := by
    have : v < 2 ^ 32 := lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega))
    simp
    omega
  have h : bsW.Hyps m c.sb c.so c.zb c.zo os oz Z buff live n (UInt32.ofNat v) :=
    { s_obj := hos, s_live := osl, s_writable := osw, s_align := w.s_align
      s_size := by omega
      zbits_ptr := hptr
      z_obj := hoz, z_live := ozl, z_writable := ozw, z_ne := w.z_ne
      numZ_bytes := hnz
      z_bytes := hz
      z_room := by rw [← bytesOf_eq hoz]; exact hroom.1
      numZ_lt := hroom.2
      buff_bytes := hbb
      live_bytes := hbl
      live_le := w.live_le
      buff_low := w.buff_low
      n_pos := by omega
      n_le := by omega
      v_lt := by rw [hv32]; exact hv }
  obtain ⟨r, m2, hrun2, hpost⟩ := hb (bsW.callArgs c.sb c.so n (UInt32.ofNat v)) m hs
    ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, h⟩
  obtain ⟨rfl, rfl⟩ := hpost _ _ _ _ _ _ _ _ _ _ _ rfl h
  have e : m' = bsW.after m c.sb c.so c.zb c.zo os oz Z buff live n (UInt32.ofNat v) := by
    have := hrun.symm.trans hrun2
    simpa using this
  obtain ⟨⟨o1, ho1, -, -, -, -, h1⟩, -⟩ := w'.holds
  obtain ⟨⟨o2, ho2, -, -, -, -, h2⟩, -⟩ := bsW.holds_after h
  rw [← e] at ho2
  rw [ho1] at ho2
  cases Option.some.inj ho2
  have he := congrArg (decode 32) (h1.symm.trans h2)
  rw [bsW.decode_encode32, bsW.decode_encode32, Option.some.injEq] at he
  have := congrArg BitVec.toNat he
  have := w'.live_le
  have := w.live_le
  simp only [BitVec.toNat_ofNat] at *
  omega

/-- **A call of `bsW`** (`compress.c:71-78`) from an `Out` memory: it appends the `n` bits of
`v`. -/
theorem Out.emit {E : Env} (hb : bsW.Spec E (E.call "bsW")) {c : Call} {st : Nat} {m1 m : Mem}
    (h : Start E c st m1) {bits : List Bool} {last : Option Nat} (o : Out c m1 bits last m)
    (n v : Nat) (hn : 1 ≤ n) (hn' : n ≤ 24) (hv : v < 2 ^ n)
    (hbound : bits.length ≤ writeBound c) :
    ∃ m', (E.call "bsW" [.ptr (.mem c.sb c.so), .int 32 (BitVec.ofNat 32 n),
        .int 32 (BitVec.ofNat 32 v)]).run m = .ok (.void, m') ∧
      Out c m1 (bits ++ written n v) (some n) m' := by
  obtain ⟨u, Z, buff, live, w, hview, hcount, hlen, -⟩ := o
  have hs : StackRoom E m 0 := by
    have := u.stackRoom h.1.stack
    unfold StackRoom at *
    omega
  have hroom := h.1.room.at_call (Z' := Z) (live' := live) (by omega)
  rw [← u.size_bytesOf h.1.hyps.z_obj.lt] at hroom
  obtain ⟨m', Z', buff', live', hrun, w', u', hw, hc', hZ⟩ :=
    call_bsW E hb c m Z buff live w hs n v hn hn' hv hroom
  have hv32 : (UInt32.ofNat v).toNat = v := by
    have : v < 2 ^ 32 := lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega))
    simp
    omega
  have hview' : view (bsW.writer Z' buff' live') = view0 c ++ (bits ++ written n v) := by
    rw [hw, (writes_writeBits n (by omega) (UInt32.ofNat v) _ (bsW.wf_writer Z buff live)).2,
      hview, hv32, List.append_assoc]
  have hlen' : (written n v).length = n := by simp [written]
  have hlive : n ≤ live' ∧ live' < n + 8 := by
    have h1 := w'.live_le
    have := call_live hb w hs hn hn' hv hroom hrun w'
    have := w.live_le
    omega
  refine ⟨m', hrun, u.trans (u'.mono ?_), Z', buff', live', w', hview', ?_, le_trans hlen hZ, ?_⟩
  · rintro b i (x | x | ⟨x, y⟩)
    · exact Or.inl x
    · exact Or.inr (Or.inl x)
    · exact Or.inr (Or.inr ⟨x, by omega⟩)
  · rw [List.length_append, hlen']
    omega
  · rintro k ⟨rfl⟩
    exact hlive

/-! ## Reading an `Out` memory -/

/-- Byte `i` of the struct is none of the writer's fields. -/
def NotWriter (c : Call) (i : Nat) : Prop :=
  ¬ (c.so + 116 ≤ i ∧ i < c.so + 120) ∧ ¬ (c.so + 640 ≤ i ∧ i < c.so + 648)

section
variable {E : Env} {c : Call} {st : Nat} {m1 m : Mem} {bits : List Bool} {last : Option Nat}

theorem Out.s_obj (o : Out c m1 bits last m) : Obj8 m c.sb (c.so + 55768) := by
  obtain ⟨-, Z, buff, live, w, -⟩ := o
  exact w.s_obj

theorem Out.s_byte (h : Start E c st m1) (o : Out c m1 bits last m) {i : Nat}
    (hi : NotWriter c i) : (bytesOf m c.sb)[i]! = (bytesOf m1 c.sb)[i]! := by
  refine o.frame.byte h.1.hyps.s_obj.lt ?_
  have := h.1.hyps.z_ne
  unfold NotWriter at hi
  unfold bsWWrites InField
  omega

theorem Out.s_read (h : Start E c st m1) (o : Out c m1 bits last m) {off n : Nat}
    (hi : ∀ i, off ≤ i → i < off + n → NotWriter c i) :
    readBytes (bytesOf m c.sb) off n = readBytes (bytesOf m1 c.sb) off n := by
  refine o.frame.read h.1.hyps.s_obj.lt fun i h1 h2 => ?_
  have := h.1.hyps.z_ne
  have := hi i h1 h2
  unfold NotWriter at this
  unfold bsWWrites InField
  omega

theorem Out.v_obj (h : Start E c st m1) (o : Out c m1 bits last m) :
    Obj8 m c.vb (c.vo + 2 * c.nMTF) :=
  o.frame.obj8 h.1.hyps.v_obj

theorem Out.mtfv (h : Start E c st m1) (o : Out c m1 bits last m) {i : Nat} (hi : i < c.nMTF) :
    readBytes (bytesOf m c.vb) (c.vo + 2 * i) 2 = encode 16 (c.mtfv[i]!).toBitVec := by
  rw [o.frame.read h.1.hyps.v_obj.lt fun j _ _ => ?_]
  · exact h.1.hyps.mtfv_bytes i hi
  have := h.1.hyps.v_ne
  have := h.1.hyps.vz_ne
  unfold bsWWrites InField
  omega

/-- The stack objects are not written by `bsW`. -/
theorem Out.stack_byte (h : Start E c st m1) (o : Out c m1 bits last m) {b i : Nat}
    (hb : st ≤ b) (hm : b < m1.size) : (bytesOf m b)[i]! = (bytesOf m1 b)[i]! := by
  refine o.frame.byte hm ?_
  have := h.1.locals.s_lt
  have := h.1.locals.z_lt
  unfold bsWWrites InField
  omega

/-- `numZ` is some word, which the messages' code loads (`compress.c:518`, `529`, `546`). -/
theorem Out.numZ (o : Out c m1 bits last m) :
    ∃ x : BitVec 32, (load 32 (.mem c.sb (c.so + 116 : Nat)) 4).run m =
      .ok (Bits.ofBitVec x, m) := by
  obtain ⟨-, Z, buff, live, w, -⟩ := o
  obtain ⟨⟨os, ho, -, -, hnz, -⟩, -⟩ := w.holds
  refine ⟨_, load_32 w.s_obj (c.so + 116) 4 (BitVec.ofNat 32 Z.length) (by omega)
    (by have := w.s_align; omega) ?_⟩
  rw [bytesOf_eq ho]
  exact hnz

theorem Out.verbosity (h : Start E c st m1) (o : Out c m1 bits last m) :
    (load 32 (.mem c.sb (c.so + 656 : Nat)) 8).run m = .ok (Bits.ofBitVec c.verbosity, m) := by
  refine load_32 o.s_obj (c.so + 656) 8 _ (by omega) (by have := h.1.hyps.s_align; omega) ?_
  rw [o.s_read h fun i _ _ => by unfold NotWriter; omega]
  exact h.1.hyps.verbosity_word

theorem Out.nMTF (h : Start E c st m1) (o : Out c m1 bits last m) :
    (load 32 (.mem c.sb (c.so + 668 : Nat)) 4).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 c.nMTF), m) := by
  refine load_32 o.s_obj (c.so + 668) 4 _ (by omega) (by have := h.1.hyps.s_align; omega) ?_
  rw [o.s_read h fun i _ _ => by unfold NotWriter; omega]
  exact h.1.hyps.nMTF_word

end

/-! ## Operations on small numbers -/

/-- A `getelementptr` within an object. -/
theorem gepn {m : Mem} {b n : Nat} (h : Obj8 m b n) (o o' : Nat) (d : Int)
    (e : (o : Int) + d = o') (h0 : 0 ≤ d) (h1 : o' ≤ n) :
    (gep (.mem b o) [d]).run m = .ok (.mem b o', m) := by
  rw [gep1 h _ _ (by omega) (by omega) (by omega) (by omega), e]

theorem addn (a b : Nat) (h : a + b < 2 ^ 31) (m : Mem) :
    (add true false (Bits.ofBitVec (BitVec.ofNat 32 a))
      (Bits.ofBitVec (BitVec.ofNat 32 b))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (a + b)), m) := by
  rw [run_add_nsw (by rw [bsW.saddOverflow_ofNat32 a b h]; simp), bsW.ofNat_add32]

theorem setWidth32_byte (v : Nat) (h : v < 256) :
    (BitVec.ofNat 8 v).setWidth 32 = BitVec.ofNat 32 v := by
  apply BitVec.eq_of_toNat_eq
  simp
  omega

/-- `zext i8 to i64`, as a `getelementptr` index. -/
theorem idx8 (v : Nat) (h : v < 256) (m : Mem) :
    (Bits.index (Bits.ofBitVec ((BitVec.ofNat 8 v).setWidth 64))).run m = .ok ((v : Int), m) := by
  have e : (BitVec.ofNat 8 v).setWidth 64 = BitVec.ofNat 64 v := by
    apply BitVec.eq_of_toNat_eq
    simp
    omega
  rw [e, Bits.run_index, BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]

end Bzip2.Bridge.Fn.sendMTFValues
