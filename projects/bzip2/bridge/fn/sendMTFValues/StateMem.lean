import fn.sendMTFValues.Lifted
import fn.bsW.Spec

/-!
# `sendMTFValues`: runs of blocks, what a run leaves unchanged, and the memory operations

* `Reach`: the run from one label to another, with the number of blocks it takes;
* `Unchanged W m m'`: `m'` is `m` except at the bytes `W` names, with maybe more, dead, objects
  (the stack objects of the callees);
* loads and stores of the sizes the function uses, stated with the facts a proof holds about
  memory (`Obj8`, `readBytes`), not with a particular memory term.

Nothing here is about `sendMTFValues` but the type of its labels: these lemmas belong in the
shared library (`bridge/Bzip2/Bridge/Proofs/`), which this task may not change.
-/

namespace Bzip2.Bridge.Fn.sendMTFValues

open Bzip2.Bridge

/-! ## Runs -/

/-- From label `l` in memory `m` the run goes on to label `l'` in memory `m'`, in `k` blocks. -/
def Reach (E : Env) (k : Nat) (l : Label) (m : Mem) (l' : Label) (m' : Mem) : Prop :=
  ∀ fuel, (Step.run (step E) (fuel + k) l).run m = (Step.run (step E) fuel l').run m'

theorem Reach.refl (E : Env) (l : Label) (m : Mem) : Reach E 0 l m l m := fun _ => rfl

theorem Reach.trans {E : Env} {k1 k2 : Nat} {l l1 l2 : Label} {m m1 m2 : Mem}
    (h1 : Reach E k1 l m l1 m1) (h2 : Reach E k2 l1 m1 l2 m2) : Reach E (k1 + k2) l m l2 m2 := by
  intro fuel
  rw [show fuel + (k1 + k2) = fuel + k2 + k1 by omega, h1, h2]

/-- One block. -/
theorem Reach.block {E : Env} {l l' : Label} {m m' : Mem}
    (h : (step E l).run m = .ok (.jump l', m')) : Reach E 1 l m l' m' := by
  intro fuel
  rw [run_step_succ, h]

/-! ## What a run leaves unchanged -/

/-- `m'` is `m` but for the bytes `W b i` names (byte `i` of object `b`): every object of `m` is
there with the same kind, liveness, write flag, address and size, and every byte outside `W` is as
it was. `m'` may have more objects, all dead: the stack objects of the calls that returned. -/
structure Unchanged (W : Nat → Nat → Prop) (m m' : Mem) : Prop where
  size_le : m.size ≤ m'.size
  old : ∀ b o, m[b]? = some o → ∃ bs : Array Byte, m'[b]? = some { o with bytes := bs } ∧
    bs.size = o.bytes.size ∧ ∀ i, ¬ W b i → bs[i]! = o.bytes[i]!
  new : ∀ b o, m.size ≤ b → m'[b]? = some o → o.live = false

theorem lt_of_get? {m : Mem} {b : Nat} {o : Obj} (h : m[b]? = some o) : b < m.size :=
  bsW.lt_size_of_get? h

theorem Unchanged.refl (W : Nat → Nat → Prop) (m : Mem) : Unchanged W m m where
  size_le := le_rfl
  old b o h := ⟨o.bytes, h, rfl, fun _ _ => rfl⟩
  new b o hb h := absurd (lt_of_get? h) (by omega)

theorem Unchanged.mono {W W' : Nat → Nat → Prop} {m m' : Mem} (h : Unchanged W m m')
    (hw : ∀ b i, W b i → W' b i) : Unchanged W' m m' where
  size_le := h.size_le
  old b o hb := by
    obtain ⟨bs, h1, h2, h3⟩ := h.old b o hb
    exact ⟨bs, h1, h2, fun i hi => h3 i fun hc => hi (hw _ _ hc)⟩
  new := h.new

theorem Unchanged.trans {W : Nat → Nat → Prop} {m m' m'' : Mem} (h1 : Unchanged W m m')
    (h2 : Unchanged W m' m'') : Unchanged W m m'' where
  size_le := le_trans h1.size_le h2.size_le
  old b o hb := by
    obtain ⟨bs, a1, a2, a3⟩ := h1.old b o hb
    obtain ⟨bs', b1, b2, b3⟩ := h2.old b _ a1
    exact ⟨bs', b1, b2.trans a2, fun i hi => (b3 i hi).trans (a3 i hi)⟩
  new b o hb h := by
    rcases Nat.lt_or_ge b m'.size with hlt | hge
    · have hm : m'[b]? = some m'[b] := by simp [hlt]
      have hdead := h1.new b _ hb hm
      obtain ⟨bs, a1, -, -⟩ := h2.old b _ hm
      rw [h] at a1
      cases Option.some.inj a1
      exact hdead
    · exact h2.new b o hge h

theorem Unchanged.set {W : Nat → Nat → Prop} {m : Mem} {b : Nat} {o : Obj} {bs : Array Byte}
    (h : m[b]? = some o) (hs : bs.size = o.bytes.size)
    (hb : ∀ i, ¬ W b i → bs[i]! = o.bytes[i]!) :
    Unchanged W m (m.set! b { o with bytes := bs }) where
  size_le := by simp
  old b' o' h' := by
    by_cases e : b = b'
    · subst e
      rw [h] at h'
      cases Option.some.inj h'
      exact ⟨bs, by simp [lt_of_get? h], hs, hb⟩
    · exact ⟨o'.bytes, by simpa [Array.getElem?_setIfInBounds_ne e] using h', rfl, fun _ _ => rfl⟩
  new b' o' hge h' := by
    have := lt_of_get? h'
    simp at this
    omega

/-! ## The bytes of an object -/

/-- The bytes of object `b`, none if there is no such object. -/
def bytesOf (m : Mem) (b : Nat) : Array Byte := (m[b]?.map (·.bytes)).getD #[]

theorem bytesOf_eq {m : Mem} {b : Nat} {o : Obj} (h : m[b]? = some o) : bytesOf m b = o.bytes := by
  simp [bytesOf, h]

/-- Object `b` of `m` is live and writable and has `n` bytes or more. -/
def Obj8 (m : Mem) (b n : Nat) : Prop :=
  ∃ o : Obj, m[b]? = some o ∧ o.live = true ∧ o.writable = true ∧ n ≤ o.bytes.size

theorem Obj8.size {m : Mem} {b n : Nat} (h : Obj8 m b n) : n ≤ (bytesOf m b).size := by
  obtain ⟨o, ho, -, -, hn⟩ := h
  rwa [bytesOf_eq ho]

theorem Obj8.lt {m : Mem} {b n : Nat} (h : Obj8 m b n) : b < m.size := by
  obtain ⟨o, ho, -⟩ := h
  exact lt_of_get? ho

theorem Obj8.mono {m : Mem} {b n n' : Nat} (h : Obj8 m b n) (hn : n' ≤ n) : Obj8 m b n' := by
  obtain ⟨o, ho, hl, hw, hs⟩ := h
  exact ⟨o, ho, hl, hw, le_trans hn hs⟩

theorem Unchanged.obj8 {W : Nat → Nat → Prop} {m m' : Mem} (h : Unchanged W m m') {b n : Nat}
    (ho : Obj8 m b n) : Obj8 m' b n := by
  obtain ⟨o, ho, hl, hw, hs⟩ := ho
  obtain ⟨bs, h1, h2, -⟩ := h.old b o ho
  exact ⟨_, h1, hl, hw, by simpa [h2] using hs⟩

theorem Unchanged.size_bytesOf {W : Nat → Nat → Prop} {m m' : Mem} (h : Unchanged W m m') {b : Nat}
    (hb : b < m.size) : (bytesOf m' b).size = (bytesOf m b).size := by
  have hm : m[b]? = some m[b] := by simp [hb]
  obtain ⟨bs, h1, h2, -⟩ := h.old b _ hm
  rw [bytesOf_eq h1, bytesOf_eq hm, h2]

theorem Unchanged.byte {W : Nat → Nat → Prop} {m m' : Mem} (h : Unchanged W m m') {b i : Nat}
    (hb : b < m.size) (hi : ¬ W b i) : (bytesOf m' b)[i]! = (bytesOf m b)[i]! := by
  have hm : m[b]? = some m[b] := by simp [hb]
  obtain ⟨bs, h1, -, h3⟩ := h.old b _ hm
  rw [bytesOf_eq h1, bytesOf_eq hm]
  exact h3 i hi

/-- Two arrays of one size that agree on `[o, o + n)` read the same there, in bounds or not. -/
theorem readBytes_ext {a b : Array Byte} {o n : Nat} (hs : a.size = b.size)
    (h : ∀ i, o ≤ i → i < o + n → a[i]! = b[i]!) : readBytes a o n = readBytes b o n := by
  unfold readBytes
  congr 1
  apply Array.ext
  · simp [hs]
  · intro i h1 h2
    simp only [Array.getElem_extract]
    have ha : o + i < a.size := by simp at h1; omega
    have hb : o + i < b.size := by omega
    have := h (o + i) (by omega) (by simp at h1; omega)
    rwa [getElem!_pos a _ ha, getElem!_pos b _ hb] at this

theorem Unchanged.read {W : Nat → Nat → Prop} {m m' : Mem} (h : Unchanged W m m') {b o n : Nat}
    (hb : b < m.size) (hw : ∀ i, o ≤ i → i < o + n → ¬ W b i) :
    readBytes (bytesOf m' b) o n = readBytes (bytesOf m b) o n :=
  readBytes_ext (h.size_bytesOf hb) fun i h1 h2 => h.byte hb (hw i h1 h2)

/-! ## Operations -/

theorem gep1 {m : Mem} {b n : Nat} (h : Obj8 m b n) (o d : Int) (h0 : 0 ≤ o) (h1 : o ≤ n)
    (h2 : 0 ≤ o + d) (h3 : o + d ≤ n) :
    (gep (.mem b o) [d]).run m = .ok (.mem b (o + d), m) := by
  obtain ⟨obj, ho, hl, -, hs⟩ := h
  rw [run_gep ho hl (by simp [inbounds]; omega)]
  simp

theorem gep0 {m : Mem} {b n : Nat} (h : Obj8 m b n) (o : Int) (h0 : 0 ≤ o) (h1 : o ≤ n) :
    (gep (.mem b o) []).run m = .ok (.mem b o, m) := by
  obtain ⟨obj, ho, hl, -, hs⟩ := h
  rw [run_gep ho hl (by simp [inbounds]; omega)]
  simp

/-- A load of bytes that hold `v`. -/
theorem load_enc {m : Mem} {b n : Nat} (h : Obj8 m b n) (w o align : Nat) (v : BitVec w)
    (hn : o + w / 8 ≤ n) (ha : o % align = 0) (hv : readBytes (bytesOf m b) o (w / 8) = encode w v)
    (hdec : decode w (encode w v) = some v) (hw : w % 8 = 0 := by decide) :
    (load w (.mem b o) align).run m = .ok (Bits.ofBitVec v, m) := by
  obtain ⟨obj, ho, hl, -, hs⟩ := h
  rw [bytesOf_eq ho] at hv
  refine run_load ho hl (by omega) ?_ (by omega) ?_ hw
  · exact_mod_cast le_trans hn hs
  · rw [Int.toNat_natCast, hv, hdec]

theorem decode8 (v : BitVec 8) : decode 8 (encode 8 v) = some v := by
  rw [bsW.encode8]
  simp [decode, decodeNat]

theorem decode16 (v : BitVec 16) : decode 16 (encode 16 v) = some v := by
  have : encode 16 v = [.val (v.extractLsb' 0 8), .val (v.extractLsb' 8 8)] := by
    simp [encode, List.range_succ]
  rw [this]
  simp only [decode, decodeNat, Option.map_some, Option.some.injEq]
  apply BitVec.eq_of_toNat_eq
  have := v.isLt
  simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

theorem load_32 {m : Mem} {b n : Nat} (h : Obj8 m b n) (o align : Nat) (v : BitVec 32)
    (hn : o + 4 ≤ n) (ha : o % align = 0) (hv : readBytes (bytesOf m b) o 4 = encode 32 v) :
    (load 32 (.mem b o) align).run m = .ok (Bits.ofBitVec v, m) :=
  load_enc h 32 o align v hn ha hv (bsW.decode_encode32 v)

theorem load_16 {m : Mem} {b n : Nat} (h : Obj8 m b n) (o align : Nat) (v : BitVec 16)
    (hn : o + 2 ≤ n) (ha : o % align = 0) (hv : readBytes (bytesOf m b) o 2 = encode 16 v) :
    (load 16 (.mem b o) align).run m = .ok (Bits.ofBitVec v, m) :=
  load_enc h 16 o align v hn ha hv (decode16 v)

/-- One byte of an object, as a one-byte read. -/
theorem readBytes_one {a : Array Byte} {o : Nat} (h : o < a.size) :
    readBytes a o 1 = [a[o]!] := by
  rw [bsW.readBytes_eq a o 1 (by omega)]
  simp

theorem load_8 {m : Mem} {b n : Nat} (h : Obj8 m b n) (o : Nat) (v : BitVec 8)
    (hn : o < n) (hv : (bytesOf m b)[o]! = .val v) :
    (load 8 (.mem b o) 1).run m = .ok (Bits.ofBitVec v, m) := by
  refine load_enc h 8 o 1 v (by omega) (by omega) ?_ (decode8 v)
  have := h.size
  rw [show 8 / 8 = 1 from rfl, readBytes_one (by omega), hv, bsW.encode8]

theorem load_ptr {m : Mem} {b n : Nat} (h : Obj8 m b n) (o align : Nat) (p : Ptr)
    (hn : o + 8 ≤ n) (ha : o % align = 0) (hv : readBytes (bytesOf m b) o 8 = encodePtr p) :
    (loadPtr (.mem b o) align).run m = .ok (p, m) := by
  obtain ⟨obj, ho, hl, -, hs⟩ := h
  rw [bytesOf_eq ho] at hv
  refine run_loadPtr ho hl (by omega) (by omega) (by omega) ?_
  rw [Int.toNat_natCast, hv, bsW.decodePtr_encodePtr]

theorem encode_length (w : Nat) (v : BitVec w) : (encode w v).length = w / 8 := by simp [encode]

theorem writeBytes_read (a : Array Byte) (o : Nat) (bs : List Byte) (h : o + bs.length ≤ a.size) :
    readBytes (writeBytes a o bs) o bs.length = bs := by
  apply List.ext_getElem
  · rw [readBytes_length _ _ _ (by rw [bsW.writeBytes_size]; exact h)]
  · intro i h1 h2
    have hs : o + bs.length ≤ (writeBytes a o bs).size := by rwa [bsW.writeBytes_size]
    simp only [bsW.readBytes_eq _ _ _ hs, List.getElem_map, List.getElem_range]
    rw [bsW.writeBytes_get! a o bs (o + i) (by omega), if_pos (by omega),
      show o + i - o = i by omega, getElem!_pos bs i h2]

/-- A store: it changes the `w / 8` bytes from `o` and nothing else, and they hold `v`. -/
theorem store_enc {m : Mem} {b n : Nat} (h : Obj8 m b n) (w o align : Nat) (v : BitVec w)
    (hn : o + w / 8 ≤ n) (ha : o % align = 0) :
    ∃ m', (store (Bits.ofBitVec v) (.mem b o) align).run m = .ok ((), m') ∧
      Unchanged (fun b' i => b' = b ∧ o ≤ i ∧ i < o + w / 8) m m' ∧
      readBytes (bytesOf m' b) o (w / 8) = encode w v := by
  obtain ⟨obj, ho, hl, hw, hs⟩ := h
  have hlen := encode_length w v
  refine ⟨_, run_store ho hl hw (by omega) (by exact_mod_cast le_trans hn hs) (by omega), ?_, ?_⟩
  · rw [Int.toNat_natCast]
    refine Unchanged.set ho (bsW.writeBytes_size _ _ _) fun i hi => ?_
    rcases Nat.lt_or_ge i obj.bytes.size with hlt | hge
    · rw [bsW.writeBytes_get! _ _ _ _ hlt, if_neg]
      rw [hlen]
      exact fun hc => hi ⟨rfl, hc⟩
    · rw [getElem!_neg _ _ (by rw [bsW.writeBytes_size]; omega), getElem!_neg _ _ (by omega)]
  · rw [Int.toNat_natCast,
      bytesOf_eq (o := { obj with bytes := writeBytes obj.bytes o (encode w v) })
      (by simp [lt_of_get? ho])]
    have := writeBytes_read obj.bytes o (encode w v) (by rw [hlen]; omega)
    rwa [hlen] at this

theorem store_8 {m : Mem} {b n : Nat} (h : Obj8 m b n) (o : Nat) (v : BitVec 8) (hn : o < n) :
    ∃ m', (store (Bits.ofBitVec v) (.mem b o) 1).run m = .ok ((), m') ∧
      Unchanged (fun b' i => b' = b ∧ i = o) m m' ∧ (bytesOf m' b)[o]! = .val v := by
  obtain ⟨m', h1, h2, h3⟩ := store_enc h 8 o 1 v (by omega) (by omega)
  refine ⟨m', h1, h2.mono fun _ _ ⟨e, _, _⟩ => ⟨e, by omega⟩, ?_⟩
  have hsz := (h2.obj8 h).size
  rw [show 8 / 8 = 1 from rfl, readBytes_one (by omega), bsW.encode8] at h3
  exact (List.cons.inj h3).1

/-! ## Indices and comparisons -/

theorem toInt_sext32 (j : Nat) (h : j < 2 ^ 31) :
    ((BitVec.ofNat 32 j).signExtend 64).toInt = j := by
  rw [BitVec.toInt_signExtend_of_le (by omega), bsW.toInt_ofNat32 j h]

/-- `sext i32 to i64` of a small number, as a `getelementptr` index. -/
theorem idx32 (j : Nat) (h : j < 2 ^ 31) (m : Mem) :
    (Bits.index (Bits.ofBitVec ((BitVec.ofNat 32 j).signExtend 64))).run m =
      .ok ((j : Int), m) := by
  rw [Bits.run_index, toInt_sext32 j h]

/-- `zext i16 to i64`, as a `getelementptr` index. -/
theorem idx16 (x : BitVec 16) (m : Mem) :
    (Bits.index (Bits.ofBitVec (x.setWidth 64))).run m = .ok ((x.toNat : Int), m) := by
  rw [Bits.run_index]
  congr 2
  have := x.isLt
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (by omega), if_pos (by omega)]

theorem slt_ofNat32 (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    BitVec.slt (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (a < b) := by
  rw [BitVec.slt, bsW.toInt_ofNat32 a ha, bsW.toInt_ofNat32 b hb]
  simp

/-! ## Branches on signed comparisons -/

theorem br_slt (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) (m : Mem) :
    (Bits.branch (Bits.slt (Bits.ofBitVec (BitVec.ofNat 32 a))
      (Bits.ofBitVec (BitVec.ofNat 32 b)))).run m = .ok (decide (a < b), m) := by
  rw [Bits.slt_ofBitVec, Bits.run_branch, slt_ofNat32 a b ha hb]

theorem br_sle (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) (m : Mem) :
    (Bits.branch (Bits.sle (Bits.ofBitVec (BitVec.ofNat 32 a))
      (Bits.ofBitVec (BitVec.ofNat 32 b)))).run m = .ok (decide (a ≤ b), m) := by
  rw [Bits.sle_ofBitVec, Bits.run_branch, bsW.sle_ofNat32 a b ha hb]

/-- `i + 1` in an `add nsw i32`. -/
theorem inc32 (i : Nat) (h : i + 1 < 2 ^ 31) (m : Mem) :
    (add true false (Bits.ofBitVec (BitVec.ofNat 32 i)) (Bits.ofBitVec (1 : BitVec 32))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (i + 1)), m) := by
  rw [run_add_nsw (by rw [bsW.saddOverflow_one i h]; simp), bsW.ofNat_add_one32]

end Bzip2.Bridge.Fn.sendMTFValues
