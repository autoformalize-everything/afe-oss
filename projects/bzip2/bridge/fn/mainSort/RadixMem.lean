import fn.mainSort.State
import fn.mainSort.Rank

/-!
# `mainSort`: the operations on the memory of a call

Reads and writes of integer cells (`Cell`, `Words`, `Outside`), the objects of `mem`, and the
`run` lemmas of each operation the first half of `mainSort` does, specialised to `mem E m A X`:
they carry no side conditions but the bounds. Also `Reach`, a run of blocks with any fuel.

`writeBytes_size`, `writeBytes_getElem?`, `writeBytes_get!_outside`,
`readBytes_writeBytes_disjoint`, `readBytes_writeBytes_same`, `encode_length` and the `Cell`
lemmas are general and belong in the shared library (`Bzip2/Bridge/Proofs/`);
`fn/mainGtU/Mem.lean` has some of them already.
-/

namespace Bzip2.Bridge.Fn.mainSort

open Bzip2.Bridge

/-! ## Bytes -/

theorem writeBytes_size (a : Array Byte) (o : Nat) (bs : List Byte) :
    (writeBytes a o bs).size = a.size := by
  induction bs generalizing a o with
  | nil => rfl
  | cons b bs ih => simp [writeBytes, ih]

theorem writeBytes_getElem? (a : Array Byte) (o : Nat) (bs : List Byte) (i : Nat) :
    (writeBytes a o bs)[i]? =
      if o ≤ i ∧ i < o + bs.length ∧ i < a.size then bs[i - o]? else a[i]? := by
  induction bs generalizing a o with
  | nil =>
    simp only [writeBytes, List.length_nil, Nat.add_zero]
    rw [ite_eq_right (by omega)]
  | cons b bs ih =>
    simp only [writeBytes]
    rw [ih]
    simp only [Array.set!, Array.size_setIfInBounds, Array.getElem?_setIfInBounds,
      List.length_cons]
    by_cases h1 : o + 1 ≤ i ∧ i < o + 1 + bs.length ∧ i < a.size
    · rw [ite_eq_left h1, ite_eq_left (by omega), show i - o = (i - (o + 1)) + 1 by omega,
        List.getElem?_cons_succ]
    · rw [ite_eq_right h1]
      by_cases h2 : o = i
      · subst h2
        by_cases h3 : o < a.size
        · rw [ite_eq_left rfl, ite_eq_left h3, ite_eq_left (by omega)]; simp
        · rw [ite_eq_left rfl, ite_eq_right h3, ite_eq_right (by omega),
            Array.getElem?_eq_none (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

theorem writeBytes_get!_outside (a : Array Byte) (o : Nat) (bs : List Byte) (i : Nat)
    (h : i < o ∨ o + bs.length ≤ i) : (writeBytes a o bs)[i]! = a[i]! := by
  rw [getElem!_def, getElem!_def, writeBytes_getElem?, ite_eq_right (by omega)]

theorem readBytes_getElem? (a : Array Byte) (o n k : Nat) :
    (readBytes a o n)[k]? = if k < n then a[o + k]? else none := by
  simp only [readBytes, Array.getElem?_toList, Array.getElem?_extract]
  by_cases h : k < n
  · rw [ite_eq_left h]
    split
    · rfl
    · rw [Array.getElem?_eq_none (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem readBytes_writeBytes_disjoint (a : Array Byte) (o n o' : Nat) (bs : List Byte)
    (h : o + n ≤ o' ∨ o' + bs.length ≤ o) :
    readBytes (writeBytes a o' bs) o n = readBytes a o n := by
  apply List.ext_getElem?
  intro k
  rw [readBytes_getElem?, readBytes_getElem?]
  split
  · rw [writeBytes_getElem?, ite_eq_right (by omega)]
  · rfl

theorem readBytes_writeBytes_same (a : Array Byte) (o : Nat) (bs : List Byte)
    (h : o + bs.length ≤ a.size) : readBytes (writeBytes a o bs) o bs.length = bs := by
  apply List.ext_getElem?
  intro k
  rw [readBytes_getElem?]
  split
  · rw [writeBytes_getElem?, ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · rw [List.getElem?_eq_none (by omega)]

@[simp] theorem encode_length (w : Nat) (v : BitVec w) : (encode w v).length = w / 8 := by
  simp [encode]

/-! ## Cells -/

/-- `B` with the `w`-bit cell `j` from the offset `off` set to `v`. -/
def wr (w : Nat) (B : Array Byte) (off j v : Nat) : Array Byte :=
  writeBytes B (off + w / 8 * j) (encode w (BitVec.ofNat w v))

@[simp] theorem wr_size (w : Nat) (B : Array Byte) (off j v : Nat) :
    (wr w B off j v).size = B.size := writeBytes_size _ _ _

theorem cell_wr_same {w : Nat} {B : Array Byte} {off j v : Nat}
    (h : off + w / 8 * j + w / 8 ≤ B.size) : Cell w (wr w B off j v) off j v := by
  unfold Cell wr
  have := readBytes_writeBytes_same B (off + w / 8 * j) (encode w (BitVec.ofNat w v))
    (by simpa using h)
  simpa using this

theorem cell_wr_disjoint {w w' : Nat} {B : Array Byte} {off off' j j' v v' : Nat}
    (h : off + w / 8 * j + w / 8 ≤ off' + w' / 8 * j' ∨
      off' + w' / 8 * j' + w' / 8 ≤ off + w / 8 * j) :
    Cell w (wr w' B off' j' v') off j v ↔ Cell w B off j v := by
  unfold Cell wr
  rw [readBytes_writeBytes_disjoint _ _ _ _ _ (by simpa using h)]

theorem cell_wr_ne {w : Nat} {B : Array Byte} {off j j' v v' : Nat} (h : j ≠ j') :
    Cell w (wr w B off j' v') off j v ↔ Cell w B off j v := by
  apply cell_wr_disjoint
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have := Nat.mul_le_mul_left (w / 8) (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this
    exact Or.inl (by omega)
  · have := Nat.mul_le_mul_left (w / 8) (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this
    exact Or.inr (by omega)

theorem words_wr {w : Nat} {B : Array Byte} {off j v : Nat} {a : Array Nat}
    (h : Words w B off a) (hj : j < a.size) : Words w (wr w B off j v) off (a.set! j v) := by
  refine ⟨by simpa using h.1, fun k hk => ?_⟩
  have hk' : k < a.size := by simpa using hk
  rw [Bzip2.Bridge.get!_set! a j k v hk']
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl]
    apply cell_wr_same
    have := Nat.mul_le_mul_left (w / 8) (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at this
    have := h.1
    omega
  · rw [ite_eq_right hjk, cell_wr_ne (Ne.symm hjk)]
    exact h.2 k hk'

/-- A write in another region leaves an array as it is. -/
theorem words_wr_disjoint {w w' : Nat} {B : Array Byte} {off off' j v : Nat} {a : Array Nat}
    (h : Words w B off a)
    (hd : off + w / 8 * a.size ≤ off' + w' / 8 * j ∨ off' + w' / 8 * j + w' / 8 ≤ off) :
    Words w (wr w' B off' j v) off a := by
  refine ⟨by simpa using h.1, fun k hk => ?_⟩
  have := Nat.mul_le_mul_left (w / 8) (Nat.succ_le_of_lt hk)
  rw [Nat.mul_succ] at this
  rw [cell_wr_disjoint (by omega)]
  exact h.2 k hk

theorem outside_refl (B : Array Byte) (lo hi : Nat) : Outside B B lo hi :=
  ⟨rfl, fun _ _ => rfl⟩

theorem outside_wr {w : Nat} {B B0 : Array Byte} {off j v lo hi : Nat} (h : Outside B B0 lo hi)
    (h1 : lo ≤ off + w / 8 * j) (h2 : off + w / 8 * j + w / 8 ≤ hi) :
    Outside (wr w B off j v) B0 lo hi := by
  refine ⟨by simpa using h.1, fun k hk => ?_⟩
  unfold wr
  rw [writeBytes_get!_outside _ _ _ _ (by rw [encode_length]; omega)]
  exact h.2 k (by simpa using hk)

/-! ## Objects -/

theorem lt_size_of_get? {m : Mem} {b : Nat} {o : Obj} (h : m[b]? = some o) : b < m.size := by
  rcases Nat.lt_or_ge b m.size with h' | h'
  · exact h'
  · simp [Array.getElem?_eq_none h'] at h


/-- The object `b` of `mm` is live and writable and holds the bytes `B`. -/
def Has (mm : Mem) (b : Nat) (B : Array Byte) : Prop :=
  ∃ o, mm[b]? = some o ∧ o.live = true ∧ o.writable = true ∧ o.bytes = B

theorem upd_getElem? (m : Mem) (b c : Nat) (B : Array Byte) :
    (upd m b B)[c]? = if b = c then m[c]?.map (fun o => { o with bytes := B }) else m[c]? := by
  unfold upd
  rw [Array.getElem?_modify]

@[simp] theorem upd_size (m : Mem) (b : Nat) (B : Array Byte) : (upd m b B).size = m.size := by
  simp [upd]

theorem has_upd_same {mm : Mem} {b : Nat} {B0 B : Array Byte} (h : Has mm b B0) :
    Has (upd mm b B) b B := by
  obtain ⟨o, ho, hl, hw, _⟩ := h
  exact ⟨{ o with bytes := B }, by rw [upd_getElem?, ite_eq_left rfl, ho]; rfl, hl, hw, rfl⟩

theorem has_upd_ne {mm : Mem} {b c : Nat} {B C : Array Byte} (h : Has mm c C) (hne : b ≠ c) :
    Has (upd mm b B) c C := by
  obtain ⟨o, ho, hl, hw, hb⟩ := h
  exact ⟨o, by rw [upd_getElem?, ite_eq_right hne]; exact ho, hl, hw, hb⟩

theorem upd_upd (m : Mem) (b : Nat) (B B' : Array Byte) : upd (upd m b B) b B' = upd m b B' := by
  apply Array.ext_getElem?
  intro c
  simp only [upd_getElem?]
  split
  · cases m[c]? <;> rfl
  · rfl

theorem upd_comm {m : Mem} {b c : Nat} {B C : Array Byte} (h : b ≠ c) :
    upd (upd m c C) b B = upd (upd m b B) c C := by
  apply Array.ext_getElem?
  intro d
  simp only [upd_getElem?]
  by_cases h1 : b = d
  · subst h1
    simp [h.symm]
  · simp [h1]

theorem allocs_size (E : Env) (m : Mem) : (allocs E m).size = m.size + 4 := by
  simp [allocs]

theorem allocs_old (E : Env) (m : Mem) {c : Nat} (h : c < m.size) : (allocs E m)[c]? = m[c]? := by
  simp only [allocs, Array.getElem?_push, Array.size_push]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

theorem has_allocs_local (E : Env) (m : Mem) (k : Nat) (hk : k < 4) :
    Has (allocs E m) (m.size + k) (Array.replicate (if k = 1 then 256 else 1024) .undef) := by
  obtain ⟨a0, a1, a2, a3, h⟩ : ∃ a0 a1 a2 a3 : Option Nat, allocs E m =
      (((m.push ⟨Array.replicate 1024 .undef, .stack, true, true, a0⟩).push
        ⟨Array.replicate 256 .undef, .stack, true, true, a1⟩).push
        ⟨Array.replicate 1024 .undef, .stack, true, true, a2⟩).push
        ⟨Array.replicate 1024 .undef, .stack, true, true, a3⟩ := ⟨_, _, _, _, rfl⟩
  rw [h]
  unfold Has
  have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;>
    · simp only [Array.getElem?_push, Array.size_push]
      split_ifs <;> first | (exfalso; omega) | exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem has_allocs_old {E : Env} {m : Mem} {c : Nat} {o : Obj} (h : m[c]? = some o)
    (hl : o.live = true) (hw : o.writable = true) : Has (allocs E m) c o.bytes := by
  have hc : c < m.size := by
    rcases Nat.lt_or_ge c m.size with h' | h'
    · exact h'
    · simp [Array.getElem?_eq_none h'] at h
  exact ⟨o, by rw [allocs_old E m hc]; exact h, hl, hw, rfl⟩

/-! ## The memory of a call -/

/-- The sizes of the bytes during a call: those of the objects. -/
structure Sizes (O : Objs) (X : Bytes) : Prop where
  P : X.P.size = O.ptr.bytes.size
  K : X.K.size = O.block.bytes.size
  F : X.F.size = O.ftab.bytes.size
  B : X.B.size = O.budget.bytes.size
  I : X.I.size = 1024
  J : X.J.size = 256
  C : X.C.size = 1024
  D : X.D.size = 1024

section

variable {E : Env} {m : Mem} {A : Args} {O : Objs} {w : ByteArray} {wf : Nat}

/-- The call's objects are different, and different from the local arrays. -/
structure Distinct (m : Mem) (A : Args) : Prop where
  pb_bb : A.pb ≠ A.bb
  pb_fb : A.pb ≠ A.fb
  pb_kb : A.pb ≠ A.kb
  bb_fb : A.bb ≠ A.fb
  bb_kb : A.bb ≠ A.kb
  fb_kb : A.fb ≠ A.kb
  pb_lt : A.pb < m.size
  bb_lt : A.bb < m.size
  fb_lt : A.fb < m.size
  kb_lt : A.kb < m.size

theorem Hyps.distinct (h : Hyps E m A O w wf) : Distinct m A where
  pb_bb := h.pb_ne_bb
  pb_fb := h.pb_ne_fb
  pb_kb := h.pb_ne_kb
  bb_fb := h.bb_ne_fb
  bb_kb := h.bb_ne_kb
  fb_kb := h.fb_ne_kb
  pb_lt := lt_size_of_get? h.ptr_obj
  bb_lt := lt_size_of_get? h.block_obj
  fb_lt := lt_size_of_get? h.ftab_obj
  kb_lt := lt_size_of_get? h.budget_obj

/-- The eight written objects are in `mem` with the bytes `X`. -/
structure HasAll (E : Env) (m : Mem) (A : Args) (X : Bytes) : Prop where
  P : Has (mem E m A X) A.pb X.P
  K : Has (mem E m A X) A.bb X.K
  F : Has (mem E m A X) A.fb X.F
  B : Has (mem E m A X) A.kb X.B
  I : Has (mem E m A X) m.size X.I
  J : Has (mem E m A X) (m.size + 1) X.J
  C : Has (mem E m A X) (m.size + 2) X.C
  D : Has (mem E m A X) (m.size + 3) X.D

theorem has_all (h : Hyps E m A O w wf) (X : Bytes) : HasAll E m A X := by
  have d := h.distinct
  have := d.pb_bb; have := d.pb_fb; have := d.pb_kb; have := d.bb_fb; have := d.bb_kb
  have := d.fb_kb; have := d.pb_lt; have := d.bb_lt; have := d.fb_lt; have := d.kb_lt
  have hP := has_allocs_old (E := E) h.ptr_obj h.ptr_live h.ptr_writable
  have hK := has_allocs_old (E := E) h.block_obj h.block_live h.block_writable
  have hF := has_allocs_old (E := E) h.ftab_obj h.ftab_live h.ftab_writable
  have hB := has_allocs_old (E := E) h.budget_obj h.budget_live h.budget_writable
  have hI := has_allocs_local E m 0 (by omega)
  have hJ := has_allocs_local E m 1 (by omega)
  have hC := has_allocs_local E m 2 (by omega)
  have hD := has_allocs_local E m 3 (by omega)
  rw [Nat.add_zero] at hI
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals unfold mem
  · iterate 7 refine has_upd_ne ?_ (by omega)
    exact has_upd_same hP
  · iterate 6 refine has_upd_ne ?_ (by omega)
    refine has_upd_same (B0 := O.block.bytes) ?_
    exact has_upd_ne hK (by omega)
  · iterate 5 refine has_upd_ne ?_ (by omega)
    refine has_upd_same (B0 := O.ftab.bytes) ?_
    iterate 2 refine has_upd_ne ?_ (by omega)
    exact hF
  · iterate 4 refine has_upd_ne ?_ (by omega)
    refine has_upd_same (B0 := O.budget.bytes) ?_
    iterate 3 refine has_upd_ne ?_ (by omega)
    exact hB
  · iterate 3 refine has_upd_ne ?_ (by omega)
    refine has_upd_same (B0 := Array.replicate 1024 .undef) ?_
    iterate 4 refine has_upd_ne ?_ (by omega)
    exact hI
  · iterate 2 refine has_upd_ne ?_ (by omega)
    refine has_upd_same (B0 := Array.replicate 256 .undef) ?_
    iterate 5 refine has_upd_ne ?_ (by omega)
    exact hJ
  · refine has_upd_ne ?_ (by omega)
    refine has_upd_same (B0 := Array.replicate 1024 .undef) ?_
    iterate 6 refine has_upd_ne ?_ (by omega)
    exact hC
  · refine has_upd_same (B0 := Array.replicate 1024 .undef) ?_
    iterate 7 refine has_upd_ne ?_ (by omega)
    exact hD

theorem mem_P (h : Hyps E m A O w wf) (X : Bytes) (B : Array Byte) :
    upd (mem E m A X) A.pb B = mem E m A { X with P := B } := by
  have d := h.distinct
  have := d.pb_bb; have := d.pb_fb; have := d.pb_kb; have := d.pb_lt
  unfold mem
  dsimp only
  rw [upd_comm (show A.pb ≠ m.size + 3 by omega), upd_comm (show A.pb ≠ m.size + 2 by omega),
    upd_comm (show A.pb ≠ m.size + 1 by omega), upd_comm (show A.pb ≠ m.size by omega),
    upd_comm d.pb_kb, upd_comm d.pb_fb, upd_comm d.pb_bb, upd_upd]

theorem mem_K (h : Hyps E m A O w wf) (X : Bytes) (B : Array Byte) :
    upd (mem E m A X) A.bb B = mem E m A { X with K := B } := by
  have d := h.distinct
  have := d.bb_lt
  unfold mem
  dsimp only
  rw [upd_comm (show A.bb ≠ m.size + 3 by omega), upd_comm (show A.bb ≠ m.size + 2 by omega),
    upd_comm (show A.bb ≠ m.size + 1 by omega), upd_comm (show A.bb ≠ m.size by omega),
    upd_comm d.bb_kb, upd_comm d.bb_fb, upd_upd]

theorem mem_F (h : Hyps E m A O w wf) (X : Bytes) (B : Array Byte) :
    upd (mem E m A X) A.fb B = mem E m A { X with F := B } := by
  have d := h.distinct
  have := d.fb_lt
  unfold mem
  dsimp only
  rw [upd_comm (show A.fb ≠ m.size + 3 by omega), upd_comm (show A.fb ≠ m.size + 2 by omega),
    upd_comm (show A.fb ≠ m.size + 1 by omega), upd_comm (show A.fb ≠ m.size by omega),
    upd_comm d.fb_kb, upd_upd]

theorem mem_I (X : Bytes) (B : Array Byte) :
    upd (mem E m A X) m.size B = mem E m A { X with I := B } := by
  unfold mem
  dsimp only
  rw [upd_comm (show m.size ≠ m.size + 3 by omega), upd_comm (show m.size ≠ m.size + 2 by omega),
    upd_comm (show m.size ≠ m.size + 1 by omega), upd_upd]

theorem mem_J (X : Bytes) (B : Array Byte) :
    upd (mem E m A X) (m.size + 1) B = mem E m A { X with J := B } := by
  unfold mem
  dsimp only
  rw [upd_comm (show m.size + 1 ≠ m.size + 3 by omega),
    upd_comm (show m.size + 1 ≠ m.size + 2 by omega), upd_upd]

/-! ## The operations -/

theorem run_gep_has {mm : Mem} {b : Nat} {B : Array Byte} (h : Has mm b B) {o d : Int}
    (h0 : 0 ≤ o) (h1 : o ≤ B.size) (h2 : 0 ≤ o + d) (h3 : o + d ≤ B.size) :
    (gep (.mem b o) [d]).run mm = .ok (.mem b (o + d), mm) := by
  obtain ⟨obj, ho, hl, _, rfl⟩ := h
  rw [run_gep ho hl (by simp [inbounds]; omega)]
  simp

theorem run_load_cell {w : Nat} {mm : Mem} {b : Nat} {B : Array Byte} (h : Has mm b B)
    {off j v : Nat} {o : Int} {align : Nat} (hc : Cell w B off j v)
    (hn : off + w / 8 * j + w / 8 ≤ B.size) (ho : o = ((off + w / 8 * j : Nat) : Int))
    (ha : o % align = 0) (hw : w % 8 = 0 := by decide) :
    (load w (.mem b o) align).run mm = .ok (Bits.ofBitVec (BitVec.ofNat w v), mm) := by
  obtain ⟨obj, ho', hl, _, rfl⟩ := h
  subst ho
  apply run_load ho' hl (by omega) (by omega) ha _ hw
  rw [Int.toNat_natCast, hc]
  have : ∀ x : BitVec w, decode w (encode w x) = some x := by
    intro x
    have key : ∀ k, decodeNat ((List.range k).map fun i => Byte.val (x.extractLsb' (8 * i) 8)) =
        some (x.toNat % 2 ^ (8 * k)) := by
      have : ∀ (k s : Nat), decodeNat ((List.range' s k).map
          fun i => Byte.val (x.extractLsb' (8 * i) 8)) =
            some (x.toNat / 2 ^ (8 * s) % 2 ^ (8 * k)) := by
        intro k
        induction k with
        | zero => intro s; simp [decodeNat, Nat.mod_one]
        | succ k ih =>
          intro s
          simp only [List.range'_succ, List.map_cons, decodeNat, ih, Option.map_some,
            BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
          congr 1
          rw [show 8 * (s + 1) = 8 * s + 8 by omega, show 8 * (k + 1) = 8 + 8 * k by omega,
            Nat.pow_add 2 8 (8 * k), Nat.pow_add 2 (8 * s) 8, ← Nat.div_div_eq_div_mul,
            Nat.mod_mul]
      intro k
      rw [List.range_eq_range', this]
      simp
    unfold decode encode
    rw [key, Option.map_some]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, show 8 * (w / 8) = w by omega, Nat.mod_mod,
      Nat.mod_eq_of_lt x.isLt]
  exact this _

theorem set!_eq_upd {mm : Mem} {b : Nat} {obj : Obj} (h : mm[b]? = some obj) (B : Array Byte) :
    mm.set! b { obj with bytes := B } = upd mm b B := by
  have hb : b < mm.size := lt_size_of_get? h
  apply Array.ext_getElem?
  intro c
  rw [upd_getElem?]
  simp only [Array.set!, Array.getElem?_setIfInBounds]
  by_cases hbc : b = c
  · subst hbc
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left hb, h]
    rfl
  · rw [ite_eq_right hbc, ite_eq_right hbc]

theorem run_store_cell {w : Nat} {mm : Mem} {b : Nat} {B : Array Byte} (h : Has mm b B)
    {off j v : Nat} {o : Int} {align : Nat}
    (hn : off + w / 8 * j + w / 8 ≤ B.size) (ho : o = ((off + w / 8 * j : Nat) : Int))
    (ha : o % align = 0) :
    (store (Bits.ofBitVec (BitVec.ofNat w v)) (.mem b o) align).run mm =
      .ok ((), upd mm b (wr w B off j v)) := by
  obtain ⟨obj, ho', hl, hwr, rfl⟩ := h
  subst ho
  rw [run_store ho' hl hwr (by omega) (by omega) ha, Int.toNat_natCast, set!_eq_upd ho']
  rfl

/-! ### `ftab` -/

theorem gep_F (h : Hyps E m A O w wf) {X : Bytes} (hs : Sizes O X) (j : Nat) (hj : j ≤ 65537) :
    (gep (.mem A.fb 0) [(j : Int) * 4]).run (mem E m A X) =
      .ok (.mem A.fb ((4 * j : Nat) : Int), mem E m A X) := by
  have := h.ftab_size; have := hs.F
  rw [run_gep_has (has_all h X).F (by omega) (by omega) (by omega) (by omega)]
  congr 3
  omega

theorem load_F (h : Hyps E m A O w wf) {X : Bytes} (hs : Sizes O X) (j v : Nat) (hj : j < 65537)
    (hc : Cell 32 X.F 0 j v) :
    (load 32 (.mem A.fb ((4 * j : Nat) : Int)) 4).run (mem E m A X) =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 v), mem E m A X) := by
  have := h.ftab_size; have := hs.F
  exact run_load_cell (has_all h X).F hc (by omega) (by omega) (by omega)

theorem store_F (h : Hyps E m A O w wf) {X : Bytes} (hs : Sizes O X) (j v : Nat)
    (hj : j < 65537) :
    (store (Bits.ofBitVec (BitVec.ofNat 32 v)) (.mem A.fb ((4 * j : Nat) : Int)) 4).run
        (mem E m A X) = .ok ((), mem E m A { X with F := wr 32 X.F 0 j v }) := by
  have := h.ftab_size; have := hs.F
  rw [run_store_cell (off := 0) (j := j) (has_all h X).F (by omega) (by omega) (by omega),
    mem_F h]

/-! ### `ptr` -/

theorem gep_P (h : Hyps E m A O w wf) {X : Bytes} (hs : Sizes O X) (j : Nat) (hj : j ≤ w.size) :
    (gep (.mem A.pb 0) [(j : Int) * 4]).run (mem E m A X) =
      .ok (.mem A.pb ((4 * j : Nat) : Int), mem E m A X) := by
  have := h.ptr_size; have := hs.P
  rw [run_gep_has (has_all h X).P (by omega) (by omega) (by omega) (by omega)]
  congr 3
  omega

theorem store_P (h : Hyps E m A O w wf) {X : Bytes} (hs : Sizes O X) (j v : Nat)
    (hj : j < w.size) :
    (store (Bits.ofBitVec (BitVec.ofNat 32 v)) (.mem A.pb ((4 * j : Nat) : Int)) 4).run
        (mem E m A X) = .ok ((), mem E m A { X with P := wr 32 X.P 0 j v }) := by
  have := h.ptr_size; have := hs.P
  rw [run_store_cell (off := 0) (j := j) (has_all h X).P (by omega) (by omega) (by omega),
    mem_P h]

/-! ### `block` -/

theorem gep_blk0 (h : Hyps E m A O w wf) {X : Bytes} (_hs : Sizes O X) :
    (gep (.mem A.bb 0) []).run (mem E m A X) = .ok (.mem A.bb 0, mem E m A X) := by
  obtain ⟨obj, ho, hl, _, _⟩ := (has_all h X).K
  rw [run_gep ho hl (by simp [inbounds])]
  simp

theorem gep_blk (h : Hyps E m A O w wf) {X : Bytes} (hs : Sizes O X) (j : Nat)
    (hj : j ≤ w.size + 34) :
    (gep (.mem A.bb 0) [(j : Int)]).run (mem E m A X) =
      .ok (.mem A.bb (j : Int), mem E m A X) := by
  have := h.quad_size; have := h.quad_after; have := hs.K
  rw [run_gep_has (has_all h X).K (by omega) (by omega) (by omega) (by omega)]
  congr 3
  omega

theorem load_blk (h : Hyps E m A O w wf) {X : Bytes} (hs : Sizes O X) (j v : Nat)
    (hj : j < w.size + 34) (hc : Cell 8 X.K 0 j v) :
    (load 8 (.mem A.bb (j : Int)) 1).run (mem E m A X) =
      .ok (Bits.ofBitVec (BitVec.ofNat 8 v), mem E m A X) := by
  have := h.quad_size; have := h.quad_after; have := hs.K
  exact run_load_cell (has_all h X).K hc (by omega) (by omega) (by omega)

theorem load_blk0 (h : Hyps E m A O w wf) {X : Bytes} (hs : Sizes O X) (v : Nat)
    (hc : Cell 8 X.K 0 0 v) :
    (load 8 (.mem A.bb 0) 1).run (mem E m A X) =
      .ok (Bits.ofBitVec (BitVec.ofNat 8 v), mem E m A X) :=
  load_blk h hs 0 v (by omega) hc

theorem loadByte_blk (h : Hyps E m A O w wf) {X : Bytes} (hs : Sizes O X) (j v : Nat)
    (hj : j < w.size + 34) (hc : Cell 8 X.K 0 j v) :
    (loadByte (.mem A.bb (j : Int)) 1).run (mem E m A X) =
      .ok (.val (BitVec.ofNat 8 v), mem E m A X) := by
  have := h.quad_size; have := h.quad_after; have := hs.K
  obtain ⟨obj, ho, hl, _, hb⟩ := (has_all h X).K
  have hrd : readBytes obj.bytes j 1 = [.val (BitVec.ofNat 8 v)] := by
    have h' := hc
    unfold Cell at h'
    rw [hb]
    simpa [encode] using h'
  have hj' : j < obj.bytes.size := by rw [hb]; omega
  unfold loadByte
  rw [run_bind, run_access ho hl (by omega) (by omega) (by omega)]
  have : obj.bytes[j]? = some (.val (BitVec.ofNat 8 v)) := by
    have := readBytes_getElem? obj.bytes j 1 0
    rw [hrd] at this
    simpa using this.symm
  show Except.ok (obj.bytes[(j : Int).toNat]!, mem E m A X) = _
  rw [Int.toNat_natCast, getElem!_def, this]

theorem storeByte_blk (h : Hyps E m A O w wf) {X : Bytes} (hs : Sizes O X) (j v : Nat)
    (hj : j < w.size + 34) :
    (storeByte (.val (BitVec.ofNat 8 v)) (.mem A.bb (j : Int)) 1).run (mem E m A X) =
      .ok ((), mem E m A { X with K := wr 8 X.K 0 j v }) := by
  have := h.quad_size; have := h.quad_after; have := hs.K
  obtain ⟨obj, ho, hl, hwr, hb⟩ := (has_all h X).K
  have hsz : obj.bytes.size = X.K.size := by rw [hb]
  have hw8 : wr 8 X.K 0 j v = writeBytes obj.bytes j [.val (BitVec.ofNat 8 v)] := by
    rw [hb]
    simp [wr, encode]
  rw [run_storeByte, run_storeBytes ho hl hwr (by omega) (by simp; omega) (by omega),
    Int.toNat_natCast, set!_eq_upd ho, ← hw8, mem_K h]

/-! ### `quadrant` -/

theorem gep_quad (h : Hyps E m A O w wf) {X : Bytes} (hs : Sizes O X) (j : Nat)
    (hj : j ≤ w.size + 34) :
    (gep (.mem A.bb (A.qo : Int)) [(j : Int) * 2]).run (mem E m A X) =
      .ok (.mem A.bb ((A.qo + 2 * j : Nat) : Int), mem E m A X) := by
  have := h.quad_size; have := h.quad_after; have := hs.K
  rw [run_gep_has (has_all h X).K (by omega) (by omega) (by omega) (by omega)]
  congr 3
  omega

theorem store_quad (h : Hyps E m A O w wf) {X : Bytes} (hs : Sizes O X) (j v : Nat)
    (hj : j < w.size + 34) :
    (store (Bits.ofBitVec (BitVec.ofNat 16 v)) (.mem A.bb ((A.qo + 2 * j : Nat) : Int)) 2).run
        (mem E m A X) = .ok ((), mem E m A { X with K := wr 16 X.K A.qo j v }) := by
  have := h.quad_size; have := h.quad_align; have := hs.K
  rw [run_store_cell (off := A.qo) (j := j) (has_all h X).K (by omega) (by omega) (by omega),
    mem_K h]

/-! ### `runningOrder` and `bigDone` -/

theorem gep_I (h : Hyps E m A O w wf) {X : Bytes} (hs : Sizes O X) (j : Nat) (hj : j ≤ 256) :
    (gep (.mem m.size 0) [(j : Int) * 4]).run (mem E m A X) =
      .ok (.mem m.size ((4 * j : Nat) : Int), mem E m A X) := by
  have := hs.I
  rw [run_gep_has (has_all h X).I (by omega) (by omega) (by omega) (by omega)]
  congr 3
  omega

theorem load_I (h : Hyps E m A O w wf) {X : Bytes} (hs : Sizes O X) (j v : Nat) (hj : j < 256)
    (hc : Cell 32 X.I 0 j v) :
    (load 32 (.mem m.size ((4 * j : Nat) : Int)) 4).run (mem E m A X) =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 v), mem E m A X) := by
  have := hs.I
  exact run_load_cell (has_all h X).I hc (by omega) (by omega) (by omega)

theorem store_I (h : Hyps E m A O w wf) {X : Bytes} (hs : Sizes O X) (j v : Nat)
    (hj : j < 256) :
    (store (Bits.ofBitVec (BitVec.ofNat 32 v)) (.mem m.size ((4 * j : Nat) : Int)) 4).run
        (mem E m A X) = .ok ((), mem E m A { X with I := wr 32 X.I 0 j v }) := by
  have := hs.I
  rw [run_store_cell (off := 0) (j := j) (has_all h X).I (by omega) (by omega) (by omega),
    mem_I]

theorem gep_J (h : Hyps E m A O w wf) {X : Bytes} (hs : Sizes O X) (j : Nat) (hj : j ≤ 256) :
    (gep (.mem (m.size + 1) 0) [(j : Int)]).run (mem E m A X) =
      .ok (.mem (m.size + 1) (j : Int), mem E m A X) := by
  have := hs.J
  rw [run_gep_has (has_all h X).J (by omega) (by omega) (by omega) (by omega)]
  congr 3
  omega

theorem store_J (h : Hyps E m A O w wf) {X : Bytes} (hs : Sizes O X) (j v : Nat)
    (hj : j < 256) :
    (store (Bits.ofBitVec (BitVec.ofNat 8 v)) (.mem (m.size + 1) (j : Int)) 1).run
        (mem E m A X) = .ok ((), mem E m A { X with J := wr 8 X.J 0 j v }) := by
  have := hs.J
  rw [run_store_cell (off := 0) (j := j) (has_all h X).J (by omega) (by omega) (by omega),
    mem_J]

end

/-! ## Indices -/

/-- An `Int32` that is not negative, sign-extended to an index. -/
theorem run_index_sext (j : Nat) (hj : j < 2 ^ 31) (mm : Mem) :
    (Bits.index ((Bits.ofBitVec (BitVec.ofNat 32 j)).signExtend 64)).run mm =
      .ok ((j : Int), mm) := by
  rw [Bits.signExtend_ofBitVec, Bits.run_index]
  congr 2
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]

/-- A `UInt16`, zero-extended to an index. -/
theorem run_index_zext (j : Nat) (hj : j < 2 ^ 16) (mm : Mem) :
    (Bits.index ((Bits.ofBitVec (BitVec.ofNat 16 j)).setWidth 64)).run mm =
      .ok ((j : Int), mm) := by
  rw [Bits.setWidth_ofBitVec, Bits.run_index]
  congr 2
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show j < 2 ^ 16 by omega), Nat.mod_eq_of_lt (by omega),
    ite_eq_left (by omega)]

/-! ## Runs of blocks -/

/-- From the label `l` in `m1` the function goes on, whatever fuel is left, to `l'` in `m2`. The
blocks it takes are at most what the rank falls by (`Rank.lean`). -/
def Reach (E : Env) (l : Label) (m1 : Mem) (l' : Label) (m2 : Mem) : Prop :=
  ∃ k, rank l' + k ≤ rank l ∧
    ∀ fuel, (Step.run (step E) (fuel + k) l).run m1 = (Step.run (step E) fuel l').run m2

theorem Reach.refl (E : Env) (l : Label) (m1 : Mem) : Reach E l m1 l m1 :=
  ⟨0, Nat.le_refl _, fun _ => rfl⟩

theorem Reach.trans {E : Env} {l l' l'' : Label} {m1 m2 m3 : Mem} (h : Reach E l m1 l' m2)
    (h' : Reach E l' m2 l'' m3) : Reach E l m1 l'' m3 := by
  obtain ⟨k, hr, hk⟩ := h
  obtain ⟨k', hr', hk'⟩ := h'
  refine ⟨k' + k, by omega, fun fuel => ?_⟩
  rw [← Nat.add_assoc, hk, hk']

/-- One block. -/
theorem Reach.one {E : Env} {l l' : Label} {m1 m2 : Mem}
    (h : (step E l).run m1 = .ok (.jump l', m2)) (hr : rank l' < rank l := by rank_lt) :
    Reach E l m1 l' m2 :=
  ⟨1, hr, fun fuel => by rw [run_step_succ, h]⟩

/-- One block, then the rest. -/
theorem Reach.head {E : Env} {l l' l'' : Label} {m1 m2 m3 : Mem}
    (h : (step E l).run m1 = .ok (.jump l', m2)) (h' : Reach E l' m2 l'' m3)
    (hr : rank l' < rank l := by rank_lt) : Reach E l m1 l'' m3 :=
  (Reach.one h hr).trans h'

end Bzip2.Bridge.Fn.mainSort
