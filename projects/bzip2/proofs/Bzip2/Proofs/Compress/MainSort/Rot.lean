import Bzip2.Proofs.Compress.MainSort.Basic

/-!
# Rotations of a block: the order facts the scan of a big bucket needs

The scan of a big bucket `ss` (`blocksort.c:918-935`) reads the places of the sorted bucket in
turn and writes the rotation one place before each (`k = ptr[j]-1`, `blocksort.c:924` and
`blocksort.c:930`) to the next free place of the small bucket `[t, ss]` of its first byte `t`.
That this orders the small buckets `[t, ss]`, `[ss, ss]` included, rests on facts about the
order of rotations alone, which are proved here. The block is read through `Basic.byte`
(cyclically) and the rotation at `x` is `Basic.rot w x`, the `w.size` bytes from `x` on as a
`List Nat`, ordered lexicographically.

* `rot_eq_cons`, `rot_succ_eq_append`: a rotation is its first byte followed by the next
  `w.size - 1` bytes; the next rotation is those followed by the first byte. So two rotations
  with the same first byte compare as the two rotations one place on do (`rot_lt_succ_iff`,
  `rot_le_succ_iff`): the shared first byte moves from the front to the back, which changes
  neither the order nor the equality. `rot_pred_lt_iff` and `rot_pred_le_iff` say it for the
  places before two places, `(a + w.size - 1) % w.size`, the `k` of the scan.
* `rot_lt_of_byte_lt`: rotations that agree on the first `k` bytes and then have a smaller byte
  are in order. `rot_lt_of_second` and `rot_lt_of_third` are the cases `k = 1` and `k = 2`
  with `k < w.size` derived. `rot_eq_of_all`: if every byte is the same, so is every rotation.
* `LowM w ss k`, `HighM w ss k`: from `k` on there are two bytes `ss`, more `ss`, and then a
  byte below (respectively above) `ss`. A place where `ss ss` begins is one or the other
  (`lowM_or_highM`, if some byte is not `ss`), not both (`not_lowM_and_highM`), and a `LowM`
  place starts a smaller rotation than a `HighM` place (`rot_lt_of_lowM_highM`).
* `rot_lt_of_L_M`, `rot_lt_of_M_U`, `rot_lt_of_L_U` and the forms for `LowM` and `HighM`
  places: of the rotations that begin with `ss`, those that go on with a byte below `ss` (`L`)
  come first, then those that go on with `ss` (`M`), then those that go on with a byte above
  `ss` (`U`).

Edge cases: the lemmas assume `0 < w.size` (a block has bytes), except `byte_mod`, `rot_mod` and
`rot_eq_of_all`, which hold for the empty block too (`_hw` of the last is not used: all
rotations of the empty block are `[]`). `rot_lt_of_byte_lt` needs `k < w.size`;
`rot_lt_of_second` and `rot_lt_of_third` derive it, because in a block of one byte all bytes
are equal, and in a block of two `byte w (x + 2) = byte w x`, so there is no smaller byte to
compare.
-/

namespace Bzip2.Proofs.Compress.MainSort.Rot

open Bzip2.Proofs.Compress.MainSort.Basic
open Bzip2.Proofs.Bwt.Prefixes

variable {w : ByteArray} {ss : Nat}

/-- The place of a byte may be reduced modulo the size. -/
theorem byte_mod (w : ByteArray) (x : Nat) : byte w (x % w.size) = byte w x := by
  simp only [byte, Nat.mod_mod]

/-- The place of a rotation may be reduced modulo the size. -/
theorem rot_mod (w : ByteArray) (x : Nat) : rot w (x % w.size) = rot w x :=
  pre_mod w w.size x

/-- Reading `w.size` places on gives the same byte. -/
theorem byte_add_size (w : ByteArray) (x : Nat) : byte w (x + w.size) = byte w x := by
  simp only [byte, Nat.add_mod_right]

/-- The prefix of length one is the byte. -/
theorem pre_one (w : ByteArray) (x : Nat) : pre w 1 x = [byte w x] := by
  simp [pre, byte]

/-- A prefix of positive length is the byte at its start followed by the rest. -/
theorem pre_succ (w : ByteArray) (K x : Nat) :
    pre w (K + 1) x = byte w x :: pre w K (x + 1) := by
  rw [Nat.add_comm K 1, pre_add, pre_one, List.singleton_append]

/-- A rotation is its first byte followed by the next `w.size - 1` bytes. -/
theorem rot_eq_cons (hw : 0 < w.size) (x : Nat) :
    rot w x = byte w x :: pre w (w.size - 1) (x + 1) := by
  show pre w w.size x = _
  rw [← pre_succ, Nat.sub_add_cancel hw]

/-- The rotation one place on is the next `w.size - 1` bytes followed by the first byte. -/
theorem rot_succ_eq_append (hw : 0 < w.size) (a : Nat) :
    rot w (a + 1) = pre w (w.size - 1) (a + 1) ++ [byte w a] := by
  have e : a + 1 + (w.size - 1) = a + w.size := by omega
  have h : pre w w.size (a + 1) = pre w (w.size - 1 + 1) (a + 1) := by
    rw [Nat.sub_add_cancel hw]
  show pre w w.size (a + 1) = _
  rw [h, pre_add, pre_one, e, byte_add_size]

/-- Two rotations with the same first byte compare as the rotations one place on do. -/
theorem rot_lt_succ_iff (hw : 0 < w.size) {a b : Nat} (h : byte w a = byte w b) :
    rot w a < rot w b ↔ rot w (a + 1) < rot w (b + 1) := by
  rw [rot_eq_cons hw a, rot_eq_cons hw b, rot_succ_eq_append hw a, rot_succ_eq_append hw b, ← h,
    List.append_right_lt_iff_of_length_eq _ (by simp [length_pre])]
  simp

/-- `rot_lt_succ_iff` for `≤`. -/
theorem rot_le_succ_iff (hw : 0 < w.size) {a b : Nat} (h : byte w a = byte w b) :
    rot w a ≤ rot w b ↔ rot w (a + 1) ≤ rot w (b + 1) := by
  rw [← not_lt, ← not_lt, rot_lt_succ_iff hw h.symm]

/-- The place one on from the place before `a` is `a`, as far as the byte goes. -/
theorem byte_pred_add_one (hw : 0 < w.size) (a : Nat) :
    byte w ((a + w.size - 1) % w.size + 1) = byte w a := by
  have e : a + w.size - 1 + 1 = a + w.size := by omega
  rw [← byte_mod w ((a + w.size - 1) % w.size + 1), Nat.mod_add_mod, e, Nat.add_mod_right,
    byte_mod]

/-- The place one on from the place before `a` is `a`, as far as the rotation goes. -/
theorem rot_pred_add_one (hw : 0 < w.size) (a : Nat) :
    rot w ((a + w.size - 1) % w.size + 1) = rot w a := by
  have e : a + w.size - 1 + 1 = a + w.size := by omega
  rw [← rot_mod w ((a + w.size - 1) % w.size + 1), Nat.mod_add_mod, e, Nat.add_mod_right,
    rot_mod]

/-- If the places before `a` and `b` have the same byte, their rotations compare as the
rotations at `a` and `b` do. -/
theorem rot_pred_lt_iff (hw : 0 < w.size) {a b : Nat}
    (h : byte w ((a + w.size - 1) % w.size) = byte w ((b + w.size - 1) % w.size)) :
    rot w ((a + w.size - 1) % w.size) < rot w ((b + w.size - 1) % w.size) ↔
      rot w a < rot w b := by
  rw [rot_lt_succ_iff hw h, rot_pred_add_one hw, rot_pred_add_one hw]

/-- `rot_pred_lt_iff` for `≤`. -/
theorem rot_pred_le_iff (hw : 0 < w.size) {a b : Nat}
    (h : byte w ((a + w.size - 1) % w.size) = byte w ((b + w.size - 1) % w.size)) :
    rot w ((a + w.size - 1) % w.size) ≤ rot w ((b + w.size - 1) % w.size) ↔
      rot w a ≤ rot w b := by
  rw [rot_le_succ_iff hw h, rot_pred_add_one hw, rot_pred_add_one hw]

/-- Rotations that agree on the first `k < w.size` bytes and then have a smaller byte are in
order. -/
theorem rot_lt_of_byte_lt (hw : 0 < w.size) {a b : Nat} (k : Nat) (hk : k < w.size)
    (heq : ∀ i, i < k → byte w (a + i) = byte w (b + i))
    (hlt : byte w (a + k) < byte w (b + k)) : rot w a < rot w b := by
  induction k generalizing a b with
  | zero =>
    rw [rot_eq_cons hw a, rot_eq_cons hw b]
    exact List.cons_lt_cons_of_lt hlt
  | succ k ih =>
    have h0 : byte w a = byte w b := heq 0 (Nat.succ_pos k)
    rw [rot_lt_succ_iff hw h0]
    refine ih (by omega) (fun i hi => ?_) ?_
    · have h := heq (i + 1) (by omega)
      rw [show a + 1 + i = a + (i + 1) by omega, show b + 1 + i = b + (i + 1) by omega]
      exact h
    · rw [show a + 1 + k = a + (k + 1) by omega, show b + 1 + k = b + (k + 1) by omega]
      exact hlt

/-- If every byte is `ss`, all rotations are equal. -/
theorem rot_eq_of_all (_hw : 0 < w.size) {ss : Nat} (h : ∀ x, byte w x = ss) (a b : Nat) :
    rot w a = rot w b := by
  unfold rot pre
  apply List.map_congr_left
  intro t _
  exact (h (a + t)).trans (h (b + t)).symm

/-- In a block of one byte every place has that byte. -/
theorem byte_eq_of_size_eq_one (h : w.size = 1) (x y : Nat) : byte w x = byte w y := by
  simp only [byte, h, Nat.mod_one]

/-- In a block of at most two bytes, reading two places on gives the same byte. -/
theorem byte_add_two_of_size_le (hw : 0 < w.size) (hn : w.size ≤ 2) (x : Nat) :
    byte w (x + 2) = byte w x := by
  rcases (by omega : w.size = 1 ∨ w.size = 2) with h | h
  · exact byte_eq_of_size_eq_one h _ _
  · simp [byte, h]

/-- `rot_lt_of_byte_lt` for `k = 1`, with `1 < w.size` derived: rotations with the same first
byte and a smaller second byte are in order. -/
theorem rot_lt_of_second (hw : 0 < w.size) {a b : Nat} (h0 : byte w a = byte w b)
    (h1 : byte w (a + 1) < byte w (b + 1)) : rot w a < rot w b := by
  have hk : 1 < w.size := by
    by_contra hn
    have e : w.size = 1 := by omega
    have e1 := byte_eq_of_size_eq_one e (a + 1) (b + 1)
    omega
  refine rot_lt_of_byte_lt hw 1 hk (fun i hi => ?_) h1
  obtain rfl : i = 0 := by omega
  exact h0

/-- `rot_lt_of_byte_lt` for `k = 2`, with `2 < w.size` derived: rotations with the same first two
bytes and a smaller third byte are in order. -/
theorem rot_lt_of_third (hw : 0 < w.size) {a b : Nat} (h0 : byte w a = byte w b)
    (h1 : byte w (a + 1) = byte w (b + 1)) (h2 : byte w (a + 2) < byte w (b + 2)) :
    rot w a < rot w b := by
  have hk : 2 < w.size := by
    by_contra hn
    have e1 := byte_add_two_of_size_le hw (by omega) a
    have e2 := byte_add_two_of_size_le hw (by omega) b
    omega
  refine rot_lt_of_byte_lt hw 2 hk (fun i hi => ?_) h2
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · exact h0
  · exact h1

/-- `k` starts a run `ss ss … ss x` with `x < ss`: two bytes `ss`, then (after more `ss`) a byte
below `ss`. -/
inductive LowM (w : ByteArray) (ss : Nat) : Nat → Prop
  | base {k : Nat} : byte w k = ss → byte w (k + 1) = ss → byte w (k + 2) < ss → LowM w ss k
  | step {k : Nat} : byte w k = ss → byte w (k + 1) = ss → byte w (k + 2) = ss →
      LowM w ss (k + 1) → LowM w ss k

/-- `k` starts a run `ss ss … ss x` with `ss < x`: two bytes `ss`, then (after more `ss`) a byte
above `ss`. -/
inductive HighM (w : ByteArray) (ss : Nat) : Nat → Prop
  | base {k : Nat} : byte w k = ss → byte w (k + 1) = ss → ss < byte w (k + 2) → HighM w ss k
  | step {k : Nat} : byte w k = ss → byte w (k + 1) = ss → byte w (k + 2) = ss →
      HighM w ss (k + 1) → HighM w ss k

/-- A `LowM` place starts with two `ss`. -/
theorem LowM.byte_eq {k : Nat} (h : LowM w ss k) : byte w k = ss ∧ byte w (k + 1) = ss := by
  cases h with
  | base h0 h1 _ => exact ⟨h0, h1⟩
  | step h0 h1 _ _ => exact ⟨h0, h1⟩

/-- A `HighM` place starts with two `ss`. -/
theorem HighM.byte_eq {k : Nat} (h : HighM w ss k) : byte w k = ss ∧ byte w (k + 1) = ss := by
  cases h with
  | base h0 h1 _ => exact ⟨h0, h1⟩
  | step h0 h1 _ _ => exact ⟨h0, h1⟩

/-- The third byte of a `LowM` place is at most `ss`. -/
theorem LowM.byte_third_le {k : Nat} (h : LowM w ss k) : byte w (k + 2) ≤ ss := by
  cases h with
  | base _ _ h2 => exact h2.le
  | step _ _ h2 _ => exact h2.le

/-- The third byte of a `HighM` place is at least `ss`. -/
theorem HighM.le_byte_third {k : Nat} (h : HighM w ss k) : ss ≤ byte w (k + 2) := by
  cases h with
  | base _ _ h2 => exact h2.le
  | step _ _ h2 _ => exact h2.ge

/-- No place is both `LowM` and `HighM`. -/
theorem not_lowM_and_highM {k : Nat} (h : LowM w ss k) (h' : HighM w ss k) : False := by
  induction h with
  | base _ _ h2 =>
    have h3 := h'.le_byte_third
    omega
  | step _ _ h2 _ ih =>
    cases h' with
    | base _ _ h2' => omega
    | step _ _ _ hh => exact ih hh

/-- Ahead of every place there is a place with a byte other than `ss`, if there is one at all:
the block is read cyclically. -/
theorem exists_add_byte_ne (hw : 0 < w.size) (hex : ∃ x, byte w x ≠ ss) (k : Nat) :
    ∃ m, byte w (k + m) ≠ ss := by
  obtain ⟨x, hx⟩ := hex
  refine ⟨x + (w.size * k - k), ?_⟩
  have hk : k ≤ w.size * k := Nat.le_mul_of_pos_left k hw
  have e : k + (x + (w.size * k - k)) = x + w.size * k := by omega
  have h : byte w (x + w.size * k) = byte w x := by
    simp only [byte, Nat.add_mul_mod_self_left]
  rw [e, h]
  exact hx

/-- `lowM_or_highM` for a first byte other than `ss` that is `m` places ahead. -/
theorem lowM_or_highM_of_ne {m : Nat} :
    ∀ {k : Nat}, byte w k = ss → byte w (k + 1) = ss → byte w (k + m) ≠ ss →
      LowM w ss k ∨ HighM w ss k := by
  induction m with
  | zero =>
    intro k h0 _ hm
    exact absurd h0 hm
  | succ m ih =>
    intro k h0 h1 hm
    rcases lt_trichotomy (byte w (k + 2)) ss with h2 | h2 | h2
    · exact Or.inl (LowM.base h0 h1 h2)
    · have hm' : byte w (k + 1 + m) ≠ ss := by
        rwa [show k + 1 + m = k + (m + 1) by omega]
      rcases ih h1 h2 hm' with h | h
      · exact Or.inl (LowM.step h0 h1 h2 h)
      · exact Or.inr (HighM.step h0 h1 h2 h)
    · exact Or.inr (HighM.base h0 h1 h2)

/-- A place where two `ss` begin is a `LowM` or a `HighM` place if some byte is not `ss`: the
block is cyclic, so the run of `ss` ends. -/
theorem lowM_or_highM (hw : 0 < w.size) {ss : Nat} (hex : ∃ x, byte w x ≠ ss) {k : Nat}
    (h0 : byte w k = ss) (h1 : byte w (k + 1) = ss) : LowM w ss k ∨ HighM w ss k := by
  obtain ⟨m, hm⟩ := exists_add_byte_ne hw hex k
  exact lowM_or_highM_of_ne h0 h1 hm

/-- The rotation at a `LowM` place is smaller than the one at a `HighM` place. -/
theorem rot_lt_of_lowM_highM (hw : 0 < w.size) {k k' : Nat} (hl : LowM w ss k)
    (hh : HighM w ss k') : rot w k < rot w k' := by
  induction hl generalizing k' with
  | base h0 h1 h2 =>
    obtain ⟨h0', h1'⟩ := hh.byte_eq
    exact rot_lt_of_third hw (h0.trans h0'.symm) (h1.trans h1'.symm)
      (lt_of_lt_of_le h2 hh.le_byte_third)
  | step h0 h1 h2 _ ih =>
    cases hh with
    | base h0' h1' h2' =>
      exact rot_lt_of_third hw (h0.trans h0'.symm) (h1.trans h1'.symm) (lt_of_eq_of_lt h2 h2')
    | step h0' _ _ hh' => exact (rot_lt_succ_iff hw (h0.trans h0'.symm)).2 (ih hh')

/-- A rotation that begins with `ss` and a byte below `ss` is smaller than one that begins with
two `ss`. -/
theorem rot_lt_of_L_M (hw : 0 < w.size) {l m : Nat} (hl0 : byte w l = ss)
    (hl1 : byte w (l + 1) < ss) (hm0 : byte w m = ss) (hm1 : byte w (m + 1) = ss) :
    rot w l < rot w m :=
  rot_lt_of_second hw (hl0.trans hm0.symm) (lt_of_lt_of_eq hl1 hm1.symm)

/-- A rotation that begins with two `ss` is smaller than one that begins with `ss` and a byte
above `ss`. -/
theorem rot_lt_of_M_U (hw : 0 < w.size) {m u : Nat} (hm0 : byte w m = ss)
    (hm1 : byte w (m + 1) = ss) (hu0 : byte w u = ss) (hu1 : ss < byte w (u + 1)) :
    rot w m < rot w u :=
  rot_lt_of_second hw (hm0.trans hu0.symm) (lt_of_eq_of_lt hm1 hu1)

/-- A rotation that begins with `ss` and a byte below `ss` is smaller than one that begins with
`ss` and a byte above `ss`. -/
theorem rot_lt_of_L_U (hw : 0 < w.size) {l u : Nat} (hl0 : byte w l = ss)
    (hl1 : byte w (l + 1) < ss) (hu0 : byte w u = ss) (hu1 : ss < byte w (u + 1)) :
    rot w l < rot w u :=
  rot_lt_of_second hw (hl0.trans hu0.symm) (hl1.trans hu1)

/-- `rot_lt_of_L_M` for a `LowM` place. -/
theorem rot_lt_of_L_lowM (hw : 0 < w.size) {l k : Nat} (hl0 : byte w l = ss)
    (hl1 : byte w (l + 1) < ss) (hm : LowM w ss k) : rot w l < rot w k :=
  rot_lt_of_L_M hw hl0 hl1 hm.byte_eq.1 hm.byte_eq.2

/-- `rot_lt_of_L_M` for a `HighM` place. -/
theorem rot_lt_of_L_highM (hw : 0 < w.size) {l k' : Nat} (hl0 : byte w l = ss)
    (hl1 : byte w (l + 1) < ss) (hm : HighM w ss k') : rot w l < rot w k' :=
  rot_lt_of_L_M hw hl0 hl1 hm.byte_eq.1 hm.byte_eq.2

/-- `rot_lt_of_M_U` for a `LowM` place. -/
theorem rot_lt_of_lowM_U (hw : 0 < w.size) {k u : Nat} (hm : LowM w ss k)
    (hu0 : byte w u = ss) (hu1 : ss < byte w (u + 1)) : rot w k < rot w u :=
  rot_lt_of_M_U hw hm.byte_eq.1 hm.byte_eq.2 hu0 hu1

/-- `rot_lt_of_M_U` for a `HighM` place. -/
theorem rot_lt_of_highM_U (hw : 0 < w.size) {k' u : Nat} (hm : HighM w ss k')
    (hu0 : byte w u = ss) (hu1 : ss < byte w (u + 1)) : rot w k' < rot w u :=
  rot_lt_of_M_U hw hm.byte_eq.1 hm.byte_eq.2 hu0 hu1

end Bzip2.Proofs.Compress.MainSort.Rot
