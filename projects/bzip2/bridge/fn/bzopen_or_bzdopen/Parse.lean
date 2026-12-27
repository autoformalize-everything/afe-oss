import fn.bzopen_or_bzdopen.Contract

/-!
# The mode string: the Oracle's `parseMode`, byte by byte (`bzlib.c:1405-1419`)

`modeStep` is one pass of the C loop on the Oracle's `Mode`, and `parseMode_text` says that the
Oracle's `parseMode` is the fold of it over the bytes of the C string. So the last of `r` and `w`
and the last digit win, and every other byte but `s` is ignored, one above 127 included.
-/

namespace Bzip2.Bridge.Fn.bzopen_or_bzdopen

open Bzip2.Bridge
open Bzip2.Oracle.Stdio (File Mode parseMode emptyPath)

/-- One pass of the loop on the character `c`. -/
def modeStep (M : Mode) (c : BitVec 8) : Mode :=
  if c = 114 then { M with writing := false }
  else if c = 119 then { M with writing := true }
  else if c = 115 then { M with small := true }
  else if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then { M with blockSize100k := c.toNat - 48 }
  else M

/-- What the Oracle's tests say of a byte's character. -/
theorem char_tests : ∀ n < 256,
    (Char.ofNat n == 'r') = decide (n = 114) ∧ (Char.ofNat n == 'w') = decide (n = 119) ∧
      (Char.ofNat n == 's') = decide (n = 115) ∧
      (Char.ofNat n).isDigit = decide (48 ≤ n ∧ n ≤ 57) ∧ (Char.ofNat n).toNat = n ∧
      (Char.ofNat n != '\x00') = decide (n ≠ 0) := by
  decide +kernel

theorem eq_ofNat (c : BitVec 8) (k : Nat) (hk : k < 256) : c = BitVec.ofNat 8 k ↔ c.toNat = k := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

theorem oracle_step (M : Mode) (c : BitVec 8) :
    (if Char.ofNat c.toNat == 'r' then { M with writing := false }
      else if Char.ofNat c.toNat == 'w' then { M with writing := true }
      else if Char.ofNat c.toNat == 's' then { M with small := true }
      else if (Char.ofNat c.toNat).isDigit then
        { M with blockSize100k := (Char.ofNat c.toNat).toNat - '0'.toNat }
      else M) = modeStep M c := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := char_tests c.toNat c.isLt
  have e1 := eq_ofNat c 114 (by omega)
  have e2 := eq_ofNat c 119 (by omega)
  have e3 := eq_ofNat c 115 (by omega)
  unfold modeStep
  rw [h1, h2, h3, h4, h5]
  simp only [decide_eq_true_eq, BitVec.ofNat_eq_ofNat] at *
  simp only [e1, e2, e3]
  rfl

theorem take_all {α : Type} (p : α → Bool) (l : List α) (h : ∀ x ∈ l, p x = true) :
    l.takeWhile p = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.takeWhile_cons, h x (List.mem_cons_self ..), ite_eq_left rfl,
      ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- **The Oracle's parse is the C loop's**, for every C string. -/
theorem parseMode_text {s : List (BitVec 8)} (h : ∀ c ∈ s, c ≠ 0) :
    parseMode (text s) = s.foldl modeStep {} := by
  have all : (s.map fun c => Char.ofNat c.toNat).takeWhile (· != '\x00') =
      s.map fun c => Char.ofNat c.toNat := by
    refine take_all _ _ fun x hx => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    rw [(char_tests c.toNat c.isLt).2.2.2.2.2, decide_eq_true_eq]
    exact fun e => h c hc (BitVec.eq_of_toNat_eq e)
  unfold parseMode text
  rw [String.toList_ofList, all, List.foldl_map]
  congr 1
  funext M c
  exact oracle_step M c

/-- The level is a digit. -/
theorem foldl_digit (s : List (BitVec 8)) : ∀ M : Mode, M.blockSize100k ≤ 9 →
    (s.foldl modeStep M).blockSize100k ≤ 9 := by
  induction s with
  | nil => exact fun _ h => h
  | cons c s ih =>
    intro M h
    refine ih _ ?_
    unfold modeStep
    split_ifs <;> first | exact h | (dsimp only; omega)

/-- The Oracle's test for an empty path (`bzlib.c:1424`), on a C string. -/
theorem emptyPath_text {s : Option (List (BitVec 8))} (h : ∀ t, s = some t → ∀ c ∈ t, c ≠ 0) :
    emptyPath (s.map text) = decide (s = none ∨ s = some []) := by
  rcases s with _ | _ | ⟨c, t⟩
  · rfl
  · rfl
  · have ne : c.toNat ≠ 0 := fun e => h _ rfl c (List.mem_cons_self ..) (BitVec.eq_of_toNat_eq e)
    have hc := (char_tests c.toNat c.isLt).2.2.2.2.2
    rw [decide_eq_true ne, bne_iff_ne] at hc
    simp [emptyPath, text, String.toList_ofList, hc]

end Bzip2.Bridge.Fn.bzopen_or_bzdopen
