import Batteries.Tactic.OpenPrivate
import Bzip2.Oracle.Compress.MainSort
import Bzip2.Proofs.Bwt.Loops
import Bzip2.Proofs.Compress.MainSort.Basic
import Bzip2.Proofs.Huffman.Loops

/-!
# The comparison of the main sort is right

The oracle's `gt` (a port of `mainGtU`, `blocksort.c:347-469`) says whether the rotation of the
block that starts at `a` is greater than the one that starts at `b`. It compares the bytes from
`a` and `b` on: twelve bytes (`blocksort.c:360-406`), then rounds of eight bytes, each byte followed
by the quadrant values of its place (`blocksort.c:410-466`). Reading goes past the end of the
block into the 34 bytes copied after it (`blocksort.c:795-796`), and after each round the places
that went past the end are brought back into the block (`blocksort.c:460-461`). Each round lowers
the work budget by one (`blocksort.c:464`), and the rounds end once `k`, which starts at
`nblock + 8` and falls by 8 per round, is negative (`blocksort.c:408`, `blocksort.c:463`,
`blocksort.c:466`): the answer is then "not greater" (`blocksort.c:468`).

This module proves `Basic.GtSound`, as `gt_sound`: for a block `w` of 10000 bytes or more, `block`
its copy with the 34 bytes after the end (`Ext`), `quadrant` the quadrant values (`QuadOk`), and
two starts `x` and `y` whose rotations agree on the first `d ≤ 15` bytes, the answer of `gt`
called at `x + d` and `y + d` is right for the rotations at `x` and `y`, and the budget it
returns is not above the one it is given. The proof follows the code:

* the places read stay below `nblock + 34` (twelve bytes from a place below `nblock + 15` end
  below `nblock + 26`, a round from a place below `nblock + 27` reads below `nblock + 34`, and the
  places a round ends at are `nblock + 26` or below), so `Ext` and `QuadOk` give the byte and the
  quadrant value of the place they stand for in the block;
* at the first byte that differs the order of the bytes is the order of the rotations
  (`rot_le_of_byte_lt`); at the first quadrant value that differs, with equal bytes, it is the order
  of the rotations by what `QuadOk` says (`rot_le_of_quad_lt`);
* if the bytes and the quadrant values agree for the whole of the loop, more than `n` places
  have been compared and the rotations are equal, so any answer is right (`right_of_eq`);
* the budget is lowered by one per round, never raised.

Choices: the loops of `gt` are copied as functions of their own (`step12`, `step8`, `round`, ...)
and `gt_eq` shows with `rfl` that `gt` is these functions put together. The oracle's `for` loops
with an early `return` end in `Break.runK`, the matcher `do` notation uses for them, which `rfl`
needs to see; `Option.casesOn` or a `match` would be a different matcher. The state of a loop
holds the answer once there is one, so a loop that ends early ends with it; `forIn_range_exit`,
a rule for such `for` loops, and `Bzip2.Proofs.Bwt.Loops.while_inv`, for the rounds, prove the
claims about the loops.
-/

namespace Bzip2.Proofs.Compress.MainSort.Gt

open Bzip2.Proofs.Bwt.Prefixes
open Bzip2.Proofs.Compress.MainSort.Basic
open private gt from Bzip2.Oracle.Compress.MainSort

/-! ### `gt` as functions of its loops -/

/-- The state of the loops that compare bytes: the answer once there is one (whether the first
place holds the greater byte, and the budget then), and the two places to read next. -/
abbrev Cmp : Type := Option (Bool × Int) × Nat × Nat

/-- The state of the rounds: the answer once there is one, the two places to read next, `k`
(`blocksort.c:408`) and the budget. -/
abbrev Rounds : Type := Option (Bool × Int) × Nat × Nat × Int × Int

/-- One of the first twelve comparisons (`blocksort.c:360-406`) as the body of a `for` loop:
the answer if the bytes at the two places differ, else on to the next places. -/
def step12 (block : ByteArray) (budget : Int) (_ : Nat) (s : Cmp) : Id (ForInStep Cmp) :=
  if ((block.get! s.2.1).toNat != (block.get! s.2.2).toNat) = true then
    pure (ForInStep.done (some (decide ((block.get! s.2.1).toNat > (block.get! s.2.2).toNat),
      budget), s.2.1, s.2.2))
  else pure (ForInStep.yield (none, s.2.1 + 1, s.2.2 + 1))

/-- One of the eight comparisons of a round (`blocksort.c:412-416`) as the body of a `for` loop:
the answer if the bytes at the two places differ, else the answer if the quadrant values differ,
else on to the next places. -/
def step8 (block : ByteArray) (quadrant : Array Nat) (budget : Int) (_ : Nat) (s : Cmp) :
    Id (ForInStep Cmp) :=
  if ((block.get! s.2.1).toNat != (block.get! s.2.2).toNat) = true then
    pure (ForInStep.done (some (decide ((block.get! s.2.1).toNat > (block.get! s.2.2).toNat),
      budget), s.2.1, s.2.2))
  else
    if (quadrant[s.2.1]! != quadrant[s.2.2]!) = true then
      pure (ForInStep.done (some (decide (quadrant[s.2.1]! > quadrant[s.2.2]!), budget),
        s.2.1, s.2.2))
    else pure (ForInStep.yield (none, s.2.1 + 1, s.2.2 + 1))

/-- The first twelve comparisons from the places `a` and `b` (`blocksort.c:360-406`). -/
def cmp12 (block : ByteArray) (budget : Int) (a b : Nat) : Cmp :=
  forIn (m := Id) [:12] ((none, a, b) : Cmp) (step12 block budget)

/-- The eight comparisons of a round from the places `i` and `j` (`blocksort.c:412-458`). -/
def cmp8 (block : ByteArray) (quadrant : Array Nat) (budget : Int) (i j : Nat) : Cmp :=
  forIn (m := Id) [:8] ((none, i, j) : Cmp) (step8 block quadrant budget)

/-- The end of a round: `k` falls by 8 and the budget by 1, and the rounds end if `k` is then
negative (`blocksort.c:463-466`). -/
def endRound (k budget : Int) (i j : Nat) : Id (ForInStep Rounds) :=
  if k - 8 < 0 then pure (ForInStep.done (none, i, j, k - 8, budget - 1))
  else pure (ForInStep.yield (none, i, j, k - 8, budget - 1))

/-- A place that went past the end of a block of `n` bytes, brought back into the block
(`blocksort.c:460-461`). -/
def wrapped (n i : Nat) : Nat := if i ≥ n then i - n else i

/-- One round (`blocksort.c:410-466`), as the body of the `repeat` loop: eight comparisons, which
end the loop if one of them gives the answer; else the places that went past the end of the
block are brought back, and `k` and the budget go down. -/
def round (block : ByteArray) (quadrant : Array Nat) (n : Nat) (_ : Unit) (s : Rounds) :
    Id (ForInStep Rounds) :=
  let r := cmp8 block quadrant s.2.2.2.2 s.2.1 s.2.2.1
  Break.runK r.1
    (fun _ =>
      if r.2.1 ≥ n then
        if r.2.2 ≥ n then endRound s.2.2.2.1 s.2.2.2.2 (r.2.1 - n) (r.2.2 - n)
        else endRound s.2.2.2.1 s.2.2.2.2 (r.2.1 - n) r.2.2
      else
        if r.2.2 ≥ n then endRound s.2.2.2.1 s.2.2.2.2 r.2.1 (r.2.2 - n)
        else endRound s.2.2.2.1 s.2.2.2.2 r.2.1 r.2.2)
    (fun v => pure (ForInStep.done (some v, r.2.1, r.2.2, s.2.2.2.1, s.2.2.2.2)))

/-- The rounds from the places `i` and `j` (`blocksort.c:408-466`), with `k` starting at
`n + 8`. -/
def rounds (block : ByteArray) (quadrant : Array Nat) (n i j : Nat) (budget : Int) : Rounds :=
  forIn (m := Id) Lean.Loop.mk ((none, i, j, (n : Int) + 8, budget) : Rounds)
    (round block quadrant n)

/-- What the rounds answer: the early answer if there is one, else "not greater"
(`blocksort.c:468`) with the budget the rounds left. -/
def verdict (s : Rounds) : Bool × Int :=
  Break.runK s.1 (fun _ => (false, s.2.2.2.2)) (fun r => r)

/-- `gt` as the functions above: the first twelve comparisons, then the rounds. -/
def gtM (block : ByteArray) (quadrant : Array Nat) (n a b : Nat) (budget : Int) : Bool × Int :=
  let r1 := cmp12 block budget a b
  Break.runK r1.1 (fun _ => verdict (rounds block quadrant n r1.2.1 r1.2.2 budget))
    (fun r => r)

/-- The oracle's `gt` is `gtM`: the same loops, one after the other. -/
theorem gt_eq (block : ByteArray) (quadrant : Array Nat) (n a b : Nat) (budget : Int) :
    gt block quadrant n a b budget = gtM block quadrant n a b budget := by
  unfold gt gtM cmp12 rounds verdict round endRound cmp8 step8 step12
  dsimp only [Id.run, bind, pure]
  rfl

/-! ### The order of the rotations from one byte or quadrant value -/

/-- The answer `b` of `gt` ("greater" or not) is right for the rotations at `x` and `y`:
"greater" only if the rotation at `y` is not above the one at `x`, "not greater" only if the
one at `x` is not above the one at `y`. -/
def Right (w : ByteArray) (x y : Nat) (b : Bool) : Prop :=
  (b = true → rot w y ≤ rot w x) ∧ (b = false → rot w x ≤ rot w y)

theorem pre_one (w : ByteArray) (a : Nat) : pre w 1 a = [byte w a] := by
  simp [pre, byte]

theorem pre_succ (w : ByteArray) (o a : Nat) :
    pre w (o + 1) a = pre w o a ++ [byte w (a + o)] := by
  rw [pre_add, pre_one]

/-- Rotations that agree on the first `o` bytes and on the next one agree on `o + 1`. -/
theorem pre_succ_eq {w : ByteArray} {x y o : Nat} (h : pre w o x = pre w o y)
    (hb : byte w (x + o) = byte w (y + o)) : pre w (o + 1) x = pre w (o + 1) y := by
  rw [pre_succ, pre_succ, h, hb]

/-- Equal rotations: any answer is right. -/
theorem right_of_eq {w : ByteArray} {x y : Nat} (h : rot w x = rot w y) (b : Bool) :
    Right w x y b :=
  ⟨fun _ => le_of_eq h.symm, fun _ => le_of_eq h⟩

/-- At the first byte where the rotations at `x` and `y` differ, the smaller byte makes the
smaller rotation. -/
theorem rot_le_of_byte_lt {w : ByteArray} {x y o : Nat} (h : pre w o x = pre w o y)
    (hlt : byte w (x + o) < byte w (y + o)) : rot w x ≤ rot w y := by
  by_cases ho : o < w.size
  · have h1 : pre w (o + 1) x < pre w (o + 1) y := by
      rw [pre_succ, pre_succ, h]
      exact List.append_left_lt (List.cons_lt_cons_of_lt hlt)
    exact le_of_lt (pre_lt_of_lt w (by omega) x y h1)
  · exact le_of_eq (pre_eq_of_eq w (not_lt.1 ho) x y h)

/-- The answer of a comparison that stops at a byte where the rotations at `x` and `y` differ. -/
theorem right_of_byte_ne {w : ByteArray} {x y o : Nat} (h : pre w o x = pre w o y)
    (hne : byte w (x + o) ≠ byte w (y + o)) :
    Right w x y (decide (byte w (x + o) > byte w (y + o))) := by
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · exact rot_le_of_byte_lt h.symm (of_decide_eq_true hb)
  · have hnot := of_decide_eq_false hb
    exact rot_le_of_byte_lt h (by omega)

/-- At equal bytes, the smaller quadrant value makes the smaller rotation, by `QuadOk`. -/
theorem rot_le_of_quad_lt {w : ByteArray} {q : Array Nat} (hn : 0 < w.size) (hq : QuadOk w q)
    {x y o : Nat} (h : pre w o x = pre w o y) (hb : byte w (x + o) = byte w (y + o))
    (hlt : q[(x + o) % w.size]! < q[(y + o) % w.size]!) : rot w x ≤ rot w y := by
  have hbyte : byte w ((x + o) % w.size) = byte w ((y + o) % w.size) := by
    simpa only [byte, Nat.mod_mod] using hb
  have h1 := hq.2.2 _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) hbyte hlt
  have h2 : pre w w.size (x + o) ≤ pre w w.size (y + o) := by
    simpa only [rot, pre_mod] using h1
  have h3 : pre w (o + w.size) x ≤ pre w (o + w.size) y := by
    rw [pre_add, pre_add]
    exact append_le_append (by simp only [length_pre]) (Or.inr ⟨h, h2⟩)
  exact pre_le_of_le w (Nat.le_add_left _ _) x y h3

/-- The answer of a comparison that stops at a quadrant value where the rotations at `x` and `y`
differ, after equal bytes. -/
theorem right_of_quad_ne {w : ByteArray} {q : Array Nat} (hn : 0 < w.size) (hq : QuadOk w q)
    {x y o : Nat} (h : pre w o x = pre w o y) (hb : byte w (x + o) = byte w (y + o))
    (hne : q[(x + o) % w.size]! ≠ q[(y + o) % w.size]!) :
    Right w x y (decide (q[(x + o) % w.size]! > q[(y + o) % w.size]!)) := by
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · exact rot_le_of_quad_lt hn hq h.symm hb.symm (of_decide_eq_true hd)
  · have hnot := of_decide_eq_false hd
    exact rot_le_of_quad_lt hn hq h hb (by omega)

/-! ### What `gt` reads -/

/-- Places congruent modulo `n` stay congruent as they move on together. -/
theorem add_mod_of_mod_eq {n a b : Nat} (h : a % n = b % n) (t : Nat) :
    (a + t) % n = (b + t) % n := by
  rw [Nat.add_mod, h, ← Nat.add_mod]

/-- The byte `gt` reads at a place `i` inside the copy of the block is that of any place `m`
congruent to `i` modulo the size of the block. -/
theorem read_byte {w block : ByteArray} (hext : Ext w block) {i m : Nat}
    (hi : i < w.size + 34) (hm : i % w.size = m % w.size) : (block.get! i).toNat = byte w m := by
  rw [hext.2 i hi, byte, hm]

/-- The quadrant value `gt` reads at a place `i` inside the copy of the block is that of the
place in the block that `i` is congruent to. -/
theorem read_quad {w : ByteArray} {q : Array Nat} (hn : 34 ≤ w.size) (hq : QuadOk w q)
    {i m : Nat} (hi : i < w.size + 34) (hm : i % w.size = m % w.size) :
    q[i]! = q[m % w.size]! := by
  rw [← hm]
  by_cases h : i < w.size
  · rw [Nat.mod_eq_of_lt h]
  · have h1 : i - w.size < 34 := by omega
    have h2 : i % w.size = i - w.size := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h3 := hq.2.1 (i - w.size) h1
    rw [Nat.sub_add_cancel (by omega)] at h3
    rw [h2, h3]

/-! ### A `for` loop that may end early -/

/-- A `for` loop over `j .. j + m - 1` in `Id` whose body either goes on or ends the loop: if
each iteration from a state with `I i` goes on to a state with `I (i + 1)` or ends the loop with
a state with `Q i`, then the loop ends in a state with `I (j + m)` or with `Q i` for some
iteration `i`. -/
theorem forIn_range'_exit {β : Type} (f : Nat → β → Id (ForInStep β)) (I : Nat → β → Prop)
    (Q : Nat → β → Prop) (j m : Nat)
    (step : ∀ i s, j ≤ i → i < j + m → I i s →
      (∃ s', f i s = .yield s' ∧ I (i + 1) s') ∨ (∃ s', f i s = .done s' ∧ Q i s')) :
    ∀ s, I j s → I (j + m) (forIn (List.range' j m) s f : Id β) ∨
      ∃ i, j ≤ i ∧ i < j + m ∧ Q i (forIn (List.range' j m) s f : Id β) := by
  induction m generalizing j with
  | zero => intro s hs; exact Or.inl hs
  | succ m ih =>
    intro s hs
    rcases step j s (Nat.le_refl j) (by omega) hs with ⟨s', hf, hs'⟩ | ⟨s', hf, hQ⟩
    · have key : (forIn (List.range' j (m + 1)) s f : Id β) =
          forIn (List.range' (j + 1) m) s' f := by
        rw [List.range'_succ, List.forIn_cons, hf]
        rfl
      rw [key]
      rcases ih (j + 1) (fun i s hi hi' his => step i s (by omega) (by omega) his) s' hs' with
        h | ⟨i, hi, hi', hQ⟩
      · rw [show j + 1 + m = j + (m + 1) by omega] at h
        exact Or.inl h
      · exact Or.inr ⟨i, by omega, by omega, hQ⟩
    · have key : (forIn (List.range' j (m + 1)) s f : Id β) = s' := by
        rw [List.range'_succ, List.forIn_cons, hf]
        rfl
      rw [key]
      exact Or.inr ⟨j, Nat.le_refl j, by omega, hQ⟩

/-- `forIn_range'_exit` for a `for` loop over `[:m]`. -/
theorem forIn_range_exit {β : Type} (f : Nat → β → Id (ForInStep β)) (I : Nat → β → Prop)
    (Q : Nat → β → Prop) (m : Nat)
    (step : ∀ i s, i < m → I i s →
      (∃ s', f i s = .yield s' ∧ I (i + 1) s') ∨ (∃ s', f i s = .done s' ∧ Q i s')) :
    ∀ s, I 0 s → I m (forIn (m := Id) [:m] s f) ∨
      ∃ i, i < m ∧ Q i (forIn (m := Id) [:m] s f) := by
  intro s hs
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have := forIn_range'_exit f I Q 0 m (fun i s _ hi hI => step i s (by omega) hI) s hs
  simpa [Std.Legacy.Range.size] using this

/-! ### The first twelve comparisons -/

theorem step12_of_eq {block : ByteArray} {budget : Int} {t i j : Nat}
    (h : (block.get! i).toNat = (block.get! j).toNat) :
    step12 block budget t (none, i, j) = .yield (none, i + 1, j + 1) := by
  simp only [step12, h, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem step12_of_ne {block : ByteArray} {budget : Int} {t i j : Nat}
    (h : (block.get! i).toNat ≠ (block.get! j).toNat) :
    step12 block budget t (none, i, j) =
      .done (some (decide ((block.get! i).toNat > (block.get! j).toNat), budget), i, j) := by
  have hc : ((block.get! i).toNat != (block.get! j).toNat) = true := by simpa using h
  simp only [step12, hc, ↓reduceIte]
  rfl

/-- One of the first twelve comparisons, from the places `x + d + t` and `y + d + t` for rotations
at `x` and `y` that agree on the first `d + t` bytes: it either goes on, the rotations agreeing
on one more byte, or ends with an answer that is right. -/
theorem step12_spec {w block : ByteArray} (hext : Ext w block) {x y d t : Nat} (hx : x < w.size)
    (hy : y < w.size) (hd : d ≤ 15) (ht : t < 12) (hG : pre w (d + t) x = pre w (d + t) y)
    (budget : Int) :
    (step12 block budget t (none, x + d + t, y + d + t) =
        .yield (none, x + d + (t + 1), y + d + (t + 1)) ∧
      pre w (d + (t + 1)) x = pre w (d + (t + 1)) y) ∨
    (∃ v, step12 block budget t (none, x + d + t, y + d + t) =
        .done (some v, x + d + t, y + d + t) ∧ Right w x y v.1 ∧ v.2 = budget) := by
  have hbx : (block.get! (x + d + t)).toNat = byte w (x + (d + t)) :=
    read_byte hext (by omega) (by rw [Nat.add_assoc])
  have hby : (block.get! (y + d + t)).toNat = byte w (y + (d + t)) :=
    read_byte hext (by omega) (by rw [Nat.add_assoc])
  by_cases hb : byte w (x + (d + t)) = byte w (y + (d + t))
  · left
    exact ⟨step12_of_eq (by rw [hbx, hby, hb]), pre_succ_eq hG hb⟩
  · right
    refine ⟨(decide ((block.get! (x + d + t)).toNat > (block.get! (y + d + t)).toNat), budget),
      step12_of_ne (by rw [hbx, hby]; exact hb), ?_, rfl⟩
    rw [hbx, hby]
    exact right_of_byte_ne hG hb

/-- The first twelve comparisons, from the places `x + d` and `y + d` for rotations at `x` and
`y` that agree on the first `d` bytes: either one of them ends with an answer that is right, and
the budget is the one given, or the rotations agree on `d + 12` bytes and the places to read next
are `x + d + 12` and `y + d + 12`. -/
theorem cmp12_spec {w block : ByteArray} (hext : Ext w block) {x y d : Nat} (hx : x < w.size)
    (hy : y < w.size) (hd : d ≤ 15) (hG : pre w d x = pre w d y) (budget : Int) :
    (∃ v, (cmp12 block budget (x + d) (y + d)).1 = some v ∧ Right w x y v.1 ∧ v.2 = budget) ∨
      (cmp12 block budget (x + d) (y + d) = (none, x + d + 12, y + d + 12) ∧
        pre w (d + 12) x = pre w (d + 12) y) := by
  have h := forIn_range_exit (step12 block budget)
    (fun t s => s = (none, x + d + t, y + d + t) ∧ pre w (d + t) x = pre w (d + t) y)
    (fun _ s => ∃ v, s.1 = some v ∧ Right w x y v.1 ∧ v.2 = budget) 12
    (fun t s ht hI => by
      obtain ⟨rfl, hGt⟩ := hI
      rcases step12_spec hext hx hy hd ht hGt budget with ⟨hf, hG'⟩ | ⟨v, hf, hR⟩
      · exact Or.inl ⟨_, hf, rfl, hG'⟩
      · exact Or.inr ⟨_, hf, v, rfl, hR⟩)
    (none, x + d, y + d) ⟨rfl, hG⟩
  rcases h with ⟨hs, hG'⟩ | ⟨t, _, hQ⟩
  · exact Or.inr ⟨hs, hG'⟩
  · exact Or.inl hQ

/-! ### The comparisons of a round -/

theorem step8_of_byte_ne {block : ByteArray} {q : Array Nat} {budget : Int} {t i j : Nat}
    (h : (block.get! i).toNat ≠ (block.get! j).toNat) :
    step8 block q budget t (none, i, j) =
      .done (some (decide ((block.get! i).toNat > (block.get! j).toNat), budget), i, j) := by
  have hc : ((block.get! i).toNat != (block.get! j).toNat) = true := by simpa using h
  simp only [step8, hc, ↓reduceIte]
  rfl

theorem step8_of_quad_ne {block : ByteArray} {q : Array Nat} {budget : Int} {t i j : Nat}
    (hb : (block.get! i).toNat = (block.get! j).toNat) (hq : q[i]! ≠ q[j]!) :
    step8 block q budget t (none, i, j) = .done (some (decide (q[i]! > q[j]!), budget), i, j) := by
  have hc : (q[i]! != q[j]!) = true := by simpa using hq
  simp only [step8, hb, bne_self_eq_false, Bool.false_eq_true, hc, ↓reduceIte]
  rfl

theorem step8_of_eq {block : ByteArray} {q : Array Nat} {budget : Int} {t i j : Nat}
    (hb : (block.get! i).toNat = (block.get! j).toNat) (hq : q[i]! = q[j]!) :
    step8 block q budget t (none, i, j) = .yield (none, i + 1, j + 1) := by
  simp only [step8, hb, hq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- One of the eight comparisons of a round, for rotations at `x` and `y` that agree on the first
`o + t` bytes, from the places `i + t` and `j + t` where the places `i` and `j` are `x + o` and
`y + o` (modulo the size of the block) and at most `n + 26`: it either goes on, the rotations
agreeing on one more byte, or ends with an answer that is right. -/
theorem step8_spec {w block : ByteArray} {q : Array Nat} (hn : 10000 ≤ w.size)
    (hext : Ext w block) (hq : QuadOk w q) {x y o i j t : Nat} (hi : i ≤ w.size + 26)
    (hj : j ≤ w.size + 26) (ht : t < 8) (hxi : i % w.size = (x + o) % w.size)
    (hyj : j % w.size = (y + o) % w.size) (hG : pre w (o + t) x = pre w (o + t) y)
    (budget : Int) :
    (step8 block q budget t (none, i + t, j + t) =
        .yield (none, i + (t + 1), j + (t + 1)) ∧
      pre w (o + (t + 1)) x = pre w (o + (t + 1)) y) ∨
    (∃ v, step8 block q budget t (none, i + t, j + t) = .done (some v, i + t, j + t) ∧
      Right w x y v.1 ∧ v.2 = budget) := by
  have hmx : (i + t) % w.size = (x + (o + t)) % w.size := by
    rw [← Nat.add_assoc]
    exact add_mod_of_mod_eq hxi t
  have hmy : (j + t) % w.size = (y + (o + t)) % w.size := by
    rw [← Nat.add_assoc]
    exact add_mod_of_mod_eq hyj t
  have hbx : (block.get! (i + t)).toNat = byte w (x + (o + t)) := read_byte hext (by omega) hmx
  have hby : (block.get! (j + t)).toNat = byte w (y + (o + t)) := read_byte hext (by omega) hmy
  have hqx : q[i + t]! = q[(x + (o + t)) % w.size]! := read_quad (by omega) hq (by omega) hmx
  have hqy : q[j + t]! = q[(y + (o + t)) % w.size]! := read_quad (by omega) hq (by omega) hmy
  by_cases hb : byte w (x + (o + t)) = byte w (y + (o + t))
  · by_cases hqq : q[(x + (o + t)) % w.size]! = q[(y + (o + t)) % w.size]!
    · left
      exact ⟨step8_of_eq (by rw [hbx, hby, hb]) (by rw [hqx, hqy, hqq]), pre_succ_eq hG hb⟩
    · right
      refine ⟨(decide (q[i + t]! > q[j + t]!), budget),
        step8_of_quad_ne (by rw [hbx, hby, hb]) (by rw [hqx, hqy]; exact hqq), ?_, rfl⟩
      rw [hqx, hqy]
      exact right_of_quad_ne (by omega) hq hG hb hqq
  · right
    refine ⟨(decide ((block.get! (i + t)).toNat > (block.get! (j + t)).toNat), budget),
      step8_of_byte_ne (by rw [hbx, hby]; exact hb), ?_, rfl⟩
    rw [hbx, hby]
    exact right_of_byte_ne hG hb

/-- The eight comparisons of a round, from the places `i` and `j` that are `x + o` and `y + o`
(modulo the size of the block) and at most `n + 26`, for rotations that agree on the first `o`
bytes: either one of them ends with an answer that is right, and the budget is the one given, or
the rotations agree on `o + 8` bytes and the places to read next are `i + 8` and `j + 8`. -/
theorem cmp8_spec {w block : ByteArray} {q : Array Nat} (hn : 10000 ≤ w.size)
    (hext : Ext w block) (hq : QuadOk w q) {x y o i j : Nat} (hi : i ≤ w.size + 26)
    (hj : j ≤ w.size + 26) (hxi : i % w.size = (x + o) % w.size)
    (hyj : j % w.size = (y + o) % w.size) (hG : pre w o x = pre w o y) (budget : Int) :
    (∃ v, (cmp8 block q budget i j).1 = some v ∧ Right w x y v.1 ∧ v.2 = budget) ∨
      (cmp8 block q budget i j = (none, i + 8, j + 8) ∧
        pre w (o + 8) x = pre w (o + 8) y) := by
  have h := forIn_range_exit (step8 block q budget)
    (fun t s => s = (none, i + t, j + t) ∧ pre w (o + t) x = pre w (o + t) y)
    (fun _ s => ∃ v, s.1 = some v ∧ Right w x y v.1 ∧ v.2 = budget) 8
    (fun t s ht hI => by
      obtain ⟨rfl, hGt⟩ := hI
      rcases step8_spec hn hext hq hi hj ht hxi hyj hGt budget with ⟨hf, hG'⟩ | ⟨v, hf, hR⟩
      · exact Or.inl ⟨_, hf, rfl, hG'⟩
      · exact Or.inr ⟨_, hf, v, rfl, hR⟩)
    (none, i, j) ⟨rfl, hG⟩
  rcases h with ⟨hs, hG'⟩ | ⟨t, _, hQ⟩
  · exact Or.inr ⟨hs, hG'⟩
  · exact Or.inl hQ

/-! ### The rounds -/

/-- What holds of the state of the rounds while they go on, for rotations at `x` and `y` that
agree on the first `d` bytes and the budget `budget` given to `gt`: there is no answer yet, the
places to read next are at most `n + 26` and are `x + o` and `y + o` modulo the size `n` of the
block for an `o` on which the rotations agree, `o + k` is `n + d + 20` with `k ≥ 0`, and the budget
is at most the one given. -/
def RoundInv (w : ByteArray) (x y d : Nat) (budget : Int) (s : Rounds) : Prop :=
  s.1 = none ∧ s.2.1 ≤ w.size + 26 ∧ s.2.2.1 ≤ w.size + 26 ∧ 0 ≤ s.2.2.2.1 ∧
    s.2.2.2.2 ≤ budget ∧
    ∃ o : Nat, s.2.1 % w.size = (x + o) % w.size ∧ s.2.2.1 % w.size = (y + o) % w.size ∧
      pre w o x = pre w o y ∧ (o : Int) + s.2.2.2.1 = w.size + d + 20

/-- A place brought back into the block is the same place modulo its size. -/
theorem wrapped_mod (n i : Nat) : wrapped n i % n = i % n := by
  unfold wrapped
  split_ifs with h
  · rw [Nat.mod_eq_sub_mod h]
  · rfl

/-- A place at most `n + 34` brought back into a block of `n ≥ 34` bytes is at most `n + 26`. -/
theorem wrapped_le {n i : Nat} (hn : 34 ≤ n) (hi : i ≤ n + 34) : wrapped n i ≤ n + 26 := by
  unfold wrapped
  split_ifs <;> omega

/-- A round whose eight comparisons give no answer ends as `endRound` from the places eight on,
brought back into the block. -/
theorem round_of_none (block : ByteArray) (q : Array Nat) (n i j : Nat) (k bud : Int)
    (h : cmp8 block q bud i j = (none, i + 8, j + 8)) :
    round block q n () (none, i, j, k, bud) =
      endRound k bud (wrapped n (i + 8)) (wrapped n (j + 8)) := by
  unfold round
  dsimp only
  rw [h]
  dsimp only [Break.runK]
  unfold wrapped
  split_ifs <;> rfl

/-- What `verdict` makes of a state with an answer. -/
theorem verdict_some (v : Bool × Int) (i j : Nat) (k bud : Int) :
    verdict (some v, i, j, k, bud) = v := rfl

/-- What `verdict` makes of a state without an answer: "not greater", with the budget. -/
theorem verdict_none (i j : Nat) (k bud : Int) :
    verdict (none, i, j, k, bud) = (false, bud) := rfl

/-- One round keeps `RoundInv` and lowers `k` while the rounds go on; if it ends the rounds, the
answer is right and the budget at most the one given. -/
theorem round_step {w block : ByteArray} {q : Array Nat} (hn : 10000 ≤ w.size)
    (hext : Ext w block) (hq : QuadOk w q) {x y d : Nat} {budget : Int} (s : Rounds)
    (hs : RoundInv w x y d budget s) :
    (∃ s', round block q w.size () s = .yield s' ∧ RoundInv w x y d budget s' ∧
      s'.2.2.2.1.toNat < s.2.2.2.1.toNat) ∨
    (∃ s', round block q w.size () s = .done s' ∧ Right w x y (verdict s').1 ∧
      (verdict s').2 ≤ budget) := by
  obtain ⟨s1, i, j, k, bud⟩ := s
  obtain ⟨hs1, hi, hj, hk, hbud, o, hxi, hyj, hG, hok⟩ := hs
  dsimp only at hs1 hi hj hk hbud hxi hyj hok
  subst hs1
  rcases cmp8_spec hn hext hq hi hj hxi hyj hG bud with ⟨v, hv, hR, hv2⟩ | ⟨hc, hG8⟩
  · refine Or.inr ⟨(some v, (cmp8 block q bud i j).2.1, (cmp8 block q bud i j).2.2, k, bud),
      ?_, hR, by rw [verdict_some, hv2]; exact hbud⟩
    unfold round
    dsimp only
    rw [hv]
    rfl
  · rw [round_of_none block q w.size i j k bud hc]
    unfold endRound
    have hmx : wrapped w.size (i + 8) % w.size = (x + (o + 8)) % w.size := by
      rw [wrapped_mod, ← Nat.add_assoc]
      exact add_mod_of_mod_eq hxi 8
    have hmy : wrapped w.size (j + 8) % w.size = (y + (o + 8)) % w.size := by
      rw [wrapped_mod, ← Nat.add_assoc]
      exact add_mod_of_mod_eq hyj 8
    by_cases hk8 : k - 8 < 0
    · rw [Bzip2.Proofs.Huffman.Loops.ite_of_true hk8]
      refine Or.inr ⟨_, rfl, ?_⟩
      rw [verdict_none]
      refine ⟨right_of_eq ?_ false, by omega⟩
      have hfull : w.size ≤ o + 8 := by omega
      exact pre_eq_of_eq w hfull x y hG8
    · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false hk8]
      refine Or.inl ⟨_, rfl, ⟨rfl, wrapped_le (by omega) (by omega),
        wrapped_le (by omega) (by omega), ?_, ?_, o + 8, hmx, hmy, hG8, ?_⟩, ?_⟩
      · show (0 : Int) ≤ k - 8
        omega
      · show bud - 1 ≤ budget
        omega
      · show ((o + 8 : Nat) : Int) + (k - 8) = w.size + d + 20
        push_cast
        omega
      · show (k - 8).toNat < k.toNat
        omega

/-- The rounds from a state with `RoundInv` end with an answer that is right, and a budget at most
the one given. -/
theorem rounds_spec {w block : ByteArray} {q : Array Nat} (hn : 10000 ≤ w.size)
    (hext : Ext w block) (hq : QuadOk w q) {x y d : Nat} {budget : Int} (i j : Nat)
    (hs : RoundInv w x y d budget (none, i, j, (w.size : Int) + 8, budget)) :
    Right w x y (verdict (rounds block q w.size i j budget)).1 ∧
      (verdict (rounds block q w.size i j budget)).2 ≤ budget := by
  unfold rounds
  refine Bzip2.Proofs.Bwt.Loops.while_inv (round block q w.size) (RoundInv w x y d budget)
    (fun s => s.2.2.2.1.toNat)
    (fun s => Right w x y (verdict s).1 ∧ (verdict s).2 ≤ budget) ?_ _ hs
  intro s hs
  rcases round_step hn hext hq s hs with ⟨s', h, h1, h2⟩ | ⟨s', h, h1⟩
  · rw [h]
    exact ⟨h1, h2⟩
  · rw [h]
    exact h1

/-- `gt`, which compares the rotations that start at `x + d` and `y + d` (`mainGtU`,
`blocksort.c:347-469`), is right for the rotations at `x` and `y` if they agree on the first
`d ≤ 15` bytes and the quadrant values are `QuadOk`, and only lowers the budget
(`Basic.GtSound`). -/
theorem gt_sound : GtSound := by
  intro w block q x y d budget hn hext hq hx hy hd hG
  rw [gt_eq]
  unfold gtM
  rcases cmp12_spec hext hx hy hd hG budget with ⟨v, hv, hR, hv2⟩ | ⟨hc, hG12⟩
  · dsimp only
    rw [hv]
    dsimp only [Break.runK]
    exact ⟨hR.1, hR.2, Int.le_of_eq hv2⟩
  · dsimp only
    rw [hc]
    dsimp only [Break.runK]
    have hs :
        RoundInv w x y d budget (none, x + d + 12, y + d + 12, (w.size : Int) + 8, budget) := by
      refine ⟨rfl, ?_, ?_, ?_, Int.le_refl _, d + 12, ?_, ?_, hG12, ?_⟩
      · show x + d + 12 ≤ w.size + 26
        omega
      · show y + d + 12 ≤ w.size + 26
        omega
      · show (0 : Int) ≤ (w.size : Int) + 8
        omega
      · show (x + d + 12) % w.size = (x + (d + 12)) % w.size
        rw [Nat.add_assoc]
      · show (y + d + 12) % w.size = (y + (d + 12)) % w.size
        rw [Nat.add_assoc]
      · show ((d + 12 : Nat) : Int) + ((w.size : Int) + 8) = w.size + d + 20
        push_cast
        omega
    obtain ⟨hR, hb⟩ := rounds_spec hn hext hq (x + d + 12) (y + d + 12) hs
    exact ⟨hR.1, hR.2, hb⟩

end Bzip2.Proofs.Compress.MainSort.Gt
