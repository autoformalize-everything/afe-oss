import Bzip2.Proofs.Compress.Lengths
import Bzip2.Proofs.Rle.MtfEncode

/-!
# The code lengths: the oracle's writing

`Stream.writeLengths` writes the coding tables of a block as the library's `sendMTFValues` does
(`compress.c:239`): for each table, its first length in 5 bits and then, for each symbol, the
steps from the length so far to the symbol's length, a `10` for each step up and a `11` for each
step down, and a `0` (`compress.c:531-539`: the start at `compress.c:532-533`, the two loops of
steps and the `0` at `compress.c:535-537`). The oracle's loops are the same: for each symbol, a
`while` that steps up and one that steps down. `writes_writeLengths` says that, on every
well-formed writer (`Writer.WF`), the function gives a well-formed writer that holds the bits of
the old one followed by `tablesBits`, the bits of the tables defined in
`Bzip2.Proofs.Compress.Lengths`.

The loop over the tables keeps the bits written so far as the bits of the tables before it.
Within a table, the loop over the lengths keeps the writer and the length reached, which is
`lastLen`: the start, or the last length done. For one length, the loop that steps up
(`up_loop`) writes `10` for each of the `len - curr` steps, if there are any, and the loop that
steps down (`down_loop`) writes `11` for each of the `curr - len` steps; at most one of them
takes any step. Together they write `deltaBits curr len`, and the `0` follows
(`lensBits_append_single`).

Edge cases.

* The start is `lens[0]!`, which for an empty table is `0` (the default that `get!` gives);
  such a table has no steps, and `tableBits []` is five `0` bits. A block's alphabet has
  `nInUse + 2` symbols (`compress.c:266`), so the C code has no empty table, but the statement
  holds for it.
* `writeBits` keeps only the low `n` bits of its value, where `bsW` does not mask
  (`compress.c:73-78`, the shift at `compress.c:76`), so the two agree only on values that fit.
  The theorem assumes every length is below 32, which is what the 5 bits of the start hold; the
  proof uses it only for the start, to know that turning it into a 32-bit word loses nothing.
  The steps write the constants `2` and `3` in 2 bits and need no assumption.
* The steps are counted from the length reached, whatever its distance from the next one; unlike
  the specification's reader (`Bzip2.Proofs.Compress.Lengths`), nothing here keeps the lengths
  in `1 .. 20`.
-/

namespace Bzip2.Proofs.Compress.WriteLengths

open Bzip2.Oracle Bzip2.Oracle.BitIO
open Bzip2.Proofs.Compress.Writer (WF Writes view writes_writeBit writes_writeBits)
open Bzip2.Proofs.Compress.Lengths (deltaBits lensBits tableBits tablesBits)
open Bzip2.Proofs.Rle.MtfEncode (loop_unfold forIn_inv)
open Bzip2.Proofs.Huffman.Tables (written)

/-- The last length of `q`, or `c` when `q` is empty: the length the coder has reached after the
lengths `q` that follow `c`. -/
def lastLen : Nat → List Nat → Nat
  | c, [] => c
  | _, x :: q => lastLen x q

/-- After one more length `a`, the length reached is `a`. -/
theorem lastLen_append_single (c : Nat) (q : List Nat) (a : Nat) :
    lastLen c (q ++ [a]) = a := by
  induction q generalizing c with
  | nil => rfl
  | cons x q ih => exact ih x

/-- One more length `a` adds the steps from the length reached to `a`, then a `0`. -/
theorem lensBits_append_single (c : Nat) (q : List Nat) (a : Nat) :
    lensBits c (q ++ [a]) = lensBits c q ++ (deltaBits (lastLen c q) a ++ [false]) := by
  induction q generalizing c with
  | nil => simp [lensBits, lastLen]
  | cons x q ih =>
    rw [List.cons_append, lensBits, ih]
    simp [lensBits, lastLen, List.append_assoc]

/-- The 2 bits `10` of a step up (`compress.c:535`). -/
theorem writes_two : Writes (fun w => w.writeBits 2 2) [true, false] := by
  have h := writes_writeBits 2 (by omega) 2
  have e : written 2 (2 : UInt32).toNat = [true, false] := by decide
  rw [e] at h
  exact h

/-- The 2 bits `11` of a step down (`compress.c:536`). -/
theorem writes_three : Writes (fun w => w.writeBits 2 3) [true, true] := by
  have h := writes_writeBits 2 (by omega) 3
  have e : written 2 (3 : UInt32).toNat = [true, true] := by decide
  rw [e] at h
  exact h

/-- The loop that steps up to the length (`while curr < len do bsW(2,2); curr++`,
`compress.c:535`): from `c`, it writes `10` for each of the `k = len - c` steps. -/
theorem up_loop_from (len : Nat) (F : Unit → BitWriter × Nat → Id (ForInStep (BitWriter × Nat)))
    (hF : ∀ w c, F () (w, c) =
      if c < len then .yield (w.writeBits 2 2, c + 1) else .done (w, c)) :
    ∀ (k : Nat) (w : BitWriter) (c : Nat), WF w → c + k = len →
      ∃ w', forIn Lean.Loop.mk (w, c) F = (w', len) ∧ WF w' ∧
        view w' = view w ++ (List.replicate k [true, false]).flatten := by
  intro k
  induction k with
  | zero =>
    intro w c hw hk
    refine ⟨w, ?_, hw, by simp⟩
    rw [loop_unfold, hF, ite_eq_right (by omega)]
    simp only [Nat.add_zero] at hk
    rw [hk]
  | succ k ih =>
    intro w c hw hk
    obtain ⟨hw2, hv2⟩ := writes_two w hw
    obtain ⟨w', hw', hwf, hv⟩ := ih (w.writeBits 2 2) (c + 1) hw2 (by omega)
    refine ⟨w', ?_, hwf, ?_⟩
    · rw [loop_unfold, hF, ite_eq_left (by omega)]
      exact hw'
    · rw [hv, hv2, List.replicate_succ, List.flatten_cons]
      simp [List.append_assoc]

/-- The loop that steps up, run from the state `(w, c)`: the concrete form of `up_loop_from`. -/
theorem up_loop (len k : Nat) (w : BitWriter) (c : Nat) (hw : WF w) (hk : c + k = len) :
    ∃ w', (forIn Lean.Loop.mk (w, c) fun (_ : Unit) (s : BitWriter × Nat) =>
        if s.2 < len then pure (ForInStep.yield (s.1.writeBits 2 2, s.2 + 1))
        else pure (ForInStep.done (s.1, s.2)) : Id (BitWriter × Nat)) = (w', len) ∧ WF w' ∧
      view w' = view w ++ (List.replicate k [true, false]).flatten :=
  up_loop_from len _ (fun _ _ => rfl) k w c hw hk

/-- The loop that steps up does nothing at or above `len`. -/
theorem up_loop_none (len : Nat) (w : BitWriter) (c : Nat) (hc : ¬ c < len) :
    (forIn Lean.Loop.mk (w, c) fun (_ : Unit) (s : BitWriter × Nat) =>
        if s.2 < len then pure (ForInStep.yield (s.1.writeBits 2 2, s.2 + 1))
        else pure (ForInStep.done (s.1, s.2)) : Id (BitWriter × Nat)) = (w, c) := by
  rw [loop_unfold]
  dsimp only
  rw [ite_eq_right hc]
  rfl

/-- The loop that steps down to the length (`while curr > len do bsW(2,3); curr--`,
`compress.c:536`): from `c`, it writes `11` for each of the `k = c - len` steps. -/
theorem down_loop_from (len : Nat) (F : Unit → BitWriter × Nat → Id (ForInStep (BitWriter × Nat)))
    (hF : ∀ w c, F () (w, c) =
      if c > len then .yield (w.writeBits 2 3, c - 1) else .done (w, c)) :
    ∀ (k : Nat) (w : BitWriter) (c : Nat), WF w → len + k = c →
      ∃ w', forIn Lean.Loop.mk (w, c) F = (w', len) ∧ WF w' ∧
        view w' = view w ++ (List.replicate k [true, true]).flatten := by
  intro k
  induction k with
  | zero =>
    intro w c hw hk
    refine ⟨w, ?_, hw, by simp⟩
    rw [loop_unfold, hF, ite_eq_right (by omega)]
    simp only [Nat.add_zero] at hk
    rw [hk]
  | succ k ih =>
    intro w c hw hk
    obtain ⟨hw2, hv2⟩ := writes_three w hw
    obtain ⟨w', hw', hwf, hv⟩ := ih (w.writeBits 2 3) (c - 1) hw2 (by omega)
    refine ⟨w', ?_, hwf, ?_⟩
    · rw [loop_unfold, hF, ite_eq_left (by omega)]
      exact hw'
    · rw [hv, hv2, List.replicate_succ, List.flatten_cons]
      simp [List.append_assoc]

/-- The loop that steps down, run from the state `(w, c)`: the concrete form of
`down_loop_from`. -/
theorem down_loop (len k : Nat) (w : BitWriter) (c : Nat) (hw : WF w) (hk : len + k = c) :
    ∃ w', (forIn Lean.Loop.mk (w, c) fun (_ : Unit) (s : BitWriter × Nat) =>
        if s.2 > len then pure (ForInStep.yield (s.1.writeBits 2 3, s.2 - 1))
        else pure (ForInStep.done (s.1, s.2)) : Id (BitWriter × Nat)) = (w', len) ∧ WF w' ∧
      view w' = view w ++ (List.replicate k [true, true]).flatten :=
  down_loop_from len _ (fun _ _ => rfl) k w c hw hk

/-- The loop that steps down does nothing at or below `len`. -/
theorem down_loop_none (len : Nat) (w : BitWriter) (c : Nat) (hc : ¬ c > len) :
    (forIn Lean.Loop.mk (w, c) fun (_ : Unit) (s : BitWriter × Nat) =>
        if s.2 > len then pure (ForInStep.yield (s.1.writeBits 2 3, s.2 - 1))
        else pure (ForInStep.done (s.1, s.2)) : Id (BitWriter × Nat)) = (w, c) := by
  rw [loop_unfold]
  dsimp only
  rw [ite_eq_right hc]
  rfl

/-- The start of a table, `len[t][0]` (`compress.c:532`), is the head of its list of lengths,
or `0` for an empty table. -/
theorem getElem!_zero_eq_headD (lens : Array Nat) : lens[0]! = lens.toList.headD 0 := by
  rcases lens with ⟨l⟩
  cases l with
  | nil => rfl
  | cons x xs => simp

/-- The oracle's `writeLengths` appends the bits of the tables (`tablesBits`) to the bits of
every well-formed writer, when every length is below 32. -/
theorem writes_writeLengths (tables : Compress.Huffman.Tables)
    (hlt : ∀ a ∈ tables.len.toList, ∀ x ∈ a.toList, x < 32) :
    Writes (fun w => Compress.Stream.writeLengths w tables)
      (tablesBits (tables.len.toList.map Array.toList)) := by
  intro w hw
  unfold Compress.Stream.writeLengths
  simp only [Id.run]
  rw [← Array.forIn_toList]
  generalize hres : forIn (m := Id) tables.len.toList _ _ = res
  have hI : WF res ∧
      view res = view w ++ (tables.len.toList.map fun a => tableBits a.toList).flatten := by
    rw [← hres]
    apply forIn_inv (I := fun (q : List (Array Nat)) (s : BitWriter) =>
      WF s ∧ view s = view w ++ (q.map fun a => tableBits a.toList).flatten)
    · exact ⟨hw, by simp⟩
    · intro q lens s ha hs
      obtain ⟨hws, hvs⟩ := hs
      refine ⟨_, rfl, ?_⟩
      rw [← Array.forIn_toList]
      have hc0 : lens[0]! < 32 := by
        rw [getElem!_zero_eq_headD]
        cases h : lens.toList with
        | nil => simp
        | cons x xs => exact hlt lens ha x (by rw [h]; simp)
      obtain ⟨hw5, hv5⟩ : WF (s.writeBits 5 lens[0]!.toUInt32) ∧
          view (s.writeBits 5 lens[0]!.toUInt32) = view s ++ written 5 lens[0]!.toUInt32.toNat :=
        writes_writeBits 5 (by omega) lens[0]!.toUInt32 s hws
      have e5 : lens[0]!.toUInt32.toNat = lens[0]! := by
        rw [Nat.toUInt32_eq, UInt32.toNat_ofNat_of_lt' (by change _ < 2 ^ 32; omega)]
      rw [e5] at hv5
      generalize hres2 : forIn (m := Id) lens.toList _ _ = res2
      have hI2 : WF res2.1 ∧
          view res2.1 = view (s.writeBits 5 lens[0]!.toUInt32) ++ lensBits lens[0]! lens.toList ∧
          res2.2 = lastLen lens[0]! lens.toList := by
        rw [← hres2]
        apply forIn_inv (I := fun (q2 : List Nat) (t : BitWriter × Nat) => WF t.1 ∧
          view t.1 = view (s.writeBits 5 lens[0]!.toUInt32) ++ lensBits lens[0]! q2 ∧
          t.2 = lastLen lens[0]! q2)
        · exact ⟨hw5, by simp [lensBits], rfl⟩
        · intro q2 a t ha2 ht
          obtain ⟨w', curr'⟩ := t
          obtain ⟨hw', hview', hcurr'⟩ := ht
          simp only at hw' hview' hcurr'
          refine ⟨_, rfl, ?_⟩
          dsimp only
          by_cases hc : curr' < a
          · obtain ⟨w1, hw1eq, hw1, hv1⟩ := up_loop a (a - curr') w' curr' hw' (by omega)
            rw [hw1eq]
            dsimp only
            rw [down_loop_none a w1 a (by omega)]
            obtain ⟨hwf, hvf⟩ : WF (w1.writeBit false) ∧
                view (w1.writeBit false) = view w1 ++ [false] := writes_writeBit false w1 hw1
            refine ⟨hwf, ?_, (lastLen_append_single _ _ _).symm⟩
            rw [hvf, hv1, hview', lensBits_append_single, ← hcurr']
            simp [deltaBits, hc, List.append_assoc]
          · obtain ⟨w2, hw2eq, hw2, hv2⟩ := down_loop a (curr' - a) w' curr' hw' (by omega)
            rw [up_loop_none a w' curr' hc]
            dsimp only
            rw [hw2eq]
            dsimp only
            obtain ⟨hwf, hvf⟩ : WF (w2.writeBit false) ∧
                view (w2.writeBit false) = view w2 ++ [false] := writes_writeBit false w2 hw2
            refine ⟨hwf, ?_, (lastLen_append_single _ _ _).symm⟩
            rw [hvf, hv2, hview', lensBits_append_single, ← hcurr']
            simp [deltaBits, hc, List.append_assoc]
      refine ⟨hI2.1, ?_⟩
      rw [hI2.2.1, hv5, hvs]
      simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append,
        List.flatten_cons, List.flatten_nil, List.append_nil, tableBits,
        ← getElem!_zero_eq_headD, List.append_assoc]
  obtain ⟨hwf, hview⟩ := hI
  refine ⟨hwf, ?_⟩
  show view res = _
  rw [hview, tablesBits, List.map_map]
  rfl

end Bzip2.Proofs.Compress.WriteLengths
