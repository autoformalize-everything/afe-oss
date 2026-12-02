import Bzip2.Proofs.Compress.Selectors
import Bzip2.Proofs.Rle.MtfEncode

/-!
# The selectors: the oracle's writing

`Stream.writeSelectors` writes the selectors of a block as the library's `sendMTFValues` does
(`compress.c:239`): the number of tables in 3 bits and the number of selectors in 15 bits
(`compress.c:519-520`), and then, for each selector, the unary code of its position in a
move-to-front list of the tables (`compress.c:521-524`): a `1` for each place before the
selector and a `0`. The list starts as `0, 1, .., nGroups - 1` (`compress.c:464`) and each
selector moves to its front (`compress.c:465-477`). The C code asserts `nGroups < 8`,
`nSelectors < 32768` and `nSelectors <= BZ_MAX_SELECTORS` (`compress.c:455-458`). It finds the
position and shifts the entries before it with one loop (`compress.c:469-474`) and then sets the
front (`compress.c:475`); the oracle finds the position with one loop and shifts with another.
`writes_writeSelectors` says that, on every well-formed writer (`Writer.WF`), the function gives
a well-formed writer that holds the bits of the old one followed by `selBits`, the bits of the
selectors defined in `Bzip2.Proofs.Compress.Selectors`.

The loop over the selectors keeps the list `pos` as `orderAfter (List.range nGroups) q`, the
specification's move-to-front list after the selectors `q` read so far. While every selector is
below `nGroups` it is a permutation of `List.range nGroups`, so it holds the next selector, and
the search loop (`while pos[j]! != sel`) ends at the first place of the selector in it
(`search_loop`). The shift loop (`shift_loop`) moves the entries before that place up by one,
and `pos.set! 0 sel` puts the selector in front: the list becomes `sel :: order.erase sel`.

Edge cases.

* The search for a selector ends only if the selector is in `pos`, so the theorem assumes every
  selector is below `nGroups` (`hlt`). The C loop (`compress.c:469-474`) has the same
  precondition: `pos` has `BZ_N_GROUPS` entries of which only the first `nGroups` are set
  (`compress.c:463-464`), so a selector outside them would make it read and write past them. The
  selectors the compressor makes are table indices below `nGroups` (`compress.c:399-401`).
* The number of tables and the number of selectors must fit the 3 and 15 bits written: these
  are the hypotheses `hg` and `hsz`, which the C code asserts (`compress.c:455-458`).
  `writeBits` keeps only the low `n` bits of its value, which `bsW` does not
  (`compress.c:76`), so the two agree only on values that fit.
* No selectors at all needs no special case: the loop over them runs zero times and only the
  3 and 15 bits are written.
-/

namespace Bzip2.Proofs.Compress.WriteSelectors

open Bzip2.Oracle Bzip2.Oracle.BitIO
open Bzip2.Proofs.Compress.Writer (WF Writes view writes_writeBit writes_writeBits writes_foldl)
open Bzip2.Proofs.Compress.Selectors (positions selBits unary)
open Bzip2.Proofs.Rle.MtfEncode (loop_unfold forIn_inv)
open Bzip2.Proofs.Huffman.Tables (written)

/-! ### The move-to-front list of the tables -/

/-- The move-to-front list of the tables after the selectors `q`, from the list `order`: each
selector moves to the front (`compress.c:469-475`). -/
def orderAfter (order q : List Nat) : List Nat := q.foldl (fun o s => s :: o.erase s) order

/-- One more selector `a` moves it to the front of the list. -/
theorem orderAfter_append_single (order q : List Nat) (a : Nat) :
    orderAfter order (q ++ [a]) = a :: (orderAfter order q).erase a := by
  simp [orderAfter, List.foldl_append]

/-- One more selector `a` adds its place in the list so far to the positions. -/
theorem positions_append_single (order q : List Nat) (a : Nat) :
    positions order (q ++ [a]) = positions order q ++ [(orderAfter order q).idxOf a] := by
  induction q generalizing order with
  | nil => simp [positions, orderAfter]
  | cons s q ih =>
    rw [List.cons_append, positions, ih]
    rfl

/-- While every selector is in the list, moving them to the front keeps the same tables. -/
theorem orderAfter_perm (order q : List Nat) (h : ∀ s ∈ q, s ∈ order) :
    (orderAfter order q).Perm order := by
  induction q generalizing order with
  | nil => exact List.Perm.refl _
  | cons s q ih =>
    have hs : s ∈ order := h s (by simp)
    have hp := List.perm_cons_erase hs
    refine (ih (s :: order.erase s) fun x hx => ?_).trans hp.symm
    exact hp.mem_iff.1 (h x (List.mem_cons_of_mem _ hx))

/-- Every entry before the first place of `a` is not `a`. -/
theorem getElem_ne_of_lt_idxOf (l : List Nat) (a : Nat) (i : Nat) (hi : i < l.idxOf a)
    (h : i < l.length) : l[i] ≠ a := by
  induction l generalizing i with
  | nil => simp at h
  | cons x l ih =>
    rw [List.idxOf_cons] at hi
    split at hi
    · omega
    · rename_i hx
      cases i with
      | zero => simpa [beq_iff_eq] using hx
      | succ i => exact ih i (by omega) (by simpa using h)

/-- Shifting the entries before the place `p` up by one and putting `a` in front: the entry at
`p` is replaced, the others keep their order. -/
theorem set_zero_shift (l : List Nat) (hl : l ≠ []) (a p : Nat) :
    (l.take 1 ++ l.take p ++ l.drop (p + 1)).set 0 a = a :: (l.take p ++ l.drop (p + 1)) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons y ys => simp

/-- Mapping every entry to the same single element gives that many copies of it. -/
theorem flatMap_const_singleton {α β : Type} (l : List α) (x : β) :
    l.flatMap (fun _ => [x]) = List.replicate l.length x := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih, List.replicate_succ]

/-! ### The loops of `writeSelectors` -/

/-- The search for a selector in the list of positions (`while pos[j]! != sel do j := j + 1`):
from `j`, it stops at the first `p ≥ j` with `pos[p]! = c`. -/
theorem search_loop_from (pos : Array Nat) (c p : Nat) (hp : pos[p]! = c)
    (F : Unit → Nat → Id (ForInStep Nat))
    (hF : ∀ j, F () j = if (pos[j]! != c) = true then .yield (j + 1) else .done j) :
    ∀ j, j ≤ p → (∀ i, j ≤ i → i < p → pos[i]! ≠ c) → forIn Lean.Loop.mk j F = p := by
  intro j
  induction hd : p - j generalizing j with
  | zero =>
    intro hj _
    have hjp : j = p := by omega
    subst hjp
    rw [loop_unfold, hF, ite_eq_right (by simp [hp])]
  | succ d ih =>
    intro hj hne
    have hlt : j < p := by omega
    rw [loop_unfold, hF, ite_eq_left (by simpa using hne j (Nat.le_refl _) hlt)]
    exact ih (j + 1) (by omega) (by omega) (fun i h1 h2 => hne i (by omega) h2)

/-- The search for `c` from the start: it ends at the first place of `c` in `pos`. -/
theorem search_loop (pos : Array Nat) (c p : Nat) (hp : pos[p]! = c)
    (hne : ∀ i, i < p → pos[i]! ≠ c) :
    (forIn Lean.Loop.mk 0 fun (_ : Unit) (j : Nat) =>
        if (pos[j]! != c) = true then pure (ForInStep.yield (j + 1))
        else pure (ForInStep.done j) : Id Nat) = p :=
  search_loop_from pos c p hp _ (fun _ => rfl) 0 (Nat.zero_le _) fun i _ h => hne i h

/-- The shift of the list of positions (`while k > 0 do pos := pos.set! k pos[k-1]!; k := k - 1`):
entries `0 .. k-1` move up by one, entry `0` stays. -/
theorem shift_loop_from (F : Unit → Array Nat × Nat → Id (ForInStep (Array Nat × Nat)))
    (hF : ∀ yy k, F () (yy, k) =
      if k > 0 then .yield (yy.set! k yy[k - 1]!, k - 1) else .done (yy, k)) (k : Nat) :
    ∀ (yy : Array Nat), k < yy.size →
      (forIn Lean.Loop.mk (yy, k) F).1.toList =
        yy.toList.take 1 ++ yy.toList.take k ++ yy.toList.drop (k + 1) := by
  induction k with
  | zero =>
    intro yy _
    rw [loop_unfold, hF, ite_eq_right (by omega)]
    show yy.toList = _
    rw [List.take_zero, List.append_nil, Nat.zero_add, List.take_append_drop]
  | succ k ih =>
    intro yy hk
    rw [loop_unfold, hF, ite_eq_left (by omega)]
    simp only [Nat.add_sub_cancel]
    rw [ih _ (by simp; omega)]
    have hlen : k + 1 < yy.toList.length := by simpa using hk
    simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]
    rw [List.take_set_of_le (by omega), List.take_set_of_le (by omega), List.drop_set,
      ite_eq_right (by omega), Nat.sub_self,
      List.drop_eq_getElem_cons (show k + 1 < yy.toList.length by omega), List.set_cons_zero,
      List.take_succ_eq_append_getElem (i := k) (by omega)]
    have hk' : k < yy.size := by omega
    simp [getElem!_pos yy k hk']

/-- The shift of the list of positions, run from the place `k` of the selector. -/
theorem shift_loop (yy : Array Nat) (k : Nat) (hk : k < yy.size) :
    (forIn Lean.Loop.mk (yy, k) fun (_ : Unit) (s : Array Nat × Nat) =>
        if s.2 > 0 then pure (ForInStep.yield (s.1.set! s.2 s.1[s.2 - 1]!, s.2 - 1))
        else pure (ForInStep.done (s.1, s.2)) : Id (Array Nat × Nat)).1.toList =
      yy.toList.take 1 ++ yy.toList.take k ++ yy.toList.drop (k + 1) :=
  shift_loop_from _ (fun _ _ => rfl) k yy hk

/-- `p` times `writeBit true`, as the loop `for _ in [0:p] do w := w.writeBit true` runs it
(`compress.c:522`). -/
theorem forIn_writeBit_true (p : Nat) (w : BitWriter) (hw : WF w) :
    ∃ w', (forIn [:p] w (fun _ s => pure (ForInStep.yield (s.writeBit true))) : Id BitWriter) =
      w' ∧ WF w' ∧ view w' = view w ++ List.replicate p true := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_one_sub_one, Nat.div_one, List.forIn_pure_yield_eq_foldl]
  have h : WF (List.foldl (fun w _ => w.writeBit true) w (List.range' 0 p)) ∧
      view (List.foldl (fun w _ => w.writeBit true) w (List.range' 0 p)) =
        view w ++ (List.range' 0 p).flatMap fun _ => [true] :=
    writes_foldl (List.range' 0 p) (fun _ w => w.writeBit true) (fun _ => [true])
      (fun _ _ => writes_writeBit true) w hw
  refine ⟨_, rfl, h.1, ?_⟩
  change view (List.foldl (fun w _ => w.writeBit true) w (List.range' 0 p)) = _
  rw [h.2, flatMap_const_singleton, List.length_range']

/-- The first two fields of the selectors, the number of tables and of selectors, are written
in 3 and 15 bits (`compress.c:519-520`). -/
theorem writes_header (nGroups size : Nat) (hg : nGroups < 8) (hsz : size < 2 ^ 15) :
    Writes (fun w => (w.writeBits 3 nGroups.toUInt32).writeBits 15 size.toUInt32)
      (written 3 nGroups ++ written 15 size) := by
  have h3 := writes_writeBits 3 (by omega) nGroups.toUInt32
  have h15 := writes_writeBits 15 (by omega) size.toUInt32
  have e3 : nGroups.toUInt32.toNat = nGroups := by
    rw [Nat.toUInt32_eq, UInt32.toNat_ofNat_of_lt' (by change _ < 2 ^ 32; omega)]
  have e15 : size.toUInt32.toNat = size := by
    rw [Nat.toUInt32_eq, UInt32.toNat_ofNat_of_lt' (by change _ < 2 ^ 32; omega)]
  rw [e3] at h3
  rw [e15] at h15
  exact h3.comp h15

/-- The oracle's `writeSelectors` appends the bits of the selectors (`selBits`) to the bits of
every well-formed writer. The tables are `nGroups < 8` in number and the selectors fewer than
`2 ^ 15`, each naming a table. -/
theorem writes_writeSelectors (tables : Compress.Huffman.Tables) (hg : tables.nGroups < 8)
    (hsz : tables.selector.size < 2 ^ 15) (hlt : ∀ s ∈ tables.selector.toList, s < tables.nGroups) :
    Writes (fun w => Compress.Stream.writeSelectors w tables)
      (selBits tables.nGroups tables.selector.toList) := by
  intro w hw
  obtain ⟨hwf1, hv1⟩ := writes_header tables.nGroups tables.selector.size hg hsz w hw
  unfold Compress.Stream.writeSelectors
  simp only [Id.run]
  rw [← Array.forIn_toList]
  generalize hres : forIn (m := Id) tables.selector.toList _ _ = res
  set w1 := (w.writeBits 3 tables.nGroups.toUInt32).writeBits 15
    tables.selector.size.toUInt32
  have hI : (∀ x ∈ tables.selector.toList, x < tables.nGroups) ∧ WF res.1 ∧
      view res.1 = view w1 ++
        ((positions (List.range tables.nGroups) tables.selector.toList).flatMap unary) ∧
      res.2.toList = orderAfter (List.range tables.nGroups) tables.selector.toList := by
    rw [← hres]
    apply forIn_inv (I := fun (q : List Nat) (s : BitWriter × Array Nat) =>
      (∀ x ∈ q, x < tables.nGroups) ∧ WF s.1 ∧
      view s.1 = view w1 ++ ((positions (List.range tables.nGroups) q).flatMap unary) ∧
      s.2.toList = orderAfter (List.range tables.nGroups) q)
    · refine ⟨by simp, hwf1, ?_, ?_⟩
      · simp [positions]
      · simp [orderAfter]
    · intro q a s ha hs
      obtain ⟨w', pos'⟩ := s
      obtain ⟨hq, hw', hview, hpos⟩ := hs
      simp only at hw' hview hpos
      refine ⟨_, rfl, ?_⟩
      dsimp only
      have ha' : a < tables.nGroups := hlt a ha
      have hperm := orderAfter_perm (List.range tables.nGroups) q
        (fun x hx => List.mem_range.2 (hq x hx))
      have hmem : a ∈ pos'.toList := by
        rw [hpos]
        exact hperm.mem_iff.2 (List.mem_range.2 ha')
      have hp : pos'.toList.idxOf a < pos'.toList.length := List.idxOf_lt_length_of_mem hmem
      have hsize : pos'.toList.idxOf a < pos'.size := by simpa using hp
      have hget : pos'[pos'.toList.idxOf a]! = a := by
        rw [getElem!_pos pos' _ hsize, ← Array.getElem_toList]
        exact List.getElem_idxOf hp
      have hne : ∀ i, i < pos'.toList.idxOf a → pos'[i]! ≠ a := by
        intro i hi
        have hi' : i < pos'.size := by omega
        rw [getElem!_pos pos' i hi', ← Array.getElem_toList]
        exact getElem_ne_of_lt_idxOf pos'.toList a i hi (by simpa using hi')
      obtain ⟨X, hX, hwX, hvX⟩ := forIn_writeBit_true (pos'.toList.idxOf a) w' hw'
      obtain ⟨hwY, hvY⟩ : WF (X.writeBit false) ∧ view (X.writeBit false) = view X ++ [false] :=
        writes_writeBit false X hwX
      rw [search_loop pos' a _ hget hne, hX]
      refine ⟨?_, hwY, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.1 hx with h | h
        · exact hq x h
        · rw [List.mem_singleton.1 h]
          exact ha'
      · rw [hvY, hvX, hview, positions_append_single, ← hpos]
        simp [unary]
      · rw [orderAfter_append_single, ← hpos, Array.set!_eq_setIfInBounds,
          Array.toList_setIfInBounds, shift_loop pos' _ hsize,
          set_zero_shift _ (List.ne_nil_of_mem hmem), ← List.eraseIdx_idxOf_eq_erase a pos'.toList,
          List.eraseIdx_eq_take_drop_succ]
  obtain ⟨-, hwf, hview, -⟩ := hI
  refine ⟨hwf, ?_⟩
  show view res.1 = _
  rw [hview, hv1, selBits, Array.length_toList]
  simp only [List.append_assoc]

end Bzip2.Proofs.Compress.WriteSelectors
