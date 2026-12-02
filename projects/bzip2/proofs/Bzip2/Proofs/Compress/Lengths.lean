import Bzip2.Proofs.Compress.Writer
import Bzip2.Proofs.Compress.Parse

/-!
# The code lengths: what the specification reads

The compressor writes each coding table's code lengths as the first length in 5 bits and then,
for each symbol of the alphabet, the steps from the length so far to the symbol's length, `10`
for each step up and `11` for each step down, and a `0` (`compress.c:531-539`: the start at
`compress.c:532-533`, the steps and the `0` at `compress.c:535-537`). The first symbol takes no
step, since the start is its length (`compress.c:532`, `compress.c:535-536`).
`Spec.Format.readTables` reads the tables back (`decompress.c:323-335`): 5 bits, then for each
symbol bits that step the length up (`10`) or down (`11`) until a `0` ends it
(`decompress.c:328-331`). It checks that the length so far is in `1 .. 20` before each step and
before the `0` that ends the steps (`decompress.c:327`).

This module defines the bits (`deltaBits`, `lensBits`, `tableBits`, `tablesBits`) and proves
`reads_readTables`: the specification reads the bits of any tables whose lengths are all in
`1 .. 20` back as those tables, with `Quirks.upstream`, which does not check their Kraft sums
(as C does not). (The compressor's lengths are in `1 .. 17`, `compress.c:449-451`
and `compress.c:488-489`: `Bzip2.Proofs.Huffman.choose_lengths`.) The pieces are
`reads_readDelta` (one length), the loop
of `readLengths` (`reads_lengthsLoop`) and `reads_readLengths` (one table).

Edge cases settled here.

* The range check precedes each step and the `0` that ends the steps, so it is made at every
  length on the way, the first included. The steps go straight from one length to the next, so
  every length on the way is
  between two lengths of the table, hence in `1 .. 20`; this is why legality of the table's
  lengths is all that is assumed.
* `readLengths` passes the number of bits left to `readDelta` as its fuel, which the
  specification uses only to end the recursion. A step of the written code takes two bits and
  one unit of fuel, and the `0` that ends the steps is read before any fuel is looked at, so the
  fuel never runs out here.
* The start is `lens.headD 0`, which is the first length (below 32, so that it fits in 5
  bits) of a nonempty table. An empty table would write `0` for the start and no steps; a
  block's alphabet has `nInUse + 2` symbols (`compress.c:266`), so a table is never empty in a
  stream, but the statement holds for it.
-/

namespace Bzip2.Proofs.Compress.Lengths

open Bzip2.Spec.Format Bzip2.Proofs.Compress.Writer Bzip2.Proofs.Compress.Parse
  Bzip2.Proofs.Huffman.Tables

/-- The steps from the length `curr` to `len`: `10` for each step up, `11` for each step down. -/
def deltaBits (curr len : Nat) : List Bool :=
  if curr < len then (List.replicate (len - curr) [true, false]).flatten
  else (List.replicate (curr - len) [true, true]).flatten

/-- The bits for the lengths `lens` that follow a length `curr`: the steps to each, then `0`. -/
def lensBits : Nat → List Nat → List Bool
  | _, [] => []
  | curr, len :: lens => deltaBits curr len ++ [false] ++ lensBits len lens

/-- The bits of one table: the first length in 5 bits, then the steps to every length (the
first of them needs none). -/
def tableBits (lens : List Nat) : List Bool :=
  written 5 (lens.headD 0) ++ lensBits (lens.headD 0) lens

/-- The bits of the tables, one after the other. -/
def tablesBits (tables : List (List Nat)) : List Bool := (tables.map tableBits).flatten

/-! ### The steps between two lengths -/

theorem deltaBits_self (c : Nat) : deltaBits c c = [] := by
  simp [deltaBits]

theorem deltaBits_up {curr len : Nat} (h : curr < len) :
    deltaBits curr len = [true, false] ++ deltaBits (curr + 1) len := by
  unfold deltaBits
  by_cases h' : curr + 1 < len
  · simp only [h, h', ↓reduceIte, show len - curr = (len - (curr + 1)) + 1 by omega,
      List.replicate_succ]
    simp
  · simp only [h, h', ↓reduceIte, show len - curr = 1 by omega,
      show curr + 1 - len = 0 by omega]
    simp

theorem deltaBits_down {curr len : Nat} (h : len < curr) :
    deltaBits curr len = [true, true] ++ deltaBits (curr - 1) len := by
  unfold deltaBits
  have h0 : ¬ curr < len := by omega
  by_cases h' : curr - 1 < len
  · simp only [h0, h', ↓reduceIte, show curr - len = 1 by omega,
      show len - (curr - 1) = 0 by omega]
    simp
  · simp only [h0, h', ↓reduceIte, show curr - len = (curr - 1 - len) + 1 by omega,
      List.replicate_succ]
    simp

/-- Each step is two bits. -/
theorem length_deltaBits (curr len : Nat) :
    (deltaBits curr len).length = 2 * (if curr < len then len - curr else curr - len) := by
  unfold deltaBits
  split <;> simp <;> omega

/-! ### One length -/

/-- A `0` right away ends the steps: the reader returns the length it is at. -/
theorem reads_readDelta_zero (curr fuel : Nat) (hc1 : 1 ≤ curr) (hc2 : curr ≤ 20)
    (rest : List Bool) :
    Reads (readDelta fuel curr) (false :: rest) curr rest := by
  rw [readDelta.eq_1]
  refine Reads.bind (reads_require _ (by simp [hc1, hc2]) _ _) ?_
  refine Reads.bind (reads_readBit false rest) ?_
  simp only [Bool.not_false, ↓reduceIte]
  exact Reads.pure curr rest

/-- A step `1 down` moves the length by one and goes on with one unit of fuel less. -/
theorem reads_readDelta_step {len : Nat} (curr fuel : Nat) (hc1 : 1 ≤ curr) (hc2 : curr ≤ 20)
    (down : Bool) (rest rest' : List Bool)
    (h : Reads (readDelta fuel (if down = true then curr - 1 else curr + 1)) rest len rest') :
    Reads (readDelta (fuel + 1) curr) (true :: down :: rest) len rest' := by
  rw [readDelta.eq_1]
  refine Reads.bind (reads_require _ (by simp [hc1, hc2]) _ _) ?_
  refine Reads.bind (reads_readBit true (down :: rest)) ?_
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine Reads.bind (reads_readBit down rest) ?_
  exact h

/-- Reading the steps from `curr` to `len` and the `0` that ends them: with fuel for each step
(`d` of them), the reader returns `len` and leaves what follows. Both lengths are in
`1 .. 20`, and so is every length on the way (`decompress.c:327`). -/
theorem reads_readDelta (len : Nat) (hl1 : 1 ≤ len) (hl2 : len ≤ 20) :
    ∀ (d curr fuel : Nat) (rest : List Bool), 1 ≤ curr → curr ≤ 20 →
      (if curr < len then len - curr else curr - len) = d → d ≤ fuel →
      Reads (readDelta fuel curr) (deltaBits curr len ++ [false] ++ rest) len rest := by
  intro d
  induction d with
  | zero =>
    intro curr fuel rest hc1 hc2 hd _
    have hcl : curr = len := by split at hd <;> omega
    subst hcl
    rw [deltaBits_self, List.nil_append, List.singleton_append]
    exact reads_readDelta_zero curr fuel hc1 hc2 rest
  | succ d ih =>
    intro curr fuel rest hc1 hc2 hd hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    by_cases hlt : curr < len
    · have hd' : (if curr + 1 < len then len - (curr + 1) else curr + 1 - len) = d := by
        simp only [hlt, ↓reduceIte] at hd
        split <;> omega
      have hr := ih (curr + 1) f rest (by omega) (by omega) hd' (by omega)
      rw [deltaBits_up hlt]
      simp only [List.cons_append, List.nil_append]
      exact reads_readDelta_step curr f hc1 hc2 false _ _ (by simpa using hr)
    · have hgt : len < curr := by
        simp only [hlt, ↓reduceIte] at hd
        omega
      have hd' : (if curr - 1 < len then len - (curr - 1) else curr - 1 - len) = d := by
        simp only [hlt, ↓reduceIte] at hd
        split <;> omega
      have hr := ih (curr - 1) f rest (by omega) (by omega) hd' (by omega)
      rw [deltaBits_down hgt]
      simp only [List.cons_append, List.nil_append]
      exact reads_readDelta_step curr f hc1 hc2 true _ _ (by simpa using hr)

/-! ### One table -/

/-- The body of the loop of `readLengths`: read the next length from the current one, giving
the bits left as fuel. -/
private def lengthsBody (_ : Nat) (s : Nat × List Nat) : Parser (ForInStep (Nat × List Nat)) := do
  let bits ← get
  let x ← readDelta bits.length s.1
  pure (ForInStep.yield (x, x :: s.2))

private theorem readLengths_eq (size : Nat) :
    readLengths size = (readNat 5 >>= fun curr =>
      forIn [:size] (curr, ([] : List Nat)) lengthsBody >>= fun s => pure s.2.reverse) := rfl

/-- The loop of `readLengths` over the lengths `ls`, from the length `curr`: it reads each of
them and collects them, last first, in front of `acc`. The start `curr` is legal if there is a
length to read. -/
private theorem reads_lengthsLoop : ∀ (ls : List Nat), (∀ x ∈ ls, 1 ≤ x ∧ x ≤ 20) →
    ∀ (k curr : Nat) (acc : List Nat) (rest : List Bool), (ls ≠ [] → 1 ≤ curr ∧ curr ≤ 20) →
      ∃ c, Reads (forIn (List.range' k ls.length 1) (curr, acc) lengthsBody)
        (lensBits curr ls ++ rest) (c, ls.reverse ++ acc) rest := by
  intro ls
  induction ls with
  | nil =>
    intro _ k curr acc rest _
    exact ⟨curr, by simpa [lensBits] using Reads.pure (curr, acc) rest⟩
  | cons len ls ih =>
    intro hl k curr acc rest hc
    obtain ⟨hc1, hc2⟩ := hc (List.cons_ne_nil _ _)
    obtain ⟨hl1, hl2⟩ := hl len (List.mem_cons_self ..)
    obtain ⟨c, hc'⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (k + 1) len (len :: acc)
      rest (fun _ => ⟨hl1, hl2⟩)
    refine ⟨c, ?_⟩
    rw [List.length_cons, List.range'_succ, List.forIn_cons]
    have hstep : Reads (lengthsBody k (curr, acc))
        (lensBits curr (len :: ls) ++ rest) (ForInStep.yield (len, len :: acc))
        (lensBits len ls ++ rest) := by
      have hs : lensBits curr (len :: ls) ++ rest =
          deltaBits curr len ++ [false] ++ (lensBits len ls ++ rest) := by
        simp [lensBits, List.append_assoc]
      unfold lengthsBody
      refine Reads.get ?_
      refine Reads.bind (a := len) ?_ (Reads.pure _ _)
      rw [hs]
      refine reads_readDelta len hl1 hl2 _ curr _ _ hc1 hc2 rfl ?_
      simp only [List.length_append, length_deltaBits, List.length_singleton]
      omega
    refine Reads.bind hstep ?_
    simp only
    simpa [List.reverse_cons, List.append_assoc] using hc'

/-- The specification reads the bits of one table of `t.length` lengths in `1 .. 20` back as
the table. -/
theorem reads_readLengths (t : List Nat) (hl : ∀ x ∈ t, 1 ≤ x ∧ x ≤ 20) (rest : List Bool) :
    Reads (readLengths t.length) (tableBits t ++ rest) t rest := by
  have hhead : t.headD 0 < 2 ^ 5 := by
    cases t with
    | nil => decide
    | cons x xs =>
      have := (hl x (List.mem_cons_self ..)).2
      simp only [List.headD_cons]
      omega
  have hcurr : t ≠ [] → 1 ≤ t.headD 0 ∧ t.headD 0 ≤ 20 := by
    cases t with
    | nil => intro h; exact absurd rfl h
    | cons x xs => intro _; exact hl x (List.mem_cons_self ..)
  obtain ⟨c, hloop⟩ := reads_lengthsLoop t hl 0 (t.headD 0) [] rest hcurr
  rw [readLengths_eq]
  refine Reads.bind (a := t.headD 0) (s' := lensBits (t.headD 0) t ++ rest) (by
    simpa only [tableBits, List.append_assoc] using
      reads_readNat 5 (t.headD 0) hhead (lensBits (t.headD 0) t ++ rest)) ?_
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_one_sub_one, Nat.div_one]
  refine Reads.bind (a := (c, t.reverse ++ [])) hloop ?_
  simpa using Reads.pure t rest

/-! ### The tables -/

/-- A `mapM` with a parser that ignores its argument depends only on the length of the list. -/
private theorem mapM_const_congr {α β γ : Type} (p : Parser γ) :
    ∀ (l₁ : List α) (l₂ : List β), l₁.length = l₂.length →
      l₁.mapM (fun _ => p) = l₂.mapM (fun _ => p)
  | [], [], _ => rfl
  | a :: l₁, b :: l₂, h => by
    simp only [List.mapM_cons]
    rw [mapM_const_congr p l₁ l₂ (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- The specification reads the bits of `groups` tables of `size` lengths each, all in
`1 .. 20`, back as those tables. -/
theorem reads_readTables (groups size : Nat) (tables : List (List Nat))
    (hg : tables.length = groups) (hs : ∀ t ∈ tables, t.length = size)
    (hlegal : ∀ t ∈ tables, ∀ x ∈ t, 1 ≤ x ∧ x ≤ 20) (rest : List Bool) :
    Reads (readTables .upstream groups size) (tablesBits tables ++ rest) tables rest := by
  unfold readTables
  simp only [Spec.Quirks.upstream_allowIncompleteHuffman,
    Spec.Quirks.upstream_allowOversubscribedHuffman, Bool.or_true, require_true, pure_bind,
    bind_pure]
  rw [mapM_const_congr (readLengths size) (List.range groups) tables (by simp [hg])]
  have h := reads_mapM (fun _ => readLengths size) tableBits id tables (fun x hx r => by
    have e : readLengths size = readLengths x.length := by rw [hs x hx]
    show Reads (readLengths size) (tableBits x ++ r) x r
    rw [e]
    exact reads_readLengths x (hlegal x hx) r) rest
  simpa [tablesBits, List.flatMap_def] using h

end Bzip2.Proofs.Compress.Lengths
