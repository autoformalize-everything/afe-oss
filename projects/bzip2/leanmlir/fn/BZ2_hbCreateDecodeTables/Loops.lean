import BZ2_hbCreateDecodeTables.Steps
import Bzip2.Proofs.Huffman.DecodeTables

/-!
# `BZ2_hbCreateDecodeTables`: the loops of the imported program

The seven loops of `huffman.c:180-199`, as the imported `fn` runs them (`Steps.lean`), each
proved to compute the Oracle's loop: `Bzip2.Proofs.Huffman.DecodeTables` writes the `for` loops
of `Bzip2.Oracle.Decompress.Huffman.createDecodeTables` as folds (`permLoop`, `countLoop`,
`sumLoop`, `limitLoop`, `fixLoop`, and `createDecodeTables_eq`), and each lemma here says that
running the nodes of one C loop leaves in memory what the fold computes.

`limit`, `base`, `perm` and `length` may point anywhere in live blocks, also into one block (in
`BZ2_decompress`, `decompress.c:345-351`, they are four fields of one `DState`), as long as the
regions do not overlap (`Call`).
-/

namespace Bzip2LeanMLIR.Fn.BZ2_hbCreateDecodeTables

open LeanMLIR Bzip2LeanMLIR.CFG
open Bzip2.Oracle.Decompress.Huffman Bzip2.Proofs.Huffman.DecodeTables

set_option linter.unusedSimpArgs false

/-! ### The arguments -/

/-- Slots 0 to 6 hold the arguments; no node writes them. -/
structure Args (st : St) (limit base perm len : Pointer) (mn mx a : Nat) : Prop where
  limit : st 0 = (PoisonOr.value limit : SLLVM.Ptr)
  base : st 1 = (PoisonOr.value base : SLLVM.Ptr)
  perm : st 2 = (PoisonOr.value perm : SLLVM.Ptr)
  len : st 3 = (PoisonOr.value len : SLLVM.Ptr)
  mn : st 4 = v32 mn
  mx : st 5 = v32 mx
  a : st 6 = v32 a

theorem Args.update {st : St} {limit base perm len : Pointer} {mn mx a : Nat}
    (h : Args st limit base perm len mn mx a) {k : Nat} (hk : 6 < k)
    (x : TyDenote.toType (slotTy fn.tys k)) :
    Args (Function.update st k x) limit base perm len mn mx a :=
  ⟨by rw [Function.update_of_ne (by omega)]; exact h.limit,
   by rw [Function.update_of_ne (by omega)]; exact h.base,
   by rw [Function.update_of_ne (by omega)]; exact h.perm,
   by rw [Function.update_of_ne (by omega)]; exact h.len,
   by rw [Function.update_of_ne (by omega)]; exact h.mn,
   by rw [Function.update_of_ne (by omega)]; exact h.mx,
   by rw [Function.update_of_ne (by omega)]; exact h.a⟩

/-! ### `perm`: which symbols, and how many -/

/-- The number of `j < alphaSize` with `minLen ≤ length[j] ≤ maxLen`: the entries of `perm`
that `huffman.c:181-183` sets. -/
def nPerm (L : Array UInt8) (mn mx : Nat) : Nat :=
  ((List.range L.size).filter fun j => mn ≤ L[j]!.toNat ∧ L[j]!.toNat ≤ mx).length

theorem nPerm_le (L : Array UInt8) (mn mx : Nat) : nPerm L mn mx ≤ L.size := by
  unfold nPerm
  exact (List.length_filter_le _ _).trans (by simp)

/-- The symbols `huffman.c:181-183` stores in `perm`, in order. -/
def permList (L : Array UInt8) (mn mx : Nat) : List Nat :=
  (List.range' mn (mx + 1 - mn)).flatMap fun i =>
    (List.range' 0 L.size).filter fun j => L[j]!.toNat == i

theorem permList_length (L : Array UInt8) (mn mx : Nat) :
    (permList L mn mx).length = nPerm L mn mx := by
  have h1 : permList L mn mx = (List.range' mn (mx + 1 - mn)).flatMap fun l =>
      (List.range L.size).filter fun j => (lensOf L).getD j 0 == l := by
    simp only [permList, symLen_eq, List.range_eq_range']
  rw [h1, flatMap_length, nPerm, List.countP_eq_length_filter]
  congr 1
  apply List.filter_congr
  intro j _
  rw [symLen_eq]
  simp only [decide_eq_decide]
  omega

/-- The Oracle's `perm` starts with `permList`. -/
theorem permLoop_get (L : Array UInt8) (mn mx : Nat) (ha : L.size ≤ 258) :
    ∀ k < nPerm L mn mx, (permLoop L mn mx).1[k]! = (permList L mn mx).getD k 0 := by
  have h := perm_outer L (List.range' mn (mx + 1 - mn)) (Array.replicate maxAlphaSize 0, 0) []
    ⟨by simp [maxAlphaSize], by simp, fun k hk => absurd hk (by simp)⟩ (by
      have := permList_length L mn mx
      simp only [permList] at this
      simp only [List.length_nil, Nat.zero_add, this]
      have := nPerm_le L mn mx
      simp only [maxAlphaSize]; omega)
  intro k hk
  rw [← permList_length] at hk
  exact h.2.2 k (by simpa [permList] using hk)

/-! ### What the call assumes -/

/-- The bits the function writes: `limit[0..23)`, `base[0..23)` and `perm[0..np)`. -/
def Written (limit base perm : Pointer) (np : Nat) (b : BlockId) (k : Nat) : Prop :=
  (b = limit.id ∧ 8 * limit.offset.toNat ≤ k ∧ k < 8 * (limit.offset.toNat + 4 * 23)) ∨
  (b = base.id ∧ 8 * base.offset.toNat ≤ k ∧ k < 8 * (base.offset.toNat + 4 * 23)) ∨
  (b = perm.id ∧ 8 * perm.offset.toNat ≤ k ∧ k < 8 * (perm.offset.toNat + 4 * np))

/-- The bytes `[p.offset, p.offset + m)` of `p`'s block and `[q.offset, q.offset + n)` of `q`'s do
not overlap. -/
def Apart (p : Pointer) (m : Nat) (q : Pointer) (n : Nat) : Prop :=
  Disj p.id (8 * p.offset.toNat) (8 * (p.offset.toNat + m)) q.id (8 * q.offset.toNat)
    (8 * (q.offset.toNat + n))

/-- The call: `alphaSize = L.size ≤ 258`, the lengths `L` at most 21 and at `length`, `minLen`
and `maxLen` `Int32`s with `maxLen ≤ 21` when the loops over `minLen..maxLen` run; `limit` and
`base` point at 23 words, `perm` at `nPerm` words, `length` at `alphaSize` bytes, all inside live
blocks of `s0` and below `2^64`, and no two of these regions overlap. -/
structure Call (s0 : GlobalState) (limit base perm len : Pointer) (mn mx : Nat)
    (L : Array UInt8) : Prop where
  a258 : L.size ≤ 258
  len21 : ∀ j < L.size, L[j]!.toNat ≤ 21
  mn1 : mn + 1 < 2 ^ 31
  mx31 : mx < 2 ^ 31
  mx21 : mn ≤ mx → mx ≤ 21
  bytes : Bytes s0 len L
  len64 : len.offset.toNat + L.size ≤ 2 ^ 64
  limitL : Live s0 limit (4 * 23)
  limit64 : limit.offset.toNat + 4 * 23 ≤ 2 ^ 64
  baseL : Live s0 base (4 * 23)
  base64 : base.offset.toNat + 4 * 23 ≤ 2 ^ 64
  permL : Live s0 perm (4 * nPerm L mn mx)
  perm64 : perm.offset.toNat + 4 * nPerm L mn mx ≤ 2 ^ 64
  dLB : Apart limit (4 * 23) base (4 * 23)
  dLP : Apart limit (4 * 23) perm (4 * nPerm L mn mx)
  dBP : Apart base (4 * 23) perm (4 * nPerm L mn mx)
  dNL : Apart len L.size limit (4 * 23)
  dNB : Apart len L.size base (4 * 23)
  dNP : Apart len L.size perm (4 * nPerm L mn mx)

section
variable {X : Env} {s0 : GlobalState} {limit base perm len : Pointer} {mn mx : Nat}
  {L : Array UInt8}

/-! ### The loop filling `perm` (`huffman.c:180-183`, nodes 1 to 6) -/

theorem perm_store_sub (K : Call s0 limit base perm len mn mx L) (k : Nat)
    (hk : k < nPerm L mn mx) :
    ∀ x, 8 * (perm.offset.toNat + 4 * k) ≤ x → x < 8 * (perm.offset.toNat + 4 * k) + 32 →
      Written limit base perm (nPerm L mn mx) perm.id x :=
  fun _ h1 h2 => Or.inr (Or.inr ⟨rfl, by omega, by omega⟩)

/-- The inner loop over `j` (nodes 2 to 5) for one length `i`: appends the symbols of length `i`
to `perm`. -/
theorem perm_inner (K : Call s0 limit base perm len mn mx L) (i : Nat) (hi : i < 2 ^ 31) :
    ∀ t j (acc : List Nat) (s : GlobalState) (st : St), j + t = L.size →
      Args st limit base perm len mn mx L.size →
      st 8 = v32 i → st 9 = v32 acc.length → st 10 = v32 j →
      Frame s0 s (Written limit base perm (nPerm L mn mx)) → Bytes s len L → Syms s perm acc →
      acc.length + ((List.range' j t).filter fun j => L[j]!.toNat == i).length ≤ nPerm L mn mx →
      ∃ st' s', Steps X 2 st s 2 st' s' ∧ Args st' limit base perm len mn mx L.size ∧
        st' 8 = v32 i ∧
        st' 9 = v32 (acc ++ (List.range' j t).filter fun j => L[j]!.toNat == i).length ∧
        st' 10 = v32 L.size ∧
        Frame s0 s' (Written limit base perm (nPerm L mn mx)) ∧ Bytes s' len L ∧
        Syms s' perm (acc ++ (List.range' j t).filter fun j => L[j]!.toNat == i) := by
  have ha := K.a258
  have hl64 := K.len64
  have hp64 := K.perm64
  have hnp := nPerm_le L mn mx
  intro t
  induction t with
  | zero =>
    intro j acc s st hj hA h8 h9 h10 hF hB hS _
    simp only [List.range'_zero, List.filter_nil, List.append_nil]
    exact ⟨st, s, Steps.refl _ _ _, hA, h8, h9, by rw [h10, show j = L.size by omega], hF, hB, hS⟩
  | succ t ih =>
    intro j acc s st hj hA h8 h9 h10 hF hB hS hle
    have hjL : j < L.size := by omega
    have e2 := step2_lt (env X) st s L.size j (by omega) (by omega) hA.a h10 hjL
    rw [List.range'_succ, List.filter_cons] at hle ⊢
    by_cases hLj : L[j]!.toNat = i
    · have hb : (L[j]!.toNat == i) = true := by simp [hLj]
      simp only [hb, ite_true, List.length_cons] at hle ⊢
      have e3 := step3_eq (env X) st s j i len L[j]!.toBitVec (by omega) hi h10 hA.len h8
        (by omega) (hB j hjL) (by simpa using hLj)
      obtain ⟨u, hu⟩ := (K.permL.frame hF).bits
        (off := 8 * (perm.offset.toNat + 4 * acc.length)) (w := 32) (by omega)
      let st1 : St := Function.update st 11 (st 11)
      obtain ⟨s', e4, hSt⟩ := step4 (env X) st1 s acc.length j perm u
        (by omega) (by simp [st1, h9]) (by simp [st1, hA.perm]) (by simp [st1, h10]) (by omega) hu
      let st2 : St := Function.update st1 11 (v32 (acc.length + 1 : Nat))
      have e5 := step5 (env X) st2 s' j (by omega) (by simp [st2, st1, h10])
      let st3 : St := Function.update (Function.update st2 9 (st2 11)) 10 (v32 (j + 1 : Nat))
      have hF' := hF.store hSt (perm_store_sub K acc.length (by omega))
      have hB' := hB.keep hSt (K.dNP.mono (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega))
      have hS' := hS.push j hSt
      have hA3 : Args st3 limit base perm len mn mx L.size :=
        (((hA.update (by omega) _).update (by omega) _).update (by omega) _).update (by omega) _
      obtain ⟨st', s'', hR, hA', h8', h9', h10', hF'', hB'', hS''⟩ := ih (j + 1) (acc ++ [j]) s' st3
        (by omega) hA3 (by simp [st3, st2, st1, h8]) (by simp [st3, st2, st1])
        (by simp [st3]) hF' hB' hS' (by simp only [List.length_append, List.length_singleton]; omega)
      refine ⟨st', s'', (Steps.of_step e2).trans ((Steps.of_step e3).trans
        ((Steps.of_step e4).trans ((Steps.of_step e5).trans hR))), hA', h8', ?_, h10', hF'', hB'',
        ?_⟩
      · simpa using h9'
      · simpa using hS''
    · have hb : (L[j]!.toNat == i) = false := by simp [hLj]
      simp only [hb, Bool.false_eq_true, ite_false] at hle ⊢
      have e3 := step3_ne (env X) st s j i len L[j]!.toBitVec (by omega) hi h10 hA.len h8
        (by omega) (hB j hjL) (by simpa using hLj)
      let st1 : St := Function.update st 11 (st 9)
      have e5 := step5 (env X) st1 s j (by omega) (by simp [st1, h10])
      let st2 : St := Function.update (Function.update st1 9 (st1 11)) 10 (v32 (j + 1 : Nat))
      have hA2 : Args st2 limit base perm len mn mx L.size :=
        ((hA.update (by omega) _).update (by omega) _).update (by omega) _
      obtain ⟨st', s', hR, hA', h8', h9', h10', hF', hB', hS'⟩ := ih (j + 1) acc s st2
        (by omega) hA2 (by simp [st2, st1, h8]) (by simp [st2, st1, h9]) (by simp [st2])
        hF hB hS hle
      exact ⟨st', s', (Steps.of_step e2).trans ((Steps.of_step e3).trans
        ((Steps.of_step e5).trans hR)), hA', h8', h9', h10', hF', hB', hS'⟩

end

end Bzip2LeanMLIR.Fn.BZ2_hbCreateDecodeTables
