import BZ2_hbCreateDecodeTables.Steps
import BZ2_hbCreateDecodeTables.Folds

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
open Bzip2.Oracle.Decompress.Huffman Bzip2.Proofs.Huffman.DecodeTables Bzip2.Proofs.Huffman.Loops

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

/-- The loop over `i = minLen..maxLen` (nodes 1 to 6), from length `i` on: appends the symbols of
each length to `perm`. -/
theorem perm_outer (K : Call s0 limit base perm len mn mx L) (hmx : mx ≤ 21) :
    ∀ t i (acc : List Nat) (s : GlobalState) (st : St), i + t = mx + 1 →
      Args st limit base perm len mn mx L.size → st 7 = v32 acc.length → st 8 = v32 i →
      Frame s0 s (Written limit base perm (nPerm L mn mx)) → Bytes s len L → Syms s perm acc →
      acc.length + ((List.range' i t).flatMap fun i =>
        (List.range' 0 L.size).filter fun j => L[j]!.toNat == i).length ≤ nPerm L mn mx →
      ∃ st' s', Steps X 1 st s 1 st' s' ∧ Args st' limit base perm len mn mx L.size ∧
        st' 8 = v32 (mx + 1 : Nat) ∧
        Frame s0 s' (Written limit base perm (nPerm L mn mx)) ∧ Bytes s' len L ∧
        Syms s' perm (acc ++ (List.range' i t).flatMap fun i =>
          (List.range' 0 L.size).filter fun j => L[j]!.toNat == i) := by
  have ha := K.a258
  intro t
  induction t with
  | zero =>
    intro i acc s st hi hA _ h8 hF hB hS _
    simp only [List.range'_zero, List.flatMap_nil, List.append_nil]
    exact ⟨st, s, Steps.refl _ _ _, hA, by rw [h8, show i = mx + 1 by omega], hF, hB, hS⟩
  | succ t ih =>
    intro i acc s st hi hA h7 h8 hF hB hS hle
    rw [List.range'_succ, List.flatMap_cons, List.length_append] at hle
    have e1 := step1_le (env X) st s mx i (by omega) (by omega) hA.mx h8 (by omega)
    let st1 : St := Function.update (Function.update (Function.update st 9 (st 7)) 10 (v32 0)) 12
      (st 12)
    have hA1 : Args st1 limit base perm len mn mx L.size :=
      ((hA.update (by omega) _).update (by omega) _).update (by omega) _
    obtain ⟨st2, s2, hR2, hA2, h82, h92, h102, hF2, hB2, hS2⟩ :=
      perm_inner (X := X) K i (by omega) L.size 0 acc s st1 (by omega) hA1 (by simp [st1, h8])
        (by simp [st1, h7]) (by simp [st1]) hF hB hS (by omega)
    have e2 := step2_ge (env X) st2 s2 L.size L.size (by omega) (by omega) hA2.a h102 le_rfl
    have e6 := step6 (env X) st2 s2 i (by omega) h82
    let st3 : St := Function.update (Function.update st2 7 (st2 9)) 8 (v32 (i + 1 : Nat))
    have hA3 : Args st3 limit base perm len mn mx L.size :=
      (hA2.update (by omega) _).update (by omega) _
    obtain ⟨st', s', hR, hA', h8', hF', hB', hS'⟩ := ih (i + 1) _ s2 st3 (by omega) hA3
      (by simp [st3, h92]) (by simp [st3]) hF2 hB2 hS2 (by simp only [List.length_append]; omega)
    refine ⟨st', s', (Steps.of_step e1).trans (hR2.trans ((Steps.of_step e2).trans
      ((Steps.of_step e6).trans hR))), hA', h8', hF', hB', ?_⟩
    rw [List.range'_succ, List.flatMap_cons]
    simpa [List.append_assoc] using hS'

/-- From the entry to `bb33` (nodes 0 to 6, then node 1 on to node 7): `perm[0..nPerm)` holds
`permList`, nothing else is written. -/
theorem perm_phase (K : Call s0 limit base perm len mn mx L) (st : St)
    (hA : Args st limit base perm len mn mx L.size) :
    ∃ st' s', Steps X 0 st s0 7 st' s' ∧ Args st' limit base perm len mn mx L.size ∧
      st' 12 = v32 0 ∧ Frame s0 s' (Written limit base perm (nPerm L mn mx)) ∧ Bytes s' len L ∧
      Syms s' perm (permList L mn mx) := by
  have e0 := step0 (env X) st s0
  let st1 : St := Function.update (Function.update st 7 (v32 0)) 8 (st 4)
  have hA1 : Args st1 limit base perm len mn mx L.size := (hA.update (by omega) _).update (by omega) _
  have h81 : st1 8 = v32 mn := by simp [st1, hA.mn]
  -- the loop, if `minLen ≤ maxLen`
  obtain ⟨st2, s2, hR, hA2, h82, hF2, hB2, hS2, hgt, h31⟩ : ∃ st2 s2, Steps X 1 st1 s0 1 st2 s2 ∧
      Args st2 limit base perm len mn mx L.size ∧ st2 8 = v32 (max mn (mx + 1) : Nat) ∧
      Frame s0 s2 (Written limit base perm (nPerm L mn mx)) ∧ Bytes s2 len L ∧
      Syms s2 perm (permList L mn mx) ∧ mx < max mn (mx + 1) ∧ max mn (mx + 1) < 2 ^ 31 := by
    have h1 := K.mn1
    by_cases hle : mn ≤ mx
    · obtain ⟨st2, s2, hR, hA2, h82, hF2, hB2, hS2⟩ := perm_outer (X := X) K (K.mx21 hle)
        (mx + 1 - mn) mn [] s0 st1 (by omega) hA1 (by simp [st1]) h81 (Frame.refl _ _) K.bytes
        (fun k hk => absurd hk (by simp)) (by
          have := permList_length L mn mx
          simp only [permList] at this
          simp [this])
      have := K.mx21 hle
      refine ⟨st2, s2, hR, hA2, by rw [h82, max_eq_right (by omega)], hF2, hB2, ?_, by omega,
        by omega⟩
      simpa [permList] using hS2
    · refine ⟨st1, s0, Steps.refl _ _ _, hA1, by rw [h81, max_eq_left (by omega)], Frame.refl _ _,
        K.bytes, ?_, by omega, by omega⟩
      rw [show permList L mn mx = [] by simp [permList, show mx + 1 - mn = 0 by omega]]
      exact fun k hk => absurd hk (by simp)
  have e1 := step1_gt (env X) st2 s2 mx (max mn (mx + 1)) K.mx31 h31 hA2.mx h82 hgt
  refine ⟨_, s2, (Steps.of_step e0).trans (hR.trans (Steps.of_step e1)),
    ((hA2.update (by omega) _).update (by omega) _).update (by omega) _, by simp, hF2, hB2, hS2⟩

/-! ### Stores into `base` and `limit` keep everything else -/

theorem Words.congr {s : GlobalState} {p : Pointer} {n : Nat} {v v' : Array Int}
    (h : Words s p n v) (e : ∀ k < n, v[k]! = v'[k]!) : Words s p n v' :=
  fun k hk => by rw [← e k hk]; exact h k hk

/-- A store into `base[k]`, `k < 23`, keeps the frame, `length`, `perm[0..nPerm)` and `limit`. -/
theorem keep_base (K : Call s0 limit base perm len mn mx L) {s s' : GlobalState} {k : Nat}
    (hk : k < 23) {x : BitVec 32}
    (hSt : Stored s s' base.id (8 * (base.offset.toNat + 4 * k)) 32 x) :
    (Frame s0 s (Written limit base perm (nPerm L mn mx)) →
      Frame s0 s' (Written limit base perm (nPerm L mn mx))) ∧
    (Bytes s len L → Bytes s' len L) ∧
    (Syms s perm (permList L mn mx) → Syms s' perm (permList L mn mx)) ∧
    (∀ v, Words s limit 23 v → Words s' limit 23 v) := by
  have hP := permList_length L mn mx
  refine ⟨fun hF => hF.store hSt fun _ h1 h2 => Or.inr (Or.inl ⟨rfl, by omega, by omega⟩),
    fun hB => hB.keep hSt ?_, fun hS => hS.keep hSt ?_, fun v hW => hW.keep hSt ?_⟩
  · exact Disj.mono K.dNB (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [hP]
    exact Disj.mono (Disj.symm K.dBP) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  · exact Disj.mono K.dLB (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- A store into `limit[k]`, `k < 23`, keeps the frame, `perm[0..nPerm)` and `base`. -/
theorem keep_limit (K : Call s0 limit base perm len mn mx L) {s s' : GlobalState} {k : Nat}
    (hk : k < 23) {x : BitVec 32}
    (hSt : Stored s s' limit.id (8 * (limit.offset.toNat + 4 * k)) 32 x) :
    (Frame s0 s (Written limit base perm (nPerm L mn mx)) →
      Frame s0 s' (Written limit base perm (nPerm L mn mx))) ∧
    (Syms s perm (permList L mn mx) → Syms s' perm (permList L mn mx)) ∧
    (∀ v, Words s base 23 v → Words s' base 23 v) := by
  have hP := permList_length L mn mx
  refine ⟨fun hF => hF.store hSt fun _ h1 h2 => Or.inl ⟨rfl, by omega, by omega⟩,
    fun hS => hS.keep hSt ?_, fun v hW => hW.keep hSt ?_⟩
  · rw [hP]
    exact Disj.mono (Disj.symm K.dLP) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  · exact Disj.mono (Disj.symm K.dLB) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)

/-! ### `for (i = 0; i < BZ_MAX_CODE_LEN; i++) base[i] = 0` (`huffman.c:185`, nodes 7 and 8) -/

theorem zero_base (K : Call s0 limit base perm len mn mx L) (st0 : St) (s1 : GlobalState)
    (hA : Args st0 limit base perm len mn mx L.size) (h12 : st0 12 = v32 0)
    (hF : Frame s0 s1 (Written limit base perm (nPerm L mn mx))) (hB : Bytes s1 len L)
    (hS : Syms s1 perm (permList L mn mx)) :
    ∀ k : Nat, k ≤ 23 → ∃ st s, Steps X 7 st0 s1 7 st s ∧ Args st limit base perm len mn mx L.size ∧
      st 12 = v32 k ∧ Frame s0 s (Written limit base perm (nPerm L mn mx)) ∧ Bytes s len L ∧
      Syms s perm (permList L mn mx) ∧
      ∀ k' < k, Bits s base.id (8 * (base.offset.toNat + 4 * k')) 32 (BitVec.ofInt 32 0) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨st0, s1, Steps.refl _ _ _, hA, h12, hF, hB, hS, fun _ h => absurd h (by omega)⟩
  | succ k ih =>
    intro hk
    obtain ⟨st, s, hR, hA', h12', hF', hB', hS', hZ⟩ := ih (by omega)
    have e7 := step7_lt (env X) st s k (by omega) h12'
    let st1 : St := Function.update st 13 (st 13)
    obtain ⟨u, hu⟩ := (K.baseL.frame hF').bits (off := 8 * (base.offset.toNat + 4 * k)) (w := 32)
      (by omega)
    obtain ⟨s', e8, hSt⟩ := step8 (env X) st1 s k base u (by omega) (by simp [st1, h12'])
      (by simp [st1, hA'.base]) (by have := K.base64; omega) hu
    obtain ⟨kF, kB, kS, -⟩ := keep_base K (by omega) hSt
    refine ⟨Function.update st1 12 (v32 (k + 1 : Nat)), s', hR.trans ((Steps.of_step e7).trans
      (Steps.of_step e8)), (hA'.update (by omega) _).update (by omega) _, by simp, kF hF', kB hB',
      kS hS', fun k' hk' => ?_⟩
    by_cases hkk : k' = k
    · subst hkk; exact hSt.same
    · exact hSt.keep (hZ k' (by omega)) (Or.inr (Or.inl (by omega)))

/-! ### `for (i = 0; i < alphaSize; i++) base[length[i]+1]++` (`huffman.c:186`, nodes 9 and 10) -/

theorem count_loop (K : Call s0 limit base perm len mn mx L) (st0 : St) (s1 : GlobalState)
    (hA : Args st0 limit base perm len mn mx L.size) (h13 : st0 13 = v32 0)
    (hF : Frame s0 s1 (Written limit base perm (nPerm L mn mx))) (hB : Bytes s1 len L)
    (hS : Syms s1 perm (permList L mn mx)) (hW : Words s1 base 23 (cntAt L 0)) :
    ∀ i ≤ L.size, ∃ st s, Steps X 9 st0 s1 9 st s ∧ Args st limit base perm len mn mx L.size ∧
      st 13 = v32 i ∧ Frame s0 s (Written limit base perm (nPerm L mn mx)) ∧ Bytes s len L ∧
      Syms s perm (permList L mn mx) ∧ Words s base 23 (cntAt L i) := by
  have ha := K.a258
  intro i
  induction i with
  | zero => intro _; exact ⟨st0, s1, Steps.refl _ _ _, hA, h13, hF, hB, hS, hW⟩
  | succ i ih =>
    intro hi
    obtain ⟨st, s, hR, hA', h13', hF', hB', hS', hW'⟩ := ih (by omega)
    have e9 := step9_lt (env X) st s L.size i (by omega) (by omega) hA'.a h13' (by omega)
    let st1 : St := Function.update st 14 (st 14)
    have hl := K.len21 i (by omega)
    have hbn : L[i]!.toBitVec.toNat = L[i]!.toNat := rfl
    have hz := hW' (L[i]!.toNat + 1) (by omega)
    have hzb := cntAt_bound L i (L[i]!.toNat + 1)
    obtain ⟨s', e10, hSt⟩ := step10 (env X) st1 s i len base L[i]!.toBitVec
      (cntAt L i)[L[i]!.toNat + 1]! (by omega) (by simp [st1, h13']) (by simp [st1, hA'.len])
      (by simp [st1, hA'.base]) (by have := K.len64; omega) (hB' i (by omega))
      (by rw [hbn]; have := K.base64; omega) (by rw [hbn]; exact hz)
      (R32.of_bounds (by omega) (by omega)) (R32.of_bounds (by omega) (by omega))
    rw [hbn] at hSt
    obtain ⟨kF, kB, kS, -⟩ := keep_base K (by omega) hSt
    refine ⟨Function.update st1 13 (v32 (i + 1 : Nat)), s', hR.trans ((Steps.of_step e9).trans
      (Steps.of_step e10)), (hA'.update (by omega) _).update (by omega) _, by simp, kF hF', kB hB',
      kS hS', ?_⟩
    exact (hW'.set (by rw [cntAt_size]) (by omega) hSt).congr fun k _ =>
      (cntAt_succ L i (by omega) k).symm

/-! ### `for (i = 1; i < BZ_MAX_CODE_LEN; i++) base[i] += base[i-1]` (`huffman.c:188`, nodes 11
and 12) -/

theorem sum_loop (K : Call s0 limit base perm len mn mx L) (st0 : St) (s1 : GlobalState)
    (hA : Args st0 limit base perm len mn mx L.size) (h14 : st0 14 = v32 1)
    (hF : Frame s0 s1 (Written limit base perm (nPerm L mn mx)))
    (hS : Syms s1 perm (permList L mn mx)) (hW : Words s1 base 23 (countLoop L)) :
    ∀ k ≤ 22, ∃ st s, Steps X 11 st0 s1 11 st s ∧ Args st limit base perm len mn mx L.size ∧
      st 14 = v32 (k + 1 : Nat) ∧ Frame s0 s (Written limit base perm (nPerm L mn mx)) ∧
      Syms s perm (permList L mn mx) ∧ Words s base 23 (sumAt (countLoop L) k) := by
  have ha := K.a258
  intro k
  induction k with
  | zero => intro _; exact ⟨st0, s1, Steps.refl _ _ _, hA, h14, hF, hS, hW⟩
  | succ k ih =>
    intro hk
    obtain ⟨st, s, hR, hA', h14', hF', hS', hW'⟩ := ih (by omega)
    have e11 := step11_lt (env X) st s (k + 1) (by omega) h14'
    let st1 : St := Function.update st 15 (st 15)
    obtain ⟨hsz, hget⟩ := sumAt_get L K.len21 k (by omega)
    have hx := hget k
    have hy := hget (k + 1)
    rw [ite_of_true (by omega)] at hx
    rw [ite_of_false (by omega)] at hy
    have hxb := below_le L k
    have hxb0 := below_nonneg L k
    have hyb := countLoop_bound L K.len21 (k + 1)
    obtain ⟨s', e12, hSt⟩ := step12 (env X) st1 s (k + 1) base (sumAt (countLoop L) k)[k]!
      (sumAt (countLoop L) k)[k + 1]! (by omega) (by omega) (by simp [st1, h14'])
      (by simp [st1, hA'.base]) (by have := K.base64; omega)
      (by rw [Nat.add_sub_cancel]; exact hW' k (by omega)) (hW' (k + 1) (by omega))
      (R32.of_bounds (by omega) (by omega)) (R32.of_bounds (by omega) (by omega))
      (R32.of_bounds (by omega) (by omega))
    obtain ⟨kF, -, kS, -⟩ := keep_base K (by omega) hSt
    refine ⟨Function.update st1 14 (v32 (k + 1 + 1 : Nat)), s', hR.trans ((Steps.of_step e11).trans
      (Steps.of_step e12)), (hA'.update (by omega) _).update (by omega) _, by simp, kF hF',
      kS hS', ?_⟩
    rw [sumAt_succ]
    exact hW'.set (by omega) (by omega) hSt

/-! ### `for (i = 0; i < BZ_MAX_CODE_LEN; i++) limit[i] = 0` (`huffman.c:190`, nodes 13 and 14) -/

theorem zero_limit (K : Call s0 limit base perm len mn mx L) (st0 : St) (s1 : GlobalState)
    (hA : Args st0 limit base perm len mn mx L.size) (h15 : st0 15 = v32 0)
    (hF : Frame s0 s1 (Written limit base perm (nPerm L mn mx)))
    (hS : Syms s1 perm (permList L mn mx)) (B : Array Int) (hW : Words s1 base 23 B) :
    ∀ k : Nat, k ≤ 23 → ∃ st s, Steps X 13 st0 s1 13 st s ∧ Args st limit base perm len mn mx L.size ∧
      st 15 = v32 k ∧ Frame s0 s (Written limit base perm (nPerm L mn mx)) ∧
      Syms s perm (permList L mn mx) ∧ Words s base 23 B ∧
      ∀ k' < k, Bits s limit.id (8 * (limit.offset.toNat + 4 * k')) 32 (BitVec.ofInt 32 0) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨st0, s1, Steps.refl _ _ _, hA, h15, hF, hS, hW, fun _ h => absurd h (by omega)⟩
  | succ k ih =>
    intro hk
    obtain ⟨st, s, hR, hA', h15', hF', hS', hW', hZ⟩ := ih (by omega)
    have e13 := step13_lt (env X) st s k (by omega) h15'
    let st1 : St := Function.update (Function.update st 16 (st 16)) 17 (st 17)
    obtain ⟨u, hu⟩ := (K.limitL.frame hF').bits (off := 8 * (limit.offset.toNat + 4 * k)) (w := 32)
      (by omega)
    obtain ⟨s', e14, hSt⟩ := step14 (env X) st1 s k limit u (by omega) (by simp [st1, h15'])
      (by simp [st1, hA'.limit]) (by have := K.limit64; omega) hu
    obtain ⟨kF, kS, kW⟩ := keep_limit K (by omega) hSt
    refine ⟨Function.update st1 15 (v32 (k + 1 : Nat)), s', hR.trans ((Steps.of_step e13).trans
      (Steps.of_step e14)), ((hA'.update (by omega) _).update (by omega) _).update (by omega) _,
      by simp, kF hF', kS hS', kW B hW', fun k' hk' => ?_⟩
    by_cases hkk : k' = k
    · subst hkk; exact hSt.same
    · exact hSt.keep (hZ k' (by omega)) (Or.inr (Or.inl (by omega)))

/-! ### The loop computing `limit` (`huffman.c:193-197`, nodes 15 and 16) -/

theorem limit_loop (K : Call s0 limit base perm len mn mx L) (hle : mn ≤ mx) (st0 : St)
    (s1 : GlobalState) (hA : Args st0 limit base perm len mn mx L.size) (h16 : st0 16 = v32 mn)
    (h17 : st0 17 = v32 0) (hF : Frame s0 s1 (Written limit base perm (nPerm L mn mx)))
    (hS : Syms s1 perm (permList L mn mx)) (hWb : Words s1 base 23 (sumLoop (countLoop L)))
    (hWl : Words s1 limit 23 (limAt (sumLoop (countLoop L)) mn 0).1) :
    ∀ k ≤ mx + 1 - mn, ∃ st s, Steps X 15 st0 s1 15 st s ∧
      Args st limit base perm len mn mx L.size ∧ st 16 = v32 (mn + k : Nat) ∧
      st 17 = v32 (limAt (sumLoop (countLoop L)) mn k).2 ∧
      Frame s0 s (Written limit base perm (nPerm L mn mx)) ∧ Syms s perm (permList L mn mx) ∧
      Words s base 23 (sumLoop (countLoop L)) ∧
      Words s limit 23 (limAt (sumLoop (countLoop L)) mn k).1 := by
  have ha := K.a258
  have hmx := K.mx21 hle
  intro k
  induction k with
  | zero => intro _; exact ⟨st0, s1, Steps.refl _ _ _, hA, h16, h17, hF, hS, hWb, hWl⟩
  | succ k ih =>
    intro hk
    obtain ⟨st, s, hR, hA', h16', h17', hF', hS', hWb', hWl'⟩ := ih (by omega)
    have e15 := step15_le (env X) st s mx (mn + k) (by omega) (by omega) hA'.mx h16' (by omega)
    obtain ⟨hv0, hd0, hvd⟩ := limAt_bound L K.len21 ha mn k (by omega)
    have hx := sumLoop_get' L K.len21 (mn + k + 1) (by omega)
    have hy := sumLoop_get' L K.len21 (mn + k) (by omega)
    have hxb := below_le L (mn + k + 1)
    have hyb := below_nonneg L (mn + k)
    obtain ⟨u, hu⟩ := (K.limitL.frame hF').bits (off := 8 * (limit.offset.toNat + 4 * (mn + k)))
      (w := 32) (by omega)
    obtain ⟨s', e16, hSt⟩ := step16 (env X) st s (mn + k) (limAt (sumLoop (countLoop L)) mn k).2
      (sumLoop (countLoop L))[mn + k + 1]! (sumLoop (countLoop L))[mn + k]! limit base u
      (by omega) h16' hA'.base h17' hA'.limit (by have := K.base64; omega)
      (by have := K.limit64; omega) (hWb' (mn + k + 1) (by omega)) (hWb' (mn + k) (by omega)) hu
      (R32.of_bounds (by omega) (by omega)) (R32.of_bounds (by omega) (by omega))
      (R32.of_bounds (by omega) (by omega)) (R32.of_bounds (by omega) (by omega))
      (R32.of_bounds (by omega) (by omega)) (R32.of_bounds (by omega) (by omega))
    obtain ⟨kF, kS, kW⟩ := keep_limit K (by omega) hSt
    refine ⟨_, s', hR.trans ((Steps.of_step e15).trans (Steps.of_step e16)),
      (hA'.update (by omega) _).update (by omega) _, by simp [Nat.add_assoc], ?_, kF hF', kS hS',
      kW _ hWb', ?_⟩
    · simp [limAt_succ]
    · rw [limAt_succ]
      exact hWl'.set (by rw [limAt_size]) (by omega) hSt

/-! ### The loop fixing `base` (`huffman.c:198-199`, nodes 18 and 19) -/

theorem fix_loop (K : Call s0 limit base perm len mn mx L) (hle : mn + 1 ≤ mx) (st0 : St)
    (s1 : GlobalState) (hA : Args st0 limit base perm len mn mx L.size)
    (h18 : st0 18 = v32 (mn + 1 : Nat)) (hF : Frame s0 s1 (Written limit base perm (nPerm L mn mx)))
    (hS : Syms s1 perm (permList L mn mx))
    (hWl : Words s1 limit 23 (limitLoop (sumLoop (countLoop L)) mn mx).1)
    (hWb : Words s1 base 23 (fixAt (limitLoop (sumLoop (countLoop L)) mn mx).1
      (sumLoop (countLoop L)) mn 0)) :
    ∀ k ≤ mx - mn, ∃ st s, Steps X 18 st0 s1 18 st s ∧
      Args st limit base perm len mn mx L.size ∧ st 18 = v32 (mn + 1 + k : Nat) ∧
      Frame s0 s (Written limit base perm (nPerm L mn mx)) ∧ Syms s perm (permList L mn mx) ∧
      Words s limit 23 (limitLoop (sumLoop (countLoop L)) mn mx).1 ∧
      Words s base 23 (fixAt (limitLoop (sumLoop (countLoop L)) mn mx).1
        (sumLoop (countLoop L)) mn k) := by
  have ha := K.a258
  have hmx := K.mx21 (by omega)
  intro k
  induction k with
  | zero => intro _; exact ⟨st0, s1, Steps.refl _ _ _, hA, h18, hF, hS, hWl, hWb⟩
  | succ k ih =>
    intro hk
    obtain ⟨st, s, hR, hA', h18', hF', hS', hWl', hWb'⟩ := ih (by omega)
    have e18 := step18_le (env X) st s mx (mn + 1 + k) (by omega) (by omega) hA'.mx h18'
      (by omega)
    -- `limit[i-1]` is `vec + count - 1` of pass `k`, `base[i]` not fixed up yet
    have hlim : (limitLoop (sumLoop (countLoop L)) mn mx).1[mn + k]! =
        (limAt (sumLoop (countLoop L)) mn k).2 +
          ((sumLoop (countLoop L))[mn + k + 1]! - (sumLoop (countLoop L))[mn + k]!) - 1 := by
      rw [← limAt_full, limAt_get _ _ _ (by omega), ite_of_true (by omega),
        show mn + k - mn = k by omega]
    have hfix := fixAt_get_ge (limitLoop (sumLoop (countLoop L)) mn mx).1 (sumLoop (countLoop L))
      mn k (mn + 1 + k) le_rfl
    obtain ⟨hv0, hd0, hvd⟩ := limAt_bound L K.len21 ha mn k (by omega)
    have hy := sumLoop_get' L K.len21 (mn + 1 + k) (by omega)
    have hyb := below_le L (mn + 1 + k)
    have hyb0 := below_nonneg L (mn + 1 + k)
    obtain ⟨s', e19, hSt⟩ := step19 (env X) st s (mn + 1 + k)
      (limitLoop (sumLoop (countLoop L)) mn mx).1[mn + k]!
      (fixAt (limitLoop (sumLoop (countLoop L)) mn mx).1 (sumLoop (countLoop L)) mn k)[mn + 1 + k]!
      limit base (by omega) (by omega) h18' hA'.limit hA'.base (by have := K.limit64; omega)
      (by have := K.base64; omega)
      (by rw [show mn + 1 + k - 1 = mn + k by omega]; exact hWl' (mn + k) (by omega))
      (hWb' (mn + 1 + k) (by omega))
      (R32.of_bounds (by omega) (by omega)) (R32.of_bounds (by omega) (by omega))
      (R32.of_bounds (by omega) (by omega)) (R32.of_bounds (by omega) (by omega))
      (R32.of_bounds (by omega) (by omega))
    obtain ⟨kF, -, kS, kW⟩ := keep_base K (by omega) hSt
    refine ⟨_, s', hR.trans ((Steps.of_step e18).trans (Steps.of_step e19)),
      hA'.update (by omega) _, by simp [Nat.add_assoc], kF hF', kS hS', kW _ hWl', ?_⟩
    rw [fixAt_succ]
    exact hWb'.set (by rw [fixAt_size, sumLoop_size' L K.len21]) (by omega) hSt

end

end Bzip2LeanMLIR.Fn.BZ2_hbCreateDecodeTables
