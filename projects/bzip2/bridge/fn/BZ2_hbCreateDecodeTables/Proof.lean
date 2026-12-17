import fn.BZ2_hbCreateDecodeTables.Loops

/-!
# `BZ2_hbCreateDecodeTables` (`huffman.c:170-200`): L2 and L4

* `hbCreateDecodeTables_refines` (L2): from a memory that meets `Pre`, the lifted function
  returns, without UB, within 24000 blocks, leaving exactly `tablesMem`: `m` with the Oracle's
  `limit`, `base` and the first `nPerm` entries of its `perm`
  (`Oracle.Decompress.Huffman.createDecodeTables`) written over the three arrays, and every other
  byte of every object as it was.
* `hbCreateDecodeTables_spec` (L4): on a stream's table (1 to 258 lengths, each in `1 .. 20`, and
  `minLen`, `maxLen` its least and greatest length, as `decompress.c:339-344` computes them), the
  arrays written are the Spec's `limit`, `base` and `perm` (`Spec.Huffman`), through
  `Proofs.Huffman.DecodeTables.tablesOf_eq_spec`.

The arrays are regions at any offset of any objects, the same object or several: the caller,
`BZ2_decompress` (`decompress.c:345-351`), passes rows of `DState`'s `limit`, `base`, `perm` and
`len` (`bzlib_private.h:404-408`). What the proof needs of them (`Regions`): `limit` and `base`
hold 23 `Int32`s each and do not overlap; `perm` holds the `nPerm` entries the function sets; the
lengths overlap none of the three. `perm` may overlap `limit` or `base`: it is only written, and
before them.
-/

namespace Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables

open Bzip2.Bridge
open Bzip2.Oracle.Decompress.Huffman Bzip2.Proofs.Huffman.DecodeTables

/-- The memory `BZ2_hbCreateDecodeTables` leaves, given the tables `t`: `m` with the 23 `Int32`s
of `t.limit` written from byte `oL` of object `bL`, the 23 of `t.base` from byte `oB` of object
`bB`, and the first `np` entries of `t.perm` from byte `oP` of object `bP` (little-endian, each
array written after the ones before it in this list); every other byte of every object as in
`m`. -/
def tablesMem (m : Mem) (bL oL bB oB bP oP : Nat) (t : Tables) (np : Nat) : Mem :=
  putBytes (putBytes (putBytes m bP oP (enc32s ((t.perm.toList.take np).map (BitVec.ofNat 32))))
      bB oB (enc32s (t.base.toList.map (BitVec.ofInt 32))))
    bL oL (enc32s (t.limit.toList.map (BitVec.ofInt 32)))

/-- Where the arrays are: `limit`, `base`, `perm` and `length` point at byte `oL` of object `bL`,
`oB` of `bB`, `oP` of `bP` and `oN` of `bN`; `perm` has room for `np` entries; `L` are the
lengths. -/
structure Regions (m : Mem) (L : Array UInt8) (np : Nat) (bL oL bB oB bP oP bN oN : Nat) :
    Prop where
  /-- `limit`: a live, writable object with 23 `Int32`s from byte `oL`, a multiple of 4. -/
  limit : ∃ o : Obj, m[bL]? = some o ∧ o.live = true ∧ o.writable = true ∧ oL % 4 = 0 ∧
    oL + 4 * 23 ≤ o.bytes.size
  /-- `base`: the same, from byte `oB`. -/
  base : ∃ o : Obj, m[bB]? = some o ∧ o.live = true ∧ o.writable = true ∧ oB % 4 = 0 ∧
    oB + 4 * 23 ≤ o.bytes.size
  /-- `perm`: a live, writable object with `np` `Int32`s from byte `oP`, a multiple of 4. -/
  perm : ∃ o : Obj, m[bP]? = some o ∧ o.live = true ∧ o.writable = true ∧ oP % 4 = 0 ∧
    oP + 4 * np ≤ o.bytes.size
  /-- `length`: a live object whose bytes from `oN` are the lengths `L`. -/
  length : ∃ o : Obj, m[bN]? = some o ∧ o.live = true ∧
    ∀ j < L.size, o.bytes[oN + j]? = some (.val L[j]!.toBitVec)
  /-- `limit`'s 23 entries and `base`'s do not overlap. -/
  limit_base : Apart bL oL (4 * 23) bB oB (4 * 23)
  /-- The lengths overlap none of the entries written. -/
  length_limit : Apart bN oN L.size bL oL (4 * 23)
  length_base : Apart bN oN L.size bB oB (4 * 23)
  length_perm : Apart bN oN L.size bP oP (4 * np)

/-- What `BZ2_hbCreateDecodeTables` needs, called with `minLen = mn`, `maxLen = mx` and
`alphaSize = L.size`. -/
structure Pre (m : Mem) (L : Array UInt8) (mn mx : Nat) (bL oL bB oB bP oP bN oN : Nat) :
    Prop where
  /-- The arrays, `perm` with room for the `nPerm L mn mx` entries the function sets. -/
  regions : Regions m L (nPerm L mn mx) bL oL bB oB bP oP bN oN
  /-- `alphaSize ≤ BZ_MAX_ALPHA_SIZE`. -/
  alphaSize : L.size ≤ 258
  /-- `base[i + 1]` is one of the 23 entries (`huffman.c:194`). -/
  maxLen : mx ≤ 21
  /-- `minLen + 1` does not overflow (`huffman.c:198`). -/
  minLen : mn < 2 ^ 31 - 1
  /-- `base[length[i] + 1]` is one of the 23 entries (`huffman.c:186`). -/
  lengths : ∀ j < L.size, L[j]!.toNat ≤ 21

theorem putBytes_nil (m : Mem) (b o : Nat) : putBytes m b o [] = m := by
  apply Array.ext_getElem?
  intro i
  rw [putBytes_get?]
  cases m[i]? with
  | none => rfl
  | some obj => simp [writeBytes]

theorem mk_nil (m : Mem) (bL oL bB oB bP oP : Nat) : mk m bL oL bB oB bP oP [] [] [] = m := by
  simp only [mk, enc32s, List.flatMap_nil, putBytes_nil]

theorem nPerm_le (L : Array UInt8) (mn mx : Nat) : nPerm L mn mx ≤ L.size := by
  have := List.countP_le_length (p := fun j => decide (mn ≤ L[j]!.toNat ∧ L[j]!.toNat ≤ mx))
    (l := List.range L.size)
  rw [List.length_range] at this
  exact this

theorem permC_length_le (P : Array Nat) (pp : Nat) : (permC P pp).length ≤ pp := by
  simp [permC]

theorem zeros_map_ofInt :
    (Array.replicate maxCodeLen (0 : Int)).toList.map (BitVec.ofInt 32) = List.replicate 23 0 := by
  simp [maxCodeLen]

/-- The Oracle's `limit` is the `limit` loop's after all its passes. -/
theorem createDecodeTables_limit (L : Array UInt8) (mn mx : Nat) :
    (createDecodeTables L mn mx).limit = (limPre L mn (mx + 1 - mn)).1 := by
  rw [createDecodeTables_eq]
  dsimp only
  rw [limitLoop_eq, limPre]

/-- The Oracle's `base` is the fix-up's after all its passes. -/
theorem createDecodeTables_base (L : Array UInt8) (mn mx : Nat) :
    (createDecodeTables L mn mx).base = fixPre L mn mx (mx + 1 - (mn + 1)) := by
  rw [createDecodeTables_eq]
  dsimp only
  rw [fixLoop_eq, fixPre, limitLoop_eq, limPre]

/-- The Oracle's `perm` is the `perm` loop's. -/
theorem createDecodeTables_perm (L : Array UInt8) (mn mx : Nat) :
    (createDecodeTables L mn mx).perm = (permLoop L mn mx).1 := by
  rw [createDecodeTables_eq]

/-- `tablesMem` of the Oracle's tables is the memory the loops leave (`Loops.lean`). -/
theorem tablesMem_eq (m : Mem) (L : Array UInt8) (mn mx bL oL bB oB bP oP : Nat) :
    tablesMem m bL oL bB oB bP oP (createDecodeTables L mn mx) (nPerm L mn mx) =
      mk m bL oL bB oB bP oP ((limPre L mn (mx + 1 - mn)).1.toList.map (BitVec.ofInt 32))
        ((fixPre L mn mx (mx + 1 - (mn + 1))).toList.map (BitVec.ofInt 32))
        (permC (permLoop L mn mx).1 (permLoop L mn mx).2) := by
  rw [tablesMem, createDecodeTables_limit, createDecodeTables_base, createDecodeTables_perm,
    permC, permLoop_snd, mk]

/-- **L2.** Under `Pre`, `BZ2_hbCreateDecodeTables` returns, without UB, within 24000 blocks,
and leaves the Oracle's tables (`createDecodeTables L mn mx`) in `limit`, `base` and the first
`nPerm L mn mx` entries of `perm`, every other byte of memory unchanged (`tablesMem`). -/
theorem hbCreateDecodeTables_refines (E : Env) {m : Mem} {L : Array UInt8}
    {mn mx bL oL bB oB bP oP bN oN : Nat} (h : Pre m L mn mx bL oL bB oB bP oP bN oN) :
    ∃ k, k ≤ 24000 ∧ ∀ fuel,
      (lifted E (fuel + k) (.mem bL oL) (.mem bB oB) (.mem bP oP) (.mem bN oN)
          (BitVec.ofNat 32 mn) (BitVec.ofNat 32 mx) (BitVec.ofNat 32 L.size)).run m =
        .ok ((), tablesMem m bL oL bB oB bP oP (createDecodeTables L mn mx) (nPerm L mn mx)) := by
  obtain ⟨oLm, hL, hLl, hLw, hLa, hLs⟩ := h.regions.limit
  obtain ⟨oBm, hB, hBl, hBw, hBa, hBs⟩ := h.regions.base
  obtain ⟨oPm, hP, hPl, hPw, hPa, hPs⟩ := h.regions.perm
  obtain ⟨oNm, hN, hNl, hNv⟩ := h.regions.length
  have hl : Lay m L (nPerm L mn mx) bL oL bB oB bP oP bN oN oLm oBm oPm oNm :=
    { hL := hL, hLl := hLl, hLw := hLw, hLa := hLa, hLs := hLs,
      hB := hB, hBl := hBl, hBw := hBw, hBa := hBa, hBs := hBs,
      hP := hP, hPl := hPl, hPw := hPw, hPa := hPa, hPs := hPs,
      hA := h.alphaSize, hnP := nPerm_le L mn mx, hN := hN, hNl := hNl, hNv := hNv,
      aLB := h.regions.limit_base, aNL := h.regions.length_limit,
      aNB := h.regions.length_base, aNP := h.regions.length_perm }
  have hmx := h.maxLen
  have hmn := h.minLen
  have hA := h.alphaSize
  have hlens := h.lengths
  -- `huffman.c:181-183`
  obtain ⟨n1, hn1, h1⟩ := loop_perm hl E mn mx hmx hmn (BitVec.ofNat 32 mn) (mx + 1 - mn) 0
    (Array.replicate maxAlphaSize 0) 0 (by omega) (by simp [maxAlphaSize])
    (by rw [Nat.add_zero, ← permLoop_eq, permLoop_snd])
  rw [Nat.add_zero, ← permLoop_eq, ← zero32,
    show permC (Array.replicate maxAlphaSize 0) 0 = [] from rfl, mk_nil] at h1
  have hps : (permC (permLoop L mn mx).1 (permLoop L mn mx).2).length ≤ nPerm L mn mx :=
    (permC_length_le _ _).trans (permLoop_snd L mn mx).le
  -- `huffman.c:185`
  obtain ⟨n2, hn2, h2⟩ := loop_zero_base hl E (permC (permLoop L mn mx).1 (permLoop L mn mx).2)
    (BitVec.ofNat 32 mn) (BitVec.ofNat 32 mx) (BitVec.ofNat 32 L.size) 23 0 (by omega)
  rw [List.replicate_zero, ← zero32] at h2
  -- `huffman.c:186`
  obtain ⟨n3, hn3, h3⟩ := loop_count hl E hlens (permC (permLoop L mn mx).1 (permLoop L mn mx).2)
    hps (BitVec.ofNat 32 mn) (BitVec.ofNat 32 mx) L.size 0 (by omega)
  rw [← zero32, show countPre L 0 = Array.replicate maxCodeLen 0 from rfl, zeros_map_ofInt] at h3
  -- `huffman.c:188`
  obtain ⟨n4, hn4, h4⟩ := loop_sum hl E hlens (permC (permLoop L mn mx).1 (permLoop L mn mx).2)
    (BitVec.ofNat 32 mn) (BitVec.ofNat 32 mx) 22 0 (by omega)
  rw [Nat.zero_add, ← one32, show sumPre L 0 = countLoop L from rfl] at h4
  -- `huffman.c:190`
  obtain ⟨n5, hn5, h5⟩ := loop_zero_lim hl E
    ((sumLoop (countLoop L)).toList.map (BitVec.ofInt 32))
    (permC (permLoop L mn mx).1 (permLoop L mn mx).2) (BitVec.ofNat 32 mn) (BitVec.ofNat 32 mx)
    23 0 (by omega)
  rw [List.replicate_zero, ← zero32] at h5
  -- `huffman.c:191-197`
  obtain ⟨n6, hn6, h6⟩ := loop_limit hl E hlens mn mx hmx hmn
    (permC (permLoop L mn mx).1 (permLoop L mn mx).2) (BitVec.ofNat 32 mn) (mx + 1 - mn) 0
    (by omega)
  rw [Nat.add_zero, show limPre L mn 0 = (Array.replicate maxCodeLen 0, 0) from rfl,
    zeros_map_ofInt, ← zero_eq_ofInt] at h6
  -- `huffman.c:198-199`
  obtain ⟨n7, hn7, h7⟩ := loop_fix hl E hlens mn mx hmx hmn
    (permC (permLoop L mn mx).1 (permLoop L mn mx).2) (mx + 1 - (mn + 1)) 0 (by omega)
  -- (not `rfl`: that would unfold `sumLoop`'s 22 passes)
  rw [Nat.add_zero, show fixPre L mn mx 0 = sumLoop (countLoop L) by
    simp only [fixPre, List.range'_zero, List.foldl_nil]] at h7
  -- `minLen + 1` (`huffman.c:198`)
  have hadd : ∀ m' : Mem, (add true false (Bits.ofBitVec (BitVec.ofNat 32 mn))
      (Bits.ofBitVec (1 : BitVec 32))).run m' =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (mn + 1)), m') := fun m' => by
    rw [run_add_nsw (by rw [saddOverflow_one mn (by omega)]; simp), ofNat_add_one32]
  have hprod : (mx + 1 - mn) * (4 * L.size + 3) ≤ 22 * 1035 :=
    Nat.mul_le_mul (by omega) (by omega)
  refine ⟨n1 + n2 + n3 + n4 + n5 + n6 + n7 + 3, by omega, fun fuel => ?_⟩
  unfold lifted
  rw [show fuel + (n1 + n2 + n3 + n4 + n5 + n6 + n7 + 3) =
    fuel + 1 + n7 + 1 + n6 + n5 + n4 + n3 + n2 + n1 + 1 by omega, run_step_succ]
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb, run_pure]
  rw [h1, h2, h3, h4, h5, h6, run_step_succ]
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb96, run_bind, hadd, run_pure]
  rw [h7, run_step_succ]
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb115, run_pure, tablesMem_eq]


/-! ### L4: the Spec's tables -/

/-- The memory `BZ2_hbCreateDecodeTables` leaves on the lengths `lens`, in the Spec's terms:
`m` with `Spec.Huffman.limit lens n` for `n < 23` written from byte `oL` of object `bL`,
`Spec.Huffman.base lens n` for `n < 23` from byte `oB` of object `bB`, and `Spec.Huffman.perm
lens` from byte `oP` of object `bP` (little-endian `Int32`s, in the order of `tablesMem`). -/
def specMem (m : Mem) (bL oL bB oB bP oP : Nat) (lens : List Nat) : Mem :=
  putBytes (putBytes (putBytes m bP oP
        (enc32s ((Spec.Huffman.perm lens).map (BitVec.ofNat 32))))
      bB oB (enc32s ((List.range 23).map fun n => BitVec.ofInt 32 (Spec.Huffman.base lens n))))
    bL oL (enc32s ((List.range 23).map fun n => BitVec.ofInt 32 (Spec.Huffman.limit lens n)))

/-- **L4.** On a stream's table, 1 to 258 legal lengths (`decompress.c:327`) with `minLen` and
`maxLen` their least and greatest (`decompress.c:339-344`), `BZ2_hbCreateDecodeTables` returns
within 24000 blocks and leaves the Spec's `limit`, `base` and `perm` (`specMem`): L2 chained with
`tablesOf_eq_spec`. `perm` needs room for `alphaSize` entries. -/
theorem hbCreateDecodeTables_spec (E : Env) {m : Mem} {L : Array UInt8}
    {bL oL bB oB bP oP bN oN : Nat} (hne : 0 < L.size) (hle : L.size ≤ 258)
    (hlegal : Spec.Huffman.Legal (lensOf L)) (h : Regions m L L.size bL oL bB oB bP oP bN oN) :
    ∃ k, k ≤ 24000 ∧ ∀ fuel,
      (lifted E (fuel + k) (.mem bL oL) (.mem bB oB) (.mem bP oP) (.mem bN oN)
          (BitVec.ofNat 32 (Spec.Huffman.minLen (lensOf L)))
          (BitVec.ofNat 32 (Spec.Huffman.maxLen (lensOf L))) (BitVec.ofNat 32 L.size)).run m =
        .ok ((), specMem m bL oL bB oB bP oP (lensOf L)) := by
  have hne' : lensOf L ≠ [] := by
    intro h0
    have := lensOf_length L
    rw [h0, List.length_nil] at this
    omega
  obtain ⟨hm1, hm2, hm3, hmem⟩ := minLen_maxLen (lensOf L) hne' hlegal
  have hlen : ∀ j < L.size, Spec.Huffman.minLen (lensOf L) ≤ L[j]!.toNat ∧
      L[j]!.toNat ≤ Spec.Huffman.maxLen (lensOf L) := by
    intro j hj
    apply hmem
    rw [symLen_eq, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [lensOf_length]; exact hj), Option.getD_some]
    exact List.getElem_mem _
  have hnP : nPerm L (Spec.Huffman.minLen (lensOf L)) (Spec.Huffman.maxLen (lensOf L)) =
      L.size := by
    unfold nPerm
    rw [List.countP_eq_length.mpr, List.length_range]
    intro j hj
    simpa using hlen j (List.mem_range.mp hj)
  have hlens : ∀ j < L.size, L[j]!.toNat ≤ 21 := fun j hj => by
    have := hlen j hj
    omega
  have hpre : Pre m L (Spec.Huffman.minLen (lensOf L)) (Spec.Huffman.maxLen (lensOf L))
      bL oL bB oB bP oP bN oN :=
    { regions := by rw [hnP]; exact h
      alphaSize := hle
      maxLen := by omega
      minLen := by omega
      lengths := hlens }
  obtain ⟨k, hk, hrun⟩ := hbCreateDecodeTables_refines E hpre
  refine ⟨k, hk, fun fuel => ?_⟩
  rw [hrun fuel]
  -- the Oracle's tables are the Spec's
  obtain ⟨-, hlim, hbase, hpsize, hperm⟩ :=
    tablesOf_eq_spec L hne (by simp only [maxAlphaSize]; omega) hlegal
  rw [tablesOf, minLenOf_eq, maxLenOf_eq] at hlim hbase hpsize hperm
  have hplen := perm_length (lensOf L) hne' hlegal
  rw [lensOf_length] at hplen
  have eL : ((createDecodeTables L (Spec.Huffman.minLen (lensOf L))
      (Spec.Huffman.maxLen (lensOf L))).limit.toList.map (BitVec.ofInt 32)) =
      (List.range 23).map fun n => BitVec.ofInt 32 (Spec.Huffman.limit (lensOf L) n) := by
    have hsz : (createDecodeTables L (Spec.Huffman.minLen (lensOf L))
        (Spec.Huffman.maxLen (lensOf L))).limit.size = 23 := by
      rw [createDecodeTables_limit]
      exact (limPre_get L hlens _ _ (by omega)).1
    apply List.ext_getElem (by simp [hsz])
    intro n h1 _
    simp only [List.getElem_map, Array.getElem_toList, List.getElem_range]
    rw [← hlim n, getElem!_pos _ n (by simpa using h1)]
  have eB : ((createDecodeTables L (Spec.Huffman.minLen (lensOf L))
      (Spec.Huffman.maxLen (lensOf L))).base.toList.map (BitVec.ofInt 32)) =
      (List.range 23).map fun n => BitVec.ofInt 32 (Spec.Huffman.base (lensOf L) n) := by
    have hsz : (createDecodeTables L (Spec.Huffman.minLen (lensOf L))
        (Spec.Huffman.maxLen (lensOf L))).base.size = 23 := by
      rw [createDecodeTables_base]
      exact (fixPre_get L _ _ _ (by omega)).1
    apply List.ext_getElem (by simp [hsz])
    intro n h1 h2
    simp only [List.getElem_map, Array.getElem_toList, List.getElem_range]
    rw [← hbase n (by simpa [maxCodeLen] using h2), getElem!_pos _ n (by simpa using h1)]
  have eP : (((createDecodeTables L (Spec.Huffman.minLen (lensOf L))
      (Spec.Huffman.maxLen (lensOf L))).perm.toList.take L.size).map (BitVec.ofNat 32)) =
      (Spec.Huffman.perm (lensOf L)).map (BitVec.ofNat 32) := by
    congr 1
    apply List.ext_getElem (by simp [hpsize, hplen, maxAlphaSize]; omega)
    intro k h1 h2
    rw [List.getElem_take, Array.getElem_toList, ← getElem!_pos _ k (by simp at h1; omega),
      hperm k h2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  rw [hnP, tablesMem, specMem, eL, eB, eP]

end Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables
