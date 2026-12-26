import Bzip2.Proofs.Rle.MtfEncode

/-!
# The Oracle's `generateMtf`, pass by pass

`Bzip2.Oracle.Compress.Mtf.generateMtf` runs one pass per byte of the BWT column over the state
`(freq, syms, yy, zPend)`. `mstep` is that pass on lists of numbers: the symbols written so far
`out`, the pending run `z`, and the move-to-front list `L` of sequence numbers; `mfold` runs it
over the sequence numbers of the column, from `([], 0, [0 .. nInUse))`.

`oracle_loop`: after its loop, the Oracle's state is `mfold`'s (`Rel`): `syms` is `out`, `yy` is
`L`, `zPend` is `z`, and `freq[x]` is the count of `x` in `syms` for every `x < nInUse + 2`
(`Cnt`). `generateMtf_eq`: its result is `mfold`'s symbols, the last run's digits and `EOB`, with
`freq` their counts. The C loop (`Loop.lean`) is proved to compute `mfold` too, so the C's final
memory is given in terms of `generateMtf` itself.

The proof follows `Bzip2.Proofs.Rle.MtfEncode.generateMtf_syms`, which covers the symbols only;
the counts `freq` are new here (`flush_cnt`, `cnt_push`).
-/

namespace Bzip2.Bridge.Fn.generateMTFValues

open Bzip2.Oracle.Compress.Mtf
open Bzip2.Spec.MtfRle2 (runDigits)
open Bzip2.Proofs.Rle.MtfEncode (loop_unfold search_loop shift_loop flushRun_syms forIn_inv
  id_bind id_pure makeMaps_eq usedOf length_usedOf_le)

/-- `Mtf.flushRun`, the Oracle's writing of a zero run (private to its module). -/
local macro "oflushRun" : term => `(oraclePrivate% Bzip2.Oracle.Compress.Mtf.flushRun)

/-- One pass of the main loop (`compress.c:164-208`) on the sequence number `ll`, over the
symbols written `out`, the pending run `z` and the move-to-front list `L`: `ll` in front adds to
the run; else the run's digits, then `ll`'s position plus one, are written, and `ll` moves to the
front. -/
def mstep (s : List Nat × Nat × List Nat) (ll : Nat) : List Nat × Nat × List Nat :=
  if s.2.2[0]! = ll then (s.1, s.2.1 + 1, s.2.2)
  else (s.1 ++ runDigits s.2.1 ++ [s.2.2.idxOf ll + 1], 0, ll :: s.2.2.eraseIdx (s.2.2.idxOf ll))

theorem mstep_front (out : List Nat) (z : Nat) (L : List Nat) (ll : Nat) (h : L[0]! = ll) :
    mstep (out, z, L) ll = (out, z + 1, L) := by
  simp only [mstep]; rw [ite_eq_left h]

theorem mstep_move (out : List Nat) (z : Nat) (L : List Nat) (ll : Nat) (h : ¬ L[0]! = ll) :
    mstep (out, z, L) ll =
      (out ++ runDigits z ++ [L.idxOf ll + 1], 0, ll :: L.eraseIdx (L.idxOf ll)) := by
  simp only [mstep]; rw [ite_eq_right h]

/-- `mstep` over the sequence numbers `lls`, from no symbols, no run and `[0 .. N)`
(`compress.c:159-161`). -/
def mfold (lls : List Nat) (N : Nat) : List Nat × Nat × List Nat :=
  lls.foldl mstep ([], 0, List.range N)

/-- The symbols at the end (`compress.c:212-228`): the last run's digits, then `EOB = N + 1`. -/
def mfinal (t : List Nat × Nat × List Nat) (N : Nat) : List Nat :=
  t.1 ++ runDigits t.2.1 ++ [N + 1]

theorem runDigits_zero : runDigits 0 = [] := by
  rw [runDigits.eq_def]; rfl

/-- One digit of a run of `v + 1` zeros, then the rest (`compress.c:176-186`): the digit `v % 2`
(`RUNB` for odd `v`), then, from `v ≥ 2`, the digits of a run of `(v - 2) / 2 + 1`. -/
theorem digits_succ (v : Nat) :
    runDigits (v + 1) = [v % 2] ++ (if v < 2 then [] else runDigits ((v - 2) / 2 + 1)) := by
  rw [runDigits.eq_def (v + 1), dite_eq_right (by omega)]
  by_cases hodd : (v + 1) % 2 = 1
  · rw [ite_eq_left hodd]
    simp only [Bzip2.Spec.MtfRle2.RUNA]
    by_cases hv : v < 2
    · rw [ite_eq_left hv, show v = 0 by omega]; simp [runDigits_zero]
    · rw [ite_eq_right hv, show (v + 1 - 1) / 2 = (v - 2) / 2 + 1 by omega]
      simp; omega
  · rw [ite_eq_right hodd]
    simp only [Bzip2.Spec.MtfRle2.RUNB]
    by_cases hv : v < 2
    · rw [ite_eq_left hv, show v = 1 by omega]; simp [runDigits_zero]
    · rw [ite_eq_right hv, show (v + 1 - 2) / 2 = (v - 2) / 2 + 1 by omega]
      simp; omega

theorem mfold_append (lls : List Nat) (ll N : Nat) :
    mfold (lls ++ [ll]) N = mstep (mfold lls N) ll := by
  simp [mfold, List.foldl_append]

/-- `freq` holds the counts of `syms`, for the `K` symbols `0 .. K - 1`. -/
def Cnt (K : Nat) (syms : Array UInt16) (freq : Array Nat) : Prop :=
  freq.size = K ∧ ∀ x < K, freq[x]! = (syms.toList.map UInt16.toNat).count x

theorem toNat_toUInt16 (d : Nat) (hd : d < 65536) : (d.toUInt16).toNat = d := by
  rw [Nat.toUInt16_eq, UInt16.toNat_ofNat_of_lt' (by change d < 65536; omega)]

theorem modify_get (freq : Array Nat) (d x : Nat) (hx : x < freq.size) :
    (freq.modify d (· + 1))[x]! = if d = x then freq[x]! + 1 else freq[x]! := by
  rw [getElem!_pos _ x (by simpa using hx), Array.getElem_modify, getElem!_pos freq x hx]

theorem cnt_push {K : Nat} {syms : Array UInt16} {freq : Array Nat} (h : Cnt K syms freq)
    (d : Nat) (_hd : d < K) (hd2 : d < 65536) :
    Cnt K (syms.push d.toUInt16) (freq.modify d (· + 1)) := by
  refine ⟨by simp [h.1], fun x hx => ?_⟩
  rw [modify_get _ _ _ (by rw [h.1]; exact hx), Array.toList_push, List.map_append,
    List.count_append, ← h.2 x hx]
  simp only [List.map_cons, List.map_nil, toNat_toUInt16 d hd2, List.count_singleton]
  by_cases hdx : d = x
  · subst hdx; simp
  · simp [hdx]

/-- The loop of `flushRun` keeps `Cnt` (its digits are `0` or `1`, below `K`). -/
theorem flush_cnt (K : Nat) (hK : 2 ≤ K)
    (F : Unit → Array UInt16 × Array Nat × Nat → Id (ForInStep (Array UInt16 × Array Nat × Nat)))
    (hF : ∀ syms freq z, F () (syms, freq, z) =
      if z < 2 then .done (syms.push (z % 2).toUInt16, freq.modify (z % 2) (· + 1), z)
      else .yield (syms.push (z % 2).toUInt16, freq.modify (z % 2) (· + 1), (z - 2) / 2))
    (z : Nat) :
    ∀ (syms : Array UInt16) (freq : Array Nat), Cnt K syms freq →
      Cnt K (forIn Lean.Loop.mk (syms, freq, z) F).1
        (forIn Lean.Loop.mk (syms, freq, z) F).2.1 := by
  induction z using Nat.strongRecOn with
  | _ z ih =>
    intro syms freq h
    have h' := cnt_push h (z % 2) (by omega) (by omega)
    rw [loop_unfold, hF]
    by_cases hz : z < 2
    · rw [ite_eq_left hz]
      exact h'
    · rw [ite_eq_right hz]
      exact ih ((z - 2) / 2) (by omega) _ _ h'

theorem flushRun_cnt (K : Nat) (hK : 2 ≤ K) (syms : Array UInt16) (freq : Array Nat)
    (zPend : Nat) (h : Cnt K syms freq) :
    Cnt K (oflushRun syms freq zPend).1 (oflushRun syms freq zPend).2 := by
  rw [oraclePrivate% Bzip2.Oracle.Compress.Mtf.flushRun.eq_1]
  exact flush_cnt K hK _ (fun _ _ _ => rfl) (zPend - 1) syms freq h

/-- The Oracle's loop state `s = (freq, syms, yy, zPend)` is the list state `t`, for `N` symbols
in use: `syms` is `out`, `yy` is `L`, a permutation of `[0 .. N)`, `zPend` is `z`, and `freq`
counts `syms`. -/
def Rel (N : Nat) (s : Array Nat × Array UInt16 × Array UInt8 × Nat)
    (t : List Nat × Nat × List Nat) : Prop :=
  s.2.1.toList.map UInt16.toNat = t.1 ∧ s.2.2.1.toList.map UInt8.toNat = t.2.2 ∧
    s.2.2.2 = t.2.1 ∧ Cnt (N + 2) s.2.1 s.1 ∧ t.2.2.Perm (List.range N)

theorem yy_get {yy : Array UInt8} {L : List Nat} (hy : yy.toList.map UInt8.toNat = L) (i : Nat)
    (hi : i < L.length) : (yy[i]!).toNat = L[i]! := by
  have hs : yy.size = L.length := by rw [← hy]; simp
  rw [getElem!_pos yy i (by omega), getElem!_pos L i hi]
  simp only [← hy, List.getElem_map, Array.getElem_toList]

theorem ne_of_lt_idxOf (l : List Nat) (a : Nat) (i : Nat) (hi : i < l.idxOf a)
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

/-- The facts a pass uses about `yy` and the byte's sequence number `c < N`. -/
theorem pass_facts (N : Nat) (s : Array Nat × Array UInt16 × Array UInt8 × Nat)
    (t : List Nat × Nat × List Nat) (h : Rel N s t) (c : UInt8) (hc : c.toNat < N) :
    s.2.2.1.size = N ∧ t.2.2.idxOf c.toNat < N ∧ s.2.2.1[t.2.2.idxOf c.toNat]! = c ∧
      ((s.2.2.1[0]! == c) = true ↔ t.2.2[0]! = c.toNat) ∧
      (∀ i, 1 ≤ i → i < t.2.2.idxOf c.toNat → s.2.2.1[i]! ≠ c) ∧
      (t.2.2[0]! ≠ c.toNat → t.2.2.idxOf c.toNat ≠ 0) ∧
      (c.toNat :: t.2.2.eraseIdx (t.2.2.idxOf c.toNat)).Perm (List.range N) := by
  obtain ⟨-, hyy, -, -, hperm⟩ := h
  obtain ⟨out, z, L⟩ := t
  simp only at hyy hperm ⊢
  have hLlen : L.length = N := by simpa using hperm.length_eq
  have hnd : L.Nodup := hperm.nodup_iff.2 List.nodup_range
  have hmem : c.toNat ∈ L := hperm.mem_iff.2 (List.mem_range.2 hc)
  have hysz : s.2.2.1.size = N := by rw [← hLlen, ← hyy]; simp
  have h0 : (s.2.2.1[0]!).toNat = L[0]! := yy_get hyy 0 (by omega)
  have hpl : L.idxOf c.toNat < L.length := List.idxOf_lt_length_of_mem hmem
  have hLp : L[L.idxOf c.toNat]! = c.toNat := by
    rw [getElem!_pos L _ hpl]; exact List.getElem_idxOf hpl
  refine ⟨hysz, by omega, UInt8.toNat_inj.1 (by rw [yy_get hyy _ hpl, hLp]), ?_, ?_, ?_, ?_⟩
  · rw [beq_iff_eq]
    constructor
    · intro e; rw [← h0, e]
    · intro e; exact UInt8.toNat_inj.1 (by rw [h0, e])
  · intro i _ hi e
    have := congrArg UInt8.toNat e
    rw [yy_get hyy i (by omega), getElem!_pos L i (by omega)] at this
    exact ne_of_lt_idxOf L _ i hi (by omega) this
  · intro hf e; apply hf; rw [← hLp, e]
  · rw [← hnd.erase_getElem _ hpl]
    conv => lhs; arg 1; rw [← hLp, getElem!_pos L _ hpl]
    exact (List.perm_cons_erase (List.getElem_mem hpl)).symm.trans hperm

theorem rel_front (N : Nat) (s : Array Nat × Array UInt16 × Array UInt8 × Nat)
    (t : List Nat × Nat × List Nat) (h : Rel N s t) (ll : Nat) (hf : t.2.2[0]! = ll) :
    Rel N (s.1, s.2.1, s.2.2.1, s.2.2.2 + 1) (mstep t ll) := by
  obtain ⟨hsy, hyy, hz, hcnt, hperm⟩ := h
  simp only [mstep, ite_eq_left hf]
  exact ⟨hsy, hyy, by simp [hz], hcnt, hperm⟩

theorem rel_move (N : Nat) (s : Array Nat × Array UInt16 × Array UInt8 × Nat)
    (t : List Nat × Nat × List Nat) (h : Rel N s t) (ll : Nat) (hf : ¬ t.2.2[0]! = ll)
    (freq' : Array Nat) (syms' : Array UInt16) (yy' : Array UInt8)
    (hsyms : syms'.toList.map UInt16.toNat =
      s.2.1.toList.map UInt16.toNat ++ runDigits s.2.2.2 ++ [t.2.2.idxOf ll + 1])
    (hcnt' : Cnt (N + 2) syms' freq')
    (hyy' : yy'.toList.map UInt8.toNat = ll :: t.2.2.eraseIdx (t.2.2.idxOf ll))
    (hperm' : (ll :: t.2.2.eraseIdx (t.2.2.idxOf ll)).Perm (List.range N)) (z' : Nat)
    (hz' : z' = 0) :
    Rel N (freq', syms', yy', z') (mstep t ll) := by
  obtain ⟨hsy, -, hz, -, -⟩ := h
  simp only [mstep, ite_eq_right hf]
  refine ⟨?_, hyy', hz', hcnt', hperm'⟩
  rw [hsyms, hsy, hz]

/-- After its loop over the column `bwt`, the Oracle's state is `mfold`'s over the sequence
numbers of `bwt`'s bytes, when every byte of `bwt` is marked in `inUse`. -/
theorem oracle_loop (bwt : ByteArray) (inUse : Array Bool)
    (hin : ∀ b ∈ bwt.data.toList, inUse[b.toNat]! = true) :
    Rel (makeMaps inUse).2
      (forIn (m := Id) bwt.data.toList
        (Array.replicate ((makeMaps inUse).2 + 1 + 1) 0, Array.mkEmpty (bwt.size + 1),
          Array.ofFn (n := (makeMaps inUse).2) (fun i => (i.val).toUInt8), 0)
        fun b s =>
          if (s.2.2.1[0]! == (makeMaps inUse).1[b.toNat]!) = true then
            pure (ForInStep.yield (s.1, s.2.1, s.2.2.1, s.2.2.2 + 1))
          else
            if s.2.2.2 > 0 then do
              let j ← forIn Lean.Loop.mk 1 fun _ j =>
                  if (s.2.2.1[j]! != (makeMaps inUse).1[b.toNat]!) = true then
                    pure (ForInStep.yield (j + 1))
                  else pure (ForInStep.done j)
              let yk ← forIn Lean.Loop.mk (s.2.2.1, j) fun _ (st : Array UInt8 × Nat) =>
                  if st.2 > 0 then pure (ForInStep.yield (st.1.set! st.2 st.1[st.2 - 1]!, st.2 - 1))
                  else pure (ForInStep.done (st.1, st.2))
              pure (ForInStep.yield
                ((oflushRun s.2.1 s.1 s.2.2.2).2.modify (j + 1) fun x => x + 1,
                  (oflushRun s.2.1 s.1 s.2.2.2).1.push (j + 1).toUInt16,
                  yk.1.set! 0 (makeMaps inUse).1[b.toNat]!, 0))
            else do
              let j ← forIn Lean.Loop.mk 1 fun _ j =>
                  if (s.2.2.1[j]! != (makeMaps inUse).1[b.toNat]!) = true then
                    pure (ForInStep.yield (j + 1))
                  else pure (ForInStep.done j)
              let yk ← forIn Lean.Loop.mk (s.2.2.1, j) fun _ (st : Array UInt8 × Nat) =>
                  if st.2 > 0 then pure (ForInStep.yield (st.1.set! st.2 st.1[st.2 - 1]!, st.2 - 1))
                  else pure (ForInStep.done (st.1, st.2))
              pure (ForInStep.yield
                (s.1.modify (j + 1) fun x => x + 1, s.2.1.push (j + 1).toUInt16,
                  yk.1.set! 0 (makeMaps inUse).1[b.toNat]!, s.2.2.2)))
      (mfold (bwt.data.toList.map fun b => ((makeMaps inUse).1[b.toNat]!).toNat)
        (makeMaps inUse).2) := by
  obtain ⟨hn, hmap⟩ := makeMaps_eq inUse
  have hle := length_usedOf_le inUse
  set N := (makeMaps inUse).2 with hN
  have hN256 : N ≤ 256 := hn ▸ hle
  refine forIn_inv bwt.data.toList _ _ (fun (q : List UInt8) s => Rel N s
    (mfold (q.map fun b => ((makeMaps inUse).1[b.toNat]!).toNat) N)) ?_ ?_
  · refine ⟨by simp [mfold], ?_, by simp [mfold], ⟨by simp, fun x hx => by
      rw [getElem!_pos _ x (by simp; omega)]; simp⟩,
      by simp [mfold]⟩
    apply List.ext_getElem
    · simp [mfold]
    · intro i h1 h2
      simp only [List.getElem_map, Array.toList_ofFn, List.getElem_ofFn, mfold, List.map_nil,
        List.foldl_nil, List.getElem_range]
      rw [Nat.toUInt8_eq, UInt8.toNat_ofNat_of_lt' (by
        simp only [List.length_map, Array.length_toList, Array.size_ofFn] at h1
        change i < 256; omega)]
  · intro q a s ha hs
    rw [List.map_append, List.map_singleton, mfold_append]
    obtain ⟨hc, -⟩ := hmap a (hin a ha)
    rw [← hn] at hc
    set c := (makeMaps inUse).1[a.toNat]! with hcdef
    obtain ⟨hysz, hpN, hget, hb, hne, hp0, hperm'⟩ := pass_facts N s _ hs c hc
    split
    · rename_i hfront
      exact ⟨_, rfl, rel_front N s _ hs _ (hb.1 hfront)⟩
    · rename_i hfront
      have hf : ¬ _ := fun e => hfront (hb.2 e)
      have hsearch := search_loop _ _ _ hget
        (fun _ j => if (s.2.2.1[j]! != c) = true then ForInStep.yield (j + 1)
          else ForInStep.done j) (fun _ => rfl) 1 (by have := hp0 hf; omega) hne
      have hshift := shift_loop (fun _ (st : Array UInt8 × Nat) => if st.2 > 0 then
          ForInStep.yield (st.1.set! st.2 st.1[st.2 - 1]!, st.2 - 1)
          else ForInStep.done (st.1, st.2)) (fun _ _ => rfl)
          ((mfold (q.map fun b => ((makeMaps inUse).1[b.toNat]!).toNat) N).2.2.idxOf c.toNat)
          s.2.2.1 (by omega)
      have hyy' : ∀ (rest : Array UInt8 × Nat), rest = forIn (m := Id) Lean.Loop.mk
          (s.2.2.1,
            (mfold (q.map fun b => ((makeMaps inUse).1[b.toNat]!).toNat) N).2.2.idxOf c.toNat)
          (fun _ (st : Array UInt8 × Nat) => if st.2 > 0 then
            ForInStep.yield (st.1.set! st.2 st.1[st.2 - 1]!, st.2 - 1)
            else ForInStep.done (st.1, st.2)) →
          (rest.1.set! 0 c).toList.map UInt8.toNat = c.toNat ::
            (mfold (q.map fun b => ((makeMaps inUse).1[b.toNat]!).toNat) N).2.2.eraseIdx
              ((mfold (q.map fun b => ((makeMaps inUse).1[b.toNat]!).toNat) N).2.2.idxOf
                c.toNat) := by
        intro rest hrest
        rw [hrest, Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, hshift,
          List.eraseIdx_eq_take_drop_succ, ← hs.2.1]
        obtain ⟨y, ys, hys⟩ := List.exists_cons_of_length_pos (show 0 < s.2.2.1.toList.length by
          simp; omega)
        rw [hys]
        simp [List.map_take, List.map_drop]
      set p := (mfold (q.map fun b => ((makeMaps inUse).1[b.toNat]!).toNat) N).2.2.idxOf c.toNat
        with hpdef
      have ht : ((p + 1).toUInt16).toNat = p + 1 := toNat_toUInt16 _ (by omega)
      split
      · rename_i hzp
        refine ⟨_, rfl, rel_move N s _ hs _ hf _ _ _ ?_ ?_ ?_ hperm' 0 rfl⟩
        · simp only [id_pure]
          rw [hsearch, Array.toList_push, List.map_append, flushRun_syms _ _ _ hzp]
          simp only [List.map_cons, List.map_nil, ht]
          rfl
        · simp only [id_pure]
          rw [hsearch]
          exact cnt_push (flushRun_cnt (N + 2) (by omega) _ _ _ hs.2.2.2.1) _ (by omega)
            (by omega)
        · simp only [id_pure]
          exact hyy' _ (by rw [hsearch])
      · rename_i hzp
        have hz0 : s.2.2.2 = 0 := by omega
        have e := rel_move N s _ hs _ hf (s.1.modify (p + 1) fun x => x + 1)
          (s.2.1.push (p + 1).toUInt16) _ (by
            rw [Array.toList_push, List.map_append, hz0]
            simp only [List.map_cons, List.map_nil, ht, runDigits_zero, List.append_nil]
            rfl)
          (cnt_push hs.2.2.2.1 _ (by omega) (by omega)) (hyy' _ rfl) hperm' _ hz0
        refine ⟨_, rfl, ?_⟩
        simp only [id_pure]
        rw [hsearch]
        exact e

/-- The sequence numbers of the bytes of `bwt`, by the Oracle's map (`compress.c:167`). -/
def llsOf (bwt : ByteArray) (inUse : Array Bool) : List Nat :=
  bwt.data.toList.map fun b => ((makeMaps inUse).1[b.toNat]!).toNat

/-- **The Oracle's result through `mfold`.** Its symbols are `mfinal` of `mfold` over the
sequence numbers of `bwt`'s bytes: the symbols of the passes, the last run's digits, `EOB`. Its
`freq` has `nInUse + 2` entries, the counts of those symbols, and `nInUse` is `makeMaps`'. Every
byte of `bwt` must be marked in `inUse`. -/
theorem generateMtf_eq (bwt : ByteArray) (inUse : Array Bool)
    (hin : ∀ b ∈ bwt.data.toList, inUse[b.toNat]! = true) :
    (generateMtf bwt inUse).syms.toList.map UInt16.toNat =
        mfinal (mfold (llsOf bwt inUse) (makeMaps inUse).2) (makeMaps inUse).2 ∧
      Cnt ((makeMaps inUse).2 + 2) (generateMtf bwt inUse).syms (generateMtf bwt inUse).freq ∧
      (generateMtf bwt inUse).nInUse = (makeMaps inUse).2 := by
  have hR := oracle_loop bwt inUse hin
  obtain ⟨hn, -⟩ := makeMaps_eq inUse
  have hle := length_usedOf_le inUse
  have hN256 : (makeMaps inUse).2 ≤ 256 := hn ▸ hle
  unfold generateMtf
  simp only [Id.run]
  rw [Bzip2.Proofs.Rle.Split.forIn_eq]
  generalize (forIn (m := Id) bwt.data.toList
    (_ : Array Nat × Array UInt16 × Array UInt8 × Nat) _) = res at hR ⊢
  obtain ⟨hsy, -, hz, hcnt, -⟩ := hR
  have ht : (((makeMaps inUse).2 + 1).toUInt16).toNat = (makeMaps inUse).2 + 1 :=
    toNat_toUInt16 _ (by omega)
  rw [id_bind]
  split
  · rename_i hzp
    refine ⟨?_, cnt_push (flushRun_cnt _ (by omega) _ _ _ hcnt) _ (by omega) (by omega), rfl⟩
    rw [id_pure]
    rw [Array.toList_push, List.map_append, flushRun_syms _ _ _ hzp]
    simp only [List.map_cons, List.map_nil, ht, hsy]
    rw [hz]
    rfl
  · rename_i hzp
    have hz0 : res.2.2.2 = 0 := by omega
    refine ⟨?_, cnt_push hcnt _ (by omega) (by omega), rfl⟩
    rw [id_pure]
    simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil, ht, hsy]
    rw [mfinal, llsOf, ← hz, hz0, runDigits_zero, List.append_nil]

/-! ### Lengths -/

theorem runDigits_length_le (z : Nat) : (runDigits z).length ≤ z := by
  induction z using Nat.strongRecOn with
  | _ z ih =>
    rcases z with _ | v
    · simp [runDigits_zero]
    · rw [digits_succ v]
      by_cases hv : v < 2
      · rw [ite_eq_left hv]; simp
      · rw [ite_eq_right hv, List.length_append, List.length_singleton]
        have := ih ((v - 2) / 2 + 1) (by omega)
        omega

theorem mstep_len (s : List Nat × Nat × List Nat) (ll : Nat) :
    (mstep s ll).1.length + (mstep s ll).2.1 ≤ s.1.length + s.2.1 + 1 := by
  unfold mstep
  split
  · simp; omega
  · have := runDigits_length_le s.2.1
    simp; omega

theorem foldl_len (lls : List Nat) :
    ∀ s : List Nat × Nat × List Nat, (lls.foldl mstep s).1.length + (lls.foldl mstep s).2.1 ≤
      s.1.length + s.2.1 + lls.length := by
  induction lls with
  | nil => intro s; simp
  | cons a lls ih =>
    intro s
    rw [List.foldl_cons]
    have := ih (mstep s a)
    have := mstep_len s a
    simp only [List.length_cons]
    omega

/-- The symbols `mfinal (mfold lls N) N` number at most `|lls| + 1`. -/
theorem mfinal_length_le (lls : List Nat) (N : Nat) :
    (mfinal (mfold lls N) N).length ≤ lls.length + 1 := by
  have := foldl_len lls ([], 0, List.range N)
  have := runDigits_length_le (mfold lls N).2.1
  simp only [mfinal, mfold, List.length_append, List.length_singleton] at *
  simp only [List.length_nil] at *
  omega

end Bzip2.Bridge.Fn.generateMTFValues
