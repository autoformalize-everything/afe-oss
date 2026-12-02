import Bzip2.Oracle.Decompress.Header
import Bzip2.Proofs.Decompress.Read
import Bzip2.Proofs.Huffman.DecodeTables
import Mathlib.Data.List.GetD

/-!
# Decompression proofs: the block header

`sim_parse` says that the oracle's `Header.parse` and the specification's header (`specHeader`,
the part of `readBlock` before the first Huffman-coded symbol, with `Quirks.upstream`, the C
decoder's leniencies; their checks drop out) agree: both fail with the same
class of error, or both succeed with the fields related by `HeaderRel` and the oracle's reader
where the specification's bits leave off. The proof follows the fields in the order of
`BZ2_decompress` (`decompress.c:241-352`), with a simulation (`Sim`, in
`Bzip2.Proofs.Decompress.Read`) for each loop:
* The block CRC, the randomisation flag and the 24-bit `origPtr` (`decompress.c:241-259`). An
  `origPtr` over `10 + 100000 * blockSize100k` is `Error.data` (`decompress.c:263-264`) before
  anything after it is read; the sign test before it (`decompress.c:261-262`) cannot fail on 24
  bits.
* The symbol map: 16 group flags, then 16 bits for each flagged group only (`sim_flags`,
  `sim_usedGroup`, `sim_used`; `decompress.c:267-281`). No byte in use is `Error.data`
  (`decompress.c:283`).
* The selectors (`decompress.c:287-320`): 2 to 6 tables and at least one selector, else
  `Error.data` (`decompress.c:288`, `decompress.c:290`). Each selector is a unary number below the
  number of tables (`sim_unary`, `decompress.c:292-298`). All are read and checked, and only the
  first 18002 kept, `BZ_MAX_SELECTORS` (`sim_selectorMtf`, `decompress.c:299-306`,
  `bzlib_private.h:125`); the kept ones are undone with move-to-front (`mtf_eq`,
  `decompress.c:308-320`) and are below the number of tables (`undoSelectors_lt`).
* The code lengths of each table (`decompress.c:322-335`): `curr` is checked to be in 1 to 20
  before each bit that follows it is read, so a length outside that range is `Error.data` even
  where no bits are left (`sim_delta`, `decompress.c:326-332`). The oracle turns the lengths into
  decoding tables (`decompress.c:337-352`); `Bzip2.Proofs.Huffman.DecodeTables` relates them to
  the lengths (`HeaderRel.tables`).

Choices. `Fields` is what the specification reads; `HeaderRel` says that the oracle's `Header`
holds it, and adds what the proofs after this one need of it: the map is not empty and has at
most 256 bytes, the selectors are below the number of tables, and each table has `nInUse + 2`
lengths in 1 to 20. The loops of `Header.parse` are stated with their body given by an equation
(`hbody`), so that a proof about them does not depend on how `do` notation lays the body out.
-/

namespace Bzip2.Proofs.Decompress.Header

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Decompress.Header Bzip2.Proofs.Huffman.Bits
  Bzip2.Proofs.Decompress.Read

/-! ### The symbol map -/

theorem forIn_range {m : Type → Type} [Monad m] {γ : Type} (n : Nat) (init : γ)
    (f : Nat → γ → m (ForInStep γ)) :
    forIn [:n] init f = forIn (List.range' 0 n) init f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', range_eq]

theorem set_replicate (acc : List Bool) (b : Bool) (i : Nat) (hi : acc.length = i)
    (h16 : i < 16) :
    (acc ++ List.replicate (16 - i) false).set i b =
      acc ++ [b] ++ List.replicate (16 - (i + 1)) false := by
  subst hi
  rw [List.set_append_right _ _ (by omega), Nat.sub_self,
    show 16 - acc.length = (16 - (acc.length + 1)) + 1 by omega, List.replicate_succ,
    List.set_cons_zero]
  simp

/-- The first loop of the map: the 16 group flags (`decompress.c:267-272`). -/
theorem sim_flags (r : BitReader) (data : ByteArray) (hd : r.data = data) :
    Sim Prod.fst (fun s flags => s.2.toList = flags) data
      (forIn [:16] (r, Array.replicate 16 false) fun i s =>
        s.1.readBit >>= fun x => pure (ForInStep.yield (x.2, s.2.set! i x.1)))
      ((List.range 16).mapM (fun _ => Spec.Format.readBit) (bits r)) := by
  rw [forIn_range, List.range_eq_range']
  have h := sim_forIn_mapM (σ := BitReader × Array Bool) Prod.fst data 16
    (fun i acc s => acc.length = i ∧ s.2.toList = acc ++ List.replicate (16 - i) false)
    (fun i s => s.1.readBit >>= fun x => pure (ForInStep.yield (x.2, s.2.set! i x.1)))
    (fun _ => Spec.Format.readBit) ?_ 16 0 [] (r, Array.replicate 16 false) (by omega)
    ⟨rfl, by simp⟩ hd
  · refine sim_mono h ?_
    rintro s flags ⟨_, h2⟩ _
    simpa using h2
  · rintro i acc ⟨r', a⟩ hi ⟨hl, ha⟩ hd'
    refine sim_omap _ (sim_readBit r' hd') ?_
    rintro ⟨b, r''⟩ b' rfl _
    refine ⟨⟨_, rfl, ?_, ?_⟩, rfl⟩
    · simp [hl]
    · have ha' : a.toList = acc ++ List.replicate (16 - i) false := ha
      simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, ha']
      exact set_replicate acc b i hl hi

/-- The inner loop of the map: the 16 bytes of group `i` (`decompress.c:278-281`), appended to
the bytes `pre` of the groups before. -/
theorem sim_usedGroup (i : Nat) (r : BitReader) (data : ByteArray) (hd : r.data = data)
    (pre : Array UInt8) :
    Sim Prod.fst (fun s bs => s.2.toList = pre.toList ++ bs.flatten ∧ bs.flatten.length ≤ 16)
      data
      (forIn [:16] (r, pre) fun j s => s.1.readBit >>= fun x =>
          if x.1 = true then pure (ForInStep.yield (x.2, s.2.push (i * 16 + j).toUInt8))
          else pure (ForInStep.yield (x.2, s.2)))
      ((List.range 16).mapM (fun j => Spec.Format.readBit >>= fun present =>
          pure (if present = true then [UInt8.ofNat (16 * i + j)] else [])) (bits r)) := by
  rw [forIn_range, List.range_eq_range']
  have h := sim_forIn_mapM (σ := BitReader × Array UInt8) Prod.fst data 16
    (fun j acc s => acc.length = j ∧ s.2.toList = pre.toList ++ acc.flatten ∧
      acc.flatten.length ≤ j)
    (fun j s => s.1.readBit >>= fun x =>
          if x.1 = true then pure (ForInStep.yield (x.2, s.2.push (i * 16 + j).toUInt8))
          else pure (ForInStep.yield (x.2, s.2)))
    (fun j => Spec.Format.readBit >>= fun present =>
          pure (if present = true then [UInt8.ofNat (16 * i + j)] else [])) ?_ 16 0 []
    (r, pre) (by omega) ⟨rfl, by simp, by simp⟩ hd
  · refine sim_mono h ?_
    rintro s bs ⟨_, h2, h3⟩ _
    exact ⟨by simpa using h2, by simpa using h3⟩
  · rintro j acc ⟨r', a⟩ _ ⟨hl, ha, hlen⟩ hd'
    refine sim_bind (sim_readBit r' hd') ?_
    rintro ⟨b, r''⟩ b' rfl hd''
    have ha' : a.toList = pre.toList ++ acc.flatten := ha
    cases b with
    | true =>
      refine ⟨⟨_, rfl, by simp [hl], ?_, ?_⟩, hd'', rfl⟩
      · simp only [Array.toList_push, ha', List.flatten_append, List.flatten_cons,
          List.flatten_nil, List.append_nil, List.append_assoc, ↓reduceIte]
        rw [Nat.mul_comm]
      · simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
          List.length_append, ↓reduceIte, List.length_singleton]
        omega
    | false =>
      refine ⟨⟨_, rfl, by simp [hl], ?_, ?_⟩, hd'', rfl⟩
      · simpa using ha'
      · simp only [Bool.false_eq_true, ↓reduceIte, List.flatten_append, List.flatten_cons,
          List.flatten_nil, List.append_nil]
        omega

theorem getElem!_toList (a : Array Bool) (i : Nat) : a[i]! = a.toList[i]! := by
  by_cases h : i < a.size
  · rw [getElem!_pos a i h, getElem!_pos a.toList i (by simpa using h)]
    simp
  · rw [getElem!_neg a i h, getElem!_neg a.toList i (by simpa using h)]

/-- The second loop of the map: the bytes of the flagged groups (`decompress.c:276-281`). -/
theorem sim_used (r : BitReader) (data : ByteArray) (hd : r.data = data) (inUse16 : Array Bool)
    (flags : List Bool) (hf : inUse16.toList = flags) :
    Sim Prod.fst (fun s groups => s.2.toList = groups.flatten ∧ groups.flatten.length ≤ 256)
      data
      (forIn [:16] (r, (#[] : Array UInt8)) fun i s =>
        if inUse16[i]! = true then
          (forIn [:16] (s.1, s.2) fun j s => s.1.readBit >>= fun x =>
              if x.1 = true then pure (ForInStep.yield (x.2, s.2.push (i * 16 + j).toUInt8))
              else pure (ForInStep.yield (x.2, s.2))) >>= fun s =>
            pure (ForInStep.yield (s.1, s.2))
        else pure (ForInStep.yield (s.1, s.2)))
      ((List.range 16).mapM (fun i => if flags[i]! = true then
          ((List.range 16).mapM fun j => Spec.Format.readBit >>= fun present =>
              pure (if present = true then [UInt8.ofNat (16 * i + j)] else [])) >>= fun bs =>
            pure bs.flatten
        else pure []) (bits r)) := by
  rw [forIn_range, List.range_eq_range']
  have h := sim_forIn_mapM (σ := BitReader × Array UInt8) Prod.fst data 16
    (fun i acc s => acc.length = i ∧ s.2.toList = acc.flatten ∧ acc.flatten.length ≤ 16 * i)
    (fun i s =>
        if inUse16[i]! = true then
          (forIn [:16] (s.1, s.2) fun j s => s.1.readBit >>= fun x =>
              if x.1 = true then pure (ForInStep.yield (x.2, s.2.push (i * 16 + j).toUInt8))
              else pure (ForInStep.yield (x.2, s.2))) >>= fun s =>
            pure (ForInStep.yield (s.1, s.2))
        else pure (ForInStep.yield (s.1, s.2)))
    (fun i => if flags[i]! = true then
          ((List.range 16).mapM fun j => Spec.Format.readBit >>= fun present =>
              pure (if present = true then [UInt8.ofNat (16 * i + j)] else [])) >>= fun bs =>
            pure bs.flatten
        else pure [])
    ?_ 16 0 [] (r, #[]) (by omega) ⟨rfl, by simp, by simp⟩ hd
  · refine sim_mono h ?_
    rintro s groups ⟨_, h2, h3⟩ _
    exact ⟨by simpa using h2, by simpa using h3⟩
  · rintro i acc ⟨r', a⟩ _ ⟨hl, ha, hlen⟩ hd'
    have ha' : a.toList = acc.flatten := ha
    rw [getElem!_toList, hf]
    cases hfi : flags[i]! with
    | true =>
      simp only [↓reduceIte]
      refine sim_bind (sim_usedGroup i r' data hd' a) ?_
      rintro ⟨r'', a'⟩ bs ⟨h1, h2⟩ hd''
      refine ⟨⟨_, rfl, by simp [hl], ?_, ?_⟩, hd'', rfl⟩
      · simp only at h1
        rw [h1, ha']
        simp
      · simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
          List.length_append]
        rw [Nat.mul_succ]
        omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨_, rfl, by simp [hl], by simpa using ha', ?_⟩, hd', rfl⟩
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
      rw [Nat.mul_succ]
      omega

/-! ### The selectors -/

/-- The `while` loop that reads one selector in unary (`decompress.c:293-298`), from the count
`index` so far, against the specification's `readUnary` with `fuel` steps left. -/
theorem sim_unary (groups : Nat)
    (body : Unit → BitReader × Nat × Bool → Except Error (ForInStep (BitReader × Nat × Bool)))
    (hbody : ∀ s, body () s = if s.2.2 = true then
      (s.1.readBit >>= fun x => if x.1 = true then
        (if s.2.1 + 1 ≥ groups then throw (Error.data "selector exceeds group count")
         else pure (ForInStep.yield (x.2, s.2.1 + 1, s.2.2)))
       else pure (ForInStep.yield (x.2, s.2.1, false)))
      else pure (ForInStep.done s))
    (data : ByteArray) :
    ∀ fuel index r, r.data = data → index < groups → groups ≤ index + fuel →
      Sim Prod.fst (fun s n => s.2.1 = n ∧ n < groups) data
        (forIn Lean.Loop.mk (r, index, true) body)
        (Spec.Format.readUnary groups fuel index (bits r)) := by
  intro fuel
  induction fuel with
  | zero => intro index r _ h1 h2; omega
  | succ fuel ih =>
    intro index r hd h1 h2
    rw [forIn_loop, hbody]
    simp only [↓reduceIte, bind_assoc]
    rw [Spec.Format.readUnary]
    refine sim_bind (sim_readBit r hd) ?_
    rintro ⟨b, r'⟩ b' rfl hd'
    cases b with
    | true =>
      simp only [↓reduceIte]
      by_cases hg : index + 1 ≥ groups
      · simp only [hg, ↓reduceIte]
        rfl
      · simp only [hg, ↓reduceIte, pure_bind]
        exact ih (index + 1) r' hd' (by omega) (by omega)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
      rw [forIn_loop, hbody]
      simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
      exact ⟨⟨rfl, h1⟩, hd', rfl⟩

/-- The loop over the `nSelectors` selectors (`decompress.c:291-306`): all are read and checked,
the first 18002 kept. -/
theorem sim_selectorMtf (groups count : Nat) (hg : 0 < groups)
    (body : Unit → BitReader × Nat × Bool → Except Error (ForInStep (BitReader × Nat × Bool)))
    (hbody : ∀ s, body () s = if s.2.2 = true then
      (s.1.readBit >>= fun x => if x.1 = true then
        (if s.2.1 + 1 ≥ groups then throw (Error.data "selector exceeds group count")
         else pure (ForInStep.yield (x.2, s.2.1 + 1, s.2.2)))
       else pure (ForInStep.yield (x.2, s.2.1, false)))
      else pure (ForInStep.done s))
    (r : BitReader) (data : ByteArray) (hd : r.data = data) :
    Sim Prod.fst (fun s codes => s.2.toList = codes.take maxSelectors ∧ ∀ c ∈ codes, c < groups)
      data
      (forIn [:count] (r, (#[] : Array Nat)) fun i s =>
        forIn Lean.Loop.mk (s.1, 0, true) body >>= fun s1 =>
          if i < maxSelectors then pure (ForInStep.yield (s1.1, s.2.push s1.2.1))
          else pure (ForInStep.yield (s1.1, s.2)))
      ((List.range count).mapM (fun _ => Spec.Format.readUnary groups groups 0) (bits r)) := by
  rw [forIn_range, List.range_eq_range']
  have h := sim_forIn_mapM (σ := BitReader × Array Nat) Prod.fst data count
    (fun i acc s => acc.length = i ∧ s.2.toList = acc.take maxSelectors ∧
      ∀ c ∈ acc, c < groups)
    (fun i s => forIn Lean.Loop.mk (s.1, 0, true) body >>= fun s1 =>
          if i < maxSelectors then pure (ForInStep.yield (s1.1, s.2.push s1.2.1))
          else pure (ForInStep.yield (s1.1, s.2)))
    (fun _ => Spec.Format.readUnary groups groups 0) ?_ count 0 [] (r, #[]) (by omega)
    ⟨rfl, by simp, by simp⟩ hd
  · refine sim_mono h ?_
    rintro s codes ⟨_, h2, h3⟩ _
    exact ⟨by simpa using h2, by simpa using h3⟩
  · rintro i acc ⟨r', a⟩ _ ⟨hl, ha, hlt⟩ hd'
    have ha' : a.toList = acc.take maxSelectors := ha
    have hu := sim_unary groups body hbody data groups 0 r' hd' hg (by omega)
    have hmem : ∀ c, c < groups → ∀ x ∈ acc ++ [c], x < groups := by
      intro c hc x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hlt x hx
      · simp only [List.mem_singleton] at hx
        exact hx ▸ hc
    by_cases hi : i < maxSelectors
    · simp only [hi, ↓reduceIte]
      refine sim_omap _ hu ?_
      rintro ⟨r'', c, more⟩ c' ⟨rfl, hc⟩ _
      refine ⟨⟨_, rfl, by simp [hl], ?_, hmem c hc⟩, rfl⟩
      simp only [Array.toList_push, ha']
      rw [List.take_of_length_le (l := acc ++ [c]) (by simp; omega),
        List.take_of_length_le (l := acc) (by omega)]
    · simp only [hi, ↓reduceIte]
      refine sim_omap _ hu ?_
      rintro ⟨r'', c, more⟩ c' ⟨rfl, hc⟩ _
      refine ⟨⟨_, rfl, by simp [hl], ?_, hmem c hc⟩, rfl⟩
      simp only [ha']
      rw [List.take_append_of_le_length (by omega)]

/-! ### Undoing the selectors' move-to-front coding -/

/-- The shift of the selector move-to-front loop (`decompress.c:316`) after `k` of its
steps: entries `v - k + 1 .. v` hold the entries just below them. -/
theorem shift_get (a : Array Nat) (v : Nat) (hv : v < a.size) :
    ∀ k, k ≤ v →
      ((List.range' 0 k).foldl (fun pos k => pos.set! (v - k) pos[v - k - 1]!) a).size =
          a.size ∧
      ∀ i, ((List.range' 0 k).foldl (fun pos k => pos.set! (v - k) pos[v - k - 1]!) a)[i]! =
        if v - k < i ∧ i ≤ v then a[i - 1]! else a[i]! := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨rfl, fun i => ?_⟩
    simp only [List.range'_zero, List.foldl_nil]
    split
    · omega
    · rfl
  | succ k ih =>
    intro hk
    obtain ⟨hs, hg⟩ := ih (by omega)
    rw [List.range'_concat, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, Nat.one_mul]
    refine ⟨by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hs], fun i => ?_⟩
    rw [Huffman.Loops.getElem!_set!, hg, hg, hs]
    split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- The move-to-front step on the selector list (`decompress.c:314-317`): entry `v` moves to the
front. -/
theorem shift_toList (a : Array Nat) (v : Nat) (hv : v < a.size) :
    (((List.range' 0 v).foldl (fun pos k => pos.set! (v - k) pos[v - k - 1]!) a).set! 0
        a[v]!).toList =
      a.toList[v]'(by simpa using hv) :: a.toList.eraseIdx v := by
  obtain ⟨hs, hg⟩ := shift_get a v hv v le_rfl
  generalize (List.range' 0 v).foldl (fun pos k => pos.set! (v - k) pos[v - k - 1]!) a = f
    at hs hg ⊢
  have hlen : (a.toList.eraseIdx v).length = a.size - 1 := by
    simp [List.length_eraseIdx, hv]
  have hsz : (f.set! 0 a[v]!).size = a.size := by
    rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hs]
  apply List.ext_getElem
  · rw [Array.length_toList, hsz, List.length_cons, hlen]
    omega
  · intro i h1 _
    have h1' : i < (f.set! 0 a[v]!).size := by simpa using h1
    have hi : i < a.size := hsz ▸ h1'
    rw [Array.getElem_toList, ← getElem!_pos _ i h1', Huffman.Loops.getElem!_set!, hg]
    cases i with
    | zero =>
      have h0 : 0 < f.size := by omega
      simp only [h0, and_self, ↓reduceIte, List.getElem_cons_zero, Array.getElem_toList]
      exact getElem!_pos a v hv
    | succ j =>
      simp only [show ¬(0 = j + 1 ∧ 0 < f.size) by omega, ↓reduceIte, List.getElem_cons_succ,
        List.getElem_eraseIdx, Nat.sub_self, Nat.add_sub_cancel]
      by_cases hjv : j < v
      · simp only [hjv, ↓reduceDIte, Array.getElem_toList,
          show 0 < j + 1 ∧ j + 1 ≤ v by omega, and_self]
        exact getElem!_pos a j (by omega)
      · simp only [hjv, ↓reduceDIte, Array.getElem_toList,
          show ¬(0 < j + 1 ∧ j + 1 ≤ v) by omega]
        exact getElem!_pos a (j + 1) hi

/-- The selector move-to-front fold of the oracle against the specification's
`undoSelectors`, from any states that agree. -/
theorem mtf_fold (groups : Nat) (codes : List Nat) (hc : ∀ c ∈ codes, c < groups) :
    ∀ (pos sels : Array Nat) (lst acc : List Nat), pos.toList = lst → lst.Nodup →
      lst.length = groups → sels.toList = acc.reverse →
      (codes.foldl (fun s v =>
          (((List.range' 0 v).foldl (fun pos k => pos.set! (v - k) pos[v - k - 1]!) s.1).set! 0
            s.1[v]!, s.2.push s.1[v]!)) (pos, sels)).2.toList =
        (codes.foldl (fun (s : List Nat × List Nat) i =>
          let t := s.1.getD i 0
          (t :: s.1.erase t, t :: s.2)) (lst, acc)).2.reverse := by
  induction codes with
  | nil => intro pos sels lst acc _ _ _ h4; exact h4
  | cons v codes ih =>
    intro pos sels lst acc h1 h2 h3 h4
    have hv : v < groups := hc v (by simp)
    have hvp : v < pos.size := by rw [← Array.length_toList, h1, h3]; exact hv
    have hvl : v < lst.length := by omega
    simp only [List.foldl_cons]
    have hget : pos[v]! = lst[v] := by
      rw [getElem!_pos pos v hvp]
      simp [← h1]
    apply ih (fun c hc' => hc c (by simp [hc'])) _ _ _ _ ?_ ?_ ?_ ?_
    · rw [shift_toList pos v hvp]
      simp only [List.getD_eq_getElem _ _ hvl, h2.erase_getElem v hvl]
      congr 1
      · simp [← h1]
      · simp [← h1]
    · simp only [List.getD_eq_getElem _ _ hvl, h2.erase_getElem v hvl]
      exact h2.perm (List.getElem_cons_eraseIdx_perm hvl).symm
    · simp only [List.getD_eq_getElem _ _ hvl, h2.erase_getElem v hvl, List.length_cons,
        List.length_eraseIdx, hvl, ↓reduceIte]
      omega
    · simp only [Array.toList_push, h4, hget, List.getD_eq_getElem _ _ hvl, List.reverse_cons]

/-- The selector move-to-front loop of `Header.parse` (`decompress.c:309-320`), with every coded
selector below `groups`, gives the specification's `undoSelectors`. -/
theorem mtf_eq (groups : Nat) (sel : Array Nat) (hsel : ∀ c ∈ sel.toList, c < groups) :
    ∃ pos, (forIn sel (Array.range groups, (#[] : Array Nat)) fun v s =>
        (forIn [:v] s.1 fun k pos =>
          pure (ForInStep.yield (pos.set! (v - k) pos[v - k - 1]!))) >>= fun s2 =>
          pure (ForInStep.yield (s2.set! 0 s.1[v]!, s.2.push s.1[v]!)) :
          Except Error (Array Nat × Array Nat)) =
      .ok (pos, (Spec.Format.undoSelectors groups sel.toList).toArray) := by
  simp only [forIn_range, List.forIn_pure_yield_eq_foldl, pure_bind,
    Array.forIn_pure_yield_eq_foldl]
  refine ⟨_, congrArg Except.ok (Prod.ext rfl ?_)⟩
  rw [← Array.foldl_toList]
  apply Array.ext'
  rw [mtf_fold groups sel.toList hsel (Array.range groups) #[] (List.range groups) []
    (by simp) List.nodup_range (by simp) (by simp)]
  rfl

/-! ### The code lengths -/

/-- The `while` loop of one code length's deltas (`decompress.c:326-332`), against the
specification's `readDelta`, whose `fuel` is at least the bits left. -/
theorem sim_delta
    (body : Unit → BitReader × Nat × Bool → Except Error (ForInStep (BitReader × Nat × Bool)))
    (hbody : ∀ s, body () s = if s.2.2 = true then
      (if (decide (s.2.1 < 1) || decide (s.2.1 > 20)) = true then
        throw (Error.data "code length outside 1..20")
       else s.1.readBit >>= fun x => if x.1 = true then
          (x.2.readBit >>= fun y => pure (ForInStep.yield
            (y.2, if y.1 = true then s.2.1 - 1 else s.2.1 + 1, s.2.2)))
        else pure (ForInStep.yield (x.2, s.2.1, false)))
      else pure (ForInStep.done s))
    (data : ByteArray) :
    ∀ fuel curr r, r.data = data → (bits r).length ≤ fuel →
      Sim Prod.fst (fun s c => s.2.1 = c ∧ 1 ≤ c ∧ c ≤ 20) data
        (forIn Lean.Loop.mk (r, curr, true) body)
        (Spec.Format.readDelta fuel curr (bits r)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro curr r hd hlen
    rw [forIn_loop, hbody, Spec.Format.readDelta]
    by_cases hc : 1 ≤ curr ∧ curr ≤ 20
    · have hc' : (decide (curr < 1) || decide (curr > 20)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      have hc'' : (decide (1 ≤ curr) && decide (curr ≤ 20)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      simp only [↓reduceIte, hc', Bool.false_eq_true, bind_assoc]
      rw [hc'', spec_require_true, pure_bind]
      refine sim_bind (sim_readBit_len r hd) ?_
      rintro ⟨b, r'⟩ b' ⟨rfl, hl⟩ hd'
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, Bool.not_false]
        rw [forIn_loop, hbody]
        simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
        exact ⟨⟨rfl, hc⟩, hd', rfl⟩
      | true =>
        simp only [↓reduceIte, bind_assoc, pure_bind, Bool.not_true, Bool.false_eq_true]
        refine sim_bind (sim_readBit_len r' hd') ?_
        rintro ⟨d, r''⟩ d' ⟨rfl, hl'⟩ _
        simp only at hl hl'
        omega
    · have hc' : (decide (curr < 1) || decide (curr > 20)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      have hc'' : (decide (1 ≤ curr) && decide (curr ≤ 20)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [↓reduceIte, hc']
      rw [hc'', spec_require_false, spec_throw_bind]
      rfl
  | succ fuel ih =>
    intro curr r hd hlen
    rw [forIn_loop, hbody, Spec.Format.readDelta]
    by_cases hc : 1 ≤ curr ∧ curr ≤ 20
    · have hc' : (decide (curr < 1) || decide (curr > 20)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      have hc'' : (decide (1 ≤ curr) && decide (curr ≤ 20)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      simp only [↓reduceIte, hc', Bool.false_eq_true, bind_assoc]
      rw [hc'', spec_require_true, pure_bind]
      refine sim_bind (sim_readBit_len r hd) ?_
      rintro ⟨b, r'⟩ b' ⟨rfl, hl⟩ hd'
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, Bool.not_false]
        rw [forIn_loop, hbody]
        simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
        exact ⟨⟨rfl, hc⟩, hd', rfl⟩
      | true =>
        simp only [↓reduceIte, bind_assoc, pure_bind, Bool.not_true, Bool.false_eq_true]
        refine sim_bind (sim_readBit_len r' hd') ?_
        rintro ⟨d, r''⟩ d' ⟨rfl, hl'⟩ hd''
        simp only at hl hl' hd''
        exact ih _ r'' hd'' (by omega)
    · have hc' : (decide (curr < 1) || decide (curr > 20)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      have hc'' : (decide (1 ≤ curr) && decide (curr ≤ 20)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [↓reduceIte, hc']
      rw [hc'', spec_require_false, spec_throw_bind]
      rfl

/-- The loop over the symbols of one table (`decompress.c:324-334`), against the loop of the
specification's `readLengths`: the lengths read, each in `1 .. 20`. -/
theorem sim_lengths (size : Nat)
    (body : Unit → BitReader × Nat × Bool → Except Error (ForInStep (BitReader × Nat × Bool)))
    (hbody : ∀ s, body () s = if s.2.2 = true then
      (if (decide (s.2.1 < 1) || decide (s.2.1 > 20)) = true then
        throw (Error.data "code length outside 1..20")
       else s.1.readBit >>= fun x => if x.1 = true then
          (x.2.readBit >>= fun y => pure (ForInStep.yield
            (y.2, if y.1 = true then s.2.1 - 1 else s.2.1 + 1, s.2.2)))
        else pure (ForInStep.yield (x.2, s.2.1, false)))
      else pure (ForInStep.done s))
    (r : BitReader) (data : ByteArray) (hd : r.data = data) (curr : Nat) :
    Sim Prod.fst (fun s t => s.2.2.toList.map UInt8.toNat = t.2.reverse ∧ s.2.2.size = size ∧
        ∀ x ∈ s.2.2, 1 ≤ x.toNat ∧ x.toNat ≤ 20) data
      (forIn [:size] (r, curr, (#[] : Array UInt8)) fun _ s =>
        forIn Lean.Loop.mk (s.1, s.2.1, true) body >>= fun s4 =>
          pure (ForInStep.yield (s4.1, s4.2.1, s.2.2.push s4.2.1.toUInt8)))
      (forIn [:size] (curr, ([] : List Nat)) (fun _ s => get >>= fun rest =>
          Spec.Format.readDelta rest.length s.1 >>= fun c =>
            pure (ForInStep.yield (c, c :: s.2))) (bits r)) := by
  rw [forIn_range, forIn_range]
  have h := sim_forIn_forIn (σ := BitReader × Nat × Array UInt8) (τ := Nat × List Nat)
    Prod.fst data size
    (fun i s t => s.2.1 = t.1 ∧ s.2.2.toList.map UInt8.toNat = t.2.reverse ∧ s.2.2.size = i ∧
      ∀ x ∈ s.2.2, 1 ≤ x.toNat ∧ x.toNat ≤ 20)
    (fun _ s => forIn Lean.Loop.mk (s.1, s.2.1, true) body >>= fun s4 =>
          pure (ForInStep.yield (s4.1, s4.2.1, s.2.2.push s4.2.1.toUInt8)))
    (fun _ s => get >>= fun rest =>
          Spec.Format.readDelta rest.length s.1 >>= fun c =>
            pure (ForInStep.yield (c, c :: s.2))) ?_ size 0 (r, curr, #[]) (curr, [])
    (by omega) ⟨rfl, by simp, rfl, by simp⟩ hd
  · refine sim_mono h ?_
    rintro s t ⟨_, h2, h3, h4⟩ _
    exact ⟨h2, by simpa using h3, h4⟩
  · rintro i ⟨r1, c, a⟩ ⟨c1, l⟩ _ ⟨hc, ha, hs, hx⟩ hd1
    simp only at hc ha hs hx hd1
    subst hc
    rw [spec_get_bind]
    refine sim_bind (sim_delta body hbody data _ c r1 hd1 le_rfl) ?_
    rintro ⟨r2, c2, more⟩ c3 ⟨rfl, h1, h20⟩ hd2
    simp only at h1 h20
    have hc2 : c2.toUInt8.toNat = c2 := UInt8.toNat_ofNat_of_lt' (by unfold UInt8.size; omega)
    refine ⟨⟨_, _, rfl, rfl, rfl, ?_, ?_, ?_⟩, hd2, rfl⟩
    · simp only [Array.toList_push, List.map_append, ha, List.map_cons, List.map_nil,
        List.reverse_cons, hc2]
    · simp [hs]
    · intro x hx'
      simp only [Array.mem_push] at hx'
      rcases hx' with hx' | hx'
      · exact hx x hx'
      · subst hx'
        rw [hc2]
        omega

/-- The loop over the tables (`decompress.c:323-335`), against the specification's
`readTables`: the oracle builds `tablesOf` of the lengths whose `lensOf` the specification
reads, each of `size` lengths in `1 .. 20`. -/
theorem sim_tables (groups size : Nat)
    (body : Unit → BitReader × Nat × Bool → Except Error (ForInStep (BitReader × Nat × Bool)))
    (hbody : ∀ s, body () s = if s.2.2 = true then
      (if (decide (s.2.1 < 1) || decide (s.2.1 > 20)) = true then
        throw (Error.data "code length outside 1..20")
       else s.1.readBit >>= fun x => if x.1 = true then
          (x.2.readBit >>= fun y => pure (ForInStep.yield
            (y.2, if y.1 = true then s.2.1 - 1 else s.2.1 + 1, s.2.2)))
        else pure (ForInStep.yield (x.2, s.2.1, false)))
      else pure (ForInStep.done s))
    (r : BitReader) (data : ByteArray) (hd : r.data = data) :
    Sim Prod.fst (fun s tables => tables.length = groups ∧ ∃ ls : List (Array UInt8),
        s.2.toList = ls.map Huffman.DecodeTables.tablesOf ∧
        tables = ls.map Huffman.DecodeTables.lensOf ∧
        ∀ l ∈ ls, l.size = size ∧ ∀ x ∈ l, 1 ≤ x.toNat ∧ x.toNat ≤ 20) data
      (forIn [:groups] (r, (#[] : Array Decompress.Huffman.Tables)) fun _ s =>
        s.1.readBits 5 >>= fun x =>
          forIn [:size] (x.2, x.1.toNat, (#[] : Array UInt8)) (fun _ s =>
            forIn Lean.Loop.mk (s.1, s.2.1, true) body >>= fun s4 =>
              pure (ForInStep.yield (s4.1, s4.2.1, s.2.2.push s4.2.1.toUInt8))) >>= fun s' =>
          pure (ForInStep.yield (s'.1, s.2.push (Decompress.Huffman.createDecodeTables s'.2.2
            (Array.foldl (fun m l => min m l.toNat) 32 s'.2.2)
            (Array.foldl (fun m l => max m l.toNat) 0 s'.2.2)))))
      (Spec.Format.readTables .upstream groups size (bits r)) := by
  rw [forIn_range]
  unfold Spec.Format.readTables
  simp only [Spec.Quirks.upstream_allowIncompleteHuffman,
    Spec.Quirks.upstream_allowOversubscribedHuffman, Bool.or_true, spec_require_true, pure_bind,
    bind_pure]
  rw [List.range_eq_range']
  have h := sim_forIn_mapM (σ := BitReader × Array Decompress.Huffman.Tables) Prod.fst data
    groups
    (fun i acc s => acc.length = i ∧ ∃ ls : List (Array UInt8),
        s.2.toList = ls.map Huffman.DecodeTables.tablesOf ∧
        acc = ls.map Huffman.DecodeTables.lensOf ∧
        ∀ l ∈ ls, l.size = size ∧ ∀ x ∈ l, 1 ≤ x.toNat ∧ x.toNat ≤ 20)
    (fun _ s => s.1.readBits 5 >>= fun x =>
          forIn [:size] (x.2, x.1.toNat, (#[] : Array UInt8)) (fun _ s =>
            forIn Lean.Loop.mk (s.1, s.2.1, true) body >>= fun s4 =>
              pure (ForInStep.yield (s4.1, s4.2.1, s.2.2.push s4.2.1.toUInt8))) >>= fun s' =>
          pure (ForInStep.yield (s'.1, s.2.push (Decompress.Huffman.createDecodeTables s'.2.2
            (Array.foldl (fun m l => min m l.toNat) 32 s'.2.2)
            (Array.foldl (fun m l => max m l.toNat) 0 s'.2.2)))))
    (fun _ => Spec.Format.readLengths size) ?_ groups 0 [] (r, #[]) (by omega)
    ⟨rfl, [], by simp, by simp, by simp⟩ hd
  · refine sim_mono h ?_
    rintro s tables ⟨hlen, ls, h1, h2, h3⟩ _
    exact ⟨by simpa using hlen, ls, h1, by simpa using h2, h3⟩
  · rintro i acc ⟨r1, a⟩ _ ⟨hl, ls, ha, hacc, hls⟩ hd1
    simp only at ha hd1
    unfold Spec.Format.readLengths
    refine sim_bind (sim_readBits r1 hd1 5 (by omega) (by omega)) ?_
    rintro ⟨v, r2⟩ curr rfl hd2
    refine sim_bind (sim_lengths size body hbody r2 data hd2 v.toNat) ?_
    rintro ⟨r3, c3, lengths⟩ ⟨c4, lens⟩ ⟨h1, h2, h3⟩ hd3
    simp only at h1 h2 h3 hd3
    refine ⟨⟨_, rfl, by simp [hl], ls ++ [lengths], ?_, ?_, ?_⟩, hd3, rfl⟩
    · simp only [Array.toList_push, ha, List.map_append, List.map_cons, List.map_nil]
      rfl
    · simp only [hacc, List.map_append, List.map_cons, List.map_nil]
      congr 2
      rw [Huffman.DecodeTables.lensOf, ← h1]
    · intro l hl'
      rcases List.mem_append.1 hl' with hl' | hl'
      · exact hls l hl'
      · simp only [List.mem_singleton] at hl'
        subst hl'
        exact ⟨h2, h3⟩

/-- Every selector `undoSelectors` gives is below the number of tables. -/
theorem undoSelectors_lt (groups : Nat) (hg : 0 < groups) (codes : List Nat) :
    ∀ s ∈ Spec.Format.undoSelectors groups codes, s < groups := by
  have key : ∀ (codes : List Nat) (st : List Nat × List Nat), (∀ x ∈ st.1, x < groups) →
      (∀ x ∈ st.2, x < groups) →
      ∀ x ∈ (codes.foldl (fun (s : List Nat × List Nat) i =>
          let t := s.1.getD i 0
          (t :: s.1.erase t, t :: s.2)) st).2, x < groups := by
    intro codes
    induction codes with
    | nil => intro st _ h2; exact h2
    | cons c codes ih =>
      intro st h1 h2
      simp only [List.foldl_cons]
      have ht : st.1.getD c 0 < groups := by
        by_cases hc : c < st.1.length
        · rw [List.getD_eq_getElem _ _ hc]
          exact h1 _ (List.getElem_mem hc)
        · rw [List.getD_eq_default _ _ (by omega)]
          exact hg
      apply ih
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with hx | hx
        · exact hx ▸ ht
        · exact h1 x (List.mem_of_mem_erase hx)
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with hx | hx
        · exact hx ▸ ht
        · exact h2 x hx
  intro s hs
  unfold Spec.Format.undoSelectors at hs
  rw [List.mem_reverse] at hs
  exact key codes (List.range groups, []) (fun x hx => List.mem_range.1 hx) (by simp) s hs

/-- A step of the oracle that cannot fail. -/
theorem sim_ok_bind {σ σ' β : Type} {rd : σ' → BitReader} {R : σ' → β → Prop}
    {data : ByteArray} {o : Except Error σ} {x : σ} (ho : o = .ok x)
    {f : σ → Except Error σ'} {p : Except Spec.Format.Error (β × List Bool)}
    (h : Sim rd R data (f x) p) : Sim rd R data (o >>= f) p := by
  rw [ho]
  exact h

/-! ### The whole header -/

/-- The fields of a block header as the specification's `readBlock` reads them, up to the
first Huffman-coded symbol. -/
structure Fields where
  /-- The stored block CRC. -/
  storedCrc : Nat
  /-- The randomisation flag. -/
  randomised : Bool
  /-- `origPtr`. -/
  origPtr : Nat
  /-- The used bytes, in increasing order. -/
  used : List UInt8
  /-- The number of coding tables. -/
  groups : Nat
  /-- The selectors kept (at most 18002), as table indices. -/
  selectors : List Nat
  /-- The code lengths of each table. -/
  tables : List Spec.Huffman.Lens

/-- The first part of the specification's `readBlock`, with `Quirks.upstream`: the header
fields. -/
def specHeader (level : Nat) : Spec.Format.Parser Fields := do
  let storedCrc ← Spec.Format.readNat 32
  let randomised ← Spec.Format.readBit
  let origPtr ← Spec.Format.readNat 24
  Spec.Format.require (origPtr ≤ 10 + Spec.MtfRle2.maxBlock level)
  let used ← Spec.Format.readMap
  let (groups, selectors) ← Spec.Format.readSelectors .upstream
  let tables ← Spec.Format.readTables .upstream groups (used.length + 2)
  return ⟨storedCrc, randomised, origPtr, used, groups, selectors, tables⟩

/-- The oracle's header `h` holds the fields `f` the specification reads, and what the later
stages need of them: a nonempty map of at most 256 bytes, selectors below the number of tables,
and tables of `nInUse + 2` lengths in `1 .. 20`, which the oracle has turned into decoding
tables (`tablesOf`). -/
structure HeaderRel (h : Header) (f : Fields) : Prop where
  crc : h.storedBlockCRC.toNat = f.storedCrc
  randomised : h.blockRandomised = f.randomised
  origPtr : h.origPtr = f.origPtr
  used : h.usedBytes.toList = f.used
  used_ne : f.used ≠ []
  used_le : f.used.length ≤ 256
  alphaSize : h.alphaSize = f.used.length + 2
  selectors : h.selectors.toList = f.selectors
  selectors_lt : ∀ s ∈ f.selectors, s < f.groups
  tables_length : f.tables.length = f.groups
  tables : ∃ ls : List (Array UInt8), h.tables.toList = ls.map Huffman.DecodeTables.tablesOf ∧
    f.tables = ls.map Huffman.DecodeTables.lensOf ∧
    ∀ l ∈ ls, l.size = f.used.length + 2 ∧ ∀ x ∈ l, 1 ≤ x.toNat ∧ x.toNat ≤ 20

theorem sim_parse (level : Nat) (hl : 1 ≤ level ∧ level ≤ 9) (r : BitReader) (data : ByteArray)
    (hd : r.data = data) :
    Sim Prod.snd (fun s f => HeaderRel s.1 f) data (parse level r)
      (specHeader level (bits r)) := by
  unfold parse
  have h1 : ¬ level < 1 := by omega
  have h2 : ¬ level > 9 := by omega
  simp only [h1, h2, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  simp only [specHeader, Spec.Format.readMap, Spec.Format.readSelectors,
    Spec.Quirks.upstream_ignoreExcessSelectors, Bool.or_true, spec_require_true, bind_assoc,
    pure_bind]
  refine sim_bind (sim_readBits r hd 32 (by omega) (by omega)) ?_
  rintro ⟨crc, r1⟩ _ rfl hd1
  refine sim_bind (sim_readBit r1 hd1) ?_
  rintro ⟨rand, r2⟩ _ rfl hd2
  refine sim_bind (sim_readBits r2 hd2 24 (by omega) (by omega)) ?_
  rintro ⟨ptr, r3⟩ _ rfl hd3
  simp only at hd1 hd2 hd3 ⊢
  by_cases hp : ptr.toNat > 10 + 100000 * level
  · have hp' : decide (ptr.toNat ≤ 10 + Spec.MtfRle2.maxBlock level) = false := by
      rw [decide_eq_false_iff_not, Spec.MtfRle2.maxBlock]; omega
    simp only [hp, ↓reduceIte]
    rw [hp', spec_require_false, spec_throw_bind]
    rfl
  have hp' : decide (ptr.toNat ≤ 10 + Spec.MtfRle2.maxBlock level) = true := by
    rw [decide_eq_true_eq, Spec.MtfRle2.maxBlock]; omega
  simp only [hp, ↓reduceIte]
  rw [hp', spec_require_true, pure_bind]
  refine sim_bind (sim_flags r3 data hd3) ?_
  rintro ⟨r4, inUse⟩ flags hf hd4
  refine sim_bind (sim_used r4 data hd4 inUse flags hf) ?_
  rintro ⟨r5, usedBytes⟩ groupsUsed ⟨hu, hulen⟩ hd5
  simp only at hf hd4 hu hd5 ⊢
  have hE : usedBytes.isEmpty = groupsUsed.flatten.isEmpty := by
    rw [← Array.isEmpty_toList, hu]
  by_cases he : groupsUsed.flatten.isEmpty = true
  · simp only [hE, he, ↓reduceIte, Bool.not_true]
    rw [spec_require_false, spec_throw_bind]
    rfl
  have he' : groupsUsed.flatten.isEmpty = false := by simpa using he
  simp only [hE, he', Bool.false_eq_true, ↓reduceIte, Bool.not_false]
  rw [spec_require_true, pure_bind]
  refine sim_bind (sim_readBits r5 hd5 3 (by omega) (by omega)) ?_
  rintro ⟨g, r6⟩ _ rfl hd6
  simp only at hd6 ⊢
  by_cases hg : 2 ≤ g.toNat ∧ g.toNat ≤ 6
  swap
  · have hg1 : (decide (g.toNat < 2) || decide (g.toNat > 6)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    have hg2 : (decide (2 ≤ g.toNat) && decide (g.toNat ≤ 6)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hg1, ↓reduceIte]
    rw [hg2, spec_require_false, spec_throw_bind]
    rfl
  have hg1 : (decide (g.toNat < 2) || decide (g.toNat > 6)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hg2 : (decide (2 ≤ g.toNat) && decide (g.toNat ≤ 6)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hg1, Bool.false_eq_true, ↓reduceIte]
  rw [hg2, spec_require_true, pure_bind]
  refine sim_bind (sim_readBits r6 hd6 15 (by omega) (by omega)) ?_
  rintro ⟨n, r7⟩ _ rfl hd7
  simp only at hd7 ⊢
  by_cases hn : n.toNat = 0
  · have hn1 : (n.toNat == 0) = true := by simp [hn]
    have hn2 : decide (0 < n.toNat) = false := by simp [hn]
    simp only [hn1, ↓reduceIte]
    rw [hn2, spec_require_false, spec_throw_bind]
    rfl
  have hn1 : (n.toNat == 0) = false := by simp [hn]
  have hn2 : decide (0 < n.toNat) = true := by simp; omega
  simp only [hn1, Bool.false_eq_true, ↓reduceIte]
  rw [hn2, spec_require_true, pure_bind]
  refine sim_bind (sim_selectorMtf g.toNat n.toNat (by omega) _ (fun s => rfl) r7 data hd7) ?_
  rintro ⟨r8, selMtf⟩ codes ⟨hsm, hcodes⟩ hd8
  simp only at hsm hd8 ⊢
  have hsel : ∀ c ∈ selMtf.toList, c < g.toNat := by
    intro c hc
    rw [hsm] at hc
    exact hcodes c (List.mem_of_mem_take hc)
  obtain ⟨pos, hpos⟩ := mtf_eq g.toNat selMtf hsel
  refine sim_ok_bind hpos ?_
  have hsz : usedBytes.size = groupsUsed.flatten.length := by rw [← Array.length_toList, hu]
  rw [hsz]
  refine sim_bind (sim_tables g.toNat _ _ (fun s => rfl) r8 data hd8) ?_
  rintro ⟨r9, tables⟩ specTables ⟨htl, ls, ht1, ht2, ht3⟩ hd9
  refine ⟨⟨rfl, rfl, rfl, hu, ?_, hulen, rfl, ?_, ?_, htl, ⟨ls, ht1, ht2, ht3⟩⟩, hd9, rfl⟩
  · intro h0
    simp only at h0
    rw [h0] at he'
    simp at he'
  · simp only [hsm, maxSelectors]
  · exact undoSelectors_lt g.toNat (by omega) _

end Bzip2.Proofs.Decompress.Header
