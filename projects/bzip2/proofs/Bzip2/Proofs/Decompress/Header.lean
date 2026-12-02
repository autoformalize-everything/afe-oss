import Bzip2.Oracle.Decompress.Header
import Bzip2.Proofs.Decompress.Read
import Bzip2.Proofs.Huffman.DecodeTables

/-!
# Decompression proofs: the block header

WIP
-/

namespace Bzip2.Proofs.Decompress.Header

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Decompress.Header Bzip2.Proofs.Huffman.Bits
  Bzip2.Proofs.Decompress.Read

/-! ### The symbol map -/

theorem forIn_range {m : Type → Type} [Monad m] {γ : Type} (n : Nat) (init : γ)
    (f : Nat → γ → m (ForInStep γ)) :
    forIn [:n] init f = forIn (List.range' 0 n) init f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', range_eq]

theorem set_replicate (acc : List Bool) (b : Bool) (i : Nat) (hi : acc.length = i) (h16 : i < 16) :
    (acc ++ List.replicate (16 - i) false).set i b = acc ++ [b] ++ List.replicate (16 - (i + 1)) false := by
  subst hi
  rw [List.set_append_right _ _ (by omega), Nat.sub_self,
    show 16 - acc.length = (16 - (acc.length + 1)) + 1 by omega, List.replicate_succ,
    List.set_cons_zero]
  simp

/-- The first loop of the map: the 16 group flags (`decompress.c:267-270`). -/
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

/-- The inner loop of the map: the 16 bytes of group `i` (`decompress.c:271-276`), appended to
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

/-- The second loop of the map: the bytes of the flagged groups (`decompress.c:271-276`). -/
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

/-- The `while` loop that reads one selector in unary (`decompress.c:296-303`), from the count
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

/-- The loop over the `nSelectors` selectors (`decompress.c:294-307`): all are read and checked,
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

end Bzip2.Proofs.Decompress.Header
