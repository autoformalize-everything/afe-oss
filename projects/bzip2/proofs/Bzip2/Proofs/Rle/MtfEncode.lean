import Bzip2.Oracle.Compress.Mtf
import Bzip2.Proofs.Rle.Private
import Bzip2.Proofs.Rle.Split
import Bzip2.Proofs.Rle.MtfCode

/-!
# MTF/RUNA-RUNB encoding: the oracle's symbols decode back to the BWT output

`Bzip2.Oracle.Compress.Mtf.generateMtf` is `generateMTFValues` (`compress.c:120-231`) with
`makeMaps_e` (`compress.c:106-115`). `generateMtf_syms` proves that its symbols are what the
specification's `mtfIndices` and `rle2Aux` give for the block, from the list of the bytes marked
in `inUse` (`usedOf`), followed by `EOB`; `decode_generateMtf`, that the specification's
`MtfRle2.decode` turns them back into the block, the BWT output.

The proof follows the loop over the block with an invariant (`EncInv`): the symbols written so
far, followed by what `rle2Aux` writes for the pending zeros, are what `rle2Aux` writes for the
bytes read; and the oracle's move-to-front list `yy`, of sequence numbers (`unseqToSeq`,
`compress.c:112`), stands for the specification's list of bytes. In a pass, a byte at the front
adds a pending zero (`compress.c:170-171`); any other byte first writes the pending run
(`flushRun`, `compress.c:174-188`), then is found in `yy` and moved to the front
(`compress.c:189-207`). The oracle finds it with two `while` loops where C has one; both are
unfolded one step at a time (`Lean.Loop.forIn_eq_of_monadTail`) and proved by induction on the
steps left (`search_loop`, `shift_loop`), as is the `repeat` loop of `flushRun` (`flush_loop`).

Choices. Every byte of the block must be marked in `inUse`: the compressor's `inUse` marks the
bytes of the block before the sort, which are the bytes of the BWT output. Bytes marked but not
in the block are allowed; they stay in the move-to-front list, as in C. The roundtrip is stated
for a level up to 9, where a block has at most 900000 bytes and no zero run reaches the
decoder's digit limit (`MtfCode.decodeAux_runDigits`).
-/

namespace Bzip2.Proofs.Rle.MtfEncode

open Bzip2.Oracle.Compress.Mtf Bzip2.Spec.MtfRle2 Bzip2.Proofs.Rle.MtfCode

/-- `Mtf.flushRun`, the oracle's writing of a zero run (private to its module). -/
local macro "oflushRun" : term => `(oraclePrivate% Bzip2.Oracle.Compress.Mtf.flushRun)

/-! ### Loops in `Id` -/

theorem forIn_inv_aux {α β : Type} (l : List α) (body : α → β → Id (ForInStep β))
    (I : List α → β → Prop)
    (hstep : ∀ q a s, a ∈ l → I q s → ∃ s', body a s = pure (.yield s') ∧ I (q ++ [a]) s') :
    ∀ (r p : List α) (s : β), p ++ r = l → I p s → I l (forIn r s body) := by
  intro r
  induction r with
  | nil => intro p s hp h; rw [List.append_nil] at hp; subst hp; exact h
  | cons a r ih =>
    intro p s hp h
    obtain ⟨s', hs', hI⟩ := hstep p a s (by rw [← hp]; simp) h
    rw [List.forIn_cons, hs']
    exact ih (p ++ [a]) s' (by rw [← hp]; simp) hI

/-- A `for` loop over a list, with an invariant `I` of the elements read so far and the state:
every pass continues, and keeps `I`. -/
theorem forIn_inv {α β : Type} (l : List α) (init : β) (body : α → β → Id (ForInStep β))
    (I : List α → β → Prop) (h0 : I [] init)
    (hstep : ∀ q a s, a ∈ l → I q s → ∃ s', body a s = pure (.yield s') ∧ I (q ++ [a]) s') :
    I l (forIn l init body) :=
  forIn_inv_aux l body I hstep l [] init (List.nil_append l) h0

theorem id_bind {α β : Type} (x : Id α) (f : α → Id β) : (x >>= f) = f x := rfl

theorem id_pure {α : Type} (a : α) : (pure a : Id α) = a := rfl

/-- One unfolding of a `while`/`repeat` loop in `Id`. -/
theorem loop_unfold {β : Type} (b : β) (f : Unit → β → Id (ForInStep β)) :
    forIn Lean.Loop.mk b f = (match f () b with
      | .done v => v
      | .yield v => forIn Lean.Loop.mk v f) :=
  Lean.Loop.forIn_eq_of_monadTail (m := Id) (l := Lean.Loop.mk) (b := b) (f := f)

/-! ### The loops of `generateMTFValues` -/

/-- The search for `c` in the move-to-front list (`while yy[j]! != c do j := j + 1`): from `j`,
it stops at the first `p ≥ j` with `yy[p]! = c`. -/
theorem search_loop (yy : Array UInt8) (c : UInt8) (p : Nat) (hp : yy[p]! = c)
    (F : Unit → Nat → Id (ForInStep Nat))
    (hF : ∀ j, F () j = if (yy[j]! != c) = true then .yield (j + 1) else .done j) :
    ∀ j, j ≤ p → (∀ i, j ≤ i → i < p → yy[i]! ≠ c) → forIn Lean.Loop.mk j F = p := by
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

/-- The shift of the move-to-front list (`while k > 0 do yy := yy.set! k yy[k-1]!; k := k - 1`):
entries `0 .. k-1` move up by one, entry `0` stays. -/
theorem shift_loop (F : Unit → Array UInt8 × Nat → Id (ForInStep (Array UInt8 × Nat)))
    (hF : ∀ yy k, F () (yy, k) =
      if k > 0 then .yield (yy.set! k yy[k - 1]!, k - 1) else .done (yy, k)) (k : Nat) :
    ∀ (yy : Array UInt8), k < yy.size →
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

/-- The loop of `flushRun` (`compress.c:176-186`), from `z = zPend - 1`: it appends the digits
of a run of `z + 1` zeros. -/
theorem flush_loop
    (F : Unit → Array UInt16 × Array Nat × Nat → Id (ForInStep (Array UInt16 × Array Nat × Nat)))
    (hF : ∀ syms freq z, F () (syms, freq, z) =
      if z < 2 then .done (syms.push (z % 2).toUInt16, freq.modify (z % 2) (· + 1), z)
      else .yield (syms.push (z % 2).toUInt16, freq.modify (z % 2) (· + 1), (z - 2) / 2))
    (z : Nat) :
    ∀ (syms : Array UInt16) (freq : Array Nat),
      (forIn Lean.Loop.mk (syms, freq, z) F).1.toList.map UInt16.toNat =
        syms.toList.map UInt16.toNat ++ runDigits (z + 1) := by
  induction z using Nat.strongRecOn with
  | _ z ih =>
    intro syms freq
    have hd : ((z % 2).toUInt16).toNat = z % 2 :=
      UInt16.toNat_ofNat_of_lt' (by change z % 2 < 65536; omega)
    rw [loop_unfold, hF]
    by_cases hz : z < 2
    · rw [ite_eq_left hz]
      simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil, hd]
      congr 1
      rw [runDigits]
      rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl
      · simp [runDigits, RUNA]
      · simp [runDigits, RUNB]
    · rw [ite_eq_right hz]
      simp only
      rw [ih ((z - 2) / 2) (by omega), Array.toList_push, List.map_append, List.map_cons,
        List.map_nil, hd, List.append_assoc, List.singleton_append]
      congr 1
      rw [runDigits.eq_def (z + 1)]
      rw [dite_eq_right (by omega)]
      by_cases hodd : (z + 1) % 2 = 1
      · rw [ite_eq_left hodd]
        simp only [RUNA]
        congr 1
        · omega
        · congr 1
          omega
      · rw [ite_eq_right hodd]
        simp only [RUNB]
        congr 1
        · omega
        · congr 1
          omega

/-- `flushRun syms freq zPend` appends the digits of a run of `zPend ≥ 1` zeros to `syms`. -/
theorem flushRun_syms (syms : Array UInt16) (freq : Array Nat) (zPend : Nat) (hz : 0 < zPend) :
    (oflushRun syms freq zPend).1.toList.map UInt16.toNat =
      syms.toList.map UInt16.toNat ++ runDigits zPend := by
  rw [oraclePrivate% Bzip2.Oracle.Compress.Mtf.flushRun.eq_1]
  simp only [Id.run]
  rw [show zPend = zPend - 1 + 1 by omega, Nat.add_sub_cancel]
  rw [← flush_loop _ ?_ (zPend - 1) syms freq]
  · rfl
  · intro syms freq z
    rfl

/-! ### The symbol map -/

/-- The bytes marked in `inUse`, in increasing order: the list that `makeMaps_e` numbers
(`compress.c:106-115`), and the used bytes a decoder reads from the stream's bitmap. -/
def usedOf (inUse : Array Bool) : List UInt8 :=
  ((List.range 256).filter fun i => inUse[i]!).map UInt8.ofNat

theorem makeMaps_fold (inUse : Array Bool) (k : Nat) (hk : k ≤ 256) :
    let r := (List.range' 0 k).foldl (fun (mn : Array UInt8 × Nat) i =>
      if inUse[i]! = true then (mn.1.set! i mn.2.toUInt8, mn.2 + 1) else (mn.1, mn.2))
      (Array.replicate 256 0, 0)
    r.2 = ((List.range k).filter fun i => inUse[i]!).length ∧ r.1.size = 256 ∧
      ∀ i < k, inUse[i]! = true →
        r.1[i]! = (((List.range i).filter fun i => inUse[i]!).length).toUInt8 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h2, hsize, hget⟩ := ih (by omega)
    simp only [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Nat.zero_add, Nat.one_mul, List.range_succ, List.filter_append]
    generalize (List.range' 0 k).foldl (fun (mn : Array UInt8 × Nat) i =>
      if inUse[i]! = true then (mn.1.set! i mn.2.toUInt8, mn.2 + 1) else (mn.1, mn.2))
      (Array.replicate 256 0, 0) = r at h2 hsize hget
    by_cases hk' : inUse[k]! = true
    · simp only [hk', ↓reduceIte, List.filter_cons_of_pos hk', List.filter_nil,
        List.length_append, List.length_singleton]
      refine ⟨by rw [h2], by simp [hsize], ?_⟩
      intro i hi hP
      rw [Array.set!_eq_setIfInBounds]
      by_cases hik : i = k
      · subst hik
        rw [getElem!_pos _ i (by simp [hsize]; omega), Array.getElem_setIfInBounds_self, h2]
      · rw [getElem!_pos _ i (by simp [hsize]; omega),
          Array.getElem_setIfInBounds_ne (by omega) (Ne.symm hik),
          ← getElem!_pos r.1 i (by rw [hsize]; omega)]
        exact hget i (by omega) hP
    · simp only [hk', Bool.false_eq_true, ↓reduceIte, List.filter_cons_of_neg hk',
        List.filter_nil, List.append_nil]
      refine ⟨h2, hsize, fun i hi hP => hget i ?_ hP⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · exact h
      · subst h; exact absurd hP hk'

theorem filter_range_getElem (P : Nat → Bool) (n i : Nat) (hi : i < n) (hP : P i = true) :
    ((List.range n).filter P)[((List.range i).filter P).length]? = some i := by
  obtain ⟨d, rfl⟩ : ∃ d, n = i + (d + 1) := ⟨n - i - 1, by omega⟩
  rw [List.range_add, List.filter_append, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.range_succ_eq_map, List.map_cons,
    List.filter_cons_of_pos (by simpa using hP)]
  simp

/-- `makeMaps` (`makeMaps_e`, `compress.c:106-115`): `nInUse` is the number of used bytes, and a
used byte's sequence number is its position in the list of used bytes. -/
theorem makeMaps_eq (inUse : Array Bool) :
    (makeMaps inUse).2 = (usedOf inUse).length ∧
      ∀ b : UInt8, inUse[b.toNat]! = true →
        ((makeMaps inUse).1[b.toNat]!).toNat < (usedOf inUse).length ∧
          (usedOf inUse)[((makeMaps inUse).1[b.toNat]!).toNat]! = b := by
  have hfold := makeMaps_fold inUse 256 (Nat.le_refl _)
  have heq : makeMaps inUse = (List.range' 0 256).foldl (fun (mn : Array UInt8 × Nat) i =>
      if inUse[i]! = true then (mn.1.set! i mn.2.toUInt8, mn.2 + 1) else (mn.1, mn.2))
      (Array.replicate 256 0, 0) := by
    unfold makeMaps
    simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
    rw [Split.forIn_eq_foldl _ _ _ (fun (mn : Array UInt8 × Nat) i =>
      if inUse[i]! = true then (mn.1.set! i mn.2.toUInt8, mn.2 + 1) else (mn.1, mn.2))]
    · simp only [pure_bind, Prod.mk.eta]
      rfl
    · intro a b
      split <;> rfl
  rw [heq]
  obtain ⟨h2, -, hget⟩ := hfold
  refine ⟨by rw [h2, usedOf, List.length_map], ?_⟩
  intro b hb
  have hlt : b.toNat < 256 := b.toNat_lt
  rw [hget b.toNat hlt hb]
  have hcount : ((List.range b.toNat).filter fun i => inUse[i]!).length < 256 := by
    have := List.length_filter_le (fun i => inUse[i]!) (List.range b.toNat)
    simp at this
    omega
  rw [UInt8.toNat_ofNat_of_lt' (by change _ < 256; exact hcount)]
  have hsome := filter_range_getElem (fun i => inUse[i]!) 256 b.toNat hlt hb
  obtain ⟨hlen, hval⟩ := List.getElem?_eq_some_iff.1 hsome
  refine ⟨by simpa [usedOf] using hlen, ?_⟩
  rw [usedOf, getElem!_pos _ _ (by simpa using hlen), List.getElem_map, hval]
  simp

theorem nodup_usedOf (inUse : Array Bool) : (usedOf inUse).Nodup := by
  unfold usedOf
  apply (List.nodup_map_iff_inj_on (List.Nodup.filter _ List.nodup_range)).2
  intro x hx y hy hxy
  simp only [List.mem_filter, List.mem_range] at hx hy
  have := congrArg UInt8.toNat hxy
  rwa [UInt8.toNat_ofNat_of_lt' (by change x < 256; omega),
    UInt8.toNat_ofNat_of_lt' (by change y < 256; omega)] at this

theorem mem_usedOf {inUse : Array Bool} {b : UInt8} (hb : inUse[b.toNat]! = true) :
    b ∈ usedOf inUse := by
  unfold usedOf
  refine List.mem_map.2 ⟨b.toNat, List.mem_filter.2 ⟨List.mem_range.2 b.toNat_lt, hb⟩, ?_⟩
  simp

theorem length_usedOf_le (inUse : Array Bool) : (usedOf inUse).length ≤ 256 := by
  unfold usedOf
  rw [List.length_map]
  have := List.length_filter_le (fun i => inUse[i]!) (List.range 256)
  simpa using this

/-! ### The move-to-front list -/

/-- The specification's move-to-front list after the bytes `p`, from the list `order`. -/
def orderAfter (order p : List UInt8) : List UInt8 :=
  p.foldl (fun o b => b :: o.erase b) order

theorem mtfIndices_append (order p q : List UInt8) :
    mtfIndices order (p ++ q) = mtfIndices order p ++ mtfIndices (orderAfter order p) q := by
  induction p generalizing order with
  | nil => rfl
  | cons b p ih => simp only [List.cons_append, mtfIndices, ih, orderAfter, List.foldl_cons]

theorem orderAfter_append (order p : List UInt8) (b : UInt8) :
    orderAfter order (p ++ [b]) = b :: (orderAfter order p).erase b := by
  simp [orderAfter, List.foldl_append]

theorem orderAfter_perm (p : List UInt8) :
    ∀ order : List UInt8, (∀ b ∈ p, b ∈ order) → (orderAfter order p).Perm order := by
  induction p with
  | nil => intro order _; exact List.Perm.refl _
  | cons b p ih =>
    intro order hsub
    have hb : b ∈ order := hsub b (by simp)
    have hsub' : ∀ x ∈ p, x ∈ b :: order.erase b := by
      intro x hx
      by_cases hxb : x = b
      · simp [hxb]
      · exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne hxb).2 (hsub x (by simp [hx])))
    exact (ih _ hsub').trans (List.perm_cons_erase hb).symm

theorem idxOf_map {f : UInt8 → UInt8} (l : List UInt8) (c : UInt8)
    (hinj : ∀ x ∈ l, f x = f c → x = c) : (l.map f).idxOf (f c) = l.idxOf c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.idxOf_cons]
    by_cases hx : x = c
    · subst hx
      simp
    · have hfx : ¬ (f x == f c) = true := by
        rw [beq_iff_eq]
        exact fun h => hx (hinj x (by simp) h)
      have hxc : ¬ (x == c) = true := by
        rw [beq_iff_eq]
        exact hx
      simp only [hfx, hxc, Bool.false_eq_true, ↓reduceIte]
      rw [ih (fun y hy => hinj y (by simp [hy]))]

theorem getElem_ne_of_lt_idxOf (l : List UInt8) (a : UInt8) (i : Nat) (hi : i < l.idxOf a)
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

/-! ### The loop over the block -/

/-- What the loop of `generateMtf` keeps after the bytes `q` of the block, with `used` the used
bytes: the symbols written so far, followed by what `rle2Aux` writes for the pending zeros and
anything after `q`, are what `rle2Aux` writes for the whole; and the move-to-front list `yy`
holds sequence numbers (below `nInUse`) and stands for the specification's list after `q`. -/
def EncInv (used q : List UInt8) (s : Array Nat × Array UInt16 × Array UInt8 × Nat) : Prop :=
  (∀ js, rle2Aux 0 (mtfIndices used q ++ js) =
    s.2.1.toList.map UInt16.toNat ++ rle2Aux s.2.2.2 js) ∧
  (∀ x ∈ s.2.2.1.toList, x.toNat < used.length) ∧
  s.2.2.1.toList.map (fun x => used[x.toNat]!) = orderAfter used q

/-- The facts a pass uses, for the byte `a` with sequence number `c`: `c` is in `yy`, and its
position there is the position of `a` in the specification's list. -/
theorem encInv_facts (used q : List UInt8) (s : Array Nat × Array UInt16 × Array UInt8 × Nat)
    (a c : UInt8) (hnd : used.Nodup) (hsub : ∀ b ∈ q, b ∈ used) (ha : a ∈ used)
    (hc : c.toNat < used.length) (hca : used[c.toNat]! = a) (h : EncInv used q s) :
    c ∈ s.2.2.1.toList ∧
      s.2.2.1.toList.idxOf c = (orderAfter used q).idxOf a ∧
      s.2.2.1.toList.length = used.length ∧
      ∀ x ∈ s.2.2.1.toList, used[x.toNat]! = a → x = c := by
  obtain ⟨-, hlt, hmap⟩ := h
  have hperm := orderAfter_perm q used hsub
  have hinj : ∀ x ∈ s.2.2.1.toList, used[x.toNat]! = a → x = c := by
    intro x hx hfx
    have hx' := hlt x hx
    rw [getElem!_pos used _ hx', ← hca, getElem!_pos used _ hc] at hfx
    exact UInt8.toNat_inj.1 ((List.Nodup.getElem_inj_iff hnd).1 hfx)
  refine ⟨?_, ?_, ?_, hinj⟩
  · have : a ∈ s.2.2.1.toList.map (fun x => used[x.toNat]!) := by
      rw [hmap]
      exact hperm.mem_iff.2 ha
    obtain ⟨x, hx, hfx⟩ := List.mem_map.1 this
    rw [← hinj x hx hfx]
    exact hx
  · rw [← hmap, ← hca]
    refine (idxOf_map (f := fun x => used[x.toNat]!) _ c ?_).symm
    intro x hx hfx
    exact hinj x hx (hfx.trans hca)
  · have := congrArg List.length hmap
    rw [List.length_map, hperm.length_eq] at this
    exact this

theorem encInv_front (used q : List UInt8) (s : Array Nat × Array UInt16 × Array UInt8 × Nat)
    (a c : UInt8) (hnd : used.Nodup) (hsub : ∀ b ∈ q, b ∈ used) (ha : a ∈ used)
    (hc : c.toNat < used.length) (hca : used[c.toNat]! = a) (h : EncInv used q s)
    (h0 : s.2.2.1[0]! = c) :
    EncInv used (q ++ [a]) (s.1, s.2.1, s.2.2.1, s.2.2.2 + 1) := by
  obtain ⟨hmem, -, hlen, -⟩ := encInv_facts used q s a c hnd hsub ha hc hca h
  obtain ⟨hrle, hlt, hmap⟩ := h
  have hpos : 0 < s.2.2.1.toList.length := List.length_pos_of_mem hmem
  have hhead : ∃ rest, orderAfter used q = a :: rest := by
    rw [← hmap]
    obtain ⟨y, ys, hys⟩ := List.exists_cons_of_length_pos hpos
    refine ⟨ys.map (fun x => used[x.toNat]!), ?_⟩
    rw [hys, List.map_cons]
    congr 1
    rw [← hca, ← h0, getElem!_pos s.2.2.1 0 (by simpa using hpos), ← Array.getElem_toList]
    simp [hys]
  obtain ⟨rest, hrest⟩ := hhead
  refine ⟨?_, hlt, ?_⟩
  · intro js
    rw [mtfIndices_append, hrest]
    simp only [mtfIndices, List.idxOf_cons_self, List.append_assoc, List.cons_append,
      List.nil_append]
    rw [hrle]
    rfl
  · rw [orderAfter_append, hrest, List.erase_cons_head, ← hrest, ← hmap]

theorem encInv_move (used q : List UInt8) (s : Array Nat × Array UInt16 × Array UInt8 × Nat)
    (a c : UInt8) (hnd : used.Nodup) (hsub : ∀ b ∈ q, b ∈ used) (ha : a ∈ used)
    (hc : c.toNat < used.length) (hca : used[c.toNat]! = a) (h : EncInv used q s)
    (h0 : s.2.2.1.toList.idxOf c ≠ 0) (freq' : Array Nat) (syms' : Array UInt16)
    (yy' : Array UInt8) (z' : Nat)
    (hsyms : syms'.toList.map UInt16.toNat = s.2.1.toList.map UInt16.toNat ++
      runDigits s.2.2.2 ++ [s.2.2.1.toList.idxOf c + 1])
    (hyy : yy'.toList = c :: s.2.2.1.toList.eraseIdx (s.2.2.1.toList.idxOf c)) (hz' : z' = 0) :
    EncInv used (q ++ [a]) (freq', syms', yy', z') := by
  subst hz'
  obtain ⟨hmem, hidx, -, -⟩ := encInv_facts used q s a c hnd hsub ha hc hca h
  obtain ⟨hrle, hlt, hmap⟩ := h
  obtain ⟨i, hi⟩ : ∃ i, s.2.2.1.toList.idxOf c = i + 1 :=
    ⟨s.2.2.1.toList.idxOf c - 1, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro js
    rw [mtfIndices_append]
    simp only [mtfIndices, List.append_assoc, List.cons_append, List.nil_append]
    rw [hrle, ← hidx, hi]
    simp only [rle2Aux]
    rw [hsyms, hi]
    simp
  · intro x hx
    rw [hyy] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hc
    · exact hlt x (List.mem_of_mem_eraseIdx hx)
  · rw [hyy, List.map_cons, ← map_eraseIdx, hmap, orderAfter_append, hca, hidx,
      List.eraseIdx_idxOf_eq_erase]

theorem encInv_init (inUse : Array Bool) (freq : Array Nat) (k n : Nat)
    (hn : n = (usedOf inUse).length) :
    EncInv (usedOf inUse) []
      (freq, Array.mkEmpty k, Array.ofFn (n := n) fun i => i.val.toUInt8, 0) := by
  have hle := length_usedOf_le inUse
  have hround : ∀ i < n, (i.toUInt8).toNat = i := fun i hi => by
    rw [Nat.toUInt8_eq, UInt8.toNat_ofNat_of_lt' (by change i < 256; omega)]
  refine ⟨?_, ?_, ?_⟩
  · intro js
    simp [mtfIndices]
  · intro x hx
    simp only [Array.toList_ofFn, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    rw [hround i.val i.isLt]
    omega
  · apply List.ext_getElem
    · simp [orderAfter, hn]
    · intro i h1 h2
      simp only [List.getElem_map, Array.toList_ofFn, List.getElem_ofFn]
      have hi : i < n := by simpa using h1
      rw [hround i hi]
      simp only [orderAfter, List.foldl_nil]
      exact getElem!_pos _ _ (by omega)

/-- The symbols of `generateMtf` are what the specification's `mtfIndices` and `rle2Aux` give
for the block, from the list of the used bytes, followed by `EOB`; every byte of the block must
be marked in `inUse`. -/
theorem generateMtf_syms (bwt : ByteArray) (inUse : Array Bool)
    (hin : ∀ b ∈ bwt.data.toList, inUse[b.toNat]! = true) :
    (generateMtf bwt inUse).syms.toList.map UInt16.toNat =
      rle2Aux 0 (mtfIndices (usedOf inUse) bwt.data.toList) ++ [(usedOf inUse).length + 1] := by
  obtain ⟨hn, hmap⟩ := makeMaps_eq inUse
  have hnd := nodup_usedOf inUse
  have hle := length_usedOf_le inUse
  unfold generateMtf
  simp only [Id.run]
  rw [Split.forIn_eq]
  generalize hres : (forIn (m := Id) bwt.data.toList
    (_ : Array Nat × Array UInt16 × Array UInt8 × Nat) _) = res
  have hI : (∀ b ∈ bwt.data.toList, inUse[b.toNat]! = true) ∧
      EncInv (usedOf inUse) bwt.data.toList res := by
    rw [← hres]
    apply forIn_inv (I := fun q s => (∀ b ∈ q, inUse[b.toNat]! = true) ∧ EncInv (usedOf inUse) q s)
    · exact ⟨by simp, encInv_init inUse _ _ _ hn⟩
    · intro q a s ha hs
      obtain ⟨hq, henc⟩ := hs
      have ha' := hin a ha
      have hq' : ∀ b ∈ q ++ [a], inUse[b.toNat]! = true := by
        intro b hb
        rcases List.mem_append.1 hb with hb | hb
        · exact hq b hb
        · rw [List.mem_singleton.1 hb]; exact ha'
      have hsub : ∀ b ∈ q, b ∈ usedOf inUse := fun b hb => mem_usedOf (hq b hb)
      obtain ⟨hc, hca⟩ := hmap a ha'
      have hua := mem_usedOf ha'
      obtain ⟨hmem, -, hlen, -⟩ := encInv_facts _ q s a _ hnd hsub hua hc hca henc
      split
      · rename_i hfront
        refine ⟨_, rfl, hq', encInv_front _ q s a _ hnd hsub hua hc hca henc ?_⟩
        simpa using hfront
      · rename_i hfront
        have h0 : s.2.2.1.toList.idxOf ((makeMaps inUse).1[a.toNat]!) ≠ 0 := by
          intro h0
          apply hfront
          rw [beq_iff_eq, getElem!_pos s.2.2.1 0 (by simpa using List.length_pos_of_mem hmem),
            ← Array.getElem_toList]
          have := List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)
          simp only [h0] at this
          exact this
        have hp := List.idxOf_lt_length_of_mem hmem
        have hget : s.2.2.1[s.2.2.1.toList.idxOf ((makeMaps inUse).1[a.toNat]!)]! =
            (makeMaps inUse).1[a.toNat]! := by
          rw [getElem!_pos s.2.2.1 _ (by simpa using hp), ← Array.getElem_toList]
          exact List.getElem_idxOf hp
        have hne : ∀ i, 1 ≤ i → i < s.2.2.1.toList.idxOf ((makeMaps inUse).1[a.toNat]!) →
            s.2.2.1[i]! ≠ (makeMaps inUse).1[a.toNat]! := by
          intro i _ hi heq
          have hi' : i < s.2.2.1.size := by
            have := List.idxOf_lt_length_of_mem hmem
            simp only [Array.length_toList] at this
            omega
          rw [getElem!_pos s.2.2.1 i hi', ← Array.getElem_toList] at heq
          exact getElem_ne_of_lt_idxOf _ _ i hi (by simpa using hi') heq
        split
        · rename_i hz
          refine ⟨_, rfl, hq', encInv_move _ q s a _ hnd hsub hua hc hca henc h0 _ _ _ _ ?_ ?_ rfl⟩
          · rw [search_loop _ _ _ hget _ ?_ 1 (by omega) hne, Array.toList_push, List.map_append,
              flushRun_syms _ _ _ hz]
            · simp only [List.map_cons, List.map_nil, List.append_assoc]
              congr 2
              rw [Nat.toUInt16_eq, UInt16.toNat_ofNat_of_lt' (by change _ < 65536; omega)]
            · intro j; rfl
          · rw [search_loop _ _ _ hget _ ?_ 1 (by omega) hne, Array.set!_eq_setIfInBounds,
              Array.toList_setIfInBounds, shift_loop _ ?_ _ _ (by simpa using hp),
              List.eraseIdx_eq_take_drop_succ]
            · obtain ⟨y, ys, hys⟩ := List.exists_cons_of_length_pos (List.length_pos_of_mem hmem)
              rw [hys]
              simp
            · intro yy k; rfl
            · intro j; rfl
        · rename_i hz
          have hz0 : s.2.2.2 = 0 := by omega
          refine ⟨_, rfl, hq', encInv_move _ q s a _ hnd hsub hua hc hca henc h0 _ _ _ _ ?_ ?_ hz0⟩
          · rw [search_loop _ _ _ hget _ ?_ 1 (by omega) hne, Array.toList_push, List.map_append,
              hz0]
            · simp only [List.map_cons, List.map_nil]
              rw [Nat.toUInt16_eq, UInt16.toNat_ofNat_of_lt' (by change _ < 65536; omega)]
              simp [runDigits]
            · intro j; rfl
          · rw [search_loop _ _ _ hget _ ?_ 1 (by omega) hne, Array.set!_eq_setIfInBounds,
              Array.toList_setIfInBounds, shift_loop _ ?_ _ _ (by simpa using hp),
              List.eraseIdx_eq_take_drop_succ]
            · obtain ⟨y, ys, hys⟩ := List.exists_cons_of_length_pos (List.length_pos_of_mem hmem)
              rw [hys]
              simp
            · intro yy k; rfl
            · intro j; rfl
  obtain ⟨-, hrle, -, -⟩ := hI
  have hfinal := hrle []
  simp only [List.append_nil, rle2Aux] at hfinal
  rw [hfinal, hn, id_bind]
  split
  · rename_i hz
    rw [id_pure]
    simp only [Array.toList_push, List.map_append, flushRun_syms _ _ _ hz, List.map_cons,
      List.map_nil, List.append_assoc]
    rw [Nat.toUInt16_eq, UInt16.toNat_ofNat_of_lt' (by change _ < 65536; omega)]
  · rename_i hz
    have hz0 : res.2.2.2 = 0 := by omega
    rw [id_pure]
    simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil, hz0]
    rw [Nat.toUInt16_eq, UInt16.toNat_ofNat_of_lt' (by change _ < 65536; omega)]
    simp [runDigits]

/-- The oracle's MTF/RUNA-RUNB encoding decodes back to the BWT output: decoding the symbols of
`generateMtf bwt inUse` with the bytes marked in `inUse` (what the stream's bitmap holds) gives
`bwt`, when `inUse` marks every byte of `bwt` and some byte, and `bwt` fits in `maxBlock level`
bytes for a level up to 9. -/
theorem decode_generateMtf (level : Nat) (bwt : ByteArray) (inUse : Array Bool)
    (hin : ∀ b ∈ bwt.data.toList, inUse[b.toNat]! = true) (hne : usedOf inUse ≠ [])
    (hlen : bwt.size ≤ maxBlock level) (hlevel : level ≤ 9) :
    decode level (usedOf inUse) ((generateMtf bwt inUse).syms.toList.map UInt16.toNat) =
      .ok bwt.data.toList := by
  rw [generateMtf_syms bwt inUse hin]
  exact decode_rle2Aux level _ _ hne (nodup_usedOf inUse) (fun b hb => mem_usedOf (hin b hb))
    (by rw [Split.length_data]; exact hlen) hlevel

end Bzip2.Proofs.Rle.MtfEncode
