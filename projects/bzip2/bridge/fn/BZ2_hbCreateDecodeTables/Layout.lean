import fn.BZ2_hbCreateDecodeTables.Mem

/-!
# `BZ2_hbCreateDecodeTables`: the memory while it runs

The function writes three arrays: `perm` (`huffman.c:180-183`), then `base` (`huffman.c:185-188`,
`198-199`), then `limit` (`huffman.c:190-197`), and reads `length` and its own `base` and
`limit`. At every point of the run the memory is `mk ls bs ps`: the caller's memory `m` with the
first entries of `perm`'s array holding `ps`, `base`'s holding `bs` and `limit`'s holding `ls`
(`[]` before the function writes the array). The arrays may lie in one object, as they do in
`DState`, or in several.

`Lay` names the objects the pointers point into and states what the caller guarantees of them
(`Regions` and `Pre`, in `Proof.lean`, say it without naming them). This module proves, once,
what each `gep`, `load` and `store` of the lifted code does to `mk`: the loop proofs rewrite with
these lemmas, which carry no side condition about other objects.
-/

namespace Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables

open Bzip2.Bridge

section
variable (m : Mem) (bL oL bB oB bP oP : Nat)

/-- The memory while the function runs: `m` with `perm`'s region holding `ps`, then `base`'s
holding `bs` and `limit`'s holding `ls`, each list from the array's first entry. -/
def mk (ls bs ps : List (BitVec 32)) : Mem :=
  putBytes (putBytes (putBytes m bP oP (enc32s ps)) bB oB (enc32s bs)) bL oL (enc32s ls)

/-- The bytes object `b` has in `mk`, from those it has in `m`. -/
def view (ls bs ps : List (BitVec 32)) (b : Nat) (a : Array Byte) : Array Byte :=
  let a1 := if b = bP then writeBytes a oP (enc32s ps) else a
  let a2 := if b = bB then writeBytes a1 oB (enc32s bs) else a1
  if b = bL then writeBytes a2 oL (enc32s ls) else a2

variable {m bL oL bB oB bP oP}

theorem mk_get? (ls bs ps : List (BitVec 32)) (b : Nat) :
    (mk m bL oL bB oB bP oP ls bs ps)[b]? = (m[b]?).map fun obj =>
      { obj with bytes := view bL oL bB oB bP oP ls bs ps b obj.bytes } := by
  simp only [mk, putBytes_get?, Option.map_map]
  congr 1; funext obj
  simp only [Function.comp, view]
  split_ifs <;> rfl

theorem view_size (ls bs ps : List (BitVec 32)) (b : Nat) (a : Array Byte) :
    (view bL oL bB oB bP oP ls bs ps b a).size = a.size := by
  simp only [view, wr_size]

theorem view_get! (ls bs ps : List (BitVec 32)) (b : Nat) (a : Array Byte) (i : Nat)
    (hi : i < a.size) : (view bL oL bB oB bP oP ls bs ps b a)[i]! =
      if b = bL ∧ oL ≤ i ∧ i < oL + 4 * ls.length then (enc32s ls)[i - oL]!
      else if b = bB ∧ oB ≤ i ∧ i < oB + 4 * bs.length then (enc32s bs)[i - oB]!
      else if b = bP ∧ oP ≤ i ∧ i < oP + 4 * ps.length then (enc32s ps)[i - oP]!
      else a[i]! := by
  simp only [view]
  rw [wr_get! _ _ _ _ _ (by rw [wr_size, wr_size]; exact hi),
    wr_get! _ _ _ _ _ (by rw [wr_size]; exact hi), wr_get! _ _ _ _ _ hi,
    enc32s_length, enc32s_length, enc32s_length]

theorem gep_mk {b : Nat} {obj : Obj} (h : m[b]? = some obj) (hl : obj.live = true)
    (ls bs ps : List (BitVec 32)) (o : Int) (ds : List Int)
    (hin : inbounds obj.bytes.size o ds = true) :
    (gep (.mem b o) ds).run (mk m bL oL bB oB bP oP ls bs ps) =
      .ok (.mem b (o + ds.sum), mk m bL oL bB oB bP oP ls bs ps) := by
  have h' : (mk m bL oL bB oB bP oP ls bs ps)[b]? =
      some { obj with bytes := view bL oL bB oB bP oP ls bs ps b obj.bytes } := by
    rw [mk_get?, h]; rfl
  exact run_gep h' hl (by simpa [view_size] using hin)

theorem load_mk {b : Nat} {obj : Obj} (h : m[b]? = some obj) (hl : obj.live = true)
    (ls bs ps : List (BitVec 32)) (w : Nat) (o : Nat) (al : Nat)
    (hn : o + w / 8 ≤ obj.bytes.size) (ha : (o : Int) % al = 0) (v : BitVec w)
    (hv : decode w (readBytes (view bL oL bB oB bP oP ls bs ps b obj.bytes) o (w / 8)) = some v)
    (hw8 : w % 8 = 0 := by decide) :
    (load w (.mem b o) al).run (mk m bL oL bB oB bP oP ls bs ps) =
      .ok (Bits.ofBitVec v, mk m bL oL bB oB bP oP ls bs ps) := by
  have h' : (mk m bL oL bB oB bP oP ls bs ps)[b]? =
      some { obj with bytes := view bL oL bB oB bP oP ls bs ps b obj.bytes } := by
    rw [mk_get?, h]; rfl
  exact run_load h' hl (by omega) (by rw [view_size]; exact_mod_cast hn) ha (by simpa using hv) hw8

theorem store_mk {b : Nat} {obj : Obj} (h : m[b]? = some obj) (hl : obj.live = true)
    (hw : obj.writable = true) (ls bs ps : List (BitVec 32)) (o : Nat) (v : BitVec 32)
    (hn : o + 4 ≤ obj.bytes.size) (ha : (o : Int) % 4 = 0) :
    (store (Bits.ofBitVec v) (.mem b o) 4).run (mk m bL oL bB oB bP oP ls bs ps) =
      .ok ((), putBytes (mk m bL oL bB oB bP oP ls bs ps) b o (encode 32 v)) := by
  have h' : (mk m bL oL bB oB bP oP ls bs ps)[b]? =
      some { obj with bytes := view bL oL bB oB bP oP ls bs ps b obj.bytes } := by
    rw [mk_get?, h]; rfl
  rw [run_store h' hl hw (by omega) (by rw [view_size]; push_cast; omega) ha]
  simpa using set!_eq_putBytes h' o (encode 32 v)

/-- A write to `mk` that leaves it an `mk`: it suffices to compare the bytes object by object. -/
theorem putBytes_mk_eq (ls bs ps ls' bs' ps' : List (BitVec 32)) (b' o' : Nat) (ys : List Byte)
    (H : ∀ b obj, m[b]? = some obj → ∀ i < obj.bytes.size,
      (if b = b' then writeBytes (view bL oL bB oB bP oP ls bs ps b obj.bytes) o' ys
        else view bL oL bB oB bP oP ls bs ps b obj.bytes)[i]! =
      (view bL oL bB oB bP oP ls' bs' ps' b obj.bytes)[i]!) :
    putBytes (mk m bL oL bB oB bP oP ls bs ps) b' o' ys = mk m bL oL bB oB bP oP ls' bs' ps' := by
  apply Array.ext_getElem?
  intro b
  rw [putBytes_get?, mk_get?, mk_get?, Option.map_map]
  cases hb : m[b]? with
  | none => rfl
  | some obj =>
    simp only [Option.map_some, Function.comp, Option.some.injEq]
    have e := ext! (by split_ifs <;> simp [writeBytes_size, view_size]) (fun i hi =>
      H b obj hb i (by split_ifs at hi <;> simpa [writeBytes_size, view_size] using hi))
    split_ifs at e ⊢ with hbb
    · rw [e]
    · rw [e]
end


/-- The objects `limit` (object `bL`, byte `oL`), `base` (`bB`, `oB`), `perm` (`bP`, `oP`) and
`length` (`bN`, `oN`) point into, named `oLm`, `oBm`, `oPm`, `oNm`, with what the caller
guarantees about them: live, written ones writable, each array inside its object and aligned to
4, the lengths `L` in `length`'s bytes, `length` apart from the arrays written and `limit` apart
from `base`. `nP` is the number of `perm` entries the function writes. -/
structure Lay (m : Mem) (L : Array UInt8) (nP bL oL bB oB bP oP bN oN : Nat)
    (oLm oBm oPm oNm : Obj) : Prop where
  hL : m[bL]? = some oLm
  hLl : oLm.live = true
  hLw : oLm.writable = true
  hLa : oL % 4 = 0
  hLs : oL + 92 ≤ oLm.bytes.size
  hB : m[bB]? = some oBm
  hBl : oBm.live = true
  hBw : oBm.writable = true
  hBa : oB % 4 = 0
  hBs : oB + 92 ≤ oBm.bytes.size
  hP : m[bP]? = some oPm
  hPl : oPm.live = true
  hPw : oPm.writable = true
  hPa : oP % 4 = 0
  hPs : oP + 4 * nP ≤ oPm.bytes.size
  hA : L.size ≤ 258
  hnP : nP ≤ L.size
  hN : m[bN]? = some oNm
  hNl : oNm.live = true
  hNv : ∀ j < L.size, oNm.bytes[oN + j]? = some (.val L[j]!.toBitVec)
  aLB : Apart bL oL 92 bB oB 92
  aNL : Apart bN oN L.size bL oL 92
  aNB : Apart bN oN L.size bB oB 92
  aNP : Apart bN oN L.size bP oP (4 * nP)

section ops
variable {m : Mem} {L : Array UInt8} {nP bL oL bB oB bP oP bN oN : Nat} {oLm oBm oPm oNm : Obj}
  (hl : Lay m L nP bL oL bB oB bP oP bN oN oLm oBm oPm oNm)
include hl

local notation "MK" => mk m bL oL bB oB bP oP

theorem Lay.hNs (j : Nat) (hj : j < L.size) : oN + j < oNm.bytes.size := by
  have := hl.hNv j hj
  rcases Nat.lt_or_ge (oN + j) oNm.bytes.size with h | h
  · exact h
  · simp [Array.getElem?_eq_none h] at this

theorem gep_len (ls bs ps : List (BitVec 32)) (j : Nat) (hj : j < L.size) :
    (gep (.mem bN oN) [((BitVec.ofNat 32 j).signExtend 64).toInt]).run (MK ls bs ps) =
      .ok (.mem bN (oN + j : Nat), MK ls bs ps) := by
  have hj31 : j < 2 ^ 31 := by have := hl.hA; omega
  rw [gep_mk hl.hN hl.hNl ls bs ps oN _ (by
    have := hl.hNs j hj
    simp [inbounds, toInt_signExtend_ofNat32 j hj31]; omega)]
  simp [toInt_signExtend_ofNat32 j hj31]

theorem load_len (ls bs ps : List (BitVec 32)) (hls : ls.length ≤ 23) (hbs : bs.length ≤ 23)
    (hps : ps.length ≤ nP) (j : Nat) (hj : j < L.size) :
    (load 8 (.mem bN (oN + j : Nat)) 1).run (MK ls bs ps) = .ok (L[j]!.toBitVec, MK ls bs ps) := by
  have hs := hl.hNs j hj
  apply load_mk hl.hN hl.hNl ls bs ps 8 (oN + j) 1 (by simpa using hs) (by simp)
  rw [readBytes_one _ _ (by rw [view_size]; exact hs), view_get! ls bs ps bN oNm.bytes _ hs]
  have aL := hl.aNL; have aB := hl.aNB; have aP := hl.aNP
  unfold Apart at aL aB aP
  rw [ite_neg (by omega), ite_neg (by omega), ite_neg (by omega), getElem!_def, hl.hNv j hj]
  exact decode8_val _

theorem gep_perm (ls bs ps : List (BitVec 32)) (k : Nat) (hk : k ≤ nP) :
    (gep (.mem bP oP) [((BitVec.ofNat 32 k).signExtend 64).toInt * 4]).run (MK ls bs ps) =
      .ok (.mem bP (oP + 4 * k : Nat), MK ls bs ps) := by
  have hk31 : k < 2 ^ 31 := by have := hl.hA; have := hl.hnP; omega
  rw [gep_mk hl.hP hl.hPl ls bs ps oP _ (by
    have := hl.hPs
    simp [inbounds, toInt_signExtend_ofNat32 k hk31]; omega)]
  simp [toInt_signExtend_ofNat32 k hk31]; omega

theorem gep_base (ls bs ps : List (BitVec 32)) (k : Nat) (hk : k ≤ 23) :
    (gep (.mem bB oB) [((BitVec.ofNat 32 k).signExtend 64).toInt * 4]).run (MK ls bs ps) =
      .ok (.mem bB (oB + 4 * k : Nat), MK ls bs ps) := by
  have hk31 : k < 2 ^ 31 := by omega
  rw [gep_mk hl.hB hl.hBl ls bs ps oB _ (by
    have := hl.hBs
    simp [inbounds, toInt_signExtend_ofNat32 k hk31]; omega)]
  simp [toInt_signExtend_ofNat32 k hk31]; omega

theorem gep_lim (ls bs ps : List (BitVec 32)) (k : Nat) (hk : k ≤ 23) :
    (gep (.mem bL oL) [((BitVec.ofNat 32 k).signExtend 64).toInt * 4]).run (MK ls bs ps) =
      .ok (.mem bL (oL + 4 * k : Nat), MK ls bs ps) := by
  have hk31 : k < 2 ^ 31 := by omega
  rw [gep_mk hl.hL hl.hLl ls bs ps oL _ (by
    have := hl.hLs
    simp [inbounds, toInt_signExtend_ofNat32 k hk31]; omega)]
  simp [toInt_signExtend_ofNat32 k hk31]; omega

theorem load_base (ls bs ps : List (BitVec 32)) (hls : ls.length ≤ 23) (hbs : bs.length ≤ 23)
    (k : Nat) (hk : k < bs.length) :
    (load 32 (.mem bB (oB + 4 * k : Nat)) 4).run (MK ls bs ps) = .ok (bs[k]!, MK ls bs ps) := by
  have hs := hl.hBs
  have aLB := hl.aLB
  unfold Apart at aLB
  apply load_mk hl.hB hl.hBl ls bs ps 32 (oB + 4 * k) 4 (by omega) (by have := hl.hBa; omega)
  rw [readBytes_encode32 _ _ bs[k]! (by rw [view_size]; omega) (fun r hr => by
    rw [view_get! ls bs ps bB oBm.bytes _ (by omega), ite_neg (by omega),
      ite_pos ⟨rfl, by omega, by omega⟩,
      enc32s_get! _ _ (by omega), show (oB + 4 * k + r - oB) / 4 = k by omega,
      show (oB + 4 * k + r - oB) % 4 = r by omega])]
  exact decode_encode32 _

theorem load_lim (ls bs ps : List (BitVec 32)) (k : Nat) (hk : k < ls.length)
    (hls : ls.length ≤ 23) :
    (load 32 (.mem bL (oL + 4 * k : Nat)) 4).run (MK ls bs ps) = .ok (ls[k]!, MK ls bs ps) := by
  have hs := hl.hLs
  apply load_mk hl.hL hl.hLl ls bs ps 32 (oL + 4 * k) 4 (by omega) (by have := hl.hLa; omega)
  rw [readBytes_encode32 _ _ ls[k]! (by rw [view_size]; omega) (fun r hr => by
    rw [view_get! ls bs ps bL oLm.bytes _ (by omega), ite_pos ⟨rfl, by omega, by omega⟩,
      enc32s_get! _ _ (by omega), show (oL + 4 * k + r - oL) / 4 = k by omega,
      show (oL + 4 * k + r - oL) % 4 = r by omega])]
  exact decode_encode32 _

theorem store_perm (ps : List (BitVec 32)) (k : Nat) (hk : ps.length = k) (hps : k < nP)
    (v : BitVec 32) :
    (store (Bits.ofBitVec v) (.mem bP (oP + 4 * k : Nat)) 4).run (MK [] [] ps) =
      .ok ((), MK [] [] (ps ++ [v])) := by
  subst hk
  have hs := hl.hPs
  rw [store_mk hl.hP hl.hPl hl.hPw [] [] ps _ v (by omega) (by have := hl.hPa; omega)]
  congr 2
  apply putBytes_mk_eq
  intro b obj hb i hi
  rw [view_get! [] [] (ps ++ [v]) b obj.bytes i hi]
  by_cases hbP : b = bP
  · rw [ite_pos hbP, writeBytes_get! _ _ _ _ (by rw [view_size]; exact hi),
      view_get! [] [] ps b obj.bytes i hi]
    simp only [List.length_nil, List.length_append, List.length_cons, encode32_length,
      enc32s_app_get!]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  · rw [ite_neg hbP, view_get! [] [] ps b obj.bytes i hi]
    simp only [List.length_nil, List.length_append, List.length_cons, enc32s_app_get!]
    split_ifs <;> first | rfl | omega

theorem store_base (ls bs ps : List (BitVec 32)) (hls : ls.length ≤ 23) (hbs : bs.length ≤ 23)
    (k : Nat) (hk : k < bs.length) (v : BitVec 32) :
    (store (Bits.ofBitVec v) (.mem bB (oB + 4 * k : Nat)) 4).run (MK ls bs ps) =
      .ok ((), MK ls (bs.set k v) ps) := by
  have hs := hl.hBs
  have aLB := hl.aLB; unfold Apart at aLB
  rw [store_mk hl.hB hl.hBl hl.hBw ls bs ps _ v (by omega) (by have := hl.hBa; omega)]
  congr 2
  apply putBytes_mk_eq
  intro b obj hb i hi
  rw [view_get! ls (bs.set k v) ps b obj.bytes i hi]
  by_cases hbB : b = bB
  · rw [ite_pos hbB, writeBytes_get! _ _ _ _ (by rw [view_size]; exact hi),
      view_get! ls bs ps b obj.bytes i hi]
    simp only [List.length_set, encode32_length, enc32s_set_get! _ _ _ _ hk]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  · rw [ite_neg hbB, view_get! ls bs ps b obj.bytes i hi]
    simp only [List.length_set, enc32s_set_get! _ _ _ _ hk]
    split_ifs <;> first | rfl | omega

theorem store_base_app (bs ps : List (BitVec 32)) (k : Nat) (hk : bs.length = k) (hbs : k < 23)
    (v : BitVec 32) :
    (store (Bits.ofBitVec v) (.mem bB (oB + 4 * k : Nat)) 4).run (MK [] bs ps) =
      .ok ((), MK [] (bs ++ [v]) ps) := by
  subst hk
  have hs := hl.hBs
  rw [store_mk hl.hB hl.hBl hl.hBw [] bs ps _ v (by omega) (by have := hl.hBa; omega)]
  congr 2
  apply putBytes_mk_eq
  intro b obj hb i hi
  rw [view_get! [] (bs ++ [v]) ps b obj.bytes i hi]
  by_cases hbB : b = bB
  · rw [ite_pos hbB, writeBytes_get! _ _ _ _ (by rw [view_size]; exact hi),
      view_get! [] bs ps b obj.bytes i hi]
    simp only [List.length_nil, List.length_append, List.length_cons, encode32_length,
      enc32s_app_get!]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  · rw [ite_neg hbB, view_get! [] bs ps b obj.bytes i hi]
    simp only [List.length_nil, List.length_append, List.length_cons, enc32s_app_get!]
    split_ifs <;> first | rfl | omega

theorem store_lim (ls bs ps : List (BitVec 32)) (hls : ls.length ≤ 23) (k : Nat)
    (hk : k < ls.length) (v : BitVec 32) :
    (store (Bits.ofBitVec v) (.mem bL (oL + 4 * k : Nat)) 4).run (MK ls bs ps) =
      .ok ((), MK (ls.set k v) bs ps) := by
  have hs := hl.hLs
  rw [store_mk hl.hL hl.hLl hl.hLw ls bs ps _ v (by omega) (by have := hl.hLa; omega)]
  congr 2
  apply putBytes_mk_eq
  intro b obj hb i hi
  rw [view_get! (ls.set k v) bs ps b obj.bytes i hi]
  by_cases hbL : b = bL
  · rw [ite_pos hbL, writeBytes_get! _ _ _ _ (by rw [view_size]; exact hi),
      view_get! ls bs ps b obj.bytes i hi]
    simp only [List.length_set, encode32_length, enc32s_set_get! _ _ _ _ hk]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  · rw [ite_neg hbL, view_get! ls bs ps b obj.bytes i hi]
    simp only [List.length_set, enc32s_set_get! _ _ _ _ hk]
    split_ifs <;> first | rfl | omega

theorem store_lim_app (ls bs ps : List (BitVec 32)) (k : Nat) (hk : ls.length = k) (hls : k < 23)
    (v : BitVec 32) :
    (store (Bits.ofBitVec v) (.mem bL (oL + 4 * k : Nat)) 4).run (MK ls bs ps) =
      .ok ((), MK (ls ++ [v]) bs ps) := by
  subst hk
  have hs := hl.hLs
  rw [store_mk hl.hL hl.hLl hl.hLw ls bs ps _ v (by omega) (by have := hl.hLa; omega)]
  congr 2
  apply putBytes_mk_eq
  intro b obj hb i hi
  rw [view_get! (ls ++ [v]) bs ps b obj.bytes i hi]
  by_cases hbL : b = bL
  · rw [ite_pos hbL, writeBytes_get! _ _ _ _ (by rw [view_size]; exact hi),
      view_get! ls bs ps b obj.bytes i hi]
    simp only [List.length_append, List.length_cons, List.length_nil, encode32_length,
      enc32s_app_get!]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  · rw [ite_neg hbL, view_get! ls bs ps b obj.bytes i hi]
    simp only [List.length_append, List.length_cons, List.length_nil, enc32s_app_get!]
    split_ifs <;> first | rfl | omega

end ops

end Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables
