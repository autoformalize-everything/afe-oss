import fn.sendMTFValues.StateFrame
import fn.BZ2_hbAssignCodes.Spec
import Bzip2.Proofs.Huffman.Tables

/-!
# `sendMTFValues`: the codes of the tables (`compress.c:481-492`)

`codes_tables`: from the test of the loop over the tables at `t = 0` the run reaches the cut at
`compress.c:494`. For each table it scans the lengths for the shortest and the longest
(`scan`), passes assertions 3004 and 3005 and calls `BZ2_hbAssignCodes` through its `Spec`, so
`code` holds the Oracle's codes of every symbol.
-/

namespace Bzip2.Bridge.Fn.sendMTFValues

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_hbAssignCodes (putSlots putSlots_size putSlots_get putSlots_get_of_not
  callArgs)
open Bzip2.Oracle.Compress.Huffman (assignCodes)

/-! ## The shortest and the longest length -/

private theorem le_foldl_max (l : List Nat) :
    ∀ a, a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
  induction l with
  | nil => simp
  | cons y l ih =>
    intro a
    have h := ih (max a y)
    refine ⟨le_trans (le_max_left _ _) h.1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_trans (le_max_right _ _) h.1
    · exact h.2 x hx

private theorem foldl_max_le (l : List Nat) (B : Nat) :
    ∀ a, a ≤ B → (∀ x ∈ l, x ≤ B) → l.foldl max a ≤ B := by
  induction l with
  | nil => intro a ha _; exact ha
  | cons y l ih =>
    intro a ha h
    exact ih _ (max_le ha (h y (List.mem_cons_self ..)))
      fun x hx => h x (List.mem_cons_of_mem _ hx)

private theorem foldl_min_le (l : List Nat) :
    ∀ a, l.foldl min a ≤ a ∧ ∀ x ∈ l, l.foldl min a ≤ x := by
  induction l with
  | nil => simp
  | cons y l ih =>
    intro a
    have h := ih (min a y)
    refine ⟨le_trans h.1 (min_le_left _ _), fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_trans h.1 (min_le_right _ _)
    · exact h.2 x hx

private theorem le_foldl_min (l : List Nat) (B : Nat) :
    ∀ a, B ≤ a → (∀ x ∈ l, B ≤ x) → B ≤ l.foldl min a := by
  induction l with
  | nil => intro a ha _; exact ha
  | cons y l ih =>
    intro a ha h
    exact ih _ (le_min ha (h y (List.mem_cons_self ..)))
      fun x hx => h x (List.mem_cons_of_mem _ hx)

private theorem bytesOf_set! {m : Mem} {b : Nat} {o : Obj} (h : b < m.size) :
    bytesOf (m.set! b o) b = o.bytes :=
  bytesOf_eq (by simp [h])

/-- `zext i8 to i32`. -/
private theorem zext8 (v : Nat) (h : v < 256) :
    (BitVec.ofNat 8 v).setWidth 32 = BitVec.ofNat 32 v := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show v < 4294967296 by omega)]

/-- A 32-bit slot that `BZ2_hbAssignCodes` wrote holds the bytes of its code. -/
private theorem read_putSlots (bs : Array Byte) (o n : Nat) (w : Nat → Bool) (v : Nat → Nat)
    (i : Nat) (hi : i < n) (hw : w i = true) (hn : o + 4 * n ≤ bs.size) :
    readBytes (putSlots bs o n w v) (o + 4 * i) 4 = encode 32 (BitVec.ofNat 32 (v i)) := by
  rw [readBytes_four _ _ (by simp; omega)]
  have e : ∀ k < 4, (putSlots bs o n w v)[o + 4 * i + k]! =
      .val ((BitVec.ofNat 32 (v i)).extractLsb' (8 * k) 8) := by
    intro k hk
    rw [putSlots_get bs o n w v _ (by omega),
      show (o + 4 * i + k - o) / 4 = i by omega, show (o + 4 * i + k - o) % 4 = k by omega,
      ite_eq_left ⟨by omega, by omega, hw⟩]
  rw [show o + 4 * i = o + 4 * i + 0 by rfl, e 0 (by omega), e 1 (by omega), e 2 (by omega),
    e 3 (by omega), encode32]

section
variable (E : Env) (c : Call) (st : Nat)

/-- The test of the loop over the tables (`compress.c:481`), at table `t`. -/
def tabHead (t : Nat) : Label :=
  .bb2158 (BitVec.ofNat 32 t) (.mem c.sb c.so) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
    (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 c.nSelectors)

/-- The test of the loop over the symbols (`compress.c:484`), holding `maxLen` and `minLen`. -/
private def scanHead (t i mx mn : Nat) : Label :=
  .bb2161 (BitVec.ofNat 32 mx) (BitVec.ofNat 32 mn) (BitVec.ofNat 32 i) (.mem c.sb c.so)
    (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
    (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 c.nSelectors) (BitVec.ofNat 32 t)

/-- The test of assertion 3004 (`compress.c:488`), after the scan. -/
private def scanned (t mx mn : Nat) : Label :=
  .bb2200 (.mem c.sb c.so) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
    (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 c.nSelectors) (BitVec.ofNat 32 t)
    (BitVec.ofNat 32 mx) (BitVec.ofNat 32 mn)

/-- The three `getelementptr`s of `s->len[t][i]`. -/
private theorem len_geps (m : Mem) (hs : Obj8 m c.sb (c.so + 55768)) (t i : Nat) (ht : t < 6)
    (hi : i < 258) :
    (gep (.mem c.sb c.so) [37708]).run m = .ok (.mem c.sb (c.so + 37708 : Nat), m) ∧
    (gep (.mem c.sb (c.so + 37708 : Nat)) [(t : Int) * 258]).run m =
      .ok (.mem c.sb (c.so + 37708 + 258 * t : Nat), m) ∧
    (gep (.mem c.sb (c.so + 37708 + 258 * t : Nat)) [(i : Int)]).run m =
      .ok (.mem c.sb (c.so + 37708 + 258 * t + i : Nat), m) := by
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast gep1 hs c.so 37708 (by omega) (by omega) (by omega) (by omega)
  · rw [gep1 hs _ _ (by omega) (by omega) (by omega) (by omega)]
    congr 3; omega
  · rw [gep1 hs _ _ (by omega) (by omega) (by omega) (by omega)]
    congr 3

/-- One trip of the scan (`compress.c:485-486`). -/
private theorem scan_trip (m : Mem) (hs : Obj8 m c.sb (c.so + 55768)) (t i mx mn v : Nat)
    (ht : t < 6) (ha : c.alpha ≤ 258) (hi : i < c.alpha) (hmx : mx < 256) (hmn : mn < 256)
    (hv : v < 256)
    (hbyte : (bytesOf m c.sb)[c.so + 37708 + 258 * t + i]! = .val (BitVec.ofNat 8 v)) :
    ∃ k ≤ 6, Reach E k (scanHead c st t i mx mn) m
      (scanHead c st t (i + 1) (max mx v) (min mn v)) m := by
  obtain ⟨g1, g2, g3⟩ := len_geps c m hs t i ht (by omega)
  have l : (load 8 (.mem c.sb (c.so + 37708 + 258 * t + i : Nat)) 1).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 8 v), m) :=
    load_8 hs _ _ (by omega) hbyte
  have h1 : Reach E 1 (scanHead c st t i mx mn) m
      (.bb2163 (.mem c.sb c.so) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
        (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 c.nSelectors)
        (BitVec.ofNat 32 t) (BitVec.ofNat 32 mx) (BitVec.ofNat 32 mn) (BitVec.ofNat 32 i)) m := by
    refine Reach.block ?_
    simp only [step, scanHead, bb2161, run_bind, br_slt i c.alpha (by omega) (by omega), hi,
      decide_true, ↓reduceIte, run_pure]
  have h2 : ∃ k ≤ 2, Reach E k
      (.bb2163 (.mem c.sb c.so) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
        (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 c.nSelectors)
        (BitVec.ofNat 32 t) (BitVec.ofNat 32 mx) (BitVec.ofNat 32 mn) (BitVec.ofNat 32 i)) m
      (.bb2180 (BitVec.ofNat 32 (max mx v)) (.mem c.sb c.so) (.mem (st + 3 : Nat) 0)
        (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups)
        (BitVec.ofNat 32 c.nSelectors) (BitVec.ofNat 32 t) (BitVec.ofNat 32 mn)
        (BitVec.ofNat 32 i)) m := by
    by_cases hc : mx < v
    · have a : Reach E 1
          (.bb2163 (.mem c.sb c.so) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
            (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 c.nSelectors)
            (BitVec.ofNat 32 t) (BitVec.ofNat 32 mx) (BitVec.ofNat 32 mn) (BitVec.ofNat 32 i)) m
          (.bb2172 (.mem c.sb c.so) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
            (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 c.nSelectors)
            (BitVec.ofNat 32 t) (BitVec.ofNat 32 mn) (BitVec.ofNat 32 i)) m := by
        refine Reach.block ?_
        simp only [step, bb2163, run_bind, run_pure, bits_simp, idx32 t (by omega),
          idx32 i (by omega), g1, g2, g3, l, zext8 v hv, Bits.run_branch,
          slt_ofNat32 mx v (by omega) (by omega), hc,
          decide_true, ↓reduceIte]
      have b : Reach E 1
          (.bb2172 (.mem c.sb c.so) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
            (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 c.nSelectors)
            (BitVec.ofNat 32 t) (BitVec.ofNat 32 mn) (BitVec.ofNat 32 i)) m
          (.bb2180 (BitVec.ofNat 32 v) (.mem c.sb c.so) (.mem (st + 3 : Nat) 0)
            (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups)
            (BitVec.ofNat 32 c.nSelectors) (BitVec.ofNat 32 t) (BitVec.ofNat 32 mn)
            (BitVec.ofNat 32 i)) m := by
        refine Reach.block ?_
        simp only [step, bb2172, run_bind, run_pure, bits_simp, idx32 t (by omega),
          idx32 i (by omega), g1, g2, g3, l, zext8 v hv]
      refine ⟨2, le_rfl, ?_⟩
      rw [show max mx v = v by omega]
      exact a.trans b
    · refine ⟨1, by omega, Reach.block ?_⟩
      rw [show max mx v = mx by omega]
      simp only [step, bb2163, run_bind, run_pure, bits_simp, idx32 t (by omega),
        idx32 i (by omega), g1, g2, g3, l, zext8 v hv, Bits.run_branch,
          slt_ofNat32 mx v (by omega) (by omega), hc,
        decide_false, Bool.false_eq_true, ↓reduceIte]
  have h3 : ∃ k ≤ 2, Reach E k
      (.bb2180 (BitVec.ofNat 32 (max mx v)) (.mem c.sb c.so) (.mem (st + 3 : Nat) 0)
        (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups)
        (BitVec.ofNat 32 c.nSelectors) (BitVec.ofNat 32 t) (BitVec.ofNat 32 mn)
        (BitVec.ofNat 32 i)) m
      (.bb2198 (BitVec.ofNat 32 (min mn v)) (.mem c.sb c.so) (.mem (st + 3 : Nat) 0)
        (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups)
        (BitVec.ofNat 32 c.nSelectors) (BitVec.ofNat 32 t) (BitVec.ofNat 32 i)
        (BitVec.ofNat 32 (max mx v))) m := by
    by_cases hc : v < mn
    · have a : Reach E 1
          (.bb2180 (BitVec.ofNat 32 (max mx v)) (.mem c.sb c.so) (.mem (st + 3 : Nat) 0)
            (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups)
            (BitVec.ofNat 32 c.nSelectors) (BitVec.ofNat 32 t) (BitVec.ofNat 32 mn)
            (BitVec.ofNat 32 i)) m
          (.bb2189 (.mem c.sb c.so) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
            (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 c.nSelectors)
            (BitVec.ofNat 32 t) (BitVec.ofNat 32 i) (BitVec.ofNat 32 (max mx v))) m := by
        refine Reach.block ?_
        simp only [step, bb2180, run_bind, run_pure, bits_simp, idx32 t (by omega),
          idx32 i (by omega), g1, g2, g3, l, zext8 v hv, Bits.run_branch,
          slt_ofNat32 v mn (by omega) (by omega), hc,
          decide_true, ↓reduceIte]
      have b : Reach E 1
          (.bb2189 (.mem c.sb c.so) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
            (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 c.nSelectors)
            (BitVec.ofNat 32 t) (BitVec.ofNat 32 i) (BitVec.ofNat 32 (max mx v))) m
          (.bb2198 (BitVec.ofNat 32 v) (.mem c.sb c.so) (.mem (st + 3 : Nat) 0)
            (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups)
            (BitVec.ofNat 32 c.nSelectors) (BitVec.ofNat 32 t) (BitVec.ofNat 32 i)
            (BitVec.ofNat 32 (max mx v))) m := by
        refine Reach.block ?_
        simp only [step, bb2189, run_bind, run_pure, bits_simp, idx32 t (by omega),
          idx32 i (by omega), g1, g2, g3, l, zext8 v hv]
      refine ⟨2, le_rfl, ?_⟩
      rw [show min mn v = v by omega]
      exact a.trans b
    · refine ⟨1, by omega, Reach.block ?_⟩
      rw [show min mn v = mn by omega]
      simp only [step, bb2180, run_bind, run_pure, bits_simp, idx32 t (by omega),
        idx32 i (by omega), g1, g2, g3, l, zext8 v hv, Bits.run_branch,
          slt_ofNat32 v mn (by omega) (by omega), hc,
        decide_false, Bool.false_eq_true, ↓reduceIte]
  have h4 : Reach E 1
      (.bb2198 (BitVec.ofNat 32 (min mn v)) (.mem c.sb c.so) (.mem (st + 3 : Nat) 0)
        (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups)
        (BitVec.ofNat 32 c.nSelectors) (BitVec.ofNat 32 t) (BitVec.ofNat 32 i)
        (BitVec.ofNat 32 (max mx v))) m
      (scanHead c st t (i + 1) (max mx v) (min mn v)) m := by
    refine Reach.block ?_
    simp only [step, bb2198, scanHead, run_bind, run_pure, bits_simp, inc32 i (by omega)]
  obtain ⟨k2, hk2, r2⟩ := h2
  obtain ⟨k3, hk3, r3⟩ := h3
  exact ⟨1 + k2 + k3 + 1, by omega, ((h1.trans r2).trans r3).trans h4⟩

/-- The scan from symbol `i`, with `suf` the lengths still to come (`compress.c:484-487`). -/
private theorem scan (m : Mem) (hs : Obj8 m c.sb (c.so + 55768)) (t : Nat) (ht : t < 6)
    (ha : c.alpha ≤ 258) : ∀ (suf : List Nat) (i mx mn : Nat), i + suf.length = c.alpha →
    (∀ j < suf.length,
      (bytesOf m c.sb)[c.so + 37708 + 258 * t + i + j]! = .val (BitVec.ofNat 8 suf[j]!)) →
    (∀ x ∈ suf, x < 256) → mx < 256 → mn < 256 →
    ∃ k ≤ 6 * suf.length + 1, Reach E k (scanHead c st t i mx mn) m
      (scanned c st t (suf.foldl max mx) (suf.foldl min mn)) m := by
  intro suf
  induction suf with
  | nil =>
    intro i mx mn hi _ _ _ _
    have e : i = c.alpha := by simpa using hi
    subst e
    refine ⟨1, by simp, Reach.block ?_⟩
    simp only [step, scanHead, scanned, bb2161, run_bind,
      br_slt c.alpha c.alpha (by omega) (by omega), Nat.lt_irrefl, decide_false,
      Bool.false_eq_true, ↓reduceIte, run_pure, List.foldl_nil]
  | cons v suf ih =>
    intro i mx mn hi hbytes hlt hmx hmn
    rw [List.length_cons] at hi
    have hv : v < 256 := hlt v (List.mem_cons_self ..)
    obtain ⟨k1, hk1, r1⟩ := scan_trip E c st m hs t i mx mn v ht ha (by omega) hmx hmn hv
      (by simpa using hbytes 0 (by simp))
    obtain ⟨k2, hk2, r2⟩ := ih (i + 1) (max mx v) (min mn v) (by omega)
      (by
        intro j hj
        rw [show c.so + 37708 + 258 * t + (i + 1) + j =
            c.so + 37708 + 258 * t + i + (j + 1) by omega,
          hbytes (j + 1) (by simpa using hj), List.getElem!_cons_succ])
      (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) (by omega) (by omega)
    refine ⟨k1 + k2, by simp only [List.length_cons]; omega, ?_⟩
    rw [List.foldl_cons, List.foldl_cons]
    exact r1.trans r2

/-! ## One table -/

/-- The trip of the loop over the tables for table `t`, whose lengths are `L`
(`compress.c:481-491`): assertions 3004 and 3005 pass and row `t` of `code` gets the Oracle's
codes. -/
private theorem table_trip
    (hE : BZ2_hbAssignCodes.Spec E (E.call "BZ2_hbAssignCodes"))
    (m : Mem) (h : AtCut E c st m) (t : Nat) (ht : t < c.nGroups) (L : Array Nat)
    (hL : L.size = c.alpha) (hr : ∀ x ∈ L.toList, 1 ≤ x ∧ x ≤ 17)
    (hbytes : ∀ v < c.alpha,
      (bytesOf m c.sb)[c.so + 37708 + 258 * t + v]! = .val (BitVec.ofNat 8 L[v]!)) :
    ∃ k ≤ 6 * c.alpha + 5, ∃ m',
      Reach E k (tabHead c st t) m (tabHead c st (t + 1)) m' ∧
      Unchanged (fun b i => b = c.sb ∧ c.so + 39256 + 1032 * t ≤ i ∧
        i < c.so + 39256 + 1032 * t + 4 * c.alpha) m m' ∧
      ∀ v < c.alpha,
        readBytes (bytesOf m' c.sb) (c.so + 39256 + 1032 * t + 4 * v) 4 =
          encode 32 (BitVec.ofNat 32
            (assignCodes L (L.foldl min 32) (L.foldl max 0))[v]!) := by
  have hg6 := nGroups_bounds c
  have H := h.hyps
  have ha : c.alpha ≤ 258 := by
    have := H.nInUse_le
    unfold Call.alpha
    omega
  have hn : c.nSelectors ≤ 18002 := by
    have := H.nMTF_le
    unfold Call.nSelectors
    omega
  have hlen : L.toList.length = c.alpha := by simpa using hL
  have hmx : L.foldl max 0 ≤ 17 := by
    rw [← Array.foldl_toList]
    exact foldl_max_le _ 17 0 (by omega) fun x hx => (hr x hx).2
  have hmn1 : 1 ≤ L.foldl min 32 := by
    rw [← Array.foldl_toList]
    exact le_foldl_min _ 1 32 (by omega) fun x hx => (hr x hx).1
  have hmn32 : L.foldl min 32 ≤ 32 := by
    rw [← Array.foldl_toList]
    exact (foldl_min_le _ 32).1
  have hin : ∀ v < c.alpha, L.foldl min 32 ≤ L[v]! ∧ L[v]! ≤ L.foldl max 0 ∧ L[v]! < 256 := by
    intro v hv
    have hv' : v < L.size := by omega
    have hmem : L[v]! ∈ L.toList := by
      rw [getElem!_pos L v hv']
      exact Array.getElem_mem_toList hv'
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    have := (hr _ hmem).2
    exact ⟨(foldl_min_le _ 32).2 _ hmem, (le_foldl_max _ 0).2 _ hmem, by omega⟩
  -- the scan
  have h1 : Reach E 1 (tabHead c st t) m (scanHead c st t 0 0 32) m := by
    refine Reach.block ?_
    have z : (0 : BitVec 32) = BitVec.ofNat 32 0 := rfl
    have z32 : (32 : BitVec 32) = BitVec.ofNat 32 32 := rfl
    simp only [step, tabHead, scanHead, bb2158, run_bind,
      br_slt t c.nGroups (by omega) (by omega), ht, decide_true, ↓reduceIte, run_pure, z, z32]
  obtain ⟨k, hk, r⟩ := scan E c st m H.s_obj t (by omega) ha L.toList 0 0 32 (by omega)
    (by
      intro j hj
      have hj' : j < L.size := by simpa using hj
      rw [Nat.add_zero, hbytes j (by omega), getElem!_pos L j hj', getElem!_pos L.toList j hj]
      simp)
    (fun x hx => by have := (hr x hx).2; omega) (by omega) (by omega)
  rw [Array.foldl_toList, Array.foldl_toList] at r
  have hmx0 := hmx
  generalize emx : L.foldl max 0 = mx at r hmx hin
  generalize emn : L.foldl min 32 = mn at r hmn1 hmn32 hin
  -- the two assertions
  have h3 : Reach E 1 (scanned c st t mx mn) m
      (.bb2203 (.mem c.sb c.so) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
        (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 c.nSelectors)
        (BitVec.ofNat 32 t) (BitVec.ofNat 32 mx) (BitVec.ofNat 32 mn)) m := by
    refine Reach.block ?_
    have e17 : (17 : BitVec 32) = BitVec.ofNat 32 17 := rfl
    simp only [step, scanned, bb2200, run_bind, e17, br_slt 17 mx (by omega) (by omega),
      show ¬ 17 < mx by omega, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]
  have h4 : Reach E 1
      (.bb2203 (.mem c.sb c.so) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
        (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 c.nSelectors)
        (BitVec.ofNat 32 t) (BitVec.ofNat 32 mx) (BitVec.ofNat 32 mn)) m
      (.bb2206 (.mem c.sb c.so) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
        (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 c.nSelectors)
        (BitVec.ofNat 32 t) (BitVec.ofNat 32 mx) (BitVec.ofNat 32 mn)) m := by
    refine Reach.block ?_
    have e1 : (1 : BitVec 32) = BitVec.ofNat 32 1 := rfl
    simp only [step, bb2203, run_bind, e1, br_slt mn 1 (by omega) (by omega),
      show ¬ mn < 1 by omega, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]
  -- the call
  obtain ⟨os, hos, osl, osw, ossz⟩ := H.s_obj
  have hbs : bytesOf m c.sb = os.bytes := bytesOf_eq hos
  have hyps : BZ2_hbAssignCodes.Hyps m c.sb (c.so + 39256 + 1032 * t) c.sb
      (c.so + 37708 + 258 * t) os os L mn mx := by
    refine
      { code_obj := hos, code_live := osl, code_writable := osw
        code_align := by have := H.s_align; omega
        code_size := by omega
        len_obj := hos, len_live := osl
        len_bytes := ?_
        len_lt := fun i hi => (hin i (by omega)).2.2
        disjoint := fun _ => Or.inl (by omega)
        alpha_le := by omega
        min_lt := by omega
        max_le := by omega }
    intro i hi
    have hi' : c.so + 37708 + 258 * t + i < os.bytes.size := by omega
    rw [getElem?_pos os.bytes _ hi', ← getElem!_pos os.bytes _ hi', ← hbs,
      hbytes i (by omega)]
  have hstack : StackRoom E m 0 := by
    have := h.stack
    unfold StackRoom at this ⊢
    omega
  obtain ⟨ret, m', hrun, hpost⟩ := hE _ m hstack
    ⟨_, _, _, _, _, _, _, _, _, rfl, hyps⟩
  obtain ⟨-, hm'⟩ := hpost _ _ _ _ _ _ _ _ _ rfl hyps
  have h5 : Reach E 1
      (.bb2206 (.mem c.sb c.so) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
        (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 c.nSelectors)
        (BitVec.ofNat 32 t) (BitVec.ofNat 32 mx) (BitVec.ofNat 32 mn)) m
      (tabHead c st (t + 1)) m' := by
    refine Reach.block ?_
    obtain ⟨g1, g2, -⟩ := len_geps c m H.s_obj t 0 (by omega) (by omega)
    have c1 : (gep (.mem c.sb c.so) [39256]).run m =
        .ok (.mem c.sb (c.so + 39256 : Nat), m) := by
      exact_mod_cast gep1 H.s_obj c.so 39256 (by omega) (by omega) (by omega) (by omega)
    have c2 : (gep (.mem c.sb (c.so + 39256 : Nat)) [(t : Int) * 1032]).run m =
        .ok (.mem c.sb (c.so + 39256 + 1032 * t : Nat), m) := by
      rw [gep1 H.s_obj _ _ (by omega) (by omega) (by omega) (by omega)]
      congr 3; omega
    have c3 : (gep (.mem c.sb (c.so + 39256 + 1032 * t : Nat)) []).run m =
        .ok (.mem c.sb (c.so + 39256 + 1032 * t : Nat), m) :=
      gep0 H.s_obj _ (by omega) (by omega)
    have c4 : (gep (.mem c.sb (c.so + 37708 + 258 * t : Nat)) []).run m =
        .ok (.mem c.sb (c.so + 37708 + 258 * t : Nat), m) :=
      gep0 H.s_obj _ (by omega) (by omega)
    have hcall : (E.call "BZ2_hbAssignCodes"
        [.ptr (.mem c.sb (c.so + 39256 + 1032 * t : Nat)),
          .ptr (.mem c.sb (c.so + 37708 + 258 * t : Nat)),
          .int 32 (BitVec.ofNat 32 mn), .int 32 (BitVec.ofNat 32 mx),
          .int 32 (BitVec.ofNat 32 c.alpha)]).run m = .ok (ret, m') := by
      rw [← hL]
      exact hrun
    simp only [step, bb2206, tabHead, run_bind, run_pure, bits_simp, idx32 t (by omega), c1, c2,
      c3, g1, g2, c4, hcall, inc32 t (by omega)]
  have hsize : c.so + 39256 + 1032 * t + 4 * L.size ≤ os.bytes.size := by omega
  refine ⟨1 + k + 1 + 1 + 1, by omega, m', (((h1.trans r).trans h3).trans h4).trans h5, ?_, ?_⟩
  · rw [hm']
    refine Unchanged.set hos (putSlots_size ..) fun i hi => ?_
    refine putSlots_get_of_not _ _ _ _ _ _ fun hc => hi ⟨rfl, hc.1, ?_⟩
    rw [← hL]
    exact hc.2.1
  · intro v hv
    rw [hm', bytesOf_set! (lt_of_get? hos)]
    exact read_putSlots os.bytes _ L.size (fun i => decide (mn ≤ L[i]! ∧ L[i]! ≤ mx))
      (fun i => (assignCodes L mn mx)[i]!) v (by omega)
      (decide_eq_true ⟨(hin v hv).1, (hin v hv).2.1⟩) hsize

/-! ## The loop over the tables -/

/-- The loop over the tables (`compress.c:481-492`) from table `t`. -/
private theorem tables_loop
    (hE : BZ2_hbAssignCodes.Spec E (E.call "BZ2_hbAssignCodes")) :
    ∀ n t, t + n = c.nGroups → ∀ m : Mem, AtCut E c st m →
    (∀ t < c.nGroups, ∀ v < c.alpha, (bytesOf m c.sb)[c.so + 37708 + 258 * t + v]! =
      .val (BitVec.ofNat 8 ((c.tables.len[t]!)[v]!))) →
    ∃ k ≤ 1553 * n + 1, ∃ m',
      Reach E k (tabHead c st t) m (codedCut c st) m' ∧
      Unchanged (fun b i => b = c.sb ∧ c.so + 39256 + 1032 * t ≤ i ∧
        i < c.so + 39256 + 1032 * c.nGroups) m m' ∧
      ∀ t', t ≤ t' → t' < c.nGroups → ∀ v < c.alpha,
        readBytes (bytesOf m' c.sb) (c.so + 39256 + 1032 * t' + 4 * v) 4 =
          encode 32 (BitVec.ofNat 32 ((c.tables.code[t']!)[v]!)) := by
  have hg6 := nGroups_bounds c
  intro n
  induction n with
  | zero =>
    intro t ht m _ _
    have e : t = c.nGroups := by omega
    subst e
    refine ⟨1, by omega, m, Reach.block ?_, Unchanged.refl _ _, fun t' h1 h2 => by omega⟩
    have z : (0 : BitVec 32) = BitVec.ofNat 32 0 := rfl
    simp only [step, tabHead, codedCut, bb2158, run_bind,
      br_slt c.nGroups c.nGroups (by omega) (by omega), Nat.lt_irrefl, decide_false,
      Bool.false_eq_true, ↓reduceIte, run_pure, z]
  | succ n ih =>
    intro t ht m h hbytes
    have htg : t < c.nGroups := by omega
    have H := h.hyps
    have ha : c.alpha ≤ 258 := by
      have := H.nInUse_le
      unfold Call.alpha
      omega
    have h2 : 2 ≤ c.alpha := by unfold Call.alpha; omega
    have hg : c.tables.nGroups = c.nGroups :=
      Bzip2.Proofs.Compress.Selectors.choose_nGroups_eq _ _
    obtain ⟨hlsize, hlens⟩ := Bzip2.Proofs.Huffman.Tables.choose_lengths c.mtfv c.alpha h2 ha
    obtain ⟨hsz, hrange, -⟩ := hlens t (by change t < c.tables.nGroups; omega)
    obtain ⟨-, -, -, -, hcode⟩ := Bzip2.Proofs.Huffman.Choose.choose_eq c.mtfv c.alpha
    have hcodet : c.tables.code[t]! =
        assignCodes c.tables.len[t]! (c.tables.len[t]!.foldl min 32)
          (c.tables.len[t]!.foldl max 0) := by
      have htl : t < c.tables.len.size := by
        change t < (Bzip2.Oracle.Compress.Huffman.choose c.mtfv c.alpha).len.size
        rw [hlsize]
        change t < c.tables.nGroups
        omega
      unfold Call.tables at htl ⊢
      rw [hcode, Bzip2.Proofs.Huffman.Tables.getElem!_map_of_lt _ _ t htl]
    obtain ⟨k1, hk1, m1, r1, u1, w1⟩ := table_trip E c st hE m h t htg c.tables.len[t]! hsz
      (fun x hx => hrange x (by simpa [Call.tables] using hx)) (hbytes t htg)
    have h1 : AtCut E c st m1 := h.of_codeWrites
      (u1.mono fun b i e => Or.inr (Or.inl ⟨e.1, by omega, by omega⟩))
    obtain ⟨k2, hk2, m2, r2, u2, w2⟩ := ih (t + 1) (by omega) m1 h1 (by
      intro t' ht' v hv
      rw [u1.byte H.s_obj.lt (by omega)]
      exact hbytes t' ht' v hv)
    refine ⟨k1 + k2, by omega, m2, r1.trans r2, ?_, ?_⟩
    · refine (u1.mono ?_).trans (u2.mono ?_)
      · rintro b i ⟨e1, e2, e3⟩
        exact ⟨e1, e2, by omega⟩
      · rintro b i ⟨e1, e2, e3⟩
        exact ⟨e1, by omega, e3⟩
    · intro t' h3 h4 v hv
      by_cases e : t' = t
      · subst e
        rw [u2.read h1.hyps.s_obj.lt (fun i _ _ => by omega), w1 v hv, hcodet]
      · exact w2 t' (by omega) h4 v hv

/-- **The codes of the tables** (`compress.c:480-492`): from the test of the loop over the tables
at `t = 0`, with `len` the lengths of `choose`'s tables, the run reaches the cut at
`compress.c:494`, having written only `code`, which holds the Oracle's codes of every symbol of
every table. The assertions 3004 and 3005 pass on the way. -/
theorem codes_tables (hE : BZ2_hbAssignCodes.Spec E (E.call "BZ2_hbAssignCodes"))
    (m : Mem) (h : AtCut E c st m)
    (hbytes : ∀ t < c.nGroups, ∀ v < c.alpha, (bytesOf m c.sb)[c.so + 37708 + 258 * t + v]! =
      .val (BitVec.ofNat 8 ((c.tables.len[t]!)[v]!))) :
    ∃ k ≤ 9500, ∃ m',
      Reach E k (tabHead c st 0) m (codedCut c st) m' ∧
      Unchanged (fun b i => b = c.sb ∧ c.so + 39256 ≤ i ∧
        i < c.so + 39256 + 1032 * c.nGroups) m m' ∧
      ∀ t < c.nGroups, ∀ v < c.alpha,
        readBytes (bytesOf m' c.sb) (c.so + 39256 + 1032 * t + 4 * v) 4 =
          encode 32 (BitVec.ofNat 32 ((c.tables.code[t]!)[v]!)) := by
  have hg6 := nGroups_bounds c
  obtain ⟨k, hk, m', r, u, w⟩ := tables_loop E c st hE c.nGroups 0 (by omega) m h hbytes
  exact ⟨k, by omega, m', r, u.mono fun _ _ e => ⟨e.1, by omega, e.2.2⟩,
    fun t ht v hv => w t (by omega) ht v hv⟩

end

end Bzip2.Bridge.Fn.sendMTFValues
