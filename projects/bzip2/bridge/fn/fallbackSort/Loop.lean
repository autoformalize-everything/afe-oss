import fn.fallbackSort.Scan
import fn.fallbackSort.Oracle

/-!
# `fallbackSort`: the doubling loop (`blocksort.c:261-313`)

Each round, for `H = 1, 2, 4, ..`, leaves in `fmap` and in the bits of `bhtab` what a round of the
Oracle (`Groups.round`) gives:
* `loop_eclass` (`blocksort.c:266-271`): `eclass[(fmap[i] - H) mod nblock] = j`, a bucket start.
  `fmap` is a permutation, so every word of `eclass` gets the Oracle's class.
* `loop_buckets` (`blocksort.c:273-306`): `run_scan` finds a bucket `[l, r]` with
  `0 ≤ l < r < nblock`, and `fallbackQSort3.Spec` applies to it (`call_qsort`), which gives the
  words of the Oracle's `quickSort`; then `loop_header` sets the header bits that the Oracle's
  `markGroup` sets (`blocksort.c:300-304`). The C sets them in place while it scans, the Oracle in
  a second array: they agree because the scan only looks past the bucket it has just finished.
* `run_rounds`: `H` doubles and stays at most `nblock`, so the loop ends, where the Oracle's does.
-/

namespace Bzip2.Bridge.Fn.fallbackSort

open Bzip2.Bridge
open Bzip2.Proofs.Compress.Fallback
open Bzip2.Proofs.Compress.Fallback.Eclass (eclassOf)
open Bzip2.Proofs.Compress.Fallback.Groups (round_spec groupNext)
open Bzip2.Proofs.Compress.Fallback.Marks (markGroup markGroup_spec)
open private quickSort from Bzip2.Oracle.Compress.FallbackSort
open fallbackQSort3 (toInt_ofNat32 slt_ofNat32 toInt_signExtend_ofNat32 run_add_ofNat32 zero32
  one32 toNat_ofNat32 stk stk_size stk_old)
open fallbackSimpleSort (fm Win Out Hyps Holds writeBytes_size readBytes_writeBytes_four
  readBytes_four_ne decode_encode32 lt_size_of_get? run_add_ofInt32 run_sub_ofInt32 toInt_ofInt32
  toInt_setWidth_lt)

/-! ## Values -/

theorem encode_inj {a b : BitVec 32} (h : encode 32 a = encode 32 b) : a = b := by
  have := congrArg (decode 32) h
  rw [decode_encode32, decode_encode32] at this
  exact Option.some.inj this

/-- Word `x` of `bs` is defined and below `N`. -/
def Def (bs : Array Byte) (N x : Nat) : Prop :=
  ∃ u < N, readBytes bs (4 * x) 4 = encode 32 (BitVec.ofNat 32 u)

/-- `bs` holds `p`, an array of `N` indices below `N`: `fmap` or `eclass`. -/
structure Idx (bs : Array Byte) (N : Nat) (p : Array Nat) : Prop where
  size : p.size = N
  lt : ∀ j < N, p[j]! < N
  words : ∀ j < N, readBytes bs (4 * j) 4 = encode 32 (BitVec.ofNat 32 p[j]!)

theorem Idx.dfn {bs : Array Byte} {N : Nat} {p : Array Nat} (h : Idx bs N p) :
    ∀ j < N, Def bs N j := fun j hj => ⟨_, h.lt j hj, h.words j hj⟩

/-- Bit `x < N` of `T` is the head `heads[x]`. -/
def Shows (T : Nat → Option Bool) (N : Nat) (heads : Array Bool) : Prop :=
  ∀ x < N, T x = some heads[x]!

/-- `(p - H) mod N`, as `blocksort.c:269` computes it. -/
def back (N H p : Nat) : Nat := if p < H then p + N - H else p - H

/-- The Oracle's `(p + N - H) % N` is `back`. -/
theorem mod_eq_back {N H p : Nat} (hp : p < N) (hH : H ≤ N) : (p + N - H) % N = back N H p := by
  rw [Bzip2.Proofs.Compress.Fallback.Eclass.back_eq N H p hp hH]
  unfold back
  split <;> split <;> omega

theorem ofInt_pred (r : Nat) : BitVec.ofNat 32 r = BitVec.ofInt 32 (((r + 1 : Nat) : Int) - 1) := by
  rw [show ((r + 1 : Nat) : Int) - 1 = (r : Int) by omega, BitVec.ofInt_natCast]

/-- `k = r + 1` from `r = k - 1`, which may be `-1`. -/
theorem run_add_pred (k : Nat) (M : Mem) (hk : k < 2 ^ 31) :
    (add true false (Bits.ofBitVec (BitVec.ofInt 32 ((k : Int) - 1)))
      (Bits.ofBitVec (BitVec.ofNat 32 1))).run M = .ok (Bits.ofBitVec (BitVec.ofNat 32 k), M) := by
  have := run_add_ofInt32 ((k : Int) - 1) 1 M (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  rw [show (k : Int) - 1 + 1 = (k : Int) by omega, BitVec.ofInt_natCast] at this
  exact this

theorem run_sub_ofNat32 (a b : Nat) (M : Mem) (ha : a < 2 ^ 31) (h : b ≤ a) :
    (sub true false (Bits.ofBitVec (BitVec.ofNat 32 a)) (Bits.ofBitVec (BitVec.ofNat 32 b))).run M =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (a - b)), M) := by
  have := run_sub_ofInt32 a b M (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [show (a : Int) - b = ((a - b : Nat) : Int) by omega] at this
  simpa only [BitVec.ofInt_natCast] using this

section
variable {E : Env} {m : Mem} {bf be bh : Nat} {of oe oh : Obj} {N : Nat} {v : BitVec 32}
  {F C : Nat → Option Nat}

/-! ## `blocksort.c:266-271` -/

/-- The loop that fills `eclass`: after `i` steps, `j` and the words stored are the Oracle's. -/
theorem loop_eclass (A : Args m bf be bh of oe oh N) {fb hb : Array Byte}
    {T : Nat → Option Bool} (hT : Marks hb ((N + 63) / 32 + 1) T) (hG : Good T N)
    {p : Array Nat} {heads : Array Bool} (hf : Idx fb N p) (hh : Shows T N heads) {H : Nat}
    (hH1 : 1 ≤ H) (hH : 0 < N → H ≤ N) :
    ∀ (n i j : Nat) (M : Mem) (eb : Array Byte), N - i = n → i ≤ N →
      j = (eclassRun N H heads p i).2 → St E m bf be bh of oe oh M fb eb hb F C →
      (∀ x < N, (∃ i' < i, back N H p[i']! = x) →
        readBytes eb (4 * x) 4 = encode 32 (BitVec.ofNat 32 (eclassRun N H heads p i).1[x]!)) →
      ∃ M' eb', St E m bf be bh of oe oh M' fb eb' hb F C ∧
        (∀ x < N, (∃ i' < N, back N H p[i']! = x) →
          readBytes eb' (4 * x) 4 = encode 32 (BitVec.ofNat 32 (eclassRun N H heads p N).1[x]!)) ∧
        Reach E (2 * n + 1)
          (.bb161 (BitVec.ofNat 32 i) (BitVec.ofNat 32 j) (.mem bf 0) (.mem be 0) (.mem bh 0)
            (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) (.mem be 0) (BitVec.ofNat 32 H)) M
          (.bb187 (BitVec.ofInt 32 (((0 : Nat) : Int) - 1)) (BitVec.ofNat 32 0) (.mem bf 0)
            (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) (.mem be 0)
            (BitVec.ofNat 32 H)) M' := by
  have hN := A.N_lt
  intro n
  induction n with
  | zero =>
    intro i j M eb hn hi hj S hD
    obtain rfl : i = N := by omega
    refine ⟨M, eb, S, hD, Reach.one ?_⟩
    have c := slt_ofNat32 i i (by omega) (by omega)
    simp only [Nat.lt_irrefl, decide_false] at c
    simp only [step, bb161, run_bind, bits_simp, Bits.run_branch, c, Bool.false_eq_true, ↓reduceIte,
      run_pure, zero32]
    rfl
  | succ n ih =>
    intro i j M eb hn hi hj S hD
    have hi' : i < N := by omega
    have hHN := hH (by omega)
    have c := slt_ofNat32 i N (by omega) (by omega)
    simp only [hi', decide_true] at c
    obtain ⟨q, hq⟩ : ∃ q, p[i]! = q := ⟨_, rfl⟩
    have hp : q < N := hq ▸ hf.lt i hi'
    have hpr : readBytes fb (4 * i) 4 = encode 32 (BitVec.ofNat 32 q) := hq ▸ hf.words i hi'
    have hb1 := hh i hi'
    obtain ⟨f1, f2, f3, f4, a, f5, f6⟩ := isset_facts A S hT (by omega) hb1
    have ix := toInt_signExtend_ofNat32 i (by omega)
    have g1 := S.gep_f A i hi'
    have l1 := S.load_f A hi' hpr
    -- `k = fmap[i] - H`
    have sb : (sub false false (Bits.ofBitVec (BitVec.ofNat 32 q))
        (Bits.ofBitVec (BitVec.ofNat 32 H))).run M =
        .ok (Bits.ofBitVec (BitVec.ofInt 32 ((q : Int) - H)), M) := by
      rw [run_sub (by simp) (by simp), ← BitVec.ofInt_natCast, ← BitVec.ofInt_natCast]
      congr 3
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_sub, BitVec.toInt_ofInt, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
      simp
    have c2 : BitVec.slt (BitVec.ofInt 32 ((q : Int) - H)) (0 : BitVec 32) = decide (q < H) := by
      rw [BitVec.slt, toInt_ofInt32 _ (by omega) (by omega), show (0 : BitVec 32).toInt = 0 from
        rfl]
      simp only [decide_eq_decide]; omega
    have ad := run_add_ofInt32 ((q : Int) - H) N M (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    rw [BitVec.ofInt_natCast] at ad
    have hk : (if decide (q < H) = true then BitVec.ofInt 32 ((q : Int) - H + N)
        else BitVec.ofInt 32 ((q : Int) - H)) = BitVec.ofNat 32 (back N H q) := by
      unfold back
      by_cases h : q < H
      · simp only [h, decide_true, ↓reduceIte]
        rw [show (q : Int) - H + N = ((q + N - H : Nat) : Int) by omega, BitVec.ofInt_natCast]
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [show (q : Int) - H = ((q - H : Nat) : Int) by omega, BitVec.ofInt_natCast]
    have hkN : back N H q < N := by unfold back; split <;> omega
    have ix2 := toInt_signExtend_ofNat32 (back N H q) (by omega)
    have g2 := S.gep_e A _ hkN
    -- `j`
    have hj' : (if heads[i]! = true then BitVec.ofNat 32 i else BitVec.ofNat 32 j) =
        BitVec.ofNat 32 (if heads[i]! = true then i else j) := by split <;> rfl
    have hrun : eclassRun N H heads p (i + 1) =
        ((eclassRun N H heads p i).1.set! (back N H q) (if heads[i]! = true then i else j),
          if heads[i]! = true then i else j) := by
      simp only [eclassRun, hq, mod_eq_back hp hHN, hj]
    have hjl : (if heads[i]! = true then i else j) ≤ i := by
      have := eclassRun_start N H heads p i
      split <;> omega
    generalize (if heads[i]! = true then i else j) = j' at hj' hrun hjl
    have st := S.store_e A hkN (BitVec.ofNat 32 j')
    have S' := S.set_e A (eb' := writeBytes eb (4 * back N H q) (encode 32 (BitVec.ofNat 32 j')))
      (writeBytes_size _ _ _)
    have ad2 := fun M => run_add_ofNat32 i 1 M (by omega)
    have hsz := A.e_size
    have hes := S.es
    have hsize := eclassRun_size N H heads p i
    obtain ⟨M', eb', r1, r2, r3⟩ := ih (i + 1) j' _ _ (by omega) (by omega) (by rw [hrun]) S'
      (fun x hx hgot => by
        rw [hrun, Bzip2.Proofs.Huffman.Loops.getElem!_set!]
        by_cases e : x = back N H q
        · subst e
          rw [ite_eq_left ⟨rfl, by omega⟩, readBytes_writeBytes_four _ _ _ (by omega)]
        · rw [ite_eq_right (fun h => e h.1.symm),
            readBytes_four_ne _ _ _ _ (by omega) (by omega)]
          refine hD x hx ?_
          obtain ⟨i', hi2, hqx⟩ := hgot
          rcases Nat.lt_or_ge i' i with h | h
          · exact ⟨i', h, hqx⟩
          · obtain rfl : i' = i := by omega
            rw [hq] at hqx
            exact absurd hqx.symm e)
    refine ⟨M', eb', r1, r2, ?_⟩
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega]
    refine Reach.head (M' := M) (l' := .bb163 (.mem bf 0) (.mem be 0) (.mem bh 0)
      (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) (.mem be 0) (BitVec.ofNat 32 H)
      (BitVec.ofNat 32 i) (BitVec.ofNat 32 j)) ?_ (Reach.head ?_ r3)
    · simp only [step, bb161, run_bind, bits_simp, Bits.run_branch, c, ↓reduceIte, run_pure]
    · simp only [step, bb163, run_bind, bits_simp, Bits.run_index, one32, f1, f2, f3, f5, and31, f4,
        f6, Bits.run_select, hj', ix, g1, l1, sb, c2, ad, hk, ix2, g2, st, ad2, run_pure]

/-! ## `blocksort.c:297-304`: one bucket -/

theorem killStack_get? (n : Nat) (M : Mem) (k : Nat) (hk : k < n) :
    (killStack n M)[k]? = M[k]? := by
  unfold killStack
  rw [Array.getElem?_mapIdx]
  cases M[k]? with
  | none => rfl
  | some o => simp [show ¬ n ≤ k by omega]

/-- **The call `fallbackQSort3 (fmap, eclass, l, r)`** (`blocksort.c:297`) meets the callee's
`Spec`, and leaves in `fmap` what the Oracle's `quickSort` gives, everything else as it was. -/
theorem call_qsort (A : Args m bf be bh of oe oh N) (hr : StackRoom E m 2912)
    (hspec : fallbackQSort3.Spec E (E.call "fallbackQSort3")) {M : Mem} {fb eb hb : Array Byte}
    (S : St E m bf be bh of oe oh M fb eb hb F C) {p ec : Array Nat} (hf : Idx fb N p)
    (he : Idx eb N ec) {l r : Nat} (hlr : l < r) (hrN : r < N) :
    ∃ M' fb', St E m bf be bh of oe oh M' fb' eb hb F C ∧ Idx fb' N (quickSort p ec l r) ∧
      (E.call "fallbackQSort3" [.ptr (.mem bf 0), .ptr (.mem be 0),
        .int 32 (BitVec.ofNat 32 l), .int 32 (BitVec.ofNat 32 r)]).run M = .ok (.void, M') := by
  have hN := A.N_lt
  have hfs := A.f_size
  have hes := A.e_size
  have hS1 := S.fs
  have hS2 := S.es
  have hroom : StackRoom E M 832 := by
    unfold StackRoom at hr ⊢; rw [S.use]; omega
  have hy : Hyps M bf be { of with bytes := fb } { oe with bytes := eb } (r : Int) N :=
    ⟨S.f, A.f_live, A.f_writable, by simp only; omega, S.e, A.e_live, A.ne_ef, by simp only; omega,
      fun x hx => ⟨_, he.words x hx⟩, by omega⟩
  obtain ⟨L, H, bs', q1, q2, q3, qx, q4⟩ := hspec M bf be _ _ (l : Int) (r : Int) N hroom hy
    (fun x hx c hc => by
      have hu := he.lt x hx
      have := encode_inj (hc.symm.trans (he.words x hx))
      rw [this, toNat_ofNat32 _ (by omega)]; omega)
    (by omega) (by omega) (by omega)
    (fun k hk0 hk1 => by
      have hu := hf.lt k.toNat (by omega)
      exact ⟨_, hf.words k.toNat (by omega), by rw [toNat_ofNat32 _ (by omega)]; exact hu⟩)
  simp only [BitVec.ofInt_natCast] at q4
  have hbM : bf < M.size := lt_size_of_get? S.f
  have hsz := S.size
  have lt1 := A.lt_f; have lt2 := A.lt_e; have lt3 := A.lt_h
  have ne1 := A.ne_ef; have ne2 := A.ne_hf
  -- what the memory left holds
  have key : ∀ k < M.size, (killStack M.size (fm (stk E M L H) bf { of with bytes := fb } bs'))[k]?
    =
      if k = bf then some { of with bytes := bs' } else M[k]? := by
    intro k hk
    rw [killStack_get? _ _ _ hk]
    unfold fm
    rw [get?_set! _ _ (by rw [stk_size]; omega), stk_old E M L H k hk]
  refine ⟨_, bs', ⟨?_, ?_, ?_, ?_, q1.trans S.fs, S.es, S.hs, ?_, ?_, ?_, ?_, S.clean,
    fun b o hb h => ?_⟩, ?_, q4⟩
  · simp [killStack, fm, stk_size]; omega
  · rw [key _ (by omega), ite_pos rfl]
  · rw [key _ (by omega), ite_neg (by omega)]; exact S.e
  · rw [key _ (by omega), ite_neg (by omega)]; exact S.h
  · rw [key _ (by omega), ite_neg (by omega)]; exact S.tab
  · rw [key _ (by omega), ite_neg (by omega)]; exact S.copy
  · intro k hk h1 h2 h3
    rw [key _ (by omega), ite_neg h1]; exact S.old k hk h1 h2 h3
  · rw [← S.use]
    apply Mem.stackUse_congr
    intro k
    rw [Mem.stackSize_killStack]
    by_cases hk : k < M.size
    · rw [ite_pos hk]
      have := key k hk
      rw [killStack_get? _ _ _ hk] at this
      unfold Mem.stackSize
      rw [this]
      by_cases e : k = bf
      · subst e
        rw [ite_pos rfl, S.f]
        simp only at q1 ⊢
        rw [q1]
      · rw [ite_neg e]
    · rw [ite_neg hk, Mem.stackSize_of_ge (by omega)]
  · -- what was dead stays so, and the callee's two arrays are dead
    by_cases hk : b < M.size
    · rw [key _ hk, ite_neg (by omega)] at h
      exact S.dead b o hb h
    · refine killStack_dead M.size _ (fun c o' hc e => .inl ?_) b o (by omega) h
      unfold fm at e
      rw [get?_set! _ _ (by rw [stk_size]; omega), ite_neg (by omega), stk, Array.getElem?_push,
        Array.getElem?_push] at e
      split at e
      · obtain rfl := Option.some.inj e; rfl
      split at e
      · obtain rfl := Option.some.inj e; rfl
      rw [Array.getElem?_eq_none hc] at e
      cases e
  · have val : ∀ (a : Nat), a < N → (BitVec.ofNat 32 a).toNat = a := fun a ha =>
      toNat_ofNat32 a (by omega)
    have hfp : Holds fb (l : Int) (r : Int) p := by
      refine ⟨by have := hf.size; omega, fun k h0 h1 => ?_⟩
      have hk : k < N := by omega
      exact ⟨_, hf.words k hk, (val _ (hf.lt k hk)).symm⟩
    have hep : Holds eb 0 (N - 1 : Int) ec := by
      refine ⟨by have := he.size; omega, fun k _ h1 => ?_⟩
      have hk : k < N := by omega
      exact ⟨_, he.words k hk, (val _ (he.lt k hk)).symm⟩
    obtain ⟨x1, x2, x3⟩ := qx p ec hfp hep
    simp only [Int.toNat_natCast] at x1 x2 x3
    have hsize : (quickSort p ec l r).size = N := x2.size_eq.trans hf.size
    have word : ∀ j < N, (quickSort p ec l r)[j]! < N ∧
        readBytes bs' (4 * j) 4 = encode 32 (BitVec.ofNat 32 (quickSort p ec l r)[j]!) := by
      intro j hj
      by_cases hin : l ≤ j ∧ j ≤ r
      · obtain ⟨u, hu, hu'⟩ := q2 (j : Int) (by omega) (by omega)
        rw [show ((j : Int)).toNat = j by omega] at hu
        obtain ⟨w, hw, hwv⟩ := x1.2 j (by omega) (by omega)
        obtain rfl := encode_inj (hu.symm.trans hw)
        refine ⟨by omega, ?_⟩
        rw [hw, hwv]
        congr 1
        apply BitVec.eq_of_toNat_eq
        rw [val _ hu']
      · have hout := x3 j (by omega)
        rw [hout]
        refine ⟨hf.lt j hj, ?_⟩
        have o := q3.2
        simp only at o q1
        rw [← hf.words j hj, readBytes_four _ _ (by omega), readBytes_four _ _ (by omega),
          o _ (by omega), o _ (by omega), o _ (by omega), o _ (by omega)]
    exact ⟨hsize, fun j hj => (word j hj).1, fun j hj => (word j hj).2⟩

/-- **The header bits** (`blocksort.c:300-304`): those of the bucket `[l, r]` become the
Oracle's `markGroup`. From place `i`, with `cc` the class of the place before. -/
theorem loop_header (A : Args m bf be bh of oe oh N) {fb eb : Array Byte} {p ec : Array Nat}
    (hf : Idx fb N p) (he : Idx eb N ec) {l r : Nat} (hlr : l ≤ r) (hrN : r < N)
    {nh : Array Bool} (hnh : nh.size = N) {i25 : Ptr} {h nd : BitVec 32} :
    ∀ (n i : Nat) (cc : BitVec 32) (M : Mem) (hb : Array Byte) (T : Nat → Option Bool),
      r + 1 - i = n → l ≤ i → i ≤ r + 1 →
      cc = (if i = l then BitVec.ofInt 32 (-1) else BitVec.ofNat 32 ec[p[i - 1]!]!) →
      St E m bf be bh of oe oh M fb eb hb F C → Marks hb ((N + 63) / 32 + 1) T → Good T N →
      (∀ x < N, T x = some (if l ≤ x ∧ x < i ∧ (x = l ∨ ec[p[x - 1]!]! ≠ ec[p[x]!]!) then true
        else nh[x]!)) →
      ∃ M' hb' T', St E m bf be bh of oe oh M' fb eb hb' F C ∧
        Marks hb' ((N + 63) / 32 + 1) T' ∧ Good T' N ∧ Shows T' N (markGroup ec p l (r + 1) nh) ∧
        Reach E (4 * n + 1)
          (.bb299 (BitVec.ofNat 32 i) cc (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v
            (.mem (m.size + 1) 0) i25 h (BitVec.ofNat 32 r) nd) M
          (.bb321 nd (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v
            (.mem (m.size + 1) 0) i25 h (BitVec.ofNat 32 r)) M' := by
  have hN := A.N_lt
  intro n
  induction n with
  | zero =>
    intro i cc M hb T hn hli hi _ S hT G hsh
    obtain rfl : i = r + 1 := by omega
    refine ⟨M, hb, T, S, hT, G, fun x hx => ?_, Reach.one ?_⟩
    · rw [hsh x hx, (markGroup_spec ec p nh l (r + 1) (by omega) (by omega)).2 x]
    · have c := sle_ofNat32 (r + 1) r (by omega) (by omega)
      simp only [show ¬ r + 1 ≤ r by omega, decide_false] at c
      simp only [step, bb299, run_bind, bits_simp, Bits.run_branch, c, Bool.false_eq_true,
        ↓reduceIte, run_pure]
  | succ n ih =>
    intro i cc M hb T hn hli hi hcc S hT G hsh
    have c := sle_ofNat32 i r (by omega) (by omega)
    simp only [show i ≤ r by omega, decide_true] at c
    have hiN : i < N := by omega
    obtain ⟨q, hq⟩ : ∃ q, p[i]! = q := ⟨_, rfl⟩
    have hp : q < N := hq ▸ hf.lt i hiN
    have hpr : readBytes fb (4 * i) 4 = encode 32 (BitVec.ofNat 32 q) := hq ▸ hf.words i hiN
    obtain ⟨e, heq⟩ : ∃ e, ec[q]! = e := ⟨_, rfl⟩
    have he1 : e < N := heq ▸ he.lt q hp
    have her : readBytes eb (4 * q) 4 = encode 32 (BitVec.ofNat 32 e) := heq ▸ he.words q hp
    have ix := toInt_signExtend_ofNat32 i (by omega)
    have g1 := S.gep_f A i hiN
    have l1 := S.load_f A hiN hpr
    have ix2 := toInt_setWidth_lt (BitVec.ofNat 32 q)
    rw [toNat_ofNat32 q (by omega)] at ix2
    have g2 := S.gep_e A q hp
    have l2 := S.load_e A hp her
    have R1 : (step E (.bb299 (BitVec.ofNat 32 i) cc (.mem bf 0) (.mem be 0) (.mem bh 0)
        (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25 h (BitVec.ofNat 32 r) nd)).run M =
        .ok (.jump (.bb301 (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v
          (.mem (m.size + 1) 0) i25 h (BitVec.ofNat 32 r) nd (BitVec.ofNat 32 i) cc), M) := by
      simp only [step, bb299, run_bind, bits_simp, Bits.run_branch, c, ↓reduceIte, run_pure]
    have ad := fun M => run_add_ofNat32 i 1 M (by omega)
    have R3 : ∀ (cc' : BitVec 32) (M' : Mem), (step E (.bb318 cc' (.mem bf 0) (.mem be 0)
        (.mem bh 0) (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25 h (BitVec.ofNat 32 r) nd
        (BitVec.ofNat 32 i))).run M' =
        .ok (.jump (.bb299 (BitVec.ofNat 32 (i + 1)) cc' (.mem bf 0) (.mem be 0) (.mem bh 0)
          (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25 h (BitVec.ofNat 32 r) nd), M') := by
      intro cc' M'
      simp only [step, bb318, run_bind, bits_simp, one32, ad, run_pure]
    -- the class differs from the one before exactly where the Oracle marks
    have hne : (cc != BitVec.ofNat 32 e) = true ↔ (i = l ∨ ec[p[i - 1]!]! ≠ ec[p[i]!]!) := by
      rw [bne_iff_ne, hcc, hq, heq]
      by_cases hil : i = l
      · simp only [hil, ↓reduceIte, true_or, iff_true]
        intro h'
        have := congrArg BitVec.toNat h'
        rw [show (BitVec.ofInt 32 (-1)).toNat = 4294967295 from by decide,
          toNat_ofNat32 e (by omega)] at this
        omega
      · simp only [hil, ↓reduceIte, false_or]
        have hb' : ec[p[i - 1]!]! < N := he.lt _ (hf.lt _ (by omega))
        constructor
        · intro h' h''
          exact h' (by rw [h''])
        · intro h' h''
          have := congrArg BitVec.toNat h''
          rw [toNat_ofNat32 _ (by omega), toNat_ofNat32 _ (by omega)] at this
          exact h' this
    have next : BitVec.ofNat 32 e =
        (if i + 1 = l then BitVec.ofInt 32 (-1) else BitVec.ofNat 32 ec[p[i + 1 - 1]!]!) := by
      rw [ite_eq_right (show ¬ i + 1 = l by omega), Nat.add_sub_cancel, hq, heq]
    cases hc : (cc != BitVec.ofNat 32 e) with
    | false =>
      have hcc' : cc = BitVec.ofNat 32 e := by simpa using hc
      have hno : ¬ (i = l ∨ ec[p[i - 1]!]! ≠ ec[p[i]!]!) := fun h' => by
        rw [← hne, hc] at h'; cases h'
      obtain ⟨M', hb', T', r1, r2, r3, r5, r4⟩ := ih (i + 1) cc M hb T (by omega) (by omega)
        (by omega) (hcc'.trans next) S hT G (fun x hx => by
          rw [hsh x hx]
          congr 1
          by_cases hxi : x = i
          · subst hxi
            rw [ite_eq_right (by omega), ite_eq_right (fun h' => hno h'.2.2)]
          · have : (l ≤ x ∧ x < i + 1 ∧ (x = l ∨ ec[p[x - 1]!]! ≠ ec[p[x]!]!)) ↔
                (l ≤ x ∧ x < i ∧ (x = l ∨ ec[p[x - 1]!]! ≠ ec[p[x]!]!)) := by omega
            simp only [this])
      refine ⟨M', hb', T', r1, r2, r3, r5, (Reach.head R1 (Reach.head ?_ (Reach.head (R3 cc M)
        r4))).mono (by omega)⟩
      simp only [step, bb301, run_bind, bits_simp, Bits.run_index, ix, g1, l1, ix2, g2, l2, hc,
        Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]
    | true =>
      have hyes := hne.1 hc
      obtain ⟨a, M1, hb1, l3, st, S1, hT1⟩ := S.setbh A hT (k := i) (by omega)
      have s1 := run_shl1 (i % 32) (by omega) M
      have s2 := run_ashr5 i (by omega) M
      have ix3 := toInt_signExtend_ofNat32 (i / 32) (by omega)
      have g3 := S.gep_h A (i / 32) (by omega)
      obtain ⟨M', hb', T', r1, r2, r3, r5, r4⟩ := ih (i + 1) (BitVec.ofNat 32 e) M1 hb1 _
        (by omega) (by omega) (by omega) next S1 hT1 (G.mark hiN) (fun x hx => by
          unfold mark
          by_cases hxi : x = i
          · subst hxi
            rw [ite_eq_left rfl, ite_eq_left ⟨hli, by omega, hyes⟩]
          · rw [ite_eq_right hxi, hsh x hx]
            congr 1
            have : (l ≤ x ∧ x < i + 1 ∧ (x = l ∨ ec[p[x - 1]!]! ≠ ec[p[x]!]!)) ↔
                (l ≤ x ∧ x < i ∧ (x = l ∨ ec[p[x - 1]!]! ≠ ec[p[x]!]!)) := by omega
            simp only [this])
      refine ⟨M', hb', T', r1, r2, r3, r5, (Reach.head R1 (Reach.head (M' := M) (l' := .bb309
        (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25 h
        (BitVec.ofNat 32 r) nd (BitVec.ofNat 32 i) (BitVec.ofNat 32 e)) ?_ (Reach.head ?_
        (Reach.head (R3 _ M1) r4)))).mono (by omega)⟩
      · simp only [step, bb301, run_bind, bits_simp, Bits.run_index, ix, g1, l1, ix2, g2, l2, hc,
          Bits.run_branch, ↓reduceIte, run_pure]
      · simp only [step, bb309, run_bind, bits_simp, Bits.run_index, one32, and31, s1, s2, ix3, g3,
          l3, st, run_pure]

/-! ## `blocksort.c:273-306`: all the buckets -/

/-- The blocks one bucket takes at most. -/
def bucketBlocks (N : Nat) : Nat := 16 * N + 60

/-- **All the buckets**: from `r = k - 1`, with `nNotDone ≤ 2 * k`, to `bb322`, with what the
Oracle's loop over the groups (`gloop`) leaves from the same state. `heads` are the heads of the
round and `nh` those of the next so far: they agree from `k` on, and the bits of `bhtab` are
`nh`'s. -/
theorem loop_buckets (A : Args m bf be bh of oe oh N) (hr : StackRoom E m 2912)
    (hspec : fallbackQSort3.Spec E (E.call "fallbackQSort3")) {eb : Array Byte} {ec : Array Nat}
    (he : Idx eb N ec) (heads : Array Bool) {i25 : Ptr} {h : Nat} :
    ∀ (n k nd : Nat) (M : Mem) (fb hb : Array Byte) (T : Nat → Option Bool) (p : Array Nat)
      (nh : Array Bool), N - k = n → k ≤ N → nd ≤ 2 * k → St E m bf be bh of oe oh M fb eb hb F C →
      Marks hb ((N + 63) / 32 + 1) T → Good T N → Idx fb N p → Shows T N nh → nh.size = N →
      (∀ x, k ≤ x → x < N → nh[x]! = heads[x]!) → (k < N → heads[k]! = true) →
      ∃ M' fb' hb' T' p' nh' nd', gloop N heads ec (p, nh, nd, k) = (p', nh', nd', N) ∧
        nd' ≤ 2 * N ∧ St E m bf be bh of oe oh M' fb' eb hb' F C ∧
        Marks hb' ((N + 63) / 32 + 1) T' ∧ Good T' N ∧ Idx fb' N p' ∧ Shows T' N nh' ∧
        Reach E ((n + 1) * bucketBlocks N)
          (.bb187 (BitVec.ofInt 32 ((k : Int) - 1)) (BitVec.ofNat 32 nd) (.mem bf 0) (.mem be 0)
            (.mem bh 0) (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 h)) M
          (.bb322 (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v
            (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 h) (BitVec.ofNat 32 nd')) M' := by
  have hN := A.N_lt
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k nd M fb hb T p nh hn hk hnd S hT G hf hsh hnh hag hhk
    have ad := run_add_pred k M (by omega)
    have R1 : (step E (.bb187 (BitVec.ofInt 32 ((k : Int) - 1)) (BitVec.ofNat 32 nd) (.mem bf 0)
        (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25
        (BitVec.ofNat 32 h))).run M =
        .ok (.jump (.bb189 (BitVec.ofNat 32 k) (.mem bf 0) (.mem be 0) (.mem bh 0)
          (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 h)
          (BitVec.ofNat 32 nd)), M) := by
      simp only [step, bb187, run_bind, bits_simp, one32, ad, run_pure]
    have hk1 : T k = some true := by
      rcases Nat.lt_or_ge k N with h' | h'
      · rw [hsh k h', hag k (le_refl _) h', hhk h']
      · obtain rfl : k = N := by omega
        exact G.atN
    -- a set bit at `x ≥ k` is a head of the round
    have bit : ∀ x, k ≤ x → x < N → ∀ b, T x = some b → heads[x]! = b := by
      intro x h1 h2 b hb'
      rw [hsh x h2, hag x h1 h2] at hb'
      exact Option.some.inj hb'
    rcases run_scan (v := v) (i25 := i25) (h := h) (nd := nd) A S hT G k hk hk1 with
      ⟨hrun, R2⟩ | ⟨l, r, h1, h2, h3, run1, run0, hr1, R2⟩
    · refine ⟨M, fb, hb, T, p, nh, nd, ?_, by omega, S, hT, G, hf, hsh,
        (Reach.head R1 R2).mono ?_⟩
      · rw [gloop_skip N heads ec p nh nd N (le_refl _) _ k rfl hk
          (fun x x1 _ x3 => bit x (by omega) x3 _ (hrun x (by omega) x3)), gloop_step]
        simp only [Nat.lt_irrefl, ↓reduceIte]
      · have := Nat.mul_le_mul_right (bucketBlocks N) (show 1 ≤ n + 1 by omega)
        unfold bucketBlocks at this ⊢; omega
    · obtain ⟨M1, fb1, S1, hf1, call⟩ := call_qsort A hr hspec S hf he h2 h3
      have sb := run_sub_ofNat32 r l M (by omega) (by omega)
      have a1 := run_add_ofNat32 (r - l) 1 M (by omega)
      have a2 := run_add_ofNat32 nd (r - l + 1) M (by omega)
      obtain ⟨M2, hb2, T2, S2, hT2, G2, hsh2, R3⟩ := loop_header (v := v) (i25 := i25)
        (h := BitVec.ofNat 32 h) (nd := BitVec.ofNat 32 (nd + (r - l + 1))) A hf1 he
        (Nat.le_of_lt h2) h3 hnh _ l (BitVec.ofInt 32 (-1)) M1 hb T rfl (le_refl _) (by omega)
        (by simp) S1 hT G (fun x hx => by
          rw [hsh x hx, ite_eq_right (by omega)])
      obtain ⟨msize, mspec⟩ := markGroup_spec ec (quickSort p ec l r) nh l (r + 1) (by omega)
        (by omega)
      have hhr : r + 1 < N → heads[r + 1]! = true := fun h' =>
        bit (r + 1) (by omega) h' _ hr1
      obtain ⟨M3, fb3, hb3, T3, p3, nh3, nd3, g3, hnd3, r1, r2, r3, r4, r5, R4⟩ :=
        ih (N - (r + 1)) (by omega) (r + 1) (nd + (r - l + 1)) M2 fb1 hb2 T2 _ _ rfl (by omega)
          (by omega) S2 hT2 G2 hf1 hsh2 (msize.trans hnh) (fun x x1 x2 => by
            rw [mspec x, ite_eq_right (by omega)]
            exact hag x (by omega) x2) hhr
      -- the Oracle passes over the places before `l`, then takes the group `[l, r]`
      have g1 : gloop N heads ec (p, nh, nd, k) = (p3, nh3, nd3, N) := by
        rw [gloop_skip N heads ec p nh nd l (by omega) _ k rfl h1
          (fun x x1 x2 x3 => bit x (by omega) x3 _ (run1 x (by omega) (by omega))), gloop_step]
        have hend : Marks.groupEnd N heads l = r + 1 :=
          groupEnd_eq (by omega) (by omega) (by omega)
            (fun x x1 x2 => bit x (by omega) (by omega) _ (run0 x (by omega) x2)) hhr
        have hgn : groupNext N heads ec p nh nd l = (quickSort p ec l r,
            markGroup ec (quickSort p ec l r) l (r + 1) nh, nd + (r - l + 1), r + 1) := by
          unfold groupNext
          rw [hend]
          simp only [show r + 1 - l > 1 by omega, ↓reduceIte, Nat.add_sub_cancel,
            show nd + (r + 1) - l = nd + (r - l + 1) by omega]
        simp only [show l < N by omega, ↓reduceIte, hgn]
        exact g3
      have R5 : (step E (.bb321 (BitVec.ofNat 32 (nd + (r - l + 1))) (.mem bf 0) (.mem be 0)
          (.mem bh 0) (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 h)
          (BitVec.ofNat 32 r))).run M2 =
          .ok (.jump (.bb187 (BitVec.ofInt 32 (((r + 1 : Nat) : Int) - 1))
            (BitVec.ofNat 32 (nd + (r - l + 1))) (.mem bf 0) (.mem be 0) (.mem bh 0)
            (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 h)), M2) := by
        rw [← ofInt_pred]
        simp only [step, bb321, bits_simp, run_pure]
      refine ⟨M3, fb3, hb3, T3, p3, nh3, nd3, g1, hnd3, r1, r2, r3, r4, r5,
        (Reach.head R1 (R2.trans (Reach.head ?_ (R3.trans (Reach.head R5 R4))))).mono ?_⟩
      · simp only [step, bb295, run_bind, bits_simp, sb, one32, a1, a2, call, run_pure]
      · have := Nat.mul_le_mul_right (bucketBlocks N) (show N - (r + 1) + 1 + 1 ≤ n + 1 by omega)
        rw [Nat.add_mul (N - (r + 1) + 1) 1] at this
        unfold bucketBlocks at this ⊢; omega

/-! ## The rounds -/

/-- The blocks one round takes at most. -/
def roundBlocks (N : Nat) : Nat := (N + 2) * bucketBlocks N

/-- One round (`blocksort.c:263-311`) with `verb < 4`, to the test of `blocksort.c:312`: from the
Oracle's state for `H` it leaves what the Oracle's `round` gives. -/
theorem run_round (A : Args m bf be bh of oe oh N) (hr : StackRoom E m 2912)
    (hspec : fallbackQSort3.Spec E (E.call "fallbackQSort3")) (hv : v.toInt < 4)
    {M : Mem} {fb eb hb : Array Byte} {T : Nat → Option Bool}
    (S : St E m bf be bh of oe oh M fb eb hb F C) (hT : Marks hb ((N + 63) / 32 + 1) T)
    (G : Good T N) {w : ByteArray} (hw : w.size = N) {H : Nat} {p : Array Nat}
    {heads : Array Bool} (hg : Radix.Good w H p heads)
    (hf : Idx fb N p) (hsh : Shows T N heads) (hH1 : 1 ≤ H) (hH : 0 < N → H ≤ N) :
    ∃ M' fb' eb' hb' T', St E m bf be bh of oe oh M' fb' eb' hb' F C ∧
      Marks hb' ((N + 63) / 32 + 1) T' ∧ Good T' N ∧ Idx fb' N (Groups.round N H heads p).1 ∧
      Shows T' N (Groups.round N H heads p).2.1 ∧ (Groups.round N H heads p).2.2 ≤ 2 * N ∧
      (∀ j < N, Def eb' N j) ∧
      Reach E (roundBlocks N)
        (.bb155 (BitVec.ofNat 32 H) (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v
          (.mem (m.size + 1) 0) (.mem be 0)) M
        (.bb327 (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v
          (.mem (m.size + 1) 0) (.mem be 0) (BitVec.ofNat 32 H)
          (BitVec.ofNat 32 (Groups.round N H heads p).2.2)) M' := by
  have hN := A.N_lt
  have c : BitVec.sle (4 : BitVec 32) v = false := by
    rw [BitVec.sle]; simp only [decide_eq_false_iff_not]
    rw [show (4 : BitVec 32).toInt = 4 from rfl]; omega
  obtain ⟨M1, eb1, S1, D1, R1⟩ := loop_eclass (E := E) (v := v) A hT G hf hsh hH1 hH
    N 0 0 M eb (by omega) (by omega) rfl S (fun x _ ⟨i, hi, _⟩ => absurd hi (by omega))
  have he : Idx eb1 N (eclassOf N H heads p) := by
    rw [eclassOf_eq_run]
    refine ⟨eclassRun_size _ _ _ _ _, fun j hj => eclassRun_lt N H heads p (by omega) N
      (le_refl _) j hj, fun x hx => D1 x hx ?_⟩
    -- `fmap` holds every index, so every class is written
    have hHN := hH (by omega)
    have surj : ∀ a < N, ∃ i < N, p[i]! = a := fun a ha => by
      obtain ⟨i, hi, h'⟩ := hg.perm.surj a (by omega)
      exact ⟨i, by omega, h'⟩
    by_cases e : x + H < N
    · obtain ⟨i, hi, h'⟩ := surj (x + H) e
      exact ⟨i, hi, by rw [h']; unfold back; rw [ite_eq_right (by omega)]; omega⟩
    · obtain ⟨i, hi, h'⟩ := surj (x + H - N) (by omega)
      exact ⟨i, hi, by rw [h']; unfold back; rw [ite_eq_left (by omega)]; omega⟩
  have hsz : heads.size = N := hg.size_heads.trans hw
  have h0 : 0 < N → heads[0]! = true := fun h' =>
    (hg.heads_iff 0 (by omega)).2 (Or.inl rfl)
  obtain ⟨M2, fb2, hb2, T2, p2, nh2, nd, g2, hnd, S2, hT2, G2, hf2, hsh2, R2⟩ := loop_buckets
    (v := v) (i25 := .mem be 0) (h := H) A hr hspec he heads N 0 0 M1 fb hb T p heads (by omega)
    (by omega) (by omega) S1 hT G hf hsh hsz (fun _ _ _ => rfl) h0
  have hround : Groups.round N H heads p = (p2, nh2, nd) := by
    unfold Groups.round
    dsimp only
    rw [groups_eq_gloop, g2]
  rw [hround]
  refine ⟨M2, fb2, eb1, hb2, T2, S2, hT2, G2, hf2, hsh2, hnd, he.dfn,
    (Reach.head (M' := M) (l' := .bb160 (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v
      (.mem (m.size + 1) 0) (.mem be 0) (BitVec.ofNat 32 H)) ?_ (Reach.head ?_ (R1.trans
      (R2.trans (Reach.one ?_))))).mono ?_⟩
  · simp only [step, bb155, run_bind, bits_simp, Bits.run_branch, c, Bool.false_eq_true, ↓reduceIte,
      run_pure]
  · simp only [step, bb160, run_pure, zero32]
  · simp only [step, bb322, run_bind, bits_simp, Bits.run_branch, c, Bool.false_eq_true, ↓reduceIte,
      run_pure]
  · unfold roundBlocks
    rw [show N + 2 = N + 1 + 1 by omega, Nat.add_mul (N + 1) 1]
    unfold bucketBlocks; omega

/-- **The doubling loop** (`blocksort.c:261-313`): `H` doubles and stays at most `N` at the head,
so at most `N + 1` rounds lead to `bb334`, with `fmap` as the Oracle's loop (`oloop`) leaves it. -/
theorem run_rounds (A : Args m bf be bh of oe oh N) (hr : StackRoom E m 2912)
    (hspec : fallbackQSort3.Spec E (E.call "fallbackQSort3")) (hv : v.toInt < 4)
    {w : ByteArray} (hw : w.size = N) :
    ∀ (n H : Nat) (M : Mem) (fb eb hb : Array Byte) (T : Nat → Option Bool) (p : Array Nat)
      (heads : Array Bool), N - H ≤ n → St E m bf be bh of oe oh M fb eb hb F C →
      Marks hb ((N + 63) / 32 + 1) T → Good T N →
      Radix.Good w H p heads → Idx fb N p → Shows T N heads →
      1 ≤ H → (0 < N → H ≤ N) → H ≤ N + 1 →
      ∃ M' fb' eb' hb', St E m bf be bh of oe oh M' fb' eb' hb' F C ∧
        Idx fb' N (oloop N (p, heads, H)).1 ∧ (∀ j < N, Def eb' N j) ∧
        Reach E ((n + 1) * (roundBlocks N + 1))
          (.bb155 (BitVec.ofNat 32 H) (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v
            (.mem (m.size + 1) 0) (.mem be 0)) M
          (.bb334 (.mem bf 0) (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) (.mem be 0)) M' := by
  have hN := A.N_lt
  intro n
  induction n with
  | zero =>
    intro H M fb eb hb T p heads hn S hT G hg hf hsh hH1 hH hH2
    obtain ⟨M1, fb1, eb1, hb1, T1, S1, hT1, G1, hf1, hsh1, hnd, he1, R1⟩ :=
      run_round A hr hspec hv S hT G hw hg hf hsh hH1 hH
    have mu := run_mul_ofNat32 H 2 M1 (by omega) (by omega) (by omega)
    have c := slt_ofNat32 N (H * 2) (by omega) (by omega)
    have h1 : N < H * 2 := by omega
    simp only [h1, decide_true] at c
    refine ⟨M1, fb1, eb1, hb1, S1, ?_, he1, (R1.trans (Reach.one ?_)).mono (by omega)⟩
    · rw [oloop_step]
      simp only [h1, true_or, ↓reduceIte]
      exact hf1
    · have two : (2 : BitVec 32) = BitVec.ofNat 32 2 := rfl
      simp only [step, bb327, run_bind, bits_simp, two, mu, c, Bits.run_select_bits,
        Bits.run_branch, ↓reduceIte, run_pure]
  | succ n ih =>
    intro H M fb eb hb T p heads hn S hT G hg hf hsh hH1 hH hH2
    obtain ⟨M1, fb1, eb1, hb1, T1, S1, hT1, G1, hf1, hsh1, hnd, he1, R1⟩ :=
      run_round A hr hspec hv S hT G hw hg hf hsh hH1 hH
    have mu := run_mul_ofNat32 H 2 M1 (by omega) (by omega) (by omega)
    have c := slt_ofNat32 N (H * 2) (by omega) (by omega)
    have two : (2 : BitVec 32) = BitVec.ofNat 32 2 := rfl
    have hB : (n + 1 + 1) * (roundBlocks N + 1) =
        (n + 1) * (roundBlocks N + 1) + (roundBlocks N + 1) := by ring
    rw [oloop_step]
    dsimp only
    by_cases h1 : N < H * 2
    · simp only [h1, decide_true] at c
      simp only [h1, true_or, ↓reduceIte]
      refine ⟨M1, fb1, eb1, hb1, S1, hf1, he1, (R1.trans (Reach.one ?_)).mono
        (by rw [hB]; exact Nat.le_add_left _ _)⟩
      simp only [step, bb327, run_bind, bits_simp, two, mu, c, Bits.run_select_bits,
        Bits.run_branch, ↓reduceIte, run_pure]
    · simp only [h1, decide_false] at c
      simp only [h1, false_or]
      have h2 : (BitVec.ofNat 32 (Groups.round N H heads p).2.2 == (0 : BitVec 32)) =
          decide ((Groups.round N H heads p).2.2 = 0) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
        constructor
        · intro h'
          have := congrArg BitVec.toNat h'
          rwa [toNat_ofNat32 _ (by omega)] at this
        · intro h'
          rw [h']
          rfl
      by_cases h3 : (Groups.round N H heads p).2.2 = 0
      · simp only [h3, decide_true] at h2
        simp only [h3, ↓reduceIte]
        refine ⟨M1, fb1, eb1, hb1, S1, hf1, he1, (R1.trans (Reach.one ?_)).mono
          (by rw [hB]; exact Nat.le_add_left _ _)⟩
        rw [h3]
        simp only [step, bb327, run_bind, bits_simp, two, mu, c, h2, Bits.run_select_bits,
          Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]
      · simp only [h3, decide_false] at h2
        simp only [h3, ↓reduceIte]
        have hg1 : Radix.Good w (H * 2) (Groups.round N H heads p).1
            (Groups.round N H heads p).2.1 := by
          have := (round_spec w H p heads hg (by have := hH (by omega); omega)).1
          rwa [hw, show H + H = H * 2 by omega] at this
        obtain ⟨M2, fb2, eb2, hb2, r1, r2, r3, R2⟩ := ih (H * 2) M1 fb1 eb1 hb1 T1 _ _ (by omega)
          S1 hT1 G1 hg1 hf1 hsh1 (by omega) (by omega) (by omega)
        refine ⟨M2, fb2, eb2, hb2, r1, r2, r3, (R1.trans (Reach.head ?_ R2)).mono
          (by rw [hB]; omega)⟩
        simp only [step, bb327, run_bind, bits_simp, two, mu, c, h2, Bits.run_select_bits,
          Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]

end

end Bzip2.Bridge.Fn.fallbackSort
