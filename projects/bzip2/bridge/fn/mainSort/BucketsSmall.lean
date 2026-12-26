import fn.mainSort.BucketsCall

/-!
# The main bucket loop: step 1, the small buckets `[ss, j]`

`step1_run`: from the head of the loop over `j` (`blocksort.c:886`) the function sorts each small
bucket `[ss, j]`, `j ≠ ss`, that is not marked and has two places or more, and marks it, as the
Oracle's `Model.step1` does. It reaches `j = 256` with the Oracle's state in memory, or, when a
sort leaves the budget negative, the return block (`blocksort.c:902`), and then the Oracle's step
has its early exit.
-/

namespace Bzip2.Bridge.Fn.mainSort

open Bzip2.Bridge
open Bzip2.Proofs.Compress.MainSort
open Bzip2.Proofs.Compress.MainSort.Basic
open Bzip2.Proofs.Compress.MainSort.Buckets
open Bzip2.Proofs.Compress.MainSort.Sort (range_facts outside_of_or idx_lt)
open private quickSort from Bzip2.Oracle.Compress.MainSort

/-- The arguments every block of the main loop has, in their order. -/
abbrev lab {α : Type} (f : Ptr → Ptr → Ptr → Ptr → Bits 32 → Bits 32 → Ptr → Ptr → Ptr → Ptr →
    Ptr → α) (m : Mem) (A : Args) (w : ByteArray) (verb : BitVec 32) : α :=
  f (.mem A.pb 0) (.mem A.bb 0) (.mem A.bb (A.qo : Int)) (.mem A.fb 0)
    (BitVec.ofNat 32 w.size) verb (.mem A.kb 0) (.mem m.size 0) (.mem (m.size + 1) 0)
    (.mem (m.size + 2) 0) (.mem (m.size + 3) 0)

/-- **The budget `mainQSort3` leaves is an `Int32`** when it is called with one that is not
negative, on the places of a small bucket. -/
def QuickBudget (w : ByteArray) : Prop :=
  ∀ (q p : Array Nat) (lo hi : Nat) (b : Int), QuadOk w q → p.size = w.size → lo ≤ hi →
    hi < p.size → Agree w p lo (hi + 1) 2 → 0 ≤ b →
    -2 ^ 31 ≤ (quickSort p (Model.extend w) q w.size lo hi 2 b).2

section

variable {E : Env} {m : Mem} {A : Args} {O : Objs} {w : ByteArray} {wf : Nat}

theorem count_lt_mark (h : Hyps E m A O w wf) (hc : Counts w (Model.counts w)) {k : Nat}
    (hk : k ≤ 65536) : (Model.counts w)[k]! < 2097152 := by
  have := counts_le hc hk
  have := h.n_le
  omega

/-- `ftab[sb] |= SETMASK; j++` (`blocksort.c:905`). -/
theorem mark_small (h : Hyps E m A O w wf) (hc : Counts w (Model.counts w)) (verb : BitVec 32)
    {x : Option (Option (Array Nat))} {q p : Array Nat} {bd sd : Array Bool} {b : Int}
    {X : Bytes} {dead : Mem} (H : Holds O w A (x, q, p, bd, sd, b) X) (hsd : sd.size = 65536)
    (i ns ss j : Nat) (hss : ss < 256) (hj : j < 256) :
    ∃ X', Holds O w A (x, q, p, bd, sd.set! (ss * 256 + j) true, b) X' ∧
      Reach E (lab (Label.bb403 (BitVec.ofNat 32 ns)) m A w verb (BitVec.ofNat 32 i)
          (BitVec.ofNat 32 ss) (BitVec.ofNat 32 j) (BitVec.ofNat 32 (ss * 256 + j)))
        (MM E m A X dead)
        (smallBucketAt m A w verb i ns ss (j + 1)) (MM E m A X' dead) := by
  have hk : ss * 256 + j < 65536 := idx_lt hss hj
  generalize ss * 256 + j = k at hk
  have hF := (hasMM h X dead).2.2.1
  have hs := H.sizeF
  refine ⟨_, H.setF hsd hk, Reach.head (l' := lab (Label.bb409 (BitVec.ofNat 32 ns)) m A w verb
    (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss) (BitVec.ofNat 32 j)) (m2 := MM E m A
      { X with F := wr 32 X.F 0 k ((Model.counts w)[k]! + 2097152) } dead) ?_
    (Reach.one ?_)⟩
  rotate_right
  · change (bb409 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
    simp only [bb409, run_bind, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
      run_addN j 1 (by omega), Bits.phi_ofBitVec, run_pure, smallBucketAt]
  · change (bb403 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
    simp only [bb403, run_bind, run_index_sext k (by omega), gep4 hF k (by omega),
      load4 hF (H.cellF (show k < 65537 by omega)) (by omega), Bits.or_ofBitVec,
      set_mark _ (count_lt_mark h hc (show k ≤ 65536 by omega)), store4 hF k _ (by omega),
      MM_F h, Bits.phi_ofBitVec, run_pure]

/-- `lo` and `hi = ftab[sb + 1] - 1`, compared as `Int32`s (`blocksort.c:890-892`). -/
theorem range_slt (c0 c1 : Nat) (h0 : c0 < 2 ^ 31) (h1 : c1 < 2 ^ 31) :
    BitVec.slt (BitVec.ofNat 32 c0) (BitVec.ofNat 32 c1 - 1) =
      decide ((c0 : Int) < (c1 : Int) - 1) := by
  have e : BitVec.ofNat 32 c1 - 1 = BitVec.ofInt 32 ((c1 : Int) - 1) := by
    rw [← ofInt32_sub _ _ (by omega) (by omega) (by omega) (by omega), BitVec.ofInt_natCast]
    rfl
  rw [e, ← BitVec.ofInt_natCast (n := c0), slt_ofInt32 _ _ (by omega) (by omega) (by omega)
    (by omega)]

/-- The call of `mainQSort3` and what follows it (`blocksort.c:897-902`). -/
theorem sort_block (h : Hyps E m A O w wf) (hcal : Callee E m A) (verb : BitVec 32)
    {q p : Array Nat} {bd sd : Array Bool} {b : Int} {X : Bytes} {dead : Mem}
    (H : Holds O w A (none, q, p, bd, sd, b) X) (hd : DeadStack dead) (hq : QuadOk w q)
    (hql : QuadLt w q) (hp : KeySorted w p) (hb0 : 0 ≤ b) (hb : b < 2 ^ 31) {lo hi : Nat}
    (hlo : lo ≤ hi) (hhi : hi < w.size) (hag : Agree w p lo (hi + 1) 2)
    (hge : -2 ^ 31 ≤ (quickSort p (Model.extend w) q w.size lo hi 2 b).2)
    (hle : (quickSort p (Model.extend w) q w.size lo hi 2 b).2 ≤ b)
    (i ns ss j k : Nat) (hns : ns + (hi - lo + 1) < 2 ^ 31) :
    ∃ X' dead', DeadStack dead' ∧
      Left O w A (none, q, (quickSort p (Model.extend w) q w.size lo hi 2 b).1, bd, sd,
        (quickSort p (Model.extend w) q w.size lo hi 2 b).2) X' ∧
      Reach E (lab Label.bb394 m A w verb (BitVec.ofNat 32 i)
          (BitVec.ofNat 32 ss) (BitVec.ofNat 32 j) (BitVec.ofNat 32 ns) (BitVec.ofNat 32 k)
          (BitVec.ofNat 32 lo) (BitVec.ofNat 32 hi)) (MM E m A X dead)
        (if (quickSort p (Model.extend w) q w.size lo hi 2 b).2 < 0 then .bb608 else
          lab (Label.bb403 (BitVec.ofNat 32 (ns + (hi - lo + 1)))) m A w verb (BitVec.ofNat 32 i)
            (BitVec.ofNat 32 ss) (BitVec.ofNat 32 j) (BitVec.ofNat 32 k)) (MM E m A X' dead') := by
  have hn' := h.n_le
  obtain ⟨X', dead', hd', hrun, HL⟩ := sort_call h hcal H hd hq hql hp hb0 hb hlo hhi hag hge
  generalize quickSort p (Model.extend w) q w.size lo hi 2 b = r at *
  refine ⟨X', dead', hd', HL, Reach.one ?_ (by split_ifs <;> rank_lt)⟩
  have hB := (hasMM h X' dead').2.2.2.1
  have hBs : X'.B.size = O.budget.bytes.size := HL.budget_outside.1
  have hbsz := h.budget_size
  have hl : (load 32 (.mem A.kb 0) 4).run (MM E m A X' dead') =
      .ok (Bits.ofBitVec (BitVec.ofInt 32 r.2), MM E m A X' dead') := by
    have hc : Cell 32 X'.B 0 0 (u32 r.2) := by
      unfold Cell
      rw [ofNat_u32]
      exact HL.budget
    have := load4 hB hc (by omega)
    rwa [ofNat_u32] at this
  have hs0 : BitVec.slt (BitVec.ofInt 32 r.2) (0 : BitVec 32) = decide (r.2 < 0) := by
    rw [show (0 : BitVec 32) = BitVec.ofInt 32 0 from rfl]
    exact slt_ofInt32 _ _ (by omega) (by omega) (by omega) (by omega)
  change (bb394 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
  simp only [bb394, run_bind, hrun, run_subN hi lo hlo (by omega),
    show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, run_addN (hi - lo) 1 (by omega),
    run_addN ns (hi - lo + 1) hns, hl, Bits.slt_ofBitVec, hs0, Bits.run_branch,
    decide_eq_true_eq]
  split <;> rfl

/-- What step 1 has done before the small bucket `[ss, j]`, from the label `l0` in `mm0`. -/
structure Small (E : Env) (m : Mem) (A : Args) (O : Objs) (w : ByteArray) (verb : BitVec 32)
    (i q0 ss : Nat) (quad : Array Nat) (bd : Array Bool) (b0 : Int) (l0 : Label) (mm0 : Mem)
    (j : Nat) (s : Model.Step1State) : Prop where
  exit : s.1 = none
  keySorted : KeySorted w s.2.1
  sdSize : s.2.2.1.size = 65536
  budget : 0 ≤ s.2.2.2
  budget_le : s.2.2.2 ≤ b0
  run : ∃ X dead ns, DeadStack dead ∧ Holds O w A (none, quad, s.2.1, bd, s.2.2.1, s.2.2.2) X ∧
    ns + (Model.counts w)[ss * 256]! ≤ q0 + (Model.counts w)[ss * 256 + j]! ∧
    Reach E l0 mm0 (smallBucketAt m A w verb i ns ss j) (MM E m A X dead)

/-- Step 1 has returned from the function: the budget is a negative `Int32`. The rotation map has
its `n` entries, only partly sorted. -/
def Gone (E : Env) (m : Mem) (A : Args) (O : Objs) (w : ByteArray) (quad : Array Nat)
    (bd : Array Bool) (l0 : Label) (mm0 : Mem) (s : Model.Step1State) : Prop :=
  s.1 = some none ∧ s.2.2.2 < 0 ∧ -2 ^ 31 ≤ s.2.2.2 ∧ s.2.1.size = w.size ∧
    ∃ X dead, DeadStack dead ∧
    Left O w A (some none, quad, s.2.1, bd, s.2.2.1, s.2.2.2) X ∧
    Reach E l0 mm0 .bb608 (MM E m A X dead)

set_option maxRecDepth 4096 in
/-- **Step 1 of a trip** (`blocksort.c:886-907`). -/
theorem step1_run (h : Hyps E m A O w wf) (hcal : Callee E m A) (hQB : QuickBudget w)
    (hc : Counts w (Model.counts w)) (verb : BitVec 32) (hv : verb.toInt < 4)
    {quad p0 : Array Nat} {bd sd0 : Array Bool} {b0 : Int} (hq : QuadOk w quad)
    (hql : QuadLt w quad) (hp0 : KeySorted w p0) (hsd0 : sd0.size = 65536) (hb0 : 0 ≤ b0)
    (hb1 : b0 < 2 ^ 31) (i q0 ss : Nat) (hss : ss < 256) (hq0 : q0 + w.size < 2 ^ 31)
    {X0 : Bytes} {dead0 : Mem} (hd0 : DeadStack dead0)
    (H0 : Holds O w A (none, quad, p0, bd, sd0, b0) X0) {l0 : Label} {mm0 : Mem}
    (r0 : Reach E l0 mm0 (smallBucketAt m A w verb i q0 ss 0) (MM E m A X0 dead0)) :
    Small E m A O w verb i q0 ss quad bd b0 l0 mm0 256
        (Model.step1 (Model.extend w) quad (Model.counts w) w.size ss p0 sd0 b0) ∨
      Gone E m A O w quad bd l0 mm0
        (Model.step1 (Model.extend w) quad (Model.counts w) w.size ss p0 sd0 b0) := by
  have hn := h.n_ge
  have hn' := h.n_le
  unfold Model.step1
  refine (Gt.forIn_range_exit _ (Small E m A O w verb i q0 ss quad bd b0 l0 mm0)
    (fun _ s => Gone E m A O w quad bd l0 mm0 s) 256 (fun j s hj hS => ?_) _ ?_).imp id
      fun ⟨_, _, hG⟩ => hG
  rotate_left
  · exact ⟨rfl, hp0, hsd0, hb0, Int.le_refl _, X0, dead0, q0, hd0, H0, Nat.le_refl _, r0⟩
  obtain ⟨sx, p, sd, b⟩ := s
  obtain ⟨hx, hp, hsd, hb, hbl, X, dead, ns, hd, H, hns, R⟩ := hS
  dsimp only at hx hp hsd hb hbl H hns R ⊢
  subst hx
  have hidx := idx_lt hss hj
  have hle : (Model.counts w)[ss * 256 + j + 1]! ≤ w.size := counts_le hc hidx
  have hmono : (Model.counts w)[ss * 256 + j]! ≤ (Model.counts w)[ss * 256 + j + 1]! :=
    counts_mono hc (Nat.le_add_right _ 1) hidx
  by_cases hjs : j = ss
  · rw [ite_eq_right (by simp [hjs])]
    refine Or.inl ⟨_, rfl, rfl, hp, hsd, hb, hbl, X, dead, ns, hd, H,
      Nat.le_trans hns (Nat.add_le_add_left hmono _), R.trans ?_⟩
    subst hjs
    exact small_bucket_skips_diagonal E m _ A w verb i ns j hss
  rw [ite_eq_left (by simp [hjs])]
  have hF := (hasMM h X dead).2.2.1
  have hsz := H.sizeF
  have c0 := H.cellF (k := ss * 256 + j) (Nat.lt_succ_of_lt hidx)
  have c1 := H.cellF (k := ss * 256 + j + 1) (Nat.succ_lt_succ hidx)
  have l0' := count_lt_mark h hc (k := ss * 256 + j) (Nat.le_of_lt hidx)
  have l1' := count_lt_mark h hc (k := ss * 256 + j + 1) hidx
  have R1 := R.trans (small_bucket_non_diagonal E m _ A w verb i ns ss j hss hj hjs)
  cases hs : sd[ss * 256 + j]! with
  | true =>
    rw [ite_eq_right (by simp)]
    obtain ⟨X', H', R'⟩ := mark_small h hc verb (dead := dead) H hsd i ns ss j hss hj
    refine Or.inl ⟨_, rfl, rfl, hp, by simpa using hsd, hb, hbl, X', dead, ns, hd, H',
      Nat.le_trans hns (Nat.add_le_add_left hmono _), R1.trans (Reach.trans ?_ R')⟩
    refine bucket_ftab_marked E m _ A w verb i ns ss j _ hss hj X.F hF hsz c0 fun he => ?_
    have := bucket_mask_eq_flag _ l0' sd[ss * 256 + j]!
    rw [he, hs] at this
    exact absurd this (by decide)
  | false =>
    rw [ite_eq_left (by simp)]
    have R2 := R1.trans (bucket_ftab_unmarked E m _ A w verb i ns ss j _ hss hj X.F hF hsz c0 (by
      have := bucket_mask_eq_flag _ l0' sd[ss * 256 + j]!
      rw [hs] at this
      rw [hs]
      exact bne_eq_false_iff_eq.mp this))
    have hslt := range_slt (Model.counts w)[ss * 256 + j]! (Model.counts w)[ss * 256 + j + 1]!
      (by omega) (by omega)
    rw [← clear_mark _ l0' sd[ss * 256 + j]!, ← clear_mark _ l1' sd[ss * 256 + j + 1]!] at hslt
    by_cases hcnt : (Model.counts w)[ss * 256 + j + 1]! - 1 > (Model.counts w)[ss * 256 + j]!
    · rw [ite_eq_left hcnt]
      have R3 := R2.trans (bucket_range_enters_sort E m _ A w verb i ns ss j _ _ hss hj X.F hF hsz
        c0 c1 (by rw [hslt]; simp; omega))
      have R4 := R3.trans (bucket_sort_quiet E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ verb hv)
      obtain ⟨hlohi, hhin, e⟩ := range_facts hle hcnt
      have hag := agree_bucket hc hp hidx
      have hks := fun {p'} => keySorted_of_perm_outside (q := p') hc hp hidx
      have e1 : (BitVec.ofNat 32 ((Model.counts w)[ss * 256 + j + 1]! +
          if sd[ss * 256 + j + 1]! then 2097152 else 0) &&& BitVec.ofInt 32 (-2097153)) - 1 =
          BitVec.ofNat 32 ((Model.counts w)[ss * 256 + j + 1]! - 1) := by
        rw [clear_mark _ l1']
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show (1 : BitVec 32).toNat = 1 from rfl]
        omega
      rw [Bits.and_ofBitVec, clear_mark _ l0', e1] at R4
      obtain ⟨j', hj'⟩ : ∃ j', j' = j + 1 := ⟨_, rfl⟩
      have hj1 : (Model.counts w)[ss * 256 + j']! = (Model.counts w)[ss * 256 + j + 1]! := by
        rw [hj']
        rfl
      have hns' : ns + (Model.counts w)[ss * 256]! ≤ q0 + (Model.counts w)[ss * 256 + j]! := hns
      generalize (Model.counts w)[ss * 256 + j]! = lo at *
      generalize (Model.counts w)[ss * 256 + j + 1]! = hi1 at *
      rw [← e] at hag
      have hge := hQB quad p lo (hi1 - 1) b hq hp.1 hlohi (by rw [hp.1]; exact hhin) hag hb
      obtain ⟨hrsz, hrperm, hrout, hrb, -⟩ := Quick.quickSort_spec w (Model.extend w) quad p lo
        (hi1 - 1) 2 b hn (Radix.ext_extend w (by omega)) hq (by omega) hlohi
        (by rw [hp.1]; exact hhin) (by rw [hp.1]; exact hn') hag
      obtain ⟨X1, dead1, hd1, HL, R5⟩ := sort_block h hcal verb H hd hq hql hp hb (by omega) hlohi
        hhin hag hge hrb i ns ss j (ss * 256 + j) (by omega)
      have R6 := R4.trans R5
      generalize quickSort p (Model.extend w) quad w.size lo (hi1 - 1) 2 b = r at *
      by_cases hneg : r.2 < 0
      · rw [ite_eq_left hneg] at R6 ⊢
        exact Or.inr ⟨_, rfl, rfl, hneg, hge, hrsz.trans hp.1, X1, dead1, hd1, { HL with }, R6⟩
      · rw [ite_eq_right hneg] at R6 ⊢
        have hb' : 0 ≤ r.2 := Int.not_lt.mp hneg
        obtain ⟨X', H', R'⟩ := mark_small h hc verb (dead := dead1) (HL.holds hb') hsd i
          (ns + (hi1 - 1 - lo + 1)) ss j hss hj
        exact Or.inl ⟨_, rfl, rfl,
          hks hrperm fun x hx => hrout x (outside_of_or (by omega) hx),
          by simpa using hsd, hb', Int.le_trans hrb hbl, X', dead1, _, hd1, H',
          by rw [← hj', hj1]; omega, R6.trans R'⟩
    · rw [ite_eq_right hcnt]
      obtain ⟨X', H', R'⟩ := mark_small h hc verb (dead := dead) H hsd i ns ss j hss hj
      refine Or.inl ⟨_, rfl, rfl, hp, by simpa using hsd, hb, hbl, X', dead, ns, hd, H',
        Nat.le_trans hns (Nat.add_le_add_left hmono _), R2.trans (Reach.trans ?_ R')⟩
      exact bucket_range_skips_sort E m _ A w verb i ns ss j _ _ hss hj X.F hF hsz c0 c1
        (by rw [hslt]; simp; omega)

end

end Bzip2.Bridge.Fn.mainSort
