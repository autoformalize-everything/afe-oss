import fn.mainSort.BucketsBudget
import fn.mainSort.BucketsQuad
import fn.mainSort.Radix

/-!
# The main bucket loop: one trip, and all 256

`trip` is one trip of the main loop of `mainSort` (`blocksort.c:868-1005`): from `LoopAt i` the
function reaches `LoopAt (i + 1)`, or returns with the budget below 0 where the Oracle's loop ends
with `none`. `trips` is every trip from `i` on, and `main_loop` the loop from its start to the
function's return.

`LoopAt` does not say that the quadrant values are below `2 ^ 16`, which `mainQSort3` needs: they
are the `UInt16`s memory holds. `QuadLt` says it, `trip` keeps it, and it holds at the start,
where the values are 0 (`quadLt_init`).
-/

namespace Bzip2.Bridge.Fn.mainSort

open Bzip2.Bridge
open Bzip2.Proofs.Compress.MainSort
open Bzip2.Proofs.Compress.MainSort.Basic
open Bzip2.Proofs.Compress.MainSort.Buckets
open Bzip2.Proofs.Compress.MainSort.Sort (idx_lt idx_div idx_mod)
open Bzip2.Proofs.Compress.Fallback.Marks (isPerm_of_toList_perm)

section

variable {E : Env} {m : Mem} {A : Args} {O : Objs} {w : ByteArray} {wf : Nat}

theorem quadLt_init (w : ByteArray) (b : Int) : QuadLt w (initState w b).2.1 := by
  intro i hi
  show (Array.replicate (w.size + 34) 0)[i]! < _
  rw [Bzip2.Proofs.Huffman.Loops.getElem!_replicate]
  split_ifs
  decide

/-- The budget is an `Int32` (`blocksort.c:1063-1066`). -/
theorem budget_lt (hn : w.size ≤ 900000) :
    (w.size : Int) * (Bzip2.Oracle.Compress.MainSort.budgetPerByte wf : Int) < 2 ^ 31 := by
  have h1 : Bzip2.Oracle.Compress.MainSort.budgetPerByte wf ≤ 33 := by
    unfold Bzip2.Oracle.Compress.MainSort.budgetPerByte
    omega
  have := Nat.mul_le_mul hn h1
  exact_mod_cast (show w.size * Bzip2.Oracle.Compress.MainSort.budgetPerByte wf < 2 ^ 31 by omega)

/-- What a run of the main loop from `mm` at the trip `i` ends in when the budget is used up: the
Oracle's loop ends with `none`, its budget is negative, memory is its state, and the function is
at its return (`blocksort.c:902`). -/
def Spent (E : Env) (m : Mem) (A : Args) (O : Objs) (w : ByteArray) (l0 : Label) (mm : Mem)
    (s' : Model.MainState) : Prop :=
  s'.1 = some none ∧ s'.2.2.2.2.2 < 0 ∧ -2 ^ 31 ≤ s'.2.2.2.2.2 ∧ s'.2.2.1.size = w.size ∧
    ∃ X dead, DeadStack dead ∧ Left O w A s' X ∧ Reach E l0 mm .bb608 (MM E m A X dead)

/-- **One trip of the main loop** (`blocksort.c:868-1005`). -/
theorem trip (h : Hyps E m A O w wf) (hcal : Callee E m A)
    (verb : BitVec 32) (hv : verb.toInt < 4) {i q : Nat} (hi : i < 256) {s : Model.MainState}
    {mm : Mem} (hat : LoopAt E m A O w wf i q s mm) (hql : QuadLt w s.2.1) :
    (∃ s' q' mm', body w i s = .yield s' ∧ LoopAt E m A O w wf (i + 1) q' s' mm' ∧
      QuadLt w s'.2.1 ∧
      Reach E (headLabel m A w verb i q) mm (headLabel m A w verb (i + 1) q') mm') ∨
    (∃ s', body w i s = .done s' ∧ Spent E m A O w (headLabel m A w verb i q) mm s') := by
  have hn := h.n_ge
  have hn' := h.n_le
  have hw : 0 < w.size := by omega
  have hc := hat.counts
  have hinv := hat.inv
  have hiso := isPerm_of_toList_perm hat.orderPerm.1 hat.orderPerm.2
  have hss : (order w)[i]! < 256 := hiso.1 i hi
  have hnd := bucket_selected_not_done E m mm A O w wf i q s hat hi
  have hsel := bucket_loop_selects E m mm A O w wf i q s verb h hat hi
  have hq_le := hat.q_le
  have hiw : i * w.size ≤ 255 * 900000 := Nat.mul_le_mul (by omega) hn'
  have hb1 : s.2.2.2.2.2 < 2 ^ 31 := lt_of_le_of_lt hat.budget_le (budget_lt hn')
  -- the sorted small buckets
  have hsd0 : ∀ j, j < 256 → s.2.2.2.2.1[(order w)[i]! * 256 + j]! = true →
      SortedIn w s.2.2.1 (Model.counts w)[(order w)[i]! * 256 + j]!
        (Model.counts w)[(order w)[i]! * 256 + j + 1]! := by
    intro j hj hd
    have hx := (hinv.small _ (idx_lt hss hj)).1 hd
    rw [idx_div hj, idx_mod hj, hnd] at hx
    exact hinv.colSorted _ j hss hj (hx.resolve_left (by simp))
  have hst := Sort.step1_spec Quick.quickSort_spec hn hn'
    (Radix.ext_extend w (by omega)) hinv.quad hc
    hinv.keySorted hss hinv.smallSize hinv.budget hsd0
  have hms := Sort.main_step Quick.quickSort_spec Step2.step2_spec hn hn'
    (Radix.ext_extend w (by omega)) hc hat.orderPerm hi hinv
  obtain ⟨X, dead, rfl, hd, H⟩ := hat.memory
  have horc := hat.oracle
  have hble := hat.budget_le
  have hex := hinv.exit
  have hquad := hinv.quad
  have hks := hinv.keySorted
  have hbig := hinv.bigSize
  have hsml := hinv.smallSize
  have hb0 := hinv.budget
  have hperm := hat.orderPerm
  clear hat hinv
  obtain ⟨sx, quad, p, bd, sd, b⟩ := s
  dsimp only at *
  subst hex
  have hrun := step1_run h hcal (quick_budget hn') hc verb hv hquad hql hks hsml hb0 hb1 i q
    (order w)[i]! hss (by omega) hd H hsel
  have hroll : ∀ s', body w i (none, quad, p, bd, sd, b) = .yield s' →
      rest w (i + 1) s' = rest w 0 (initState w
        ((w.size : Int) * (Bzip2.Oracle.Compress.MainSort.budgetPerByte wf : Int))) :=
    fun s' hs' => (rest_yield hi hs').symm.trans horc
  unfold body Model.mainBody at hroll ⊢
  unfold Model.mainBody at hms
  dsimp only at hms hroll ⊢
  generalize Model.step1 (Model.extend w) quad (Model.counts w) w.size (order w)[i]! p sd b = r1
    at hst hms hrun hroll ⊢
  obtain ⟨r1x, p1, sd1, b1⟩ := r1
  rcases hrun with hS | ⟨g1, g2, gb, gp, X1, dead1, g3, g4, g5⟩
  · refine Or.inl ?_
    obtain ⟨e1, hp1, hsd1, hbb, hbl, X1, dead1, ns, hd1, H1, hns, R1⟩ := hS
    dsimp only at e1 hp1 hsd1 hbb hbl H1
    subst e1
    have hsm : ∀ j, j < 256 → j ≠ (order w)[i]! →
        SortedIn w p1 (Model.counts w)[(order w)[i]! * 256 + j]!
          (Model.counts w)[(order w)[i]! * 256 + j + 1]! := by
      rcases hst with h1 | ⟨_, _, h1⟩
      · exact fun j hj hne => h1.sorted j hj hne
      · exact absurd h1 (by simp)
    obtain ⟨X2, H2, R2⟩ := step2_run h hc verb hbig (dead := dead1) H1 hp1 i ns (order w)[i]! hss
      hnd hsm
    have hbody : ∃ s', (Break.runK (none : Option (Option (Array Nat)))
        (fun _ => if i < 255 then
          (pure (ForInStep.yield (none, Model.step3 (Model.counts w)
            (Model.step2 w w.size (Model.counts w) bd (order w)[i]! p1) quad w.size (order w)[i]!,
            Model.step2 w w.size (Model.counts w) bd (order w)[i]! p1,
            bd.set! (order w)[i]! true, Model.markSmall sd1 (order w)[i]!, b1)) :
              Id (ForInStep Model.MainState))
        else pure (ForInStep.yield (none, quad,
            Model.step2 w w.size (Model.counts w) bd (order w)[i]! p1,
            bd.set! (order w)[i]! true, Model.markSmall sd1 (order w)[i]!, b1)))
        (fun r => pure (ForInStep.done (some r, quad, p1, bd, sd1, b1)))) = .yield s' ∧
        s' = (none, if i < 255 then Model.step3 (Model.counts w)
            (Model.step2 w w.size (Model.counts w) bd (order w)[i]! p1) quad w.size (order w)[i]!
              else quad,
            Model.step2 w w.size (Model.counts w) bd (order w)[i]! p1,
            bd.set! (order w)[i]! true, Model.markSmall sd1 (order w)[i]!, b1) := by
      refine ⟨_, ?_, rfl⟩
      simp only [Break.runK]
      split_ifs <;> rfl
    obtain ⟨s', hs', he⟩ := hbody
    rcases hms with ⟨s2, hs2, hI2⟩ | ⟨s2, hs2, -⟩
    swap
    · exact absurd (hs'.symm.trans hs2) (by intro h; cases h)
    obtain rfl : s' = s2 := by
      have := hs'.symm.trans hs2
      injection this
    have hks2 : KeySorted w (Model.step2 w w.size (Model.counts w) bd (order w)[i]! p1) := by
      have := hI2.keySorted
      rw [he] at this
      exact this
    obtain ⟨X3, H3, R3⟩ := step3_run h hc verb hks2 hquad.1 hbig hsd1 (dead := dead1) H2 i ns
      (order w)[i]! hi hss
    refine ⟨s', ns, _, hs', ⟨⟨X3, dead1, rfl, hd1, by rw [he]; exact H3⟩,
      hroll s' hs', hI2, hperm, hc, by omega, ?_, ?_⟩, ?_,
      R1.trans (R2.trans R3)⟩
    · have := counts_le hc (show (order w)[i]! * 256 + 256 ≤ 65536 by omega)
      have e : (i + 1) * w.size = i * w.size + w.size := Nat.succ_mul i w.size
      generalize i * w.size = iw at *
      omega
    · rw [he]
      exact Int.le_trans hbl hble
    · rw [he]
      dsimp only
      split_ifs
      · exact quadLt_step3 hc hn' hks2 hss hquad.1 hql
      · exact hql
  · dsimp only at g1 g2 gb gp g4
    subst g1
    exact Or.inr ⟨_, rfl, rfl, g2, gb, gp, X1, dead1, g3, g4, g5⟩

/-- **The trips from `i` on**: the function runs through the Oracle's loop to the head of the loop
with `i = 256`, or returns where the Oracle's loop ends with `none`. -/
theorem trips (h : Hyps E m A O w wf) (hcal : Callee E m A)
    (verb : BitVec 32) (hv : verb.toInt < 4) :
    ∀ (r i q : Nat) (s : Model.MainState) (mm : Mem), i + r = 256 →
      LoopAt E m A O w wf i q s mm → QuadLt w s.2.1 →
      (∃ q' mm', LoopAt E m A O w wf 256 q' (rest w i s) mm' ∧
        Reach E (headLabel m A w verb i q) mm (headLabel m A w verb 256 q') mm') ∨
      Spent E m A O w (headLabel m A w verb i q) mm (rest w i s) := by
  intro r
  induction r with
  | zero =>
    intro i q s mm hi hat _
    obtain rfl : i = 256 := by omega
    rw [rest_end]
    exact Or.inl ⟨q, mm, hat, Reach.refl _ _ _⟩
  | succ r ih =>
    intro i q s mm hi hat hql
    rcases trip h hcal verb hv (show i < 256 by omega) hat hql with
      ⟨s', q', mm', hb, hat', hql', R⟩ | ⟨s', hb, hS⟩
    · rw [rest_yield (by omega) hb]
      rcases ih (i + 1) q' s' mm' (by omega) hat' hql' with ⟨q2, mm2, h2, R2⟩ |
        ⟨g1, g2, gb, gp, X, d, g3, g4, g5⟩
      · exact Or.inl ⟨q2, mm2, h2, R.trans R2⟩
      · exact Or.inr ⟨g1, g2, gb, gp, X, d, g3, g4, R.trans g5⟩
    · rw [rest_done (by omega) hb]
      exact Or.inr hS

/-- The state in which the Oracle's loop over the big buckets ends. -/
def final (w : ByteArray) (wf : Nat) : Model.MainState :=
  rest w 0 (initState w
    ((w.size : Int) * (Bzip2.Oracle.Compress.MainSort.budgetPerByte wf : Int)))

/-- What the return of `mainSort` leaves, with `r` the Oracle's result: memory holds the state
`final` in which the Oracle's loop ends. If `r` is a rotation map, that is what `ptr` holds and the
budget is not negative; if it is `none`, the budget is negative (`blocksort.c:1075`). -/
structure Ends (O : Objs) (w : ByteArray) (A : Args) (wf : Nat) (r : Option (Array Nat))
    (X : Bytes) : Prop where
  left : Left O w A (final w wf) X
  size : (final w wf).2.2.1.size = w.size
  budget_ge : -2 ^ 31 ≤ (final w wf).2.2.2.2.2
  budget_lt : (final w wf).2.2.2.2.2 < 2 ^ 31
  result : (r = some (final w wf).2.2.1 ∧ 0 ≤ (final w wf).2.2.2.2.2) ∨
    (r = none ∧ (final w wf).2.2.2.2.2 < 0)

/-- **The main loop of `mainSort`** (`blocksort.c:868-1010`): from the start of the loop, the
function reaches its return, and leaves what the Oracle's `sort?` returns. -/
theorem main_loop (h : Hyps E m A O w wf) (hcal : Callee E m A)
    (verb : BitVec 32) (hv : verb.toInt < 4) {q : Nat} {mm : Mem}
    (hat : LoopAt E m A O w wf 0 q (initState w
      ((w.size : Int) * (Bzip2.Oracle.Compress.MainSort.budgetPerByte wf : Int))) mm) :
    ∃ X dead, DeadStack dead ∧
      Ends O w A wf (Bzip2.Oracle.Compress.MainSort.sort? w wf) X ∧
      Reach E (headLabel m A w verb 0 q) mm .bb608 (MM E m A X dead) := by
  have hn := h.n_ge
  have hlt := budget_lt (wf := wf) h.n_le
  rw [sort?_eq_rest w wf (by omega)]
  have he : rest w 0 (initState w
      ((w.size : Int) * (Bzip2.Oracle.Compress.MainSort.budgetPerByte wf : Int))) = final w wf :=
    rfl
  rcases trips h hcal verb hv 256 0 q _ mm rfl hat (quadLt_init w _) with
    ⟨q', mm', h2, R⟩ | ⟨g1, g2, gb, gp, X, dead, g3, g4, g5⟩
  · obtain ⟨X, dead, rfl, hd, H⟩ := h2.memory
    have hx := h2.inv.exit
    have hb := h2.inv.budget
    have hp := h2.inv.keySorted.1
    have hbl := h2.budget_le
    rw [he] at hx hb hp hbl H ⊢
    refine ⟨X, dead, hd, ⟨?_, hp, by omega, by omega, Or.inl ⟨?_, hb⟩⟩,
      R.trans (bucket_loop_finishes E m _ A w verb q' hv)⟩
    · exact { H with
        budget := by
          rw [ofInt_toNat hb]
          exact H.budget }
    · unfold result
      rw [hx]
  · rw [he] at g1 g2 gb gp g4 ⊢
    refine ⟨X, dead, g3, ⟨g4, gp, gb, by omega, Or.inr ⟨?_, g2⟩⟩, g5⟩
    unfold result
    rw [g1]

end

end Bzip2.Bridge.Fn.mainSort
