import fn.fallbackSort.Rebuild

/-!
# `fallbackSort` has no undefined behaviour and returns (`blocksort.c:211-329`)

`fallbackSort_run` chains the parts of the run, for `verb < 4`:
* `run_radix` (`Phase1.lean`): the radix sort, `blocksort.c:229-241`;
* `run_setup` (`Setup.lean`): the header bits and the sentinels, `blocksort.c:243-257`;
* `run_rounds` (`Loop.lean`): the doubling loop, `blocksort.c:261-313`, with `fallbackQSort3.Spec`
  for the calls at `blocksort.c:297`;
* `run_rebuild` (`Rebuild.lean`): the block written back, `blocksort.c:322-328`.

`Left` is what the caller finds afterwards. It does not say that `fmap` is sorted, nor that it is a
permutation, nor that the block is the one given: that is the functional statement (L2).
-/

namespace Bzip2.Bridge.Fn.fallbackSort

open Bzip2.Bridge
open fallbackQSort3 (arr arr_size)
open fallbackSimpleSort (fm lt_size_of_get?)

/-- What `fallbackSort` needs of the bytes it is given, beside `Args`: the first `N` bytes of
`eclass` (the block, read as `UChar`s) are defined, and the bytes of `bhtab` past its zeroed words
that the sentinels reach (`blocksort.c:254-257`; there are none if `N % 32 = 0`) are not a stored
pointer's. They may be undefined. -/
structure Input (oe oh : Obj) (N : Nat) : Prop where
  block : ∀ j < N, ∃ b, readBytes oe.bytes j 1 = [.val b]
  bhtab : ∀ x, 4 * (2 + N / 32) ≤ x → x < 4 * ((N + 63) / 32 + 1) → (oh.bytes[x]!).bits ≠ none

/-- The memory `m'` that `fallbackSort` leaves of `m`. The three arrays are the same objects with
other bytes, as many as before. Each of `fmap[0 .. N - 1]` is a defined value below `N`, and the
first `4 * N` bytes of `eclass` are defined, so the block written back is. Every other object of the
caller is as it was, and the same stack objects are live. -/
structure Left (m : Mem) (bf be bh : Nat) (of oe oh : Obj) (N : Nat) (m' : Mem) : Prop where
  fmap : ∃ fb, m'[bf]? = some { of with bytes := fb } ∧ fb.size = of.bytes.size ∧
    ∀ j < N, Def fb N j
  eclass : ∃ eb, m'[be]? = some { oe with bytes := eb } ∧ eb.size = oe.bytes.size ∧
    Bytes eb (4 * N)
  bhtab : ∃ hb, m'[bh]? = some { oh with bytes := hb } ∧ hb.size = oh.bytes.size
  other : ∀ k < m.size, k ≠ bf → k ≠ be → k ≠ bh → m'[k]? = m[k]?
  same : Mem.Same m m'

/-- The blocks a run on `N` bytes takes at most. -/
def blocks (N : Nat) : Nat :=
  radixBlocks N + (2 * N + 600) + (N + 1) * (roundBlocks N + 1) + (520 * N + 4) + 1

/-- Enough fuel for every `N < 2 ^ 30`. -/
def fuelBound : Nat := blocks (2 ^ 30)

theorem blocks_mono {a b : Nat} (h : a ≤ b) : blocks a ≤ blocks b := by
  have h1 : bucketBlocks a ≤ bucketBlocks b := by unfold bucketBlocks; omega
  have h2 : roundBlocks a ≤ roundBlocks b := Nat.mul_le_mul (by omega) h1
  have h3 := Nat.mul_le_mul (show a + 1 ≤ b + 1 by omega) (show roundBlocks a + 1 ≤ roundBlocks b +
    1
    by omega)
  unfold blocks radixBlocks
  omega

section
variable {E : Env} {m : Mem} {bf be bh : Nat} {of oe oh : Obj} {N : Nat}

/-- The memory after the radix sort is one `St` describes. -/
theorem st_radix (A : Args m bf be bh of oe oh N) (F C : Nat → Option Nat) {fb : Array Byte}
    (hs : fb.size = of.bytes.size) :
    St E m bf be bh of oe oh (fm (fs E m F C) bf of fb) fb oe.bytes oh.bytes F C := by
  have hbf := A.lt_f
  refine ⟨by simp [fm, fs_size], fsm_f hbf, ?_, ?_, hs, rfl, rfl, fsm_F hbf, fsm_C hbf,
    fun k hk h1 _ _ => fsm_old k hk h1, ?_⟩
  · rw [fsm_old be A.lt_e A.ne_ef]; exact A.e_obj
  · rw [fsm_old bh A.lt_h A.ne_hf]; exact A.h_obj
  · have h0 : (fs E m F C)[bf]? = some of := by rw [fs_old E m F C bf hbf]; exact A.f_obj
    unfold fm
    rw [stackUse_set! (o' := { of with bytes := fb }) h0 rfl rfl hs]
    unfold fs
    rw [Mem.stackUse_push_stack _ _ rfl rfl, Mem.stackUse_push_stack _ _ rfl rfl, arr_size,
      arr_size]
    simp [Mem.reserve]

/-- What the caller finds once the two stack arrays are dead. -/
theorem left_of_st (A : Args m bf be bh of oe oh N) {M : Mem} {fb eb hb : Array Byte}
    {F C : Nat → Option Nat} (S : St E m bf be bh of oe oh M fb eb hb F C)
    (hf : ∀ j < N, Def fb N j) (he : Bytes eb (4 * N)) :
    Left m bf be bh of oe oh N (killStack m.size M) := by
  have g := fun k hk => killStack_get? m.size M k hk
  refine ⟨⟨fb, by rw [g _ A.lt_f]; exact S.f, S.fs, hf⟩,
    ⟨eb, by rw [g _ A.lt_e]; exact S.e, S.es, he⟩, ⟨hb, by rw [g _ A.lt_h]; exact S.h, S.hs⟩,
    fun k hk h1 h2 h3 => by rw [g k hk]; exact S.old k hk h1 h2 h3, ?_, fun k => ?_⟩
  · have := S.size
    simp [killStack]; omega
  · rw [Mem.stackSize_killStack]
    by_cases hk : k < m.size
    · rw [ite_pos hk]
      unfold Mem.stackSize
      by_cases e1 : k = bf
      · subst e1; rw [S.f, A.f_obj]; simp only [S.fs]
      · by_cases e2 : k = be
        · subst e2; rw [S.e, A.e_obj]; simp only [S.es]
        · by_cases e3 : k = bh
          · subst e3; rw [S.h, A.h_obj]; simp only [S.hs]
          · rw [S.old k hk e1 e2 e3]
    · rw [ite_neg hk, Mem.stackSize_of_ge (by omega)]

end

/-- **The run of `fallbackSort`**, for `verb < 4`: with `fallbackQSort3.Spec` as its only assumption
about a callee, it returns within `blocks N` blocks and leaves the memory `Left` describes. -/
theorem fallbackSort_run (E : Env) (hspec : fallbackQSort3.Spec E (E.call "fallbackQSort3"))
    (m : Mem) (hs : StackRoom E m 2912) (bf be bh : Nat) (of oe oh : Obj) (N : Nat) (v : BitVec 32)
    (A : Args m bf be bh of oe oh N) (I : Input oe oh N) (hv : v.toInt < 4) :
    ∃ k ≤ blocks N, ∃ m', Left m bf be bh of oe oh N m' ∧
      ∀ fuel, (lifted E (fuel + k) (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v).run m
        =
        .ok ((), m') := by
  have hN := A.N_lt
  obtain ⟨blk, hblk⟩ : ∃ blk : Nat → BitVec 8, ∀ j < N, readBytes oe.bytes j 1 = [.val (blk j)] :=
    by
    classical
    exact ⟨fun j => if h : j < N then (I.block j h).choose else 0, fun j hj => by
      simp only [hj, ↓reduceDIte]; exact (I.block j hj).choose_spec⟩
  have hb : Blk m be oe N blk := ⟨A.e_obj, A.e_live, by have := A.e_size; omega, hblk⟩
  have hfo : FObj m bf of N := ⟨A.f_obj, A.f_live, A.f_writable, A.f_size⟩
  obtain ⟨fb, r1, r2, -, R1⟩ := run_radix E m hs hb hfo A.ne_ef (by omega) (.mem bh 0) v hv
  have S1 := st_radix (E := E) A (fun c => some (cum (cnt blk N) c - cnt blk N c))
    (fun c => some (cnt blk N c)) r1
  obtain ⟨p1, p2⟩ := fmap_perm blk r2
  obtain ⟨M2, hb2, T2, S2, hT2, G2, R2⟩ := run_setup (v := v) (i25 := .mem be 0) A
    (g := fun c => cum (cnt blk N) c - cnt blk N c)
    (fun c _ => by have := cum_cnt_le blk N c; omega) (by simp [cum]) I.bhtab S1
  obtain ⟨M3, fb3, eb3, hb3, S3, hf3, he3, R3⟩ := run_rounds (v := v) A hs hspec hv N 1 M2 fb
    oe.bytes hb2 T2 (by omega) S2 hT2 G2 p1 (le_refl _) (fun h => h) (by omega) (.inr p2)
  obtain ⟨M4, eb4, C4, S4, hB4, R4⟩ := run_rebuild (v := v) A hv hf3 he3 S3
    (fun c _ => cnt_le blk N c) (by rw [rest_zero, cum_cnt_255])
  have R0 : Reach E (radixBlocks N) (.bb (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v)
    m
      _ _ := ⟨radixBlocks N, le_refl _, R1⟩
  obtain ⟨k, hk, hrun⟩ := ((R0.trans R2).trans R3).trans R4
  refine ⟨k + 1, by unfold blocks; omega, _, left_of_st A S4 hf3 hB4, fun fuel => ?_⟩
  apply run_frame
  rw [show fuel + (k + 1) = fuel + 1 + k by omega, hrun, run_step_succ]
  simp only [step, bb366, run_pure]

/-- **L1: `fallbackSort` has no undefined behaviour and returns**, under the preconditions of
`fallbackSort_run`. -/
theorem fallbackSort_safe (E : Env) (hspec : fallbackQSort3.Spec E (E.call "fallbackQSort3"))
    (m : Mem) (hs : StackRoom E m 2912) (bf be bh : Nat) (of oe oh : Obj) (N : Nat) (v : BitVec 32)
    (A : Args m bf be bh of oe oh N) (I : Input oe oh N) (hv : v.toInt < 4) :
    ∃ k, ∀ fuel, ∃ r m', (lifted E (fuel + k) (.mem bf 0) (.mem be 0) (.mem bh 0)
      (BitVec.ofNat 32 N) v).run m = .ok (r, m') := by
  obtain ⟨k, -, m', -, hrun⟩ := fallbackSort_run E hspec m hs bf be bh of oe oh N v A I hv
  exact ⟨k, fun fuel => ⟨(), m', hrun fuel⟩⟩

end Bzip2.Bridge.Fn.fallbackSort
