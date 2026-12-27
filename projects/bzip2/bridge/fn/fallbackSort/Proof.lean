import fn.fallbackSort.Rebuild

/-!
# `fallbackSort` sorts the rotations of the block and puts the block back (`blocksort.c:211-329`)

`fallbackSort_refines` chains the parts of the run, for `verb < 4`, on a block `w` in the first
`nblock` bytes of `eclass`:
* `run_radix` (`Phase1.lean`): the radix sort, `blocksort.c:229-241`;
* `run_setup` (`Setup.lean`): the header bits and the sentinels, `blocksort.c:243-257`;
* `run_rounds` (`Loop.lean`): the doubling loop, `blocksort.c:261-313`, with `fallbackQSort3.Spec`
  for the calls at `blocksort.c:297`;
* `run_rebuild` (`Rebuild.lean`): the block written back, `blocksort.c:322-328`.

It returns, `fmap[0 .. nblock - 1]` is the Oracle's `FallbackSort.sort w`, the first `nblock` bytes
of `eclass` are `w` again, and `Left` holds. `fallbackSort_correct` adds what
`Bzip2.Proofs.Compress.Fallback.Sort.fallbackSortSorts` says of the Oracle's order: `fmap` lists
the start of each rotation of `w` once, and the rotations it names are the rows of the Spec's sorted
matrix. `fallbackSort_run` and `fallbackSort_safe` are the same run without the block named.
-/

namespace Bzip2.Bridge.Fn.fallbackSort

open Bzip2.Bridge
open Bzip2.Oracle.Compress (FallbackSort.sort)
open Bzip2.Proofs.Compress.Fallback
open fallbackQSort3 (arr arr_size)
open fallbackSimpleSort (fm lt_size_of_get?)

/-- What `fallbackSort` needs of the bytes it is given, beside `Args`: the first `N` bytes of
`eclass` (the block, read as `UChar`s) are defined, and the bytes of `bhtab` past its zeroed words
that the sentinels reach (`blocksort.c:254-257`; there are none if `N % 32 = 0`) are not a stored
pointer's. They may be undefined. -/
structure Input (oe oh : Obj) (N : Nat) : Prop where
  block : ∀ j < N, ∃ b, readBytes oe.bytes j 1 = [.val b]
  bhtab : ∀ x, 4 * (2 + N / 32) ≤ x → x < 4 * ((N + 63) / 32 + 1) → (oh.bytes[x]!).bits ≠ none

/-- The first `N` bytes of `oe` are those of the block `w`: how `eclass` holds it. -/
def Block (oe : Obj) (N : Nat) (w : ByteArray) : Prop :=
  w.size = N ∧ ∀ j < N, oe.bytes[j]! = .val (w.get! j).toBitVec

/-- A defined byte, read as one byte. -/
theorem readBytes_one {bs : Array Byte} {j : Nat} (hj : j < bs.size) :
    readBytes bs j 1 = [bs[j]!] := by
  have e : readBytes bs j 1 = (bs.extract j (j + 1)).toList := rfl
  rw [e]
  apply List.ext_getElem
  · simp; omega
  · intro k h1 h2
    obtain rfl : k = 0 := by simpa using h2
    simp [getElem!_pos bs j hj]

/-- The arrays that `Args` and `Input` describe hold a block. -/
theorem block_exists {m : Mem} {bf be bh : Nat} {of oe oh : Obj} {N : Nat}
    (A : Args m bf be bh of oe oh N) (I : Input oe oh N) : ∃ w, Block oe N w := by
  have h : ∀ j : Fin N, ∃ b : BitVec 8, oe.bytes[j.val]! = .val b := fun j => by
    obtain ⟨b, hb⟩ := I.block j.val j.isLt
    have := A.e_size
    have := j.isLt
    rw [readBytes_one (by omega)] at hb
    exact ⟨b, by simpa using hb⟩
  refine ⟨⟨Array.ofFn fun j : Fin N => UInt8.ofBitVec (h j).choose⟩, by simp [ByteArray.size],
    fun j hj => ?_⟩
  rw [(h ⟨j, hj⟩).choose_spec]
  simp [ByteArray.get!, hj]

/-- The block in the arrays is one: `Block` determines `w`. -/
theorem block_unique {oe : Obj} {N : Nat} {w w' : ByteArray} (h : Block oe N w)
    (h' : Block oe N w') : w = w' := by
  have get : ∀ (a : ByteArray) (j : Nat) (hj : j < a.data.size), a.get! j = a.data[j] := by
    rintro ⟨d⟩ j hj
    simp [ByteArray.get!, getElem!_pos d j hj]
  have hs : w.data.size = N := h.1
  have hs' : w'.data.size = N := h'.1
  refine ByteArray.ext (Array.ext (hs.trans hs'.symm) fun j hj hj' => ?_)
  have e := (h.2 j (by omega)).symm.trans (h'.2 j (by omega))
  rw [get w j hj, get w' j hj'] at e
  exact UInt8.toBitVec_inj.1 (Byte.val.inj e)

/-- The memory `m'` that `fallbackSort` leaves of `m`. The three arrays are the same objects with
other bytes, as many as before. Each of `fmap[0 .. N - 1]` is a defined value below `N`, and the
first `4 * N` bytes of `eclass` are defined, so the block written back is. A byte of `bhtab` that
was not a stored pointer's is not one now, so that `Input.bhtab` holds again at the next call. Every
other object of the caller is as it was, the same stack objects are live, and every object that was
not in the caller's memory is dead. -/
structure Left (m : Mem) (bf be bh : Nat) (of oe oh : Obj) (N : Nat) (m' : Mem) : Prop where
  fmap : ∃ fb, m'[bf]? = some { of with bytes := fb } ∧ fb.size = of.bytes.size ∧
    ∀ j < N, Def fb N j
  eclass : ∃ eb, m'[be]? = some { oe with bytes := eb } ∧ eb.size = oe.bytes.size ∧
    Bytes eb (4 * N)
  bhtab : ∃ hb, m'[bh]? = some { oh with bytes := hb } ∧ hb.size = oh.bytes.size ∧
    ∀ x : Nat, (oh.bytes[x]!).bits ≠ none → (hb[x]!).bits ≠ none
  other : ∀ k < m.size, k ≠ bf → k ≠ be → k ≠ bh → m'[k]? = m[k]?
  same : Mem.Same m m'
  /-- Every object that was not in `m` is dead: the call leaves no new live object of any kind. -/
  dead : ∀ (b : Nat) (o : Obj), m.size ≤ b → m'[b]? = some o → o.live = false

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
    fun k hk h1 _ _ => fsm_old k hk h1, ?_, fun _ h => h,
    fun b o hb h => absurd (lt_size_of_get? h) (by simp [fm, fs_size]; omega)⟩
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
    ⟨eb, by rw [g _ A.lt_e]; exact S.e, S.es, he⟩, ⟨hb, by rw [g _ A.lt_h]; exact S.h, S.hs, S.clean⟩,
    fun k hk h1 h2 h3 => by rw [g k hk]; exact S.old k hk h1 h2 h3, ⟨?_, fun k => ?_⟩,
    killStack_dead _ _ fun b o hb h => ?_⟩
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
  · -- `ftab`, `ftabCopy`, and the dead arrays of the calls
    by_cases e1 : b = m.size
    · subst e1; rw [S.tab] at h; obtain rfl := Option.some.inj h; exact .inl rfl
    by_cases e2 : b = m.size + 1
    · subst e2; rw [S.copy] at h; obtain rfl := Option.some.inj h; exact .inl rfl
    exact .inr (S.dead b o (by omega) h)

end

/-- **L2: `fallbackSort` sorts and puts the block back** (`blocksort.c:211-329`), for `verb < 4`
on a block `w`: with `fallbackQSort3.Spec` as its only assumption about a callee, it returns within
`blocks N` blocks; `fmap[0 .. N - 1]` is the Oracle's `FallbackSort.sort w`, the first `N` bytes of
`eclass` are `w` again, and the rest is as `Left` says. -/
theorem fallbackSort_refines (E : Env) (hspec : fallbackQSort3.Spec E (E.call "fallbackQSort3"))
    (m : Mem) (hs : StackRoom E m 2912) (bf be bh : Nat) (of oe oh : Obj) (N : Nat) (v : BitVec 32)
    (A : Args m bf be bh of oe oh N) (I : Input oe oh N) (hv : v.toInt < 4) (w : ByteArray)
    (W : Block oe N w) :
    ∃ k ≤ blocks N, ∃ m', Left m bf be bh of oe oh N m' ∧
      (∃ fb, m'[bf]? = some { of with bytes := fb } ∧
        ∀ j < N, readBytes fb (4 * j) 4 = encode 32 (BitVec.ofNat 32 (FallbackSort.sort w)[j]!)) ∧
      (∃ eb, m'[be]? = some { oe with bytes := eb } ∧
        ∀ j < N, eb[j]! = .val (w.get! j).toBitVec) ∧
      ∀ fuel, (lifted E (fuel + k) (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v).run m
        = .ok ((), m') := by
  have hN := A.N_lt
  obtain ⟨hw, hbytes⟩ := W
  let blk : Nat → BitVec 8 := fun j => (w.get! j).toBitVec
  have hblk : ∀ j < w.size, blk j = (w.get! j).toBitVec := fun _ _ => rfl
  have hb : Blk m be oe N blk := ⟨A.e_obj, A.e_live, by have := A.e_size; omega, fun j hj => by
    have := A.e_size
    rw [readBytes_one (by omega), hbytes j hj]⟩
  have hfo : FObj m bf of N := ⟨A.f_obj, A.f_live, A.f_writable, A.f_size⟩
  obtain ⟨fb, r1, r2, -, R1⟩ := run_radix E m hs hb hfo A.ne_ef (by omega) (.mem bh 0) v hv
  have S1 := st_radix (E := E) A (fun c => some (cum (cnt blk N) c - cnt blk N c))
    (fun c => some (cnt blk N c)) r1
  obtain ⟨M2, hb2, T2, S2, hT2, G2, bits, R2⟩ := run_setup (v := v) (i25 := .mem be 0) A
    (g := fun c => cum (cnt blk N) c - cnt blk N c)
    (fun c _ => by have := cum_cnt_le blk N c; omega) (by simp [cum]) I.bhtab S1
  -- the state after the radix sort is the Oracle's
  have good := Radix.radix_spec w
  have hmap : Idx fb N (Radix.radix w).1 := by
    refine ⟨good.size_p.trans hw, fun j hj => hw ▸ good.perm.1 j (by omega), fun j hj => ?_⟩
    obtain ⟨i, hi, hpos, hr⟩ := radix_fmap hblk (x := j) (by omega)
    rw [hr, ← hpos, hw]
    exact r2 i (by omega)
  have hheads : Shows T2 N (Radix.radix w).2 := fun x hx => by
    rw [bits x hx]
    congr 1
    rw [Bool.eq_iff_iff, headBit_iff, headsOf_bit hblk (x := x) (by omega), hw]
  obtain ⟨M3, fb3, eb3, hb3, S3, hf3, he3, R3⟩ := run_rounds (v := v) A hs hspec hv hw N 1 M2 fb
    oe.bytes hb2 T2 _ _ (by omega) S2 hT2 G2 good hmap hheads (le_refl _) (fun h => h) (by omega)
  have hsort : (oloop N ((Radix.radix w).1, (Radix.radix w).2, 1)).1 = FallbackSort.sort w := by
    by_cases h0 : N = 0
    · have h1 := hf3.size
      have h2 := (final_sort w).1
      have e1 : (oloop N ((Radix.radix w).1, (Radix.radix w).2, 1)).1 = #[] :=
        Array.eq_empty_of_size_eq_zero (by omega)
      have e2 : FallbackSort.sort w = #[] := Array.eq_empty_of_size_eq_zero (by omega)
      rw [e1, e2]
    · rw [sort_eq_oloop w (by omega), hw]
  rw [hsort] at hf3
  obtain ⟨M4, eb4, C4, S4, hB4, back, R4⟩ := run_rebuild (v := v) A hv hf3 hw (final_sort w) he3
    S3 (fun c _ => cnt_le blk N c) (by rw [rest_zero, cum_cnt_255])
    (fun c _ => by rw [← hw]; exact cnt_eq_countEq hblk c _ (le_refl _))
  have R0 : Reach E (radixBlocks N) (.bb (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v)
    m _ _ := ⟨radixBlocks N, le_refl _, R1⟩
  obtain ⟨k, hk, hrun⟩ := ((R0.trans R2).trans R3).trans R4
  refine ⟨k + 1, by unfold blocks; omega, _, left_of_st A S4 hf3.dfn hB4,
    ⟨fb3, by rw [killStack_get? _ _ _ A.lt_f]; exact S4.f, hf3.words⟩,
    ⟨eb4, by rw [killStack_get? _ _ _ A.lt_e]; exact S4.e, back⟩, fun fuel => ?_⟩
  apply run_frame
  rw [show fuel + (k + 1) = fuel + 1 + k by omega, hrun, run_step_succ]
  simp only [step, bb366, run_pure]

/-- **L4: `fallbackSort` sorts the rotations of the block**: what `fallbackSort_refines` says, and
the rotation map it leaves in `fmap`, `FallbackSort.sort w`, lists the start of each rotation of `w`
once, in the order of the rows of the Spec's sorted matrix. -/
theorem fallbackSort_correct (E : Env) (hspec : fallbackQSort3.Spec E (E.call "fallbackQSort3"))
    (m : Mem) (hs : StackRoom E m 2912) (bf be bh : Nat) (of oe oh : Obj) (N : Nat) (v : BitVec 32)
    (A : Args m bf be bh of oe oh N) (I : Input oe oh N) (hv : v.toInt < 4) (w : ByteArray)
    (W : Block oe N w) :
    ∃ p : Array Nat, p = FallbackSort.sort w ∧
      (∃ k ≤ blocks N, ∃ m', Left m bf be bh of oe oh N m' ∧
        (∃ fb, m'[bf]? = some { of with bytes := fb } ∧
          ∀ j < N, readBytes fb (4 * j) 4 = encode 32 (BitVec.ofNat 32 p[j]!)) ∧
        (∃ eb, m'[be]? = some { oe with bytes := eb } ∧
          ∀ j < N, eb[j]! = .val (w.get! j).toBitVec) ∧
        ∀ fuel, (lifted E (fuel + k) (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v).run
          m = .ok ((), m')) ∧
      p.toList.Perm (List.range w.size) ∧
      p.toList.map (Bzip2.Spec.Bwt.rotation w.data.toList) =
        Bzip2.Spec.Bwt.sortedRotations w.data.toList := by
  refine ⟨_, rfl, fallbackSort_refines E hspec m hs bf be bh of oe oh N v A I hv w W, ?_⟩
  have sorts : Bzip2.Proofs.Compress.Exact.SortsRotations w (FallbackSort.sort w) := by
    by_cases h : 0 < w.size
    · exact Sort.fallbackSortSorts w h
    · have h0 : FallbackSort.sort w = #[] :=
        Array.eq_empty_of_size_eq_zero (by rw [(final_sort w).1]; omega)
      rw [h0]
      exact ⟨by simp [show w.size = 0 by omega], by simp⟩
  obtain ⟨h1, h2⟩ := sorts
  refine ⟨h1, (Bzip2.Proofs.Bwt.Rotations.eq_sortedRotations _ _ ?_ h2).symm⟩
  simpa using h1.map (Bzip2.Spec.Bwt.rotation w.data.toList)

/-- **The run of `fallbackSort`**, for `verb < 4`: with `fallbackQSort3.Spec` as its only assumption
about a callee, it returns within `blocks N` blocks and leaves the memory `Left` describes. -/
theorem fallbackSort_run (E : Env) (hspec : fallbackQSort3.Spec E (E.call "fallbackQSort3"))
    (m : Mem) (hs : StackRoom E m 2912) (bf be bh : Nat) (of oe oh : Obj) (N : Nat) (v : BitVec 32)
    (A : Args m bf be bh of oe oh N) (I : Input oe oh N) (hv : v.toInt < 4) :
    ∃ k ≤ blocks N, ∃ m', Left m bf be bh of oe oh N m' ∧
      ∀ fuel, (lifted E (fuel + k) (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v).run m
        =
        .ok ((), m') := by
  obtain ⟨w, W⟩ := block_exists A I
  obtain ⟨k, hk, m', hl, -, -, hrun⟩ :=
    fallbackSort_refines E hspec m hs bf be bh of oe oh N v A I hv w W
  exact ⟨k, hk, m', hl, hrun⟩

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
