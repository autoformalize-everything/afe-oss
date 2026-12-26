import fn.fallbackSort.Fill

/-!
# `fallbackSort`: from the entry to the end of the radix sort (`blocksort.c:211-241`)

`run_radix` chains the entry block (`run_bb`, `verb < 4`) and the five loops of
`blocksort.c:231-241`. When it reaches `bb94` (`nBhtab = 2 + nblock / 32`, `blocksort.c:243`):
* `ftab[c]` is the start of bucket `c`, `cum (cnt blk N) c - cnt blk N c`;
* `ftabCopy[c]` is the number of bytes `c` in the block, `cnt blk N c` (`blocksort.c:233`);
* `fmap[pos i] = i` for each `i < N`, and `pos` is a bijection of `[0, N)` (`pos_surj`), so
  `fmap[0 .. N - 1]` is a permutation of `0 .. N - 1` (`fmap_perm`);
* no byte of `fmap` past word `N - 1` changed, and nothing else in the caller's memory did.
-/

namespace Bzip2.Bridge.Fn.fallbackSort

open Bzip2.Bridge
open fallbackSimpleSort (fm)

/-- `pos` maps `[0, N)` onto `[0, N)`: it is injective (`pos_ne`) into a set of `N` elements. -/
theorem pos_surj (blk : Nat → BitVec 8) {N k : Nat} (hk : k < N) : ∃ i < N, pos blk N i = k := by
  classical
  have hinj : Set.InjOn (pos blk N) (Finset.range N : Set Nat) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact pos_ne blk h hb hab
    · exact pos_ne blk h ha hab.symm
  have hsub : (Finset.range N).image (pos blk N) ⊆ Finset.range N := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx ⊢
    obtain ⟨i, hi, rfl⟩ := hx
    exact pos_lt blk hi
  have hcard : (Finset.range N).card ≤ ((Finset.range N).image (pos blk N)).card := by
    rw [Finset.card_image_of_injOn hinj]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have : k ∈ (Finset.range N).image (pos blk N) := by rw [heq]; simpa using hk
  simpa using this

/-- After the radix sort, every word `fmap[k]`, `k < N`, holds an index `i < N`, and every index is
held by some word. -/
theorem fmap_perm (blk : Nat → BitVec 8) {N : Nat} {fb : Array Byte}
    (hw : ∀ j < N, readBytes fb (4 * pos blk N j) 4 = encode 32 (BitVec.ofNat 32 j)) :
    (∀ k < N, ∃ i < N, readBytes fb (4 * k) 4 = encode 32 (BitVec.ofNat 32 i)) ∧
      ∀ i < N, ∃ k < N, readBytes fb (4 * k) 4 = encode 32 (BitVec.ofNat 32 i) := by
  refine ⟨fun k hk => ?_, fun i hi => ⟨pos blk N i, pos_lt blk hi, hw i hi⟩⟩
  obtain ⟨i, hi, rfl⟩ := pos_surj blk hk
  exact ⟨i, hi, hw i hi⟩

/-- The entry block and `bb30`: to the head of `blocksort.c:231` with `i = 0`. -/
theorem run_entry (E : Env) (m : Mem) {fp ep hp : Ptr} {nb v : BitVec 32}
    (hs : StackRoom E m 2912) (hv : v.toInt < 4) (fuel : Nat) :
    (Step.run (step E) (fuel + 2) (.bb fp ep hp nb v)).run m =
      (Step.run (step E) fuel
        (.bb31 (BitVec.ofNat 32 0) fp ep hp nb v (.mem m.size 0) (.mem (m.size + 1) 0) ep)).run
        (fs E m (fun _ => none) (fun _ => none)) := by
  simp only [run_step_succ, step, run_bb E m _ _ _ _ _ hs hv, bb30, run_pure]
  rfl

/-- The number of blocks from the entry to `bb94`. -/
def radixBlocks (N : Nat) : Nat :=
  2 + (2 * 257 + 1) + (2 * N + 1) + (2 * 256 + 1) + (2 * 256 + 1) + (2 * N + 1)

/-- **The radix sort** (`blocksort.c:211-241`), for `verb < 4`: from the entry, `radixBlocks N`
blocks reach `bb94` with `ftab` the bucket starts, `ftabCopy` the byte counts and `fmap[pos i] = i`
for each `i < N`. -/
theorem run_radix (E : Env) (m : Mem) (hs : StackRoom E m 2912) {be bf : Nat} {oe of : Obj}
    {N : Nat} {blk : Nat → BitVec 8} (hb : Blk m be oe N blk) (hf : FObj m bf of N)
    (hne : be ≠ bf) (hN : N < 2 ^ 31) (hp : Ptr) (v : BitVec 32) (hv : v.toInt < 4) :
    ∃ fb, fb.size = of.bytes.size ∧
      (∀ j < N, readBytes fb (4 * pos blk N j) 4 = encode 32 (BitVec.ofNat 32 j)) ∧
      (∀ x, 4 * N ≤ x → fb[x]! = of.bytes[x]!) ∧
      ∀ fuel, (Step.run (step E) (fuel + radixBlocks N)
          (.bb (.mem bf 0) (.mem be 0) hp (BitVec.ofNat 32 N) v)).run m =
        (Step.run (step E) fuel
          (.bb94 (.mem bf 0) (.mem be 0) hp (BitVec.ofNat 32 N) v
            (.mem m.size 0) (.mem (m.size + 1) 0) (.mem be 0))).run
          (fm (fs E m (fun c => some (cum (cnt blk N) c - cnt blk N c))
            (fun c => some (cnt blk N c))) bf of fb) := by
  have hcum : ∀ c, cum (cnt blk N) c < 2 ^ 31 := fun c => by
    have := cum_cnt_le blk N c; omega
  obtain ⟨fb, r1, r2, r3, hrun⟩ := loop_fill (E := E) (m := m) (hp := hp) (v := v) hb hf hne hN
    (fun c => some (cnt blk N c)) N 0 of.bytes (by omega) (by omega) rfl (fun j hj => absurd hj (by omega))
  refine ⟨fb, r1, r2, r3, fun fuel => ?_⟩
  have e0 : (fun c => some (cum (cnt blk N) c)) =
      (fun c => some (cum (cnt blk N) c - cnt blk 0 c)) := by funext c; simp [cnt]
  have hz := loop_zero (E := E) (m := m) (fp := .mem bf 0) (ep := .mem be 0) (hp := hp)
    (nb := BitVec.ofNat 32 N) (v := v) (fun _ => none) 257 0 (fun _ => none) rfl (by omega)
    (fun j hj => absurd hj (by omega))
  have hc := loop_count (E := E) (m := m) (fp := .mem bf 0) (hp := hp) (v := v) hb hN
    (fun _ => none) N 0 (fun _ => some 0) (by omega) (by omega) (fun c _ => by simp [cnt])
  have hcp := loop_copy (E := E) (m := m) (fp := .mem bf 0) (ep := .mem be 0) (hp := hp)
    (nb := BitVec.ofNat 32 N) (v := v) (cnt blk N) (fun c => by have := cnt_le blk N c; omega)
    256 0 (fun _ => none) rfl (by omega) (fun j hj => absurd hj (by omega))
  have hcu := loop_cum (E := E) (m := m) (fp := .mem bf 0) (ep := .mem be 0) (hp := hp)
    (nb := BitVec.ofNat 32 N) (v := v) (cnt blk N) (fun c _ => hcum c)
    (fun c => some (cnt blk N c)) 256 1 (fun c => some (cnt blk N c)) rfl (by omega) (by omega)
    (fun c hc => by obtain rfl : c = 0 := by omega
                    rfl)
    (fun c _ _ => rfl)
  rw [show fuel + radixBlocks N = fuel + (2 * N + 1) + (2 * (257 - 1) + 1) + (2 * 256 + 1) +
    (2 * N + 1) + (2 * 257 + 1) + 2 by unfold radixBlocks; omega, run_entry E m hs hv, hz, hc, hcp,
    hcu, e0, ← fsm_self hf.f_obj, hrun]

end Bzip2.Bridge.Fn.fallbackSort
