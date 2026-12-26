import fn.fallbackSort.Radix
import fn.fallbackSimpleSort.Words

/-!
# `fallbackSort`: the placement of the radix sort (`blocksort.c:235-240`)

```c
for (i = 0; i < nblock; i++) {
   j = eclass8[i];
   k = ftab[j] - 1;
   ftab[j] = k;
   fmap[k] = i;
}
```

From the running sums `ftab[c] = cum (cnt blk N) c` (`loop_cum`), index `i` goes to
`pos blk N i = cum (cnt blk N) b - cnt blk (i + 1) b` with `b = blk i`. `pos` is injective on
`[0, N)` (`pos_ne`), and below `N` (`pos_lt`), so every word `fmap[pos i]` holds `i`.
The memory is `fm (fs E m F C) bf of fb`: the caller's `fmap` object `of` (number `bf`) with bytes
`fb`, over the memory with the two stack arrays.
-/

namespace Bzip2.Bridge.Fn.fallbackSort

open Bzip2.Bridge
open fallbackQSort3 (arr upd arr_size run_gep_arr run_load_arr run_store_arr toInt_ofNat32
  slt_ofNat32 toInt_signExtend_ofNat32 run_add_ofNat32 zero32 one32)
open fallbackSimpleSort (fm writeBytes_size readBytes_writeBytes_four readBytes_four_ne
  decode_encode32 set!_set!_same)

/-! ## The positions -/

theorem cnt_mono (blk : Nat → BitVec 8) (c : Nat) {i i' : Nat} (h : i ≤ i') :
    cnt blk i c ≤ cnt blk i' c := by
  induction i' with
  | zero => obtain rfl : i = 0 := by omega
            exact le_refl _
  | succ i' ih =>
    rcases Nat.lt_or_ge i (i' + 1) with h' | h'
    · have := ih (by omega); simp only [cnt]; omega
    · obtain rfl : i = i' + 1 := by omega
      exact le_refl _

theorem cnt_self (blk : Nat → BitVec 8) (i : Nat) :
    cnt blk (i + 1) (blk i).toNat = cnt blk i (blk i).toNat + 1 := by
  simp [cnt]

theorem cnt_ne (blk : Nat → BitVec 8) (i c : Nat) (h : (blk i).toNat ≠ c) :
    cnt blk (i + 1) c = cnt blk i c := by
  simp [cnt, h]

theorem le_cum (g : Nat → Nat) : ∀ c, g c ≤ cum g c
  | 0 => le_refl _
  | c + 1 => by simp only [cum]; omega

/-- Where index `i` goes. -/
def pos (blk : Nat → BitVec 8) (N i : Nat) : Nat :=
  cum (cnt blk N) (blk i).toNat - cnt blk (i + 1) (blk i).toNat

theorem pos_lt (blk : Nat → BitVec 8) {N i : Nat} (hi : i < N) : pos blk N i < N := by
  have h1 := cnt_self blk i
  have h2 := cnt_mono blk (blk i).toNat (show i + 1 ≤ N by omega)
  have h3 := le_cum (cnt blk N) (blk i).toNat
  have h4 := cum_cnt_le blk N (blk i).toNat
  unfold pos; omega

/-- `pos` is injective below `N`. -/
theorem pos_ne (blk : Nat → BitVec 8) {N i i' : Nat} (hi : i < i') (hi' : i' < N) :
    pos blk N i ≠ pos blk N i' := by
  unfold pos
  by_cases e : (blk i).toNat = (blk i').toNat
  · rw [e]
    have h1 := cnt_self blk i'
    have h2 := cnt_mono blk (blk i').toNat (show i + 1 ≤ i' by omega)
    have h3 := cnt_mono blk (blk i').toNat (show i' + 1 ≤ N by omega)
    have h4 := le_cum (cnt blk N) (blk i').toNat
    omega
  · -- different bytes: different buckets
    have key : ∀ a b : Nat, ∀ j j' : Nat, j < N → j' < N → (blk j).toNat = a →
        (blk j').toNat = b → a < b →
        cum (cnt blk N) a - cnt blk (j + 1) a < cum (cnt blk N) b - cnt blk (j' + 1) b := by
      intro a b j j' hj hj' ha hb hab
      obtain ⟨d, rfl⟩ : ∃ d, b = d + 1 := ⟨b - 1, by omega⟩
      have h1 := cnt_self blk j
      rw [ha] at h1
      have h2 := cnt_mono blk a (show j + 1 ≤ N by omega)
      have h3 := le_cum (cnt blk N) a
      have h4 := cnt_mono blk (d + 1) (show j' + 1 ≤ N by omega)
      have h5 : cum (cnt blk N) (d + 1) = cum (cnt blk N) d + cnt blk N (d + 1) := rfl
      have h6 := cum_mono (cnt blk N) (show a ≤ d by omega)
      omega
    rcases Nat.lt_or_gt_of_ne e with h | h
    · exact Nat.ne_of_lt (key _ _ i i' (by omega) hi' rfl rfl h)
    · exact Nat.ne_of_gt (key _ _ i' i hi' (by omega) rfl rfl h)

/-! ## The memory with `fmap` written -/

section
variable {E : Env} {m : Mem} {bf : Nat} {of : Obj} {F C : Nat → Option Nat} {fb : Array Byte}

theorem fsm_F (hbf : bf < m.size) :
    (fm (fs E m F C) bf of fb)[m.size]? = some (arr (aF E m) 257 F) := by
  rw [fallbackSimpleSort.fm_ne _ _ (by omega), fs_F]

theorem fsm_C (hbf : bf < m.size) :
    (fm (fs E m F C) bf of fb)[m.size + 1]? = some (arr (aC E m) 256 C) := by
  rw [fallbackSimpleSort.fm_ne _ _ (by omega), fs_C]

theorem fsm_f (hbf : bf < m.size) :
    (fm (fs E m F C) bf of fb)[bf]? = some { of with bytes := fb } := by
  simp [fm, Array.set!, fs_size, show bf < m.size + 2 by omega]

theorem fsm_old (k : Nat) (hk : k < m.size) (hne : k ≠ bf) :
    (fm (fs E m F C) bf of fb)[k]? = m[k]? := by
  rw [fallbackSimpleSort.fm_ne _ _ hne, fs_old E m F C k hk]

theorem fsm_set_F (hbf : bf < m.size) (F' : Nat → Option Nat) :
    (fm (fs E m F C) bf of fb).set! m.size (arr (aF E m) 257 F') = fm (fs E m F' C) bf of fb := by
  rw [← fs_set_F E m F F' C]
  apply Array.ext_getElem?
  intro i
  simp only [fm, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases e1 : m.size = i
  · subst e1; simp [show bf ≠ m.size by omega, fs_size]
  · by_cases e2 : bf = i
    · subst e2; simp [e1, fs_size]
    · simp [e1, e2]

/-- Before any write, `fm` with `fmap`'s own bytes is the memory itself. -/
theorem fsm_self (hf : m[bf]? = some of) : fm (fs E m F C) bf of of.bytes = fs E m F C := by
  have hbf : bf < m.size := (Array.getElem?_eq_some_iff.1 hf).1
  apply Array.ext_getElem?
  intro i
  simp only [fm, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases e : bf = i
  · subst e; rw [fs_old E m F C bf hbf, hf]; simp [fs_size, show bf < m.size + 2 by omega]
  · simp [e]

end

/-! ## The loop -/

/-- What the fill loop needs of `fmap`: the start of a live, writable object `of` of the caller's
memory, with room for `N` words. -/
structure FObj (m : Mem) (bf : Nat) (of : Obj) (N : Nat) : Prop where
  f_obj : m[bf]? = some of
  f_live : of.live = true
  f_writable : of.writable = true
  f_size : 4 * N ≤ of.bytes.size

theorem FObj.lt {m : Mem} {bf : Nat} {of : Obj} {N : Nat} (h : FObj m bf of N) : bf < m.size :=
  (Array.getElem?_eq_some_iff.1 h.f_obj).1

/-- A byte, zero-extended to `Int32` and sign-extended to 64 bits. -/
theorem toInt_sext_setWidth8 (b : BitVec 8) : ((b.setWidth 32).signExtend 64).toInt = b.toNat := by
  have hb := b.isLt
  have e : b.setWidth 32 = BitVec.ofNat 32 b.toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e, toInt_signExtend_ofNat32 _ (by omega)]

section
variable {E : Env} {m : Mem} {fp ep hp : Ptr} {v : BitVec 32}

/-- **The placement** (`blocksort.c:235-240`): from `bb77` with `ftab[c]` the running sums less
the bytes `c` already placed, and `fmap[pos j] = j` for each `j < i`, `2 * (N - i) + 1` blocks
reach `bb94` with `ftab[c]` the start of bucket `c` and `fmap[pos j] = j` for each `j < N`. No
byte of `fmap` past word `N - 1` changes. -/
theorem loop_fill {be bf : Nat} {oe of : Obj} {N : Nat} {blk : Nat → BitVec 8}
    (hb : Blk m be oe N blk) (hf : FObj m bf of N) (hne : be ≠ bf) (hN : N < 2 ^ 31)
    (C : Nat → Option Nat) :
    ∀ (n i : Nat) (fb : Array Byte), N - i = n → i ≤ N → fb.size = of.bytes.size →
      (∀ j < i, readBytes fb (4 * pos blk N j) 4 = encode 32 (BitVec.ofNat 32 j)) →
      ∃ fb', fb'.size = of.bytes.size ∧
        (∀ j < N, readBytes fb' (4 * pos blk N j) 4 = encode 32 (BitVec.ofNat 32 j)) ∧
        (∀ x, 4 * N ≤ x → fb'[x]! = fb[x]!) ∧
        ∀ fuel, (Step.run (step E) (fuel + (2 * n + 1))
          (.bb77 (BitVec.ofNat 32 i) (.mem bf 0) (.mem be 0) hp (BitVec.ofNat 32 N) v
            (.mem m.size 0) (.mem (m.size + 1) 0) (.mem be 0))).run
          (fm (fs E m (fun c => some (cum (cnt blk N) c - cnt blk i c)) C) bf of fb) =
        (Step.run (step E) fuel
          (.bb94 (.mem bf 0) (.mem be 0) hp (BitVec.ofNat 32 N) v
            (.mem m.size 0) (.mem (m.size + 1) 0) (.mem be 0))).run
          (fm (fs E m (fun c => some (cum (cnt blk N) c - cnt blk N c)) C) bf of fb') := by
  have hbe := hb.lt
  have hbf := hf.lt
  intro n
  induction n with
  | zero =>
    intro i fb hn hi hs hw
    obtain rfl : i = N := by omega
    refine ⟨fb, hs, hw, fun _ _ => rfl, fun fuel => ?_⟩
    have c : BitVec.slt (BitVec.ofNat 32 i) (BitVec.ofNat 32 i) = false := by
      rw [slt_ofNat32 i i hN hN]; simp
    simp only [Nat.mul_zero, Nat.zero_add, run_step_succ, step, bb77, run_bind, bits_simp,
      Bits.run_branch, c, Bool.false_eq_true, ↓reduceIte, run_pure]
  | succ n ih =>
    intro i fb hn hi hs hw
    have hi' : i < N := by omega
    have hfs := hf.f_size
    have c : BitVec.slt (BitVec.ofNat 32 i) (BitVec.ofNat 32 N) = true := by
      rw [slt_ofNat32 i N (by omega) hN]; simp [hi']
    have hbl := (blk i).isLt
    obtain ⟨b, hbdef⟩ : ∃ b, (blk i).toNat = b := ⟨_, rfl⟩
    -- the bucket's next slot
    have h1 := cnt_self blk i
    have h2 := cnt_mono blk b (show i + 1 ≤ N by omega)
    have h3 := le_cum (cnt blk N) b
    have h4 := cum_cnt_le blk N b
    rw [hbdef] at h1 hbl
    obtain ⟨K, hK⟩ : ∃ K, cum (cnt blk N) b - cnt blk i b = K := ⟨_, rfl⟩
    have hK1 : 1 ≤ K := by omega
    have hKN : K ≤ N := by omega
    have hpos : pos blk N i = K - 1 := by unfold pos; rw [hbdef]; omega
    have ix := toInt_signExtend_ofNat32 i (by omega)
    have he : (fm (fs E m (fun c => some (cum (cnt blk N) c - cnt blk i c)) C) bf of fb)[be]? =
        some oe := by rw [fsm_old be hbe hne]; exact hb.e_obj
    have g1 := (run_gep he hb.e_live (by simp [inbounds]; have := hb.e_size; omega) :
      (gep (.mem be 0) [(i : Int)]).run _ = _)
    simp only [List.sum_cons, List.sum_nil, zero_add, add_zero] at g1
    have l1 : (load 8 (.mem be (i : Int)) 1).run
        (fm (fs E m (fun c => some (cum (cnt blk N) c - cnt blk i c)) C) bf of fb) =
        .ok (Bits.ofBitVec (blk i),
          fm (fs E m (fun c => some (cum (cnt blk N) c - cnt blk i c)) C) bf of fb) := by
      refine run_load he hb.e_live (by omega) (by have := hb.e_size; simp; omega) (by simp) ?_
      rw [show (i : Int).toNat = i by omega, hb.e_bytes i hi']
      simp [decode, decodeNat]
    have ix2 := toInt_sext_setWidth8 (blk i)
    rw [hbdef] at ix2
    have hF := fsm_F (F := fun c => some (cum (cnt blk N) c - cnt blk i c)) (C := C) (of := of)
      (fb := fb) (E := E) hbf
    have g2 := run_gep_arr hF ((b : Int) * 4) (by omega) (by omega)
    have l2 := run_load_arr hF b (by omega) _ rfl
    simp only [hK] at l2
    have s1 := run_sub_one32 K
      (fm (fs E m (fun c => some (cum (cnt blk N) c - cnt blk i c)) C) bf of fb) hK1 (by omega)
    rw [one32] at s1
    have st1 := run_store_arr hF b (by omega) (BitVec.ofNat 32 (K - 1))
    rw [fsm_set_F hbf] at st1
    have hF'e : upd (fun c => some (cum (cnt blk N) c - cnt blk i c)) b
        (BitVec.ofNat 32 (K - 1)).toNat =
        fun c => some (cum (cnt blk N) c - cnt blk (i + 1) c) := by
      funext d
      simp only [upd]
      by_cases e : d = b
      · subst e
        simp only [↓reduceIte, fallbackQSort3.toNat_ofNat32 _ (show K - 1 < 2 ^ 32 by omega), h1]
        congr 1; omega
      · simp only [e, ↓reduceIte, cnt_ne blk i d (by rw [hbdef]; exact Ne.symm e)]
    rw [hF'e] at st1
    have ix3 := toInt_signExtend_ofNat32 (K - 1) (by omega)
    have hf1 : (fm (fs E m (fun c => some (cum (cnt blk N) c - cnt blk (i + 1) c)) C) bf of
        fb)[bf]? = some { of with bytes := fb } := fsm_f hbf
    have g3 := (run_gep hf1 hf.f_live (by simp [inbounds, hs]; omega) :
      (gep (.mem bf 0) [((K - 1 : Nat) : Int) * 4]).run _ = _)
    simp only [List.sum_cons, List.sum_nil, zero_add, add_zero] at g3
    have st2 : (store (Bits.ofBitVec (BitVec.ofNat 32 i))
        (.mem bf (((K - 1 : Nat) : Int) * 4)) 4).run
          (fm (fs E m (fun c => some (cum (cnt blk N) c - cnt blk (i + 1) c)) C) bf of fb) =
        .ok ((), fm (fs E m (fun c => some (cum (cnt blk N) c - cnt blk (i + 1) c)) C) bf of
          (writeBytes fb (4 * pos blk N i) (encode 32 (BitVec.ofNat 32 i)))) := by
      rw [run_store hf1 hf.f_live hf.f_writable (by omega) (by simp [hs]; omega) (by omega)]
      simp only [fm, set!_set!_same]
      rw [hpos, show (((K - 1 : Nat) : Int) * 4).toNat = 4 * (K - 1) by omega]
    have a2 := run_add_ofNat32 i 1 (fm (fs E m (fun c => some (cum (cnt blk N) c -
      cnt blk (i + 1) c)) C) bf of
      (writeBytes fb (4 * pos blk N i) (encode 32 (BitVec.ofNat 32 i)))) (by omega)
    have hs' : (writeBytes fb (4 * pos blk N i) (encode 32 (BitVec.ofNat 32 i))).size =
        of.bytes.size := by rw [writeBytes_size]; exact hs
    have hw' : ∀ j < i + 1, readBytes (writeBytes fb (4 * pos blk N i)
        (encode 32 (BitVec.ofNat 32 i))) (4 * pos blk N j) 4 = encode 32 (BitVec.ofNat 32 j) := by
      intro j hj
      rcases Nat.lt_or_ge j i with hj' | hj'
      · have hne' := pos_ne blk hj' hi'
        have := pos_lt blk (show j < N by omega)
        rw [readBytes_four_ne _ _ _ _ (by omega) (by omega)]
        exact hw j hj'
      · obtain rfl : j = i := by omega
        exact readBytes_writeBytes_four _ _ _ (by omega)
    obtain ⟨fb', r1, r2, r3, hrun⟩ := ih (i + 1) _ (by omega) (by omega) hs' hw'
    refine ⟨fb', r1, r2, fun x hx => ?_, fun fuel => ?_⟩
    · rw [r3 x hx]
      rcases Nat.lt_or_ge x fb.size with hx' | hx'
      · rw [fallbackSimpleSort.writeBytes_get! _ _ _ _ hx', fallbackSimpleSort.encode32_length,
          ite_neg (by have := pos_lt blk hi'; omega)]
      · rw [getElem!_neg _ _ (by rw [writeBytes_size]; omega), getElem!_neg _ _ (by omega)]
    · rw [show fuel + (2 * (n + 1) + 1) = fuel + (2 * n + 1) + 1 + 1 by omega]
      simp only [run_step_succ, step, bb77, bb79, run_bind, bits_simp, Bits.run_branch, c,
        ↓reduceIte, run_pure, Bits.run_index, ix, g1, l1, ix2, g2, l2, s1, st1, ix3, g3, st2,
        one32, a2]
      exact hrun fuel

end

end Bzip2.Bridge.Fn.fallbackSort
