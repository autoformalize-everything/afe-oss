import fn.fallbackQSort3.Part

/-!
# `fallbackQSort3`: one iteration of the outer loop, and the loop

The outer loop of `blocksort.c:109-179`, from its head `bb27`, in the memories
`fm (stk E m L H) bf of bs` of `State.lean`:

* `run_pivot`: a pop of a range `[lo, hi]` with `hi - lo ≥ 10` and the choice of the pivot
  (`blocksort.c:111-133`), up to the partition's head `bb76`;
* `run_after`: from the partition's end `bb154`: the `continue` of `blocksort.c:164`, or the two
  `fvswap`s and the two `fpush`es (`blocksort.c:166-178`), back to `bb27`;
* `loop`: from `bb27` to the return, by induction on a measure of the stack.

`loop` also follows the Oracle's loop (`qrun`, `Oracle.lean`). The C's stack is the Oracle's with
empty entries between, since C pushes an empty part (`blocksort.c:169-178`) and the Oracle does not
(`ostack` drops them); popping one changes neither `fmap` nor `r`.
-/

namespace Bzip2.Bridge.Fn.fallbackQSort3

open Bzip2.Bridge
open Bzip2.Proofs.Compress.Fallback
open fallbackSimpleSort (fm Win Out Hyps Holds)
open private simpleSort from Bzip2.Oracle.Compress.FallbackSort

theorem one_toNat32 : (1 : BitVec 32).toNat = 1 := rfl

theorem b10 : ((1 : BitVec 32) == (0 : BitVec 32)) = false := by decide

/-! ## The stack of ranges, and its measure -/

/-- The number of words of a range `[x.1, x.2]`. -/
def sz (x : Int × Int) : Int := x.2 - x.1 + 1

/-- The measure of the stack `S 0, ..., S (n - 1)` that every iteration decreases: the sum of
`2 ^ size`. A pop removes a term; a partition replaces `2 ^ s` by `2 ^ a + 2 ^ b` with
`a + b < s`. -/
def mu (S : Nat → Int × Int) : Nat → Nat
  | 0 => 0
  | n + 1 => mu S n + 2 ^ (sz (S n)).toNat

theorem mu_congr (S S' : Nat → Int × Int) : ∀ n, (∀ i < n, S i = S' i) → mu S n = mu S' n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [mu]
    rw [mu_congr S S' n (fun i hi => h i (by omega)), h n (by omega)]

/-- `S` with `x` at `k` and `y` at `k + 1`. -/
def push2 (S : Nat → Int × Int) (k : Nat) (x y : Int × Int) : Nat → Int × Int :=
  fun i => if i = k then x else if i = k + 1 then y else S i

theorem mu_push2 (S : Nat → Int × Int) (k : Nat) (x y : Int × Int) :
    mu (push2 S k x y) (k + 2) = mu S k + 2 ^ (sz x).toNat + 2 ^ (sz y).toNat := by
  simp only [mu]
  rw [mu_congr (push2 S k x y) S k (fun i hi => by
    show (if i = k then x else if i = k + 1 then y else S i) = S i
    rw [if_neg (by omega), if_neg (by omega)])]
  simp [push2]

/-- The range `x` as the Oracle's stack has it: nothing if `x` is empty. -/
def ent (x : Int × Int) : List (Nat × Nat) := if x.1 ≤ x.2 then [(x.1.toNat, x.2.toNat)] else []

/-- The Oracle's stack for the stack `S 0, ..., S (n - 1)` of the C: the Oracle does not push the
empty ranges that C pushes (`blocksort.c:169-178`). -/
def ostack (S : Nat → Int × Int) : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 => ostack S n ++ ent (S n)

theorem ostack_congr (S S' : Nat → Int × Int) :
    ∀ n, (∀ i < n, S i = S' i) → ostack S n = ostack S' n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [ostack]
    rw [ostack_congr S S' n (fun i hi => h i (by omega)), h n (by omega)]

theorem ostack_push2 (S : Nat → Int × Int) (k : Nat) (x y : Int × Int) :
    ostack (push2 S k x y) (k + 2) = ostack S k ++ (ent x ++ ent y) := by
  simp only [ostack]
  rw [ostack_congr (push2 S k x y) S k (fun i hi => by
    show (if i = k then x else if i = k + 1 then y else S i) = S i
    rw [ite_eq_right (by omega), ite_eq_right (by omega)])]
  simp [push2]

/-- The part below the pivot, as the Oracle pushes it. -/
theorem ent_left (lo ltLo unLo : Int) (h0 : 0 ≤ lo) (h1 : lo ≤ ltLo) (h2 : ltLo ≤ unLo) :
    ent (lo, lo + unLo - ltLo - 1) =
      (Quick.leftRange lo.toNat unLo.toNat ltLo.toNat).toList := by
  unfold ent Quick.leftRange
  dsimp only
  by_cases h : lo ≤ lo + unLo - ltLo - 1
  · rw [ite_eq_left h, ite_eq_left (by omega)]
    simp only [Option.toList_some, List.cons.injEq, Prod.mk.injEq, true_and, and_true]
    omega
  · rw [ite_eq_right h, ite_eq_right (by omega)]
    rfl

/-- The part above the pivot, as the Oracle pushes it. -/
theorem ent_right (hi unHi gtHi : Int) (h0 : 0 ≤ hi) (h1 : unHi ≤ gtHi) (h2 : gtHi - unHi ≤ hi) :
    ent (hi - (gtHi - unHi) + 1, hi) = (Quick.rightRange hi.toNat unHi gtHi).toList := by
  unfold ent Quick.rightRange
  dsimp only
  by_cases h : hi - (gtHi - unHi) + 1 ≤ hi
  · rw [ite_eq_left h, ite_eq_left (by omega)]
    simp only [Option.toList_some, List.cons.injEq, Prod.mk.injEq, and_true]
    omega
  · rw [ite_eq_right h, ite_eq_right (by omega)]
    rfl

/-- The generator of `blocksort.c:126`, in `UInt32`, is the Oracle's: `32768` divides `2 ^ 32`. -/
theorem rng_toNat (r : BitVec 32) :
    ((r * 7621 + 1) % 32768 : BitVec 32).toNat = (r.toNat * 7621 + 1) % 32768 := by
  simp [BitVec.toNat_umod, BitVec.toNat_add, BitVec.toNat_mul]

/-- The potential that bounds the number of blocks the outer loop runs: the sum of
`size ^ 2 + 1` over the stack. A pop of a small range takes a term of at least `1` away; a
partition of a range of `s ≥ 11` words, which runs at most `10 * s + 26` blocks, replaces
`s ^ 2 + 1` by `a ^ 2 + b ^ 2 + 2` with `a + b < s`. -/
def phi (S : Nat → Int × Int) : Nat → Nat
  | 0 => 0
  | n + 1 => phi S n + ((sz (S n)).toNat * (sz (S n)).toNat + 1)

theorem phi_congr (S S' : Nat → Int × Int) : ∀ n, (∀ i < n, S i = S' i) → phi S n = phi S' n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [phi]
    rw [phi_congr S S' n (fun i hi => h i (by omega)), h n (by omega)]

theorem phi_push2 (S : Nat → Int × Int) (k : Nat) (x y : Int × Int) :
    phi (push2 S k x y) (k + 2) = phi S k + ((sz x).toNat * (sz x).toNat + 1) +
      ((sz y).toNat * (sz y).toNat + 1) := by
  simp only [phi]
  rw [phi_congr (push2 S k x y) S k (fun i hi => by
    show (if i = k then x else if i = k + 1 then y else S i) = S i
    rw [if_neg (by omega), if_neg (by omega)])]
  simp [push2]

/-- The block count of a partitioned range and the two pushes, against the potential. -/
theorem push_bound (s a b k2 j3 kI P : Nat) (h11 : 11 ≤ s) (hab : a + b + 1 ≤ s)
    (hk2 : k2 ≤ 6 * s + 12) (hj : j3 ≤ 4 * s + 8)
    (hkI : kI ≤ 8 * (P + (a * a + 1) + (b * b + 1)) + 2) :
    6 + k2 + j3 + kI ≤ 8 * (P + (s * s + 1)) + 2 := by
  have h1 : (a + b) * (a + b) ≤ (s - 1) * (s - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : a * a + b * b ≤ (a + b) * (a + b) := by nlinarith
  have h3 : (s - 1) * (s - 1) + 2 * s = s * s + 1 := by
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  omega

/-- The block count of a partitioned range that was all equal to the pivot (`continue`). -/
theorem cont_bound (s k2 kI P : Nat) (h11 : 11 ≤ s) (hk2 : k2 ≤ 6 * s + 12)
    (hkI : kI ≤ 8 * P + 2) : 6 + k2 + 1 + kI ≤ 8 * (P + (s * s + 1)) + 2 := by
  have : 11 * s ≤ s * s := Nat.mul_le_mul_right s h11
  omega

theorem pow_add_lt (A B C : Nat) (h : A + B + 1 ≤ C) (hC : 2 ≤ C) : 2 ^ A + 2 ^ B < 2 ^ C := by
  have h1 : 1 ≤ 2 ^ A := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  have h3 : 2 ^ A + 2 ^ B ≤ 2 ^ (A + B) + 1 := by rw [Nat.pow_add]; nlinarith
  have h4 : 2 ^ (A + B) ≤ 2 ^ (C - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : 2 ^ C = 2 * 2 ^ (C - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have h6 : 2 ^ 1 ≤ 2 ^ (C - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- The stack of the run, `S 0, ..., S (n - 1)`, as the two arrays hold it: each range lies in
`[loSt, hiSt]`, may be empty, and entry `i` has at most `(hiSt - loSt + 1) / 2 ^ i` words
(the smaller part is pushed last, `blocksort.c:172-178`). This bounds the depth. -/
structure Inv (loSt hiSt : Int) (L H : Nat → Option Nat) (S : Nat → Int × Int) (n : Nat) :
    Prop where
  len : n ≤ 28
  lo_w : ∀ i < n, L i = some (BitVec.ofInt 32 (S i).1).toNat
  hi_w : ∀ i < n, H i = some (BitVec.ofInt 32 (S i).2).toNat
  b_lo : ∀ i < n, loSt ≤ (S i).1
  b_le : ∀ i < n, (S i).1 ≤ (S i).2 + 1
  b_hi : ∀ i < n, (S i).2 ≤ hiSt
  depth : ∀ i < n, (2 : Int) ^ i * sz (S i) ≤ hiSt - loSt + 1

theorem Inv.pop {loSt hiSt : Int} {L H : Nat → Option Nat} {S : Nat → Int × Int} {k : Nat}
    (hi : Inv loSt hiSt L H S (k + 1)) : Inv loSt hiSt L H S k where
  len := by have := hi.len; omega
  lo_w i h := hi.lo_w i (by omega)
  hi_w i h := hi.hi_w i (by omega)
  b_lo i h := hi.b_lo i (by omega)
  b_le i h := hi.b_le i (by omega)
  b_hi i h := hi.b_hi i (by omega)
  depth i h := hi.depth i (by omega)

theorem Inv.push {loSt hiSt : Int} {L H : Nat → Option Nat} {S : Nat → Int × Int} {k : Nat}
    (hI : Inv loSt hiSt L H S (k + 1)) (x y : Int × Int) (hlen : k + 2 ≤ 28)
    (hx0 : loSt ≤ x.1) (hx1 : x.1 ≤ x.2 + 1) (hx2 : x.2 ≤ hiSt)
    (hy0 : loSt ≤ y.1) (hy1 : y.1 ≤ y.2 + 1) (hy2 : y.2 ≤ hiSt)
    (hdx : (2 : Int) ^ k * sz x ≤ hiSt - loSt + 1)
    (hdy : (2 : Int) ^ (k + 1) * sz y ≤ hiSt - loSt + 1) :
    Inv loSt hiSt (upd (upd L k (BitVec.ofInt 32 x.1).toNat) (k + 1) (BitVec.ofInt 32 y.1).toNat)
      (upd (upd H k (BitVec.ofInt 32 x.2).toNat) (k + 1) (BitVec.ofInt 32 y.2).toNat)
      (push2 S k x y) (k + 2) := by
  have cases3 : ∀ i, i < k + 2 → i < k ∨ i = k ∨ i = k + 1 := fun i hi => by omega
  have hS : ∀ i, i < k → push2 S k x y i = S i := fun i hi => by
    show (if i = k then x else if i = k + 1 then y else S i) = S i
    rw [if_neg (by omega), if_neg (by omega)]
  have hSk : push2 S k x y k = x := by simp [push2]
  have hSk1 : push2 S k x y (k + 1) = y := by simp [push2]
  have hu : ∀ (F : Nat → Option Nat) (a b i : Nat), i < k → upd (upd F k a) (k + 1) b i = F i :=
    fun F a b i hi => by simp only [upd]; rw [if_neg (by omega), if_neg (by omega)]
  have huk : ∀ (F : Nat → Option Nat) (a b : Nat), upd (upd F k a) (k + 1) b k = some a :=
    fun F a b => by simp [upd]
  have huk1 : ∀ (F : Nat → Option Nat) (a b : Nat), upd (upd F k a) (k + 1) b (k + 1) = some b :=
    fun F a b => by simp [upd]
  refine ⟨hlen, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_⟩
  all_goals rcases cases3 i hi with h | rfl | rfl
  · rw [hu _ _ _ _ h, hS _ h]; exact hI.lo_w i (by omega)
  · rw [huk, hSk]
  · rw [huk1, hSk1]
  · rw [hu _ _ _ _ h, hS _ h]; exact hI.hi_w i (by omega)
  · rw [huk, hSk]
  · rw [huk1, hSk1]
  · rw [hS _ h]; exact hI.b_lo i (by omega)
  · rw [hSk]; exact hx0
  · rw [hSk1]; exact hy0
  · rw [hS _ h]; exact hI.b_le i (by omega)
  · rw [hSk]; exact hx1
  · rw [hSk1]; exact hy1
  · rw [hS _ h]; exact hI.b_hi i (by omega)
  · rw [hSk]; exact hx2
  · rw [hSk1]; exact hy2
  · rw [hS _ h]; exact hI.depth i (by omega)
  · rw [hSk]; exact hdx
  · rw [hSk1]; exact hdy

/-- Words `lo .. hi` of `bs'` and the rest of `bs` make a window `[loSt, hiSt]` again. -/
theorem win_join {bs0 bs bs' : Array Byte} {loSt hiSt lo hi : Int} {N : Nat}
    (hsz : 4 * (hiSt + 1) ≤ (bs.size : Int)) (h0 : 0 ≤ loSt) (hl : loSt ≤ lo) (hh : hi ≤ hiSt)
    (hw : Win bs loSt hiSt N) (ho : Out bs0 bs loSt hiSt) (hw' : Win bs' lo hi N)
    (ho' : Out bs bs' lo hi) : Win bs' loSt hiSt N ∧ Out bs0 bs' loSt hiSt := by
  refine ⟨fun j hj0 hj1 => ?_, ho'.1.trans ho.1, fun i hi' => ?_⟩
  · by_cases hj : lo ≤ j ∧ j ≤ hi
    · exact hw' j hj.1 hj.2
    · obtain ⟨v, hv, hvN⟩ := hw j hj0 hj1
      refine ⟨v, ?_, hvN⟩
      have hs' := ho'.1
      unfold FW at *
      rw [readBytes_four _ _ (by omega), ho'.2 _ (by omega), ho'.2 _ (by omega),
        ho'.2 _ (by omega), ho'.2 _ (by omega), ← readBytes_four _ _ (by omega)]
      exact hv
  · rw [ho'.2 i (by omega), ho.2 i hi']

theorem win_sub {bs : Array Byte} {loSt hiSt lo hi : Int} {N : Nat} (hw : Win bs loSt hiSt N)
    (hl : loSt ≤ lo) (hh : hi ≤ hiSt) : Win bs lo hi N :=
  fun j h0 h1 => hw j (by omega) (by omega)

section
variable {E : Env} {m : Mem} {bf be : Nat} {of oe : Obj} {hiSt : Int} {N : Nat}

/-- **A pop of a large range, and the pivot** (`blocksort.c:111-133`): from the loop head with
`sp = k + 1 < 99` and `stackLo[k] = lo`, `stackHi[k] = hi`, `hi - lo ≥ 10`, six blocks pop the
range, step `r` and load the pivot `med = eclass[fmap[p]]` for `p` one of `lo`, `(lo + hi) >> 1`,
`hi`. -/
theorem run_pivot (h : Hyps m bf be of oe hiSt N)
    (he : ∀ x < N, ∀ c : BitVec 32, readBytes oe.bytes (4 * x) 4 = encode 32 c → c.toNat < 2 ^ 31)
    (loSt : Int) (h0 : 0 ≤ loSt) (h30 : hiSt < 2 ^ 30)
    (r : BitVec 32) (k : Nat) (hk : k + 1 < 99) (L H : Nat → Option Nat) (lo hi : Int)
    (hL : L k = some (BitVec.ofInt 32 lo).toNat) (hH : H k = some (BitVec.ofInt 32 hi).toNat)
    (hl : loSt ≤ lo) (hh : hi ≤ hiSt) (hbig : 10 ≤ hi - lo) (bs : Array Byte)
    (hs : bs.size = of.bytes.size) (hw : Win bs loSt hiSt N) :
    ∃ med : BitVec 32, med.toNat < 2 ^ 31 ∧ (∃ j, lo ≤ j ∧ j ≤ hi ∧ EC oe.bytes bs j med) ∧
      (∀ p eclass, Holds bs loSt hiSt p → Holds oe.bytes 0 (N - 1 : Int) eclass →
        Quick.pivotKey p eclass ((r.toNat * 7621 + 1) % 32768) lo.toNat hi.toNat = med.toNat) ∧
      ∀ fuel, (Step.run (step E) (fuel + 6)
          (.bb27 r (BitVec.ofNat 32 (k + 1)) (.mem bf 0) (.mem be 0) (.mem m.size 0)
            (.mem (m.size + 1) 0))).run (fm (stk E m L H) bf of bs) =
        (Step.run (step E) fuel
          (.bb76 (BitVec.ofInt 32 hi) (BitVec.ofInt 32 lo) (BitVec.ofInt 32 hi) (BitVec.ofInt 32 lo)
            (.mem bf 0) (.mem be 0) (.mem m.size 0) (.mem (m.size + 1) 0) (BitVec.ofNat 32 k)
            (BitVec.ofInt 32 lo) (BitVec.ofInt 32 hi) (((r * 7621 + 1) % 32768 : BitVec 32)) med)).run
          (fm (stk E m L H) bf of bs) := by
  have hb : bf < m.size := fallbackSimpleSort.lt_size_of_get? h.f_obj
  have h' := stk_hyps h E L H
  have hsz := h.f_size
  have hk31 : k + 1 < 2 ^ 31 := by omega
  have c0 : BitVec.slt 0 (BitVec.ofNat 32 (k + 1)) = true := by
    rw [zero32, slt_ofNat32 0 (k + 1) (by omega) hk31]; simp
  have c1 : BitVec.slt (BitVec.ofNat 32 (k + 1)) 99 = true := by
    rw [show (99 : BitVec 32) = BitVec.ofNat 32 99 from rfl,
      slt_ofNat32 (k + 1) 99 hk31 (by omega)]; simp; omega
  have ix : ((BitVec.ofNat 32 k).signExtend 64).toInt = (k : Int) :=
    toInt_signExtend_ofNat32 k (by omega)
  have g1 := run_gep_arr (fm_lo (E := E) (of := of) hb L H bs) ((k : Int) * 4) (by omega) (by omega)
  have g2 := run_gep_arr (fm_hi (E := E) (of := of) hb L H bs) ((k : Int) * 4) (by omega) (by omega)
  have l1 := run_load_arr (fm_lo (E := E) (of := of) hb L H bs) k (by omega) _ hL
  have l2 := run_load_arr (fm_hi (E := E) (of := of) hb L H bs) k (by omega) _ hH
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at l1 l2
  have s1 := run_sub_ofInt hi lo (fm (stk E m L H) bf of bs) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have c2 : BitVec.slt (BitVec.ofInt 32 (hi - lo)) 10 = false := by
    rw [ofInt_ten32, slt_ofInt32 _ _ (by omega) (by omega) (by omega) (by omega)]; simp; omega
  have mu := run_mul (a := r) (b := (7621 : BitVec 32)) (m := fm (stk E m L H) bf of bs)
    (nsw := false) (nuw := false) (by simp) (by simp)
  have ad := run_add_plain (r * 7621) 1 (fm (stk E m L H) bf of bs)
  have u1 := run_urem (a := r * 7621 + 1) (b := (32768 : BitVec 32))
    (m := fm (stk E m L H) bf of bs) (by decide)
  have u2 := run_urem (a := (r * 7621 + 1) % 32768) (b := (3 : BitVec 32))
    (m := fm (stk E m L H) bf of bs) (by decide)
  -- the three choices of the pivot's position
  have hpos : ∃ p, lo ≤ p ∧ p ≤ hi ∧ p.toNat =
      (if (r.toNat * 7621 + 1) % 32768 % 3 == 0 then lo.toNat
        else if (r.toNat * 7621 + 1) % 32768 % 3 == 1 then (lo.toNat + hi.toNat) / 2
        else hi.toNat) ∧ ∀ fuel, ∀ (w c : BitVec 32), FW bs p w → w.toNat < N →
      readBytes oe.bytes (4 * w.toNat) 4 = encode 32 c →
      (Step.run (step E) (fuel + 6)
          (.bb27 r (BitVec.ofNat 32 (k + 1)) (.mem bf 0) (.mem be 0) (.mem m.size 0)
            (.mem (m.size + 1) 0))).run (fm (stk E m L H) bf of bs) =
        (Step.run (step E) fuel
          (.bb76 (BitVec.ofInt 32 hi) (BitVec.ofInt 32 lo) (BitVec.ofInt 32 hi) (BitVec.ofInt 32 lo)
            (.mem bf 0) (.mem be 0) (.mem m.size 0) (.mem (m.size + 1) 0) (BitVec.ofNat 32 k)
            (BitVec.ofInt 32 lo) (BitVec.ofInt 32 hi) (((r * 7621 + 1) % 32768 : BitVec 32)) c)).run
          (fm (stk E m L H) bf of bs) := by
    have pre : ∀ fuel, fuel + 6 = fuel + 1 + 1 + 1 + 1 + 1 + 1 := fun _ => rfl
    have r3 : ((r * 7621 + 1) % 32768 % 3 : BitVec 32).toNat =
        (r.toNat * 7621 + 1) % 32768 % 3 := by
      rw [BitVec.toNat_umod, rng_toNat]; rfl
    by_cases e0 : (r * 7621 + 1) % 32768 % 3 = 0
    · have n0 : (r.toNat * 7621 + 1) % 32768 % 3 = 0 := by rw [← r3, e0]; rfl
      refine ⟨lo, le_refl _, by omega, by simp [n0], fun fuel w c hwv hwN hcv => ?_⟩
      have x1 := toInt_sext lo (by omega) (by omega)
      have gf := fallbackSimpleSort.gep_f h' bs hs lo (by omega) (by omega)
      have lf := fallbackSimpleSort.load_f h' bs hs lo (by omega) (by omega) w hwv
      have x2 := fallbackSimpleSort.toInt_setWidth_lt w
      have ge := fallbackSimpleSort.gep_e h' bs w.toNat hwN
      have le := load_e' h' bs w.toNat hwN c hcv
      rw [pre]
      simp only [run_step_succ, step, bb27, bb29, bb32, bb43, bb49, bb75, run_bind, bits_simp,
        Bits.run_branch, c0, c1, ↓reduceIte, run_pure,
        run_add_minus_one32 (k + 1) _ (by omega) hk31, Nat.add_sub_cancel, Bits.run_index, ix,
        g1, g2, l1, l2, s1, c2, Bool.false_eq_true, mu, ad, u1, u2, Bits.run_switch, e0,
        beq_self_eq_true, x1, gf, lf, x2, ge, le]
    · by_cases e1 : (r * 7621 + 1) % 32768 % 3 = 1
      · have n1 : (r.toNat * 7621 + 1) % 32768 % 3 = 1 := by rw [← r3, e1]; rfl
        refine ⟨(lo + hi) / 2, by omega, by omega, by simp [n1]; omega,
          fun fuel w c hwv hwN hcv => ?_⟩
        have a1 := run_add_ofInt lo hi (fm (stk E m L H) bf of bs) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
        have sh := run_ashr (a := BitVec.ofInt 32 (lo + hi)) (b := (1 : BitVec 32))
          (m := fm (stk E m L H) bf of bs) (by decide)
        rw [one_toNat32, sshiftRight_ofInt (lo + hi) (by omega) (by omega)] at sh
        have x1 := toInt_sext ((lo + hi) / 2) (by omega) (by omega)
        have gf := fallbackSimpleSort.gep_f h' bs hs ((lo + hi) / 2) (by omega) (by omega)
        have lf := fallbackSimpleSort.load_f h' bs hs ((lo + hi) / 2) (by omega) (by omega) w hwv
        have x2 := fallbackSimpleSort.toInt_setWidth_lt w
        have ge := fallbackSimpleSort.gep_e h' bs w.toNat hwN
        have le := load_e' h' bs w.toNat hwN c hcv
        have n0 : ((r * 7621 + 1) % 32768 % 3 == (0 : BitVec 32)) = false := by simpa using e0
        rw [pre]
        simp only [run_step_succ, step, bb27, bb29, bb32, bb43, bb58, bb75, run_bind, bits_simp,
          Bits.run_branch, c0, c1, ↓reduceIte, run_pure,
          run_add_minus_one32 (k + 1) _ (by omega) hk31, Nat.add_sub_cancel, Bits.run_index, ix,
          g1, g2, l1, l2, s1, c2, Bool.false_eq_true, mu, ad, u1, u2, Bits.run_switch, n0, e1,
          beq_self_eq_true, b10, a1, sh, x1, gf, lf, x2, ge, le]
      · have n0' : (r.toNat * 7621 + 1) % 32768 % 3 ≠ 0 := by
          rw [← r3]; exact fun e => e0 (BitVec.eq_of_toNat_eq e)
        have n1' : (r.toNat * 7621 + 1) % 32768 % 3 ≠ 1 := by
          rw [← r3]; exact fun e => e1 (BitVec.eq_of_toNat_eq e)
        refine ⟨hi, by omega, le_refl _, by simp [n0', n1'], fun fuel w c hwv hwN hcv => ?_⟩
        have x1 := toInt_sext hi (by omega) (by omega)
        have gf := fallbackSimpleSort.gep_f h' bs hs hi (by omega) (by omega)
        have lf := fallbackSimpleSort.load_f h' bs hs hi (by omega) (by omega) w hwv
        have x2 := fallbackSimpleSort.toInt_setWidth_lt w
        have ge := fallbackSimpleSort.gep_e h' bs w.toNat hwN
        have le := load_e' h' bs w.toNat hwN c hcv
        have n0 : ((r * 7621 + 1) % 32768 % 3 == (0 : BitVec 32)) = false := by simpa using e0
        have n1 : ((r * 7621 + 1) % 32768 % 3 == (1 : BitVec 32)) = false := by simpa using e1
        rw [pre]
        simp only [run_step_succ, step, bb27, bb29, bb32, bb43, bb67, bb75, run_bind, bits_simp,
          Bits.run_branch, c0, c1, ↓reduceIte, run_pure,
          run_add_minus_one32 (k + 1) _ (by omega) hk31, Nat.add_sub_cancel, Bits.run_index, ix,
          g1, g2, l1, l2, s1, c2, Bool.false_eq_true, mu, ad, u1, u2, Bits.run_switch, n0, n1,
          x1, gf, lf, x2, ge, le]
  obtain ⟨p, hp0, hp1, hpp, hrun⟩ := hpos
  obtain ⟨w, c, hwv, hwN, hcv, hc31⟩ := word_at h he hw p (by omega) (by omega)
  refine ⟨c, hc31, ⟨p, hp0, hp1, w, hwv, hcv⟩, fun q eclass hq hke => ?_,
    fun fuel => hrun fuel w c hwv hwN hcv⟩
  unfold Quick.pivotKey
  rw [← hpp]
  exact hq.key hke (i := p) (by omega) (by omega) (by omega) hwv hwN hcv

/-- `n = fmin (ltLo - lo, unLo - ltLo)` and the start of `fvswap (lo, unLo - n, n)`
(`blocksort.c:166`, block `bb157`). -/
theorem run_157 (M0 : Mem) (fp ep pi pj : Ptr) (a33 a46 : Bits 32) (lo hi ltLo unLo gtHi unHi : Int)
    (b0 : 0 ≤ lo) (b1 : lo ≤ ltLo) (b2 : ltLo ≤ unLo) (b3 : unLo < 2 ^ 31) :
    ∃ n1, 0 ≤ n1 ∧ n1 ≤ ltLo - lo ∧ n1 ≤ unLo - ltLo ∧ n1 = min (ltLo - lo) (unLo - ltLo) ∧
      ∀ fuel,
      (Step.run (step E) (fuel + 1) (.bb157 fp ep pi pj a33 (BitVec.ofInt 32 lo)
        (BitVec.ofInt 32 hi) a46 (BitVec.ofInt 32 ltLo) (BitVec.ofInt 32 unLo)
        (BitVec.ofInt 32 gtHi) (BitVec.ofInt 32 unHi))).run M0 =
      (Step.run (step E) fuel (.bb168 (BitVec.ofInt 32 lo) (BitVec.ofInt 32 (unLo - n1))
        (BitVec.ofInt 32 n1) fp ep pi pj a33 (BitVec.ofInt 32 lo) (BitVec.ofInt 32 hi) a46
        (BitVec.ofInt 32 ltLo) (BitVec.ofInt 32 unLo) (BitVec.ofInt 32 gtHi)
        (BitVec.ofInt 32 unHi))).run M0 := by
  have s1 := run_sub_ofInt ltLo lo M0 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have s2 := run_sub_ofInt unLo ltLo M0 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have c1 := slt_ofInt32 (ltLo - lo) (unLo - ltLo) (by omega) (by omega) (by omega) (by omega)
  by_cases hc : ltLo - lo < unLo - ltLo
  · have s3 := run_sub_ofInt unLo (ltLo - lo) M0 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    refine ⟨ltLo - lo, by omega, le_refl _, by omega, by omega, fun fuel => ?_⟩
    simp only [run_step_succ, step, bb157, run_bind, bits_simp, s1, s2, c1, decide_eq_true hc,
      Bits.run_select, ↓reduceIte, s3, run_pure]
  · have s3 := run_sub_ofInt unLo (unLo - ltLo) M0 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    refine ⟨unLo - ltLo, by omega, by omega, le_refl _, by omega, fun fuel => ?_⟩
    simp only [run_step_succ, step, bb157, run_bind, bits_simp, s1, s2, c1, decide_eq_false hc,
      Bits.run_select, Bool.false_eq_true, ↓reduceIte, s3, run_pure]

/-- `m = fmin (hi - gtHi, gtHi - unHi)` and the start of `fvswap (unLo, hi - m + 1, m)`
(`blocksort.c:167`, block `bb184`). -/
theorem run_184 (M0 : Mem) (fp ep pi pj : Ptr) (a33 a36 a46 : Bits 32) (hi ltLo unLo gtHi unHi : Int)
    (b0 : -1 ≤ unHi) (b1 : unHi ≤ gtHi) (b2 : gtHi ≤ hi) (b3 : hi < 2 ^ 30) :
    ∃ m1, 0 ≤ m1 ∧ m1 ≤ hi - gtHi ∧ m1 ≤ gtHi - unHi ∧ m1 = min (hi - gtHi) (gtHi - unHi) ∧
      ∀ fuel,
      (Step.run (step E) (fuel + 1) (.bb184 fp ep pi pj a33 a36
        (BitVec.ofInt 32 hi) a46 (BitVec.ofInt 32 ltLo) (BitVec.ofInt 32 unLo)
        (BitVec.ofInt 32 gtHi) (BitVec.ofInt 32 unHi))).run M0 =
      (Step.run (step E) fuel (.bb196 (BitVec.ofInt 32 unLo) (BitVec.ofInt 32 (hi - m1 + 1))
        (BitVec.ofInt 32 m1) fp ep pi pj a33 a36 (BitVec.ofInt 32 hi) a46
        (BitVec.ofInt 32 ltLo) (BitVec.ofInt 32 unLo) (BitVec.ofInt 32 gtHi)
        (BitVec.ofInt 32 unHi))).run M0 := by
  have s1 := run_sub_ofInt hi gtHi M0 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have s2 := run_sub_ofInt gtHi unHi M0 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have c1 := slt_ofInt32 (hi - gtHi) (gtHi - unHi) (by omega) (by omega) (by omega) (by omega)
  by_cases hc : hi - gtHi < gtHi - unHi
  · have s3 := run_sub_ofInt hi (hi - gtHi) M0 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have a1 := run_add_ofInt (hi - (hi - gtHi)) 1 M0 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    refine ⟨hi - gtHi, by omega, le_refl _, by omega, by omega, fun fuel => ?_⟩
    simp only [run_step_succ, step, bb184, run_bind, bits_simp, s1, s2, c1, decide_eq_true hc,
      Bits.run_select, ↓reduceIte, s3, ofInt_one32, a1, run_pure]
  · have s3 := run_sub_ofInt hi (gtHi - unHi) M0 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have a1 := run_add_ofInt (hi - (gtHi - unHi)) 1 M0 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    refine ⟨gtHi - unHi, by omega, by omega, le_refl _, by omega, fun fuel => ?_⟩
    simp only [run_step_succ, step, bb184, run_bind, bits_simp, s1, s2, c1, decide_eq_false hc,
      Bits.run_select, Bool.false_eq_true, ↓reduceIte, s3, ofInt_one32, a1, run_pure]

/-- `n = lo + unLo - ltLo - 1`, `m = hi - (gtHi - unHi) + 1` and the comparison of the two parts
(`blocksort.c:169-172`, block `bb212`). -/
theorem run_212 (M0 : Mem) (fp ep pi pj : Ptr) (a33 a46 : Bits 32) (lo hi ltLo unLo gtHi : Int)
    (b0 : 0 ≤ lo) (b1 : lo ≤ ltLo) (b2 : ltLo ≤ unLo) (b3 : unLo ≤ gtHi + 1) (b4 : gtHi ≤ hi)
    (b5 : hi < 2 ^ 30) (b6 : lo + 10 ≤ hi) (fuel : Nat) :
    (Step.run (step E) (fuel + 1) (.bb212 fp ep pi pj a33 (BitVec.ofInt 32 lo)
        (BitVec.ofInt 32 hi) a46 (BitVec.ofInt 32 ltLo) (BitVec.ofInt 32 unLo)
        (BitVec.ofInt 32 gtHi) (BitVec.ofInt 32 (unLo - 1)))).run M0 =
      if hi - (hi - (gtHi - (unLo - 1)) + 1) < lo + unLo - ltLo - 1 - lo then
        (Step.run (step E) fuel (.bb222 fp ep pi pj a33 (BitVec.ofInt 32 lo) (BitVec.ofInt 32 hi)
          a46 (BitVec.ofInt 32 (lo + unLo - ltLo - 1))
          (BitVec.ofInt 32 (hi - (gtHi - (unLo - 1)) + 1)))).run M0
      else
        (Step.run (step E) fuel (.bb233 fp ep pi pj a33 (BitVec.ofInt 32 lo) (BitVec.ofInt 32 hi)
          a46 (BitVec.ofInt 32 (lo + unLo - ltLo - 1))
          (BitVec.ofInt 32 (hi - (gtHi - (unLo - 1)) + 1)))).run M0 := by
  have a1 := run_add_ofInt lo unLo M0 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have s1 := run_sub_ofInt (lo + unLo) ltLo M0 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have s2 := run_sub_ofInt (lo + unLo - ltLo) 1 M0 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have s3 := run_sub_ofInt gtHi (unLo - 1) M0 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have s4 := run_sub_ofInt hi (gtHi - (unLo - 1)) M0 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have a2 := run_add_ofInt (hi - (gtHi - (unLo - 1))) 1 M0 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have s5 := run_sub_ofInt (lo + unLo - ltLo - 1) lo M0 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have s6 := run_sub_ofInt hi (hi - (gtHi - (unLo - 1)) + 1) M0 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have c1 := slt_ofInt32 (hi - (hi - (gtHi - (unLo - 1)) + 1)) (lo + unLo - ltLo - 1 - lo)
    (by omega) (by omega) (by omega) (by omega)
  by_cases hc : hi - (hi - (gtHi - (unLo - 1)) + 1) < lo + unLo - ltLo - 1 - lo
  · rw [ite_cond_eq_true _ _ (eq_true hc)]
    simp only [run_step_succ, step, bb212, run_bind, bits_simp, ofInt_one32, a1, s1, s2, s3, s4,
      a2, s5, s6, c1, decide_eq_true hc, Bits.run_branch, ↓reduceIte, run_pure]
  · rw [ite_cond_eq_false _ _ (eq_false hc)]
    simp only [run_step_succ, step, bb212, run_bind, bits_simp, ofInt_one32, a1, s1, s2, s3, s4,
      a2, s5, s6, c1, decide_eq_false hc, Bits.run_branch, Bool.false_eq_true, ↓reduceIte,
      run_pure]

/-- **The pushes when the left part is larger** (`blocksort.c:173-174`, blocks `bb222` and `bb244`): `stackLo[k] = lo`,
`stackHi[k] = nn`, `stackLo[k + 1] = mm`, `stackHi[k + 1] = hi`, and back to the loop
head with `sp = k + 2`. -/
theorem run_222 (h : Hyps m bf be of oe hiSt N) (k : Nat) (hk : k + 2 ≤ 99)
    (L H : Nat → Option Nat) (bs : Array Byte) (fp ep : Ptr) (r' : BitVec 32) (lo hi nn mm : Int)
    (fuel : Nat) :
    (Step.run (step E) (fuel + 2) (.bb222 fp ep (.mem m.size 0) (.mem (m.size + 1) 0)
        (BitVec.ofNat 32 k) (BitVec.ofInt 32 lo) (BitVec.ofInt 32 hi) r' (BitVec.ofInt 32 nn)
        (BitVec.ofInt 32 mm))).run (fm (stk E m L H) bf of bs) =
      (Step.run (step E) fuel (.bb27 r' (BitVec.ofNat 32 (k + 2)) fp ep (.mem m.size 0)
        (.mem (m.size + 1) 0))).run
        (fm (stk E m (upd (upd L k (BitVec.ofInt 32 lo).toNat) (k + 1) (BitVec.ofInt 32 mm).toNat)
          (upd (upd H k (BitVec.ofInt 32 nn).toNat) (k + 1) (BitVec.ofInt 32 hi).toNat)) bf of bs) := by
  have hb : bf < m.size := fallbackSimpleSort.lt_size_of_get? h.f_obj
  have ix0 := toInt_signExtend_ofNat32 k (by omega)
  have ix1 := toInt_signExtend_ofNat32 (k + 1) (by omega)
  have g1 := run_gep_arr (fm_lo (E := E) (of := of) hb L H bs) ((k : Int) * 4) (by omega) (by omega)
  have st1 := run_store_arr (fm_lo (E := E) (of := of) hb L H bs) k (by omega) (BitVec.ofInt 32 lo)
  rw [fm_set_lo hb] at st1
  have g2 := run_gep_arr (fm_hi (E := E) (of := of) hb (upd L k (BitVec.ofInt 32 lo).toNat) H bs) ((k : Int) * 4) (by omega) (by omega)
  have st2 := run_store_arr (fm_hi (E := E) (of := of) hb (upd L k (BitVec.ofInt 32 lo).toNat) H bs) k (by omega) (BitVec.ofInt 32 nn)
  rw [fm_set_hi hb] at st2
  have a1 := run_add_ofNat32 k 1 (fm (stk E m (upd L k (BitVec.ofInt 32 lo).toNat) (upd H k (BitVec.ofInt 32 nn).toNat)) bf of bs) (by omega)
  have g3 := run_gep_arr (fm_lo (E := E) (of := of) hb (upd L k (BitVec.ofInt 32 lo).toNat) (upd H k (BitVec.ofInt 32 nn).toNat) bs) (((k + 1 : Nat) : Int) * 4)
    (by omega) (by omega)
  have st3 := run_store_arr (fm_lo (E := E) (of := of) hb (upd L k (BitVec.ofInt 32 lo).toNat) (upd H k (BitVec.ofInt 32 nn).toNat) bs) (k + 1) (by omega)
    (BitVec.ofInt 32 mm)
  rw [fm_set_lo hb] at st3
  have g4 := run_gep_arr (fm_hi (E := E) (of := of) hb (upd (upd L k (BitVec.ofInt 32 lo).toNat) (k + 1) (BitVec.ofInt 32 mm).toNat) (upd H k (BitVec.ofInt 32 nn).toNat) bs)
    (((k + 1 : Nat) : Int) * 4) (by omega) (by omega)
  have st4 := run_store_arr (fm_hi (E := E) (of := of) hb (upd (upd L k (BitVec.ofInt 32 lo).toNat) (k + 1) (BitVec.ofInt 32 mm).toNat) (upd H k (BitVec.ofInt 32 nn).toNat) bs)
    (k + 1) (by omega) (BitVec.ofInt 32 hi)
  rw [fm_set_hi hb] at st4
  have a2 := run_add_ofNat32 (k + 1) 1 (fm (stk E m (upd (upd L k (BitVec.ofInt 32 lo).toNat) (k + 1) (BitVec.ofInt 32 mm).toNat)
    (upd (upd H k (BitVec.ofInt 32 nn).toNat) (k + 1) (BitVec.ofInt 32 hi).toNat)) bf of bs) (by omega)
  rw [show fuel + 2 = fuel + 1 + 1 by rfl]
  simp only [run_step_succ, step, bb222, bb244, run_bind, bits_simp, Bits.run_index, ix0, g1, st1, g2,
    st2, one32, a1, ix1, g3, st3, g4, st4, a2, run_pure]

/-- **The pushes when the right part is not smaller** (`blocksort.c:176-177`, blocks `bb233` and `bb244`): `stackLo[k] = mm`,
`stackHi[k] = hi`, `stackLo[k + 1] = lo`, `stackHi[k + 1] = nn`, and back to the loop
head with `sp = k + 2`. -/
theorem run_233 (h : Hyps m bf be of oe hiSt N) (k : Nat) (hk : k + 2 ≤ 99)
    (L H : Nat → Option Nat) (bs : Array Byte) (fp ep : Ptr) (r' : BitVec 32) (lo hi nn mm : Int)
    (fuel : Nat) :
    (Step.run (step E) (fuel + 2) (.bb233 fp ep (.mem m.size 0) (.mem (m.size + 1) 0)
        (BitVec.ofNat 32 k) (BitVec.ofInt 32 lo) (BitVec.ofInt 32 hi) r' (BitVec.ofInt 32 nn)
        (BitVec.ofInt 32 mm))).run (fm (stk E m L H) bf of bs) =
      (Step.run (step E) fuel (.bb27 r' (BitVec.ofNat 32 (k + 2)) fp ep (.mem m.size 0)
        (.mem (m.size + 1) 0))).run
        (fm (stk E m (upd (upd L k (BitVec.ofInt 32 mm).toNat) (k + 1) (BitVec.ofInt 32 lo).toNat)
          (upd (upd H k (BitVec.ofInt 32 hi).toNat) (k + 1) (BitVec.ofInt 32 nn).toNat)) bf of bs) := by
  have hb : bf < m.size := fallbackSimpleSort.lt_size_of_get? h.f_obj
  have ix0 := toInt_signExtend_ofNat32 k (by omega)
  have ix1 := toInt_signExtend_ofNat32 (k + 1) (by omega)
  have g1 := run_gep_arr (fm_lo (E := E) (of := of) hb L H bs) ((k : Int) * 4) (by omega) (by omega)
  have st1 := run_store_arr (fm_lo (E := E) (of := of) hb L H bs) k (by omega) (BitVec.ofInt 32 mm)
  rw [fm_set_lo hb] at st1
  have g2 := run_gep_arr (fm_hi (E := E) (of := of) hb (upd L k (BitVec.ofInt 32 mm).toNat) H bs) ((k : Int) * 4) (by omega) (by omega)
  have st2 := run_store_arr (fm_hi (E := E) (of := of) hb (upd L k (BitVec.ofInt 32 mm).toNat) H bs) k (by omega) (BitVec.ofInt 32 hi)
  rw [fm_set_hi hb] at st2
  have a1 := run_add_ofNat32 k 1 (fm (stk E m (upd L k (BitVec.ofInt 32 mm).toNat) (upd H k (BitVec.ofInt 32 hi).toNat)) bf of bs) (by omega)
  have g3 := run_gep_arr (fm_lo (E := E) (of := of) hb (upd L k (BitVec.ofInt 32 mm).toNat) (upd H k (BitVec.ofInt 32 hi).toNat) bs) (((k + 1 : Nat) : Int) * 4)
    (by omega) (by omega)
  have st3 := run_store_arr (fm_lo (E := E) (of := of) hb (upd L k (BitVec.ofInt 32 mm).toNat) (upd H k (BitVec.ofInt 32 hi).toNat) bs) (k + 1) (by omega)
    (BitVec.ofInt 32 lo)
  rw [fm_set_lo hb] at st3
  have g4 := run_gep_arr (fm_hi (E := E) (of := of) hb (upd (upd L k (BitVec.ofInt 32 mm).toNat) (k + 1) (BitVec.ofInt 32 lo).toNat) (upd H k (BitVec.ofInt 32 hi).toNat) bs)
    (((k + 1 : Nat) : Int) * 4) (by omega) (by omega)
  have st4 := run_store_arr (fm_hi (E := E) (of := of) hb (upd (upd L k (BitVec.ofInt 32 mm).toNat) (k + 1) (BitVec.ofInt 32 lo).toNat) (upd H k (BitVec.ofInt 32 hi).toNat) bs)
    (k + 1) (by omega) (BitVec.ofInt 32 nn)
  rw [fm_set_hi hb] at st4
  have a2 := run_add_ofNat32 (k + 1) 1 (fm (stk E m (upd (upd L k (BitVec.ofInt 32 mm).toNat) (k + 1) (BitVec.ofInt 32 lo).toNat)
    (upd (upd H k (BitVec.ofInt 32 hi).toNat) (k + 1) (BitVec.ofInt 32 nn).toNat)) bf of bs) (by omega)
  rw [show fuel + 2 = fuel + 1 + 1 by rfl]
  simp only [run_step_succ, step, bb233, bb244, run_bind, bits_simp, Bits.run_index, ix0, g1, st1, g2,
    st2, one32, a1, ix1, g3, st3, g4, st4, a2, run_pure]

/-- **After the partition** (`blocksort.c:164-178`): from `bb154` back to the loop head. Either
`gtHi < ltLo` (every word equalled the pivot) and the loop goes on with `sp = k` (`continue`), or
the two `fvswap`s move the equal words to the middle and two `fpush`es put the parts
`[lo, n]` and `[m, hi]` at `k` and `k + 1`, the larger one first (`x`, then `y`). -/
theorem run_after (h : Hyps m bf be of oe hiSt N) (loSt : Int) (h0 : 0 ≤ loSt)
    (h30 : hiSt < 2 ^ 30) (r' : BitVec 32) (k : Nat) (hk : k + 2 ≤ 99) (L H : Nat → Option Nat)
    (lo hi ltLo unLo gtHi : Int) (hl : loSt ≤ lo) (hh : hi ≤ hiSt) (hbig : lo + 10 ≤ hi)
    (b1 : lo ≤ ltLo) (b2 : ltLo ≤ unLo) (b3 : unLo ≤ gtHi + 1) (b4 : gtHi ≤ hi)
    (bs : Array Byte) (hs : bs.size = of.bytes.size) (hw : Win bs loSt hiSt N)
    (ho : Out of.bytes bs loSt hiSt) :
    (gtHi < ltLo ∧ ∀ fuel, (Step.run (step E) (fuel + 1)
        (.bb154 (.mem bf 0) (.mem be 0) (.mem m.size 0) (.mem (m.size + 1) 0) (BitVec.ofNat 32 k)
          (BitVec.ofInt 32 lo) (BitVec.ofInt 32 hi) r' (BitVec.ofInt 32 ltLo) (BitVec.ofInt 32 unLo)
          (BitVec.ofInt 32 gtHi) (BitVec.ofInt 32 (unLo - 1)))).run (fm (stk E m L H) bf of bs) =
      (Step.run (step E) fuel (.bb27 r' (BitVec.ofNat 32 k) (.mem bf 0) (.mem be 0)
        (.mem m.size 0) (.mem (m.size + 1) 0))).run (fm (stk E m L H) bf of bs)) ∨
    (ltLo ≤ gtHi ∧ ∃ (j : Nat) (bs' : Array Byte) (x y : Int × Int), bs'.size = of.bytes.size ∧
      Win bs' loSt hiSt N ∧ Out of.bytes bs' loSt hiSt ∧
      ((x = (lo, lo + unLo - ltLo - 1) ∧ y = (hi - (gtHi - (unLo - 1)) + 1, hi) ∧
          hi - (hi - (gtHi - (unLo - 1)) + 1) < lo + unLo - ltLo - 1 - lo) ∨
        (x = (hi - (gtHi - (unLo - 1)) + 1, hi) ∧ y = (lo, lo + unLo - ltLo - 1) ∧
          ¬ hi - (hi - (gtHi - (unLo - 1)) + 1) < lo + unLo - ltLo - 1 - lo)) ∧
      (∀ p, Holds bs loSt hiSt p →
        Holds bs' loSt hiSt (Partition.swapBlock
          (Partition.swapBlock p lo.toNat
            (unLo.toNat - min (ltLo.toNat - lo.toNat) (unLo.toNat - ltLo.toNat))
            (min (ltLo.toNat - lo.toNat) (unLo.toNat - ltLo.toNat)))
          unLo.toNat
          (hi.toNat - min ((hi.toNat : Int) - gtHi).toNat (gtHi - (unLo - 1)).toNat + 1)
          (min ((hi.toNat : Int) - gtHi).toNat (gtHi - (unLo - 1)).toNat))) ∧
      y.2 - y.1 ≤ x.2 - x.1 ∧ j ≤ 4 * (hi - lo + 1).toNat + 8 ∧
      ∀ fuel, (Step.run (step E) (fuel + j)
        (.bb154 (.mem bf 0) (.mem be 0) (.mem m.size 0) (.mem (m.size + 1) 0) (BitVec.ofNat 32 k)
          (BitVec.ofInt 32 lo) (BitVec.ofInt 32 hi) r' (BitVec.ofInt 32 ltLo) (BitVec.ofInt 32 unLo)
          (BitVec.ofInt 32 gtHi) (BitVec.ofInt 32 (unLo - 1)))).run (fm (stk E m L H) bf of bs) =
      (Step.run (step E) fuel (.bb27 r' (BitVec.ofNat 32 (k + 2)) (.mem bf 0) (.mem be 0)
        (.mem m.size 0) (.mem (m.size + 1) 0))).run
        (fm (stk E m (upd (upd L k (BitVec.ofInt 32 x.1).toNat) (k + 1) (BitVec.ofInt 32 y.1).toNat)
          (upd (upd H k (BitVec.ofInt 32 x.2).toNat) (k + 1) (BitVec.ofInt 32 y.2).toNat)) bf of
          bs')) := by
  have h' := stk_hyps h E L H
  have c := slt_ofInt32 gtHi ltLo (by omega) (by omega) (by omega) (by omega)
  by_cases hc : gtHi < ltLo
  · refine Or.inl ⟨hc, fun fuel => ?_⟩
    simp only [run_step_succ, step, bb154, run_bind, bits_simp, Bits.run_branch, c,
      decide_eq_true hc, ↓reduceIte, run_pure]
  · refine Or.inr ⟨by omega, ?_⟩
    obtain ⟨n1, n0, n1a, n1b, n1m, hr1⟩ := run_157 (E := E) (fm (stk E m L H) bf of bs) (.mem bf 0)
      (.mem be 0) (.mem m.size 0) (.mem (m.size + 1) 0) (BitVec.ofNat 32 k) r' lo hi ltLo unLo gtHi
      (unLo - 1) (by omega) b1 b2 (by omega)
    obtain ⟨k1, bs1, s1, w1, o1, hx1, hkv1, hv1⟩ := vswap1 (E := E) h' loSt h0 h30 _ rfl (.mem be 0)
      (.mem m.size 0) (.mem (m.size + 1) 0) (BitVec.ofNat 32 k) (BitVec.ofInt 32 lo)
      (BitVec.ofInt 32 hi) r' (BitVec.ofInt 32 ltLo) (BitVec.ofInt 32 unLo) (BitVec.ofInt 32 gtHi)
      (BitVec.ofInt 32 (unLo - 1)) n1.toNat lo (unLo - n1) n1 bs rfl n0 hl (by omega) (by omega)
      (by omega) hs hw ho
    obtain ⟨m1, m0, m1a, m1b, m1m, hr2⟩ := run_184 (E := E) (fm (stk E m L H) bf of bs1) (.mem bf 0)
      (.mem be 0) (.mem m.size 0) (.mem (m.size + 1) 0) (BitVec.ofNat 32 k) (BitVec.ofInt 32 lo) r'
      hi ltLo unLo gtHi (unLo - 1) (by omega) (by omega) b4 (by omega)
    obtain ⟨k2, bs2, s2, w2, o2, hx2, hkv2, hv2⟩ := vswap2 (E := E) h' loSt h0 h30 _ rfl (.mem be 0)
      (.mem m.size 0) (.mem (m.size + 1) 0) (BitVec.ofNat 32 k) (BitVec.ofInt 32 lo)
      (BitVec.ofInt 32 hi) r' (BitVec.ofInt 32 ltLo) (BitVec.ofInt 32 unLo) (BitVec.ofInt 32 gtHi)
      (BitVec.ofInt 32 (unLo - 1)) m1.toNat unLo (hi - m1 + 1) m1 bs1 rfl m0 (by omega) (by omega)
      (by omega) (by omega) s1 w1 o1
    have hr3 := run_212 (E := E) (fm (stk E m L H) bf of bs2) (.mem bf 0) (.mem be 0)
      (.mem m.size 0) (.mem (m.size + 1) 0) (BitVec.ofNat 32 k) r' lo hi ltLo unLo gtHi (by omega)
      b1 b2 b3 b4 (by omega) hbig
    have hjb : 1 + 1 + k1 + 1 + k2 + 1 + 2 ≤ 4 * (hi - lo + 1).toNat + 8 := by
      clear hr1 hv1 hr2 hv2 hr3; omega
    have hx : ∀ p, Holds bs loSt hiSt p →
        Holds bs2 loSt hiSt (Partition.swapBlock
          (Partition.swapBlock p lo.toNat
            (unLo.toNat - min (ltLo.toNat - lo.toNat) (unLo.toNat - ltLo.toNat))
            (min (ltLo.toNat - lo.toNat) (unLo.toNat - ltLo.toNat)))
          unLo.toNat
          (hi.toNat - min ((hi.toNat : Int) - gtHi).toNat (gtHi - (unLo - 1)).toNat + 1)
          (min ((hi.toNat : Int) - gtHi).toNat (gtHi - (unLo - 1)).toNat)) := by
      intro p hq
      have e1 : n1.toNat = min (ltLo.toNat - lo.toNat) (unLo.toNat - ltLo.toNat) := by omega
      have e2 : (unLo - n1).toNat =
          unLo.toNat - min (ltLo.toNat - lo.toNat) (unLo.toNat - ltLo.toNat) := by omega
      have e3 : m1.toNat = min ((hi.toNat : Int) - gtHi).toNat (gtHi - (unLo - 1)).toNat := by
        omega
      have e4 : (hi - m1 + 1).toNat =
          hi.toNat - min ((hi.toNat : Int) - gtHi).toNat (gtHi - (unLo - 1)).toNat + 1 := by
        omega
      have := hx2 _ (hx1 p hq)
      rwa [e1, e2, e3, e4] at this
    by_cases hd : hi - (hi - (gtHi - (unLo - 1)) + 1) < lo + unLo - ltLo - 1 - lo
    · refine ⟨1 + 1 + k1 + 1 + k2 + 1 + 2, bs2, (lo, lo + unLo - ltLo - 1),
        (hi - (gtHi - (unLo - 1)) + 1, hi), s2, w2, o2, Or.inl ⟨rfl, rfl, hd⟩, hx,
        by simp only; omega, hjb, fun fuel => ?_⟩
      rw [show fuel + (1 + 1 + k1 + 1 + k2 + 1 + 2) = fuel + 2 + 1 + k2 + 1 + k1 + 1 + 1 by omega,
        run_step_succ]
      simp only [step, bb154, run_bind, bits_simp, Bits.run_branch, c,
        decide_eq_false hc, Bool.false_eq_true, ↓reduceIte, run_pure]
      rw [hr1, hv1, hr2, hv2, hr3, ite_cond_eq_true _ _ (eq_true hd)]
      exact run_222 h k hk L H bs2 _ _ r' lo hi _ _ fuel
    · refine ⟨1 + 1 + k1 + 1 + k2 + 1 + 2, bs2, (hi - (gtHi - (unLo - 1)) + 1, hi),
        (lo, lo + unLo - ltLo - 1), s2, w2, o2, Or.inr ⟨rfl, rfl, hd⟩, hx,
        by simp only; omega, hjb, fun fuel => ?_⟩
      rw [show fuel + (1 + 1 + k1 + 1 + k2 + 1 + 2) = fuel + 2 + 1 + k2 + 1 + k1 + 1 + 1 by omega,
        run_step_succ]
      simp only [step, bb154, run_bind, bits_simp, Bits.run_branch, c,
        decide_eq_false hc, Bool.false_eq_true, ↓reduceIte, run_pure]
      rw [hr1, hv1, hr2, hv2, hr3, ite_cond_eq_false _ _ (eq_false hd)]
      exact run_233 h k hk L H bs2 _ _ r' lo hi _ _ fuel

/-- **The outer loop** (`blocksort.c:109-179`), by induction on `mu`: from the loop head with
the stack `S 0, ..., S (n - 1)` held in `stackLo`, `stackHi` (`Inv`), the run returns, with
`fmap`'s words `loSt .. hiSt` still below `N` and every other byte of `fmap` as before. Each
iteration is a small pop (`run_pop_small`, then `fallbackSimpleSort.Spec`), or a pop, a
partition and either nothing (`gtHi < ltLo`) or two pushes (`run_pivot`, `part`, `run_after`).
`Inv.depth` keeps `sp ≤ 28`, so the `AssertH` of `blocksort.c:111` (`sp < 99`) always holds. -/
theorem loop (h : Hyps m bf be of oe hiSt N)
    (he : ∀ x < N, ∀ c : BitVec 32, readBytes oe.bytes (4 * x) 4 = encode 32 c → c.toNat < 2 ^ 31)
    (hspec : fallbackSimpleSort.Spec E (E.call "fallbackSimpleSort"))
    (hsr : StackRoom E m 832) (loSt : Int) (h0 : 0 ≤ loSt) (h30 : hiSt < 2 ^ 30) :
    ∀ (μ n : Nat) (S : Nat → Int × Int) (L H : Nat → Option Nat) (bs : Array Byte)
      (r : BitVec 32), mu S n = μ → Inv loSt hiSt L H S n → bs.size = of.bytes.size →
      Win bs loSt hiSt N → Out of.bytes bs loSt hiSt →
      ∃ k L' H' bs', bs'.size = of.bytes.size ∧ Win bs' loSt hiSt N ∧ Out of.bytes bs' loSt hiSt ∧
        (∀ p eclass, Holds bs loSt hiSt p → Holds oe.bytes 0 (N - 1 : Int) eclass →
          Holds bs' loSt hiSt (qrun eclass (p, (ostack S n).toArray, r.toNat)).1) ∧
        k ≤ 8 * phi S n + 2 ∧
        ∀ fuel, (Step.run (step E) (fuel + k) (.bb27 r (BitVec.ofNat 32 n) (.mem bf 0) (.mem be 0)
          (.mem m.size 0) (.mem (m.size + 1) 0))).run (fm (stk E m L H) bf of bs) =
          .ok ((), fm (stk E m L' H') bf of bs') := by
  have hb : bf < m.size := fallbackSimpleSort.lt_size_of_get? h.f_obj
  have hsz := h.f_size
  intro μ
  induction μ using Nat.strong_induction_on with
  | _ μ ih =>
  intro n S L H bs r hμ hI hs hw ho
  cases n with
  | zero =>
    have hx : ∀ p eclass, Holds bs loSt hiSt p → Holds oe.bytes 0 (N - 1 : Int) eclass →
        Holds bs loSt hiSt (qrun eclass (p, (ostack S 0).toArray, r.toNat)).1 := by
      intro p eclass hq _
      rw [show (ostack S 0).toArray = #[] from rfl, qrun_nil]
      exact hq
    refine ⟨2, L, H, bs, hs, hw, ho, hx, by omega, fun fuel => ?_⟩
    rw [show BitVec.ofNat 32 0 = (0 : BitVec 32) from rfl]
    exact run_empty E _ _ _ _ r _ fuel
  | succ k =>
    have hk := hI.len
    obtain ⟨lo, hi, hx⟩ : ∃ lo hi, S k = (lo, hi) := ⟨(S k).1, (S k).2, rfl⟩
    have hL := hI.lo_w k (by omega)
    have hH := hI.hi_w k (by omega)
    have hl := hI.b_lo k (by omega)
    have hle := hI.b_le k (by omega)
    have hh := hI.b_hi k (by omega)
    have hd := hI.depth k (by omega)
    rw [hx] at hL hH hl hle hh hd
    simp only at hL hH hl hle hh
    have hμ' : mu S (k + 1) = mu S k + 2 ^ (sz (lo, hi)).toNat := by simp only [mu, hx]
    have hpos := Nat.one_le_two_pow (n := (sz (lo, hi)).toNat)
    have hφ : phi S (k + 1) = phi S k + ((sz (lo, hi)).toNat * (sz (lo, hi)).toNat + 1) := by
      simp only [phi, hx]
    by_cases hsm : hi - lo < 10
    · -- a small range: `fallbackSimpleSort (fmap, eclass, lo, hi)` (`blocksort.c:113-117`)
      have tl := toInt_ofInt lo (by omega) (by omega)
      have th := toInt_ofInt hi (by omega) (by omega)
      have hsub : BitVec.ssubOverflow (BitVec.ofInt 32 hi) (BitVec.ofInt 32 lo) = false := by
        rw [BitVec.ssubOverflow, tl, th]
        simp only [decide_eq_false_iff_not, Bool.or_eq_false_iff]
        omega
      have hlt : BitVec.slt (BitVec.ofInt 32 hi - BitVec.ofInt 32 lo) 10 = true := by
        have e : BitVec.ofInt 32 hi - BitVec.ofInt 32 lo = BitVec.ofInt 32 (hi - lo) := by
          apply BitVec.eq_of_toInt_eq
          simp [BitVec.toInt_sub, BitVec.toInt_ofInt]
        rw [e, BitVec.slt, toInt_ofInt (hi - lo) (by omega) (by omega)]
        simp only [decide_eq_true_eq]
        rw [show (10 : BitVec 32).toInt = 10 from rfl]
        omega
      obtain ⟨bs2, s2, w2, o2, hempty, hexact, hcall⟩ := hspec (fm (stk E m L H) bf of bs) bf be
        { of with bytes := bs } oe lo hi N (fm_room h hsr L H bs hs) (fm_hyps h L H bs hs hi hh)
        (by omega) hle (by omega) (win_sub hw hl hh)
      rw [fm_fm] at hcall
      obtain ⟨w3, o3⟩ := win_join (bs0 := of.bytes) (by rw [hs]; exact hsz) h0 hl hh hw ho w2 o2
      obtain ⟨kI, L', H', bs', r1, r2, r3, rx, hkI, hrun⟩ := ih (mu S k) (by omega) k S L H bs2 r
        rfl hI.pop (s2.trans hs) w3 o3
      have hx : ∀ p eclass, Holds bs loSt hiSt p → Holds oe.bytes 0 (N - 1 : Int) eclass →
          Holds bs' loSt hiSt (qrun eclass (p, (ostack S (k + 1)).toArray, r.toNat)).1 := by
        intro p eclass hq hke
        simp only [ostack, hx, ent]
        by_cases hlh : lo ≤ hi
        · rw [ite_eq_left hlh, qrun_small _ _ _ _ _ _ (by omega)]
          refine rx _ eclass ?_ hke
          have hpsz := hq.1
          obtain ⟨hsz', -, hframe, -⟩ :=
            Bzip2.Proofs.Compress.Fallback.Insertion.simpleSort_spec p eclass lo.toNat hi.toNat
              (by omega)
          exact holds_join hq o2
            (hexact (by omega) p eclass (Holds_sub hq hl hh) hke) (by omega) hsz'
            (fun x hx => hframe x (by omega))
        · rw [ite_eq_right hlh, List.append_nil]
          have e : bs2 = bs := hempty (by omega)
          exact rx p eclass (e ▸ hq) hke
      refine ⟨4 + kI, L', H', bs', r1, r2, r3, hx, by rw [hφ]; omega, fun fuel => ?_⟩
      rw [show fuel + (4 + kI) = fuel + kI + 4 by omega,
        run_pop_small E _ _ _ _ _ _ L H _ (fm_lo hb L H bs) (fm_hi hb L H bs) r k (by omega) _ _
          hL hH hsub hlt, hcall]
      exact hrun fuel
    · -- a large range: the pivot, the partition, and what follows
      obtain ⟨med, hmed, ⟨j, hj0, hj1, hj⟩, hpiv, hr1⟩ := run_pivot h he loSt h0 h30 r k
        (by omega) L H lo hi hL hH hl hh (by omega) bs hs hw
      obtain ⟨k2, ltLo, unLo, gtHi, bs1, p1, p2, p3, p4, p5, p6, p7, p8, hpart, hk2, hr2⟩ :=
        part (E := E) (stk_hyps h E L H) he loSt lo hi h0 hl hh h30 med hmed (.mem bf 0)
          (.mem be 0) rfl rfl (.mem m.size 0) (.mem (m.size + 1) 0) (BitVec.ofNat 32 k)
          (BitVec.ofInt 32 lo) (BitVec.ofInt 32 hi) ((r * 7621 + 1) % 32768 : BitVec 32) _ lo lo
          hi hi bs rfl le_rfl le_rfl (by omega) le_rfl le_rfl hs hw ho
          (Or.inr (Or.inr ⟨j, hj0, hj1, hj⟩))
      have hlh : lo ≤ hi := by omega
      have horacle : ∀ p eclass, Holds bs loSt hiSt p → Holds oe.bytes 0 (N - 1 : Int) eclass →
          ∃ q, Holds bs1 loSt hiSt q ∧
            qrun eclass (p, (ostack S (k + 1)).toArray, r.toNat) =
              match (Quick.afterPartition q lo.toNat hi.toNat (ostack S k).toArray
                  ((r.toNat * 7621 + 1) % 32768) unLo.toNat ltLo.toNat (unLo - 1) gtHi).run with
                | .done s' => s'
                | .yield s' => qrun eclass s' := by
        intro p eclass hq hke
        obtain ⟨q, e, hq1⟩ := hpart p eclass hq hke
        refine ⟨q, hq1, ?_⟩
        rw [show ostack S (k + 1) = ostack S k ++ [(lo.toNat, hi.toNat)] by
          simp only [ostack, hx, ent, ite_eq_left hlh]]
        refine qrun_large _ _ _ _ _ _ (by omega) ?_
        rw [hpiv p eclass hq hke, partition_eq, show (hi.toNat : Int) = hi by omega]
        exact e
      rcases run_after h loSt h0 h30 ((r * 7621 + 1) % 32768) k (by omega) L H lo hi ltLo unLo
          gtHi hl hh (by omega) p1 p2 p3 p4 bs1 p6 p7 p8 with
        ⟨hc, hr3⟩ | ⟨hc, j3, bs2, x, y, s2, w2, o2, hxy, hexact, hsxy, hj3, hr3⟩
      · -- `gtHi < ltLo`: `continue` (`blocksort.c:164`)
        obtain ⟨kI, L', H', bs', r1, r2, r3, rx, hkI, hrun⟩ := ih (mu S k) (by omega) k S L H bs1 _
          rfl hI.pop p6 p7 p8
        have hx : ∀ p eclass, Holds bs loSt hiSt p → Holds oe.bytes 0 (N - 1 : Int) eclass →
            Holds bs' loSt hiSt (qrun eclass (p, (ostack S (k + 1)).toArray, r.toNat)).1 := by
          intro p eclass hq hke
          obtain ⟨q, hq1, e⟩ := horacle p eclass hq hke
          have ha : Quick.afterPartition q lo.toNat hi.toNat (ostack S k).toArray
              ((r.toNat * 7621 + 1) % 32768) unLo.toNat ltLo.toNat (unLo - 1) gtHi =
              pure (ForInStep.yield (q, (ostack S k).toArray,
                (r.toNat * 7621 + 1) % 32768)) := by
            unfold Quick.afterPartition
            rw [ite_eq_left (by omega)]
          have hrest := rx q eclass hq1 hke
          rw [rng_toNat] at hrest
          rw [e, ha]
          exact hrest
        have hs11 : 11 ≤ (sz (lo, hi)).toNat := by simp only [sz]; omega
        have hk2' : k2 ≤ 6 * (sz (lo, hi)).toNat + 12 := by
          rw [show (sz (lo, hi)).toNat = (hi + 1 - lo).toNat by simp only [sz]; omega]; exact hk2
        refine ⟨6 + k2 + 1 + kI, L', H', bs', r1, r2, r3, hx,
          by rw [hφ]; exact cont_bound _ _ _ _ hs11 hk2' hkI, fun fuel => ?_⟩
        rw [show fuel + (6 + k2 + 1 + kI) = fuel + kI + 1 + k2 + 6 by omega, hr1, hr2, hr3]
        exact hrun fuel
      · -- two pushes (`blocksort.c:172-178`)
        have hR : (lo ≤ x.1 ∧ x.1 ≤ x.2 + 1 ∧ x.2 ≤ hi) ∧ (lo ≤ y.1 ∧ y.1 ≤ y.2 + 1 ∧ y.2 ≤ hi) ∧
            sz x + sz y + 1 ≤ sz (lo, hi) ∧ 0 ≤ sz y ∧ sz y ≤ sz x := by
          rcases hxy with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> simp only [sz] at hsxy ⊢ <;> omega
        obtain ⟨⟨hx0, hx1, hx2⟩, ⟨hy0, hy1, hy2⟩, hsum, hy, hyx⟩ := hR
        have ht : (0 : Int) < 2 ^ k := by positivity
        have hdx : (2 : Int) ^ k * sz x ≤ hiSt - loSt + 1 :=
          le_trans (Int.mul_le_mul_of_nonneg_left (show sz x ≤ sz (lo, hi) by omega) ht.le) hd
        have hdy : (2 : Int) ^ (k + 1) * sz y ≤ hiSt - loSt + 1 := by
          have e : (2 : Int) ^ (k + 1) * sz y = 2 ^ k * (2 * sz y) := by rw [pow_succ]; ring
          rw [e]
          exact le_trans (Int.mul_le_mul_of_nonneg_left (show 2 * sz y ≤ sz (lo, hi) by omega)
            ht.le) hd
        have hlen : k + 2 ≤ 28 := by
          by_contra hcon
          have h27 : (2 : Int) ^ 27 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
          have hs11 : 11 ≤ sz (lo, hi) := by simp only [sz]; omega
          have h3 : (2 : Int) ^ 27 * 11 ≤ 2 ^ k * sz (lo, hi) :=
            Int.mul_le_mul h27 hs11 (by norm_num) (by positivity)
          have h4 : hiSt - loSt + 1 < 2 ^ 27 * 11 := by omega
          exact absurd (lt_of_le_of_lt (le_trans h3 hd) h4) (lt_irrefl _)
        have hμ2 : mu (push2 S k x y) (k + 2) < μ := by
          rw [mu_push2, ← hμ, hμ']
          have := pow_add_lt (sz x).toNat (sz y).toNat (sz (lo, hi)).toNat (by omega)
            (by simp only [sz]; omega)
          omega
        obtain ⟨kI, L', H', bs', r1, r2, r3, rx, hkI, hrun⟩ := ih _ hμ2 (k + 2) (push2 S k x y) _ _
          bs2 _ rfl (hI.push x y hlen (by omega) hx1 (by omega) (by omega) hy1 (by omega) hdx hdy)
          s2 w2 o2
        have hx : ∀ p eclass, Holds bs loSt hiSt p → Holds oe.bytes 0 (N - 1 : Int) eclass →
            Holds bs' loSt hiSt (qrun eclass (p, (ostack S (k + 1)).toArray, r.toNat)).1 := by
          intro p eclass hq hke
          obtain ⟨q, hq1, e⟩ := horacle p eclass hq hke
          have hrest := rx _ eclass (hexact q hq1) hke
          rw [ostack_push2, rng_toNat] at hrest
          have hbelow := ent_left lo ltLo unLo (by omega) p1 p2
          have habove := ent_right hi (unLo - 1) gtHi (by omega) (by omega) (by omega)
          rw [e, afterPartition_push _ _ _ _ _ _ _ _ _ (by omega)]
          show Holds bs' loSt hiSt (qrun eclass (_, _, _)).1
          rcases hxy with ⟨rfl, rfl, hd⟩ | ⟨rfl, rfl, hd⟩
          · rw [ite_eq_left (by omega), ← hbelow, ← habove]
            exact hrest
          · rw [ite_eq_right (by omega), ← hbelow, ← habove]
            exact hrest
        rw [phi_push2] at hkI
        have hs11 : 11 ≤ (sz (lo, hi)).toNat := by simp only [sz]; omega
        have hk2' : k2 ≤ 6 * (sz (lo, hi)).toNat + 12 := by
          rw [show (sz (lo, hi)).toNat = (hi + 1 - lo).toNat by simp only [sz]; omega]; exact hk2
        have hj3' : j3 ≤ 4 * (sz (lo, hi)).toNat + 8 := by
          rw [show (sz (lo, hi)).toNat = (hi - lo + 1).toNat by simp only [sz]]; exact hj3
        refine ⟨6 + k2 + j3 + kI, L', H', bs', r1, r2, r3, hx,
          by rw [hφ]; exact push_bound _ _ _ _ _ _ _ hs11 (by omega) hk2' hj3' hkI,
          fun fuel => ?_⟩
        rw [show fuel + (6 + k2 + j3 + kI) = fuel + kI + j3 + k2 + 6 by omega, hr1, hr2, hr3]
        exact hrun fuel

end

end Bzip2.Bridge.Fn.fallbackQSort3
