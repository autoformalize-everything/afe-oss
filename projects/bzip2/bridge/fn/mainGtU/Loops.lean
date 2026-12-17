import fn.mainGtU.Mem
import fn.mainGtU.Oracle

/-!
# `mainGtU`: the blocks, comparison by comparison

The lifted `mainGtU` has one block per comparison: twelve for the first twelve bytes
(`blocksort.c:360-406`: `bb`, `bb24`, ..., `bb204`, each followed by `bb222` which starts the
rounds), and in the loop (`blocksort.c:410-466`) two per comparison, one for the bytes and one
for the quadrant values (`bb226`, `bb242`, `bb258`, `bb276`, ..., `bb480`), then `bb496`, which
brings the places back into the block, lowers `k` and `*budget`, and loops back to `bb226`.
Each comparison that finds a difference jumps to a block of its own (`bb18`, ..., `bb490`) that
computes the answer and jumps to the return block `bb513`.

`pro t` is the block of the `t`-th of the first twelve comparisons, `lb t` and `lq t` the byte
and quadrant blocks of the `t`-th comparison of a round (`lb 8` is `bb496`), and `proExit`,
`ebExit`, `eqExit` the blocks that answer. The step lemmas say what one block does, in the
memory `withBudget m kd od obd B`; `prologue` and `loop` put them together by induction, against
the Oracle's `pro12` and `rnd` (`Oracle.lean`).
-/

namespace Bzip2.Bridge.Fn.mainGtU

open Bzip2.Bridge
open Bzip2.Proofs.Compress.MainSort.Gt (wrapped verdict)

/-! ## The blocks of a comparison -/

/-- The block of the `t`-th of the first twelve comparisons, from the places `a` and `b`
(`bb222`, which starts the rounds, for `t = 12`). -/
def pro (pb pq : Ptr) (nv : BitVec 32) (pd : Ptr) (a b : Nat) : Nat → Label
  | 0 => .bb (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) pb pq nv pd
  | 1 => .bb24 (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) pb pq nv pd
  | 2 => .bb42 pb pq nv pd (BitVec.ofNat 32 (a + 1)) (BitVec.ofNat 32 (b + 1))
  | 3 => .bb60 pb pq nv pd (BitVec.ofNat 32 (a + 2)) (BitVec.ofNat 32 (b + 2))
  | 4 => .bb78 pb pq nv pd (BitVec.ofNat 32 (a + 3)) (BitVec.ofNat 32 (b + 3))
  | 5 => .bb96 pb pq nv pd (BitVec.ofNat 32 (a + 4)) (BitVec.ofNat 32 (b + 4))
  | 6 => .bb114 pb pq nv pd (BitVec.ofNat 32 (a + 5)) (BitVec.ofNat 32 (b + 5))
  | 7 => .bb132 pb pq nv pd (BitVec.ofNat 32 (a + 6)) (BitVec.ofNat 32 (b + 6))
  | 8 => .bb150 pb pq nv pd (BitVec.ofNat 32 (a + 7)) (BitVec.ofNat 32 (b + 7))
  | 9 => .bb168 pb pq nv pd (BitVec.ofNat 32 (a + 8)) (BitVec.ofNat 32 (b + 8))
  | 10 => .bb186 pb pq nv pd (BitVec.ofNat 32 (a + 9)) (BitVec.ofNat 32 (b + 9))
  | 11 => .bb204 pb pq nv pd (BitVec.ofNat 32 (a + 10)) (BitVec.ofNat 32 (b + 10))
  | _ => .bb222 pb pq nv pd (BitVec.ofNat 32 (a + 11)) (BitVec.ofNat 32 (b + 11))

/-- The block that answers when the `t`-th of the first twelve comparisons finds the bytes `x`
and `y` different. -/
def proExit : Nat → BitVec 8 → BitVec 8 → Label
  | 0, x, y => .bb18 x y
  | 1, x, y => .bb36 x y
  | 2, x, y => .bb54 x y
  | 3, x, y => .bb72 x y
  | 4, x, y => .bb90 x y
  | 5, x, y => .bb108 x y
  | 6, x, y => .bb126 x y
  | 7, x, y => .bb144 x y
  | 8, x, y => .bb162 x y
  | 9, x, y => .bb180 x y
  | 10, x, y => .bb198 x y
  | _, x, y => .bb216 x y

/-- The byte block of the `t`-th comparison of the round at the places `i` and `j`, with `k`
(`bb496`, the end of the round, for `t = 8`). -/
def lb (pb pq : Ptr) (nv : BitVec 32) (pd : Ptr) (k : Int) (i j : Nat) : Nat → Label
  | 0 => .bb226 (BitVec.ofInt 32 k) (BitVec.ofNat 32 j) (BitVec.ofNat 32 i) pb pq nv pd
  | 1 => .bb258 pb pq nv pd (BitVec.ofInt 32 k) (BitVec.ofNat 32 j) (BitVec.ofNat 32 i)
  | 2 => .bb292 pb pq nv pd (BitVec.ofInt 32 k) (BitVec.ofNat 32 (i + 1)) (BitVec.ofNat 32 (j + 1))
  | 3 => .bb326 pb pq nv pd (BitVec.ofInt 32 k) (BitVec.ofNat 32 (i + 2)) (BitVec.ofNat 32 (j + 2))
  | 4 => .bb360 pb pq nv pd (BitVec.ofInt 32 k) (BitVec.ofNat 32 (i + 3)) (BitVec.ofNat 32 (j + 3))
  | 5 => .bb394 pb pq nv pd (BitVec.ofInt 32 k) (BitVec.ofNat 32 (i + 4)) (BitVec.ofNat 32 (j + 4))
  | 6 => .bb428 pb pq nv pd (BitVec.ofInt 32 k) (BitVec.ofNat 32 (i + 5)) (BitVec.ofNat 32 (j + 5))
  | 7 => .bb462 pb pq nv pd (BitVec.ofInt 32 k) (BitVec.ofNat 32 (i + 6)) (BitVec.ofNat 32 (j + 6))
  | _ => .bb496 pb pq nv pd (BitVec.ofInt 32 k) (BitVec.ofNat 32 (i + 7)) (BitVec.ofNat 32 (j + 7))

/-- The quadrant block of the `t`-th comparison of the round at the places `i` and `j`. -/
def lq (pb pq : Ptr) (nv : BitVec 32) (pd : Ptr) (k : Int) (i j : Nat) : Nat → Label
  | 0 => .bb242 pb pq nv pd (BitVec.ofInt 32 k) (BitVec.ofNat 32 j) (BitVec.ofNat 32 i)
  | 1 => .bb276 pb pq nv pd (BitVec.ofInt 32 k) (BitVec.ofNat 32 (i + 1)) (BitVec.ofNat 32 (j + 1))
  | 2 => .bb310 pb pq nv pd (BitVec.ofInt 32 k) (BitVec.ofNat 32 (i + 2)) (BitVec.ofNat 32 (j + 2))
  | 3 => .bb344 pb pq nv pd (BitVec.ofInt 32 k) (BitVec.ofNat 32 (i + 3)) (BitVec.ofNat 32 (j + 3))
  | 4 => .bb378 pb pq nv pd (BitVec.ofInt 32 k) (BitVec.ofNat 32 (i + 4)) (BitVec.ofNat 32 (j + 4))
  | 5 => .bb412 pb pq nv pd (BitVec.ofInt 32 k) (BitVec.ofNat 32 (i + 5)) (BitVec.ofNat 32 (j + 5))
  | 6 => .bb446 pb pq nv pd (BitVec.ofInt 32 k) (BitVec.ofNat 32 (i + 6)) (BitVec.ofNat 32 (j + 6))
  | _ => .bb480 pb pq nv pd (BitVec.ofInt 32 k) (BitVec.ofNat 32 (i + 7)) (BitVec.ofNat 32 (j + 7))

/-- The block that answers when the `t`-th comparison of a round finds the bytes `x` and `y`
different. -/
def ebExit : Nat → BitVec 8 → BitVec 8 → Label
  | 0, x, y => .bb236 x y
  | 1, x, y => .bb270 x y
  | 2, x, y => .bb304 x y
  | 3, x, y => .bb338 x y
  | 4, x, y => .bb372 x y
  | 5, x, y => .bb406 x y
  | 6, x, y => .bb440 x y
  | _, x, y => .bb474 x y

/-- The block that answers when the `t`-th comparison of a round finds the quadrant values `x`
and `y` different. -/
def eqExit : Nat → BitVec 16 → BitVec 16 → Label
  | 0, x, y => .bb252 x y
  | 1, x, y => .bb286 x y
  | 2, x, y => .bb320 x y
  | 3, x, y => .bb354 x y
  | 4, x, y => .bb388 x y
  | 5, x, y => .bb422 x y
  | 6, x, y => .bb456 x y
  | _, x, y => .bb490 x y

/-! ## One block -/

section
variable (E : Env) {m : Mem} {kb ob kq oq kd od : Nat} {obk obq obd : Obj} {block : ByteArray}
  {quadrant : Array Nat} {n i1 i2 : Nat} {budget : Int}

theorem run_ret (M : Mem) (r : BitVec 8) : (step E (.bb513 r)).run M = .ok (.ret r, M) := rfl

/-- An answering block of the first twelve comparisons. -/
theorem proExit_step (M : Mem) (t : Nat) (ht : t < 12) (x y : BitVec 8) :
    (step E (proExit t x y)).run M =
      .ok (.jump (.bb513 (ret8 (decide (x.toNat > y.toNat)))), M) := by
  interval_cases t <;>
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, proExit, step, bb18, bb36, bb54, bb72, bb90, bb108, bb126, bb144, bb162, bb180,
    bb198, bb216, slt_byte, ret_of_bool] <;> rfl

/-- An answering block of the byte comparisons of a round. -/
theorem ebExit_step (M : Mem) (t : Nat) (ht : t < 8) (x y : BitVec 8) :
    (step E (ebExit t x y)).run M =
      .ok (.jump (.bb513 (ret8 (decide (x.toNat > y.toNat)))), M) := by
  interval_cases t <;>
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, ebExit, step, bb236, bb270, bb304, bb338, bb372, bb406, bb440, bb474, slt_byte,
    ret_of_bool] <;> rfl

/-- An answering block of the quadrant comparisons of a round. -/
theorem eqExit_step (M : Mem) (t : Nat) (ht : t < 8) (p q : Nat) (hp : p < 2 ^ 16)
    (hq : q < 2 ^ 16) :
    (step E (eqExit t (BitVec.ofNat 16 p) (BitVec.ofNat 16 q))).run M =
      .ok (.jump (.bb513 (ret8 (decide (p > q)))), M) := by
  interval_cases t <;>
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, eqExit, step, bb252, bb286, bb320, bb354, bb388, bb422, bb456, bb490,
    slt_quad p q hp hq, ret_of_bool] <;> rfl

theorem run_sub_k (M : Mem) (k : Int) (h0 : 0 ≤ k) (h1 : k < 2 ^ 31) :
    (sub true false (Bits.ofBitVec (BitVec.ofInt 32 k)) (Bits.ofBitVec (8 : BitVec 32))).run M =
      .ok (Bits.ofBitVec (BitVec.ofInt 32 (k - 8)), M) := by
  rw [run_sub_nsw (by rw [ssubOverflow_eight k h0 h1]; simp), ofInt_sub_eight32]

theorem run_dec_budget (M : Mem) (B : Int) (h0 : -2 ^ 31 ≤ B - 1) (h1 : B < 2 ^ 31) :
    (add true false (Bits.ofBitVec (BitVec.ofInt 32 B)) (Bits.ofBitVec (BitVec.ofInt 32 (-1)))).run
        M = .ok (Bits.ofBitVec (BitVec.ofInt 32 (B - 1)), M) := by
  rw [run_add_nsw (by rw [saddOverflow_minus_one B h0 h1]; simp), ofInt_add_minus_one32]

theorem wrap32 (x : Nat) (hx : x < 2 ^ 32) (hn : n < 2 ^ 32) :
    (if BitVec.ule (BitVec.ofNat 32 n) (BitVec.ofNat 32 x) = true then
        BitVec.ofNat 32 x - BitVec.ofNat 32 n else BitVec.ofNat 32 x) =
      BitVec.ofNat 32 (wrapped n x) := by
  rw [ule_ofNat32 n x hn hx]
  unfold wrapped
  by_cases hnx : n ≤ x
  · rw [ite_eq_left (by simpa using hnx), ite_eq_left hnx, ofNat_sub32 x n hnx hx]
  · rw [ite_eq_right (by simpa using hnx), ite_eq_right hnx]

theorem wrapped_lt (n8 : 8 ≤ n) (i : Nat) (hi : i < n + 27) : wrapped n (i + 8) < n + 27 := by
  unfold wrapped
  split_ifs <;> omega

variable (h : Hyps m kb ob kq oq kd od obk obq obd block quadrant n i1 i2 budget)
include h

/-- One of the first twelve comparisons, the bytes equal: on to the next. -/
theorem pro_step_eq (B : Int) (a b : Nat) (ha : a + 12 ≤ n + 34) (hb : b + 12 ≤ n + 34) (t : Nat)
    (ht : t < 12) (heq : (block.get! (a + t)).toNat = (block.get! (b + t)).toNat) :
    (step E (pro (.mem kb ob) (.mem kq oq) (BitVec.ofNat 32 n) (.mem kd od) a b t)).run
        (withBudget m kd od obd B) =
      .ok (.jump (pro (.mem kb ob) (.mem kq oq) (BitVec.ofNat 32 n) (.mem kd od) a b (t + 1)),
        withBudget m kd od obd B) := by
  interval_cases t <;>
  simp (disch := omega) only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, pro, step, bb, bb24, bb42, bb60, bb78, bb96, bb114, bb132, bb150,
    bb168, bb186, bb204, run_bind, run_add_plain, ofNat_add_one32, Nat.add_assoc, Nat.reduceAdd,
    Nat.add_zero, gep_blk h, load_blk h, bne_byte, heq, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, run_pure] at heq ⊢

/-- One of the first twelve comparisons, the bytes different: to the block that answers. -/
theorem pro_step_ne (B : Int) (a b : Nat) (ha : a + 12 ≤ n + 34) (hb : b + 12 ≤ n + 34) (t : Nat)
    (ht : t < 12) (hne : (block.get! (a + t)).toNat ≠ (block.get! (b + t)).toNat) :
    (step E (pro (.mem kb ob) (.mem kq oq) (BitVec.ofNat 32 n) (.mem kd od) a b t)).run
        (withBudget m kd od obd B) =
      .ok (.jump (proExit t (block.get! (a + t)).toBitVec (block.get! (b + t)).toBitVec),
        withBudget m kd od obd B) := by
  have hb : ((block.get! (a + t)).toNat != (block.get! (b + t)).toNat) = true :=
    bne_iff_ne.mpr hne
  interval_cases t <;> (try simp only [Nat.add_zero] at hb) <;>
  simp (disch := omega) only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, pro, proExit, step, bb, bb24, bb42, bb60, bb78, bb96, bb114, bb132,
    bb150, bb168, bb186, bb204, run_bind, run_add_plain, ofNat_add_one32, Nat.add_assoc,
    Nat.reduceAdd, Nat.add_zero, gep_blk h, load_blk h, bne_byte, hb, ↓reduceIte, run_pure]

omit h in
/-- `bb222`, after the first twelve comparisons: the rounds start from the places `a + 12` and
`b + 12`, with `k = nblock + 8` (`blocksort.c:408`). -/
theorem pro_last (B : Int) (a b : Nat) :
    (step E (pro (.mem kb ob) (.mem kq oq) (BitVec.ofNat 32 n) (.mem kd od) a b 12)).run
        (withBudget m kd od obd B) =
      .ok (.jump (lb (.mem kb ob) (.mem kq oq) (BitVec.ofNat 32 n) (.mem kd od) ((n : Int) + 8)
        (a + 12) (b + 12) 0), withBudget m kd od obd B) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, pro, lb, step, bb222, run_bind, run_add_plain, ofNat_add_one32, Nat.add_assoc,
    Nat.reduceAdd, ofNat_add_eight32, run_pure]

theorem bne_quad_at (a b : Nat) (ha : a < n + 34) (hb : b < n + 34) :
    ((BitVec.ofNat 16 quadrant[a]!).setWidth 32 != (BitVec.ofNat 16 quadrant[b]!).setWidth 32) =
      (quadrant[a]! != quadrant[b]!) :=
  bne_quad _ _ (h.quad_lt a ha) (h.quad_lt b hb)

/-- The byte block of a comparison of a round, the bytes equal: on to the quadrant block. -/
theorem lb_step_eq (B k : Int) (i j : Nat) (hi : i + 8 ≤ n + 34) (hj : j + 8 ≤ n + 34) (t : Nat)
    (ht : t < 8) (heq : (block.get! (i + t)).toNat = (block.get! (j + t)).toNat) :
    (step E (lb (.mem kb ob) (.mem kq oq) (BitVec.ofNat 32 n) (.mem kd od) k i j t)).run
        (withBudget m kd od obd B) =
      .ok (.jump (lq (.mem kb ob) (.mem kq oq) (BitVec.ofNat 32 n) (.mem kd od) k i j t),
        withBudget m kd od obd B) := by
  interval_cases t <;>
  simp (disch := omega) only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, lb, lq, step, bb226, bb258, bb292, bb326, bb360, bb394, bb428,
    bb462, run_bind, run_add_plain, ofNat_add_one32, Nat.add_assoc, Nat.reduceAdd, Nat.add_zero,
    gep_blk h, load_blk h, bne_byte, heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    run_pure] at heq ⊢

/-- The byte block of a comparison of a round, the bytes different: to the block that
answers. -/
theorem lb_step_ne (B k : Int) (i j : Nat) (hi : i + 8 ≤ n + 34) (hj : j + 8 ≤ n + 34) (t : Nat)
    (ht : t < 8) (hne : (block.get! (i + t)).toNat ≠ (block.get! (j + t)).toNat) :
    (step E (lb (.mem kb ob) (.mem kq oq) (BitVec.ofNat 32 n) (.mem kd od) k i j t)).run
        (withBudget m kd od obd B) =
      .ok (.jump (ebExit t (block.get! (i + t)).toBitVec (block.get! (j + t)).toBitVec),
        withBudget m kd od obd B) := by
  have hb : ((block.get! (i + t)).toNat != (block.get! (j + t)).toNat) = true :=
    bne_iff_ne.mpr hne
  interval_cases t <;> (try simp only [Nat.add_zero] at hb) <;>
  simp (disch := omega) only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, lb, ebExit, step, bb226, bb258, bb292, bb326, bb360, bb394, bb428,
    bb462, run_bind, run_add_plain, ofNat_add_one32, Nat.add_assoc, Nat.reduceAdd, Nat.add_zero,
    gep_blk h, load_blk h, bne_byte, hb, ↓reduceIte, run_pure]

/-- The quadrant block of a comparison of a round, the values equal: on to the next
comparison. -/
theorem lq_step_eq (B k : Int) (i j : Nat) (hi : i + 8 ≤ n + 34) (hj : j + 8 ≤ n + 34) (t : Nat)
    (ht : t < 8) (heq : quadrant[i + t]! = quadrant[j + t]!) :
    (step E (lq (.mem kb ob) (.mem kq oq) (BitVec.ofNat 32 n) (.mem kd od) k i j t)).run
        (withBudget m kd od obd B) =
      .ok (.jump (lb (.mem kb ob) (.mem kq oq) (BitVec.ofNat 32 n) (.mem kd od) k i j (t + 1)),
        withBudget m kd od obd B) := by
  interval_cases t <;>
  simp (disch := omega) only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, lb, lq, step, bb242, bb276, bb310, bb344, bb378, bb412, bb446,
    bb480, run_bind, Nat.reduceAdd, Nat.add_zero, gep_quad h, load_quad h,
    bne_quad_at h, heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, run_pure] at heq ⊢

/-- The quadrant block of a comparison of a round, the values different: to the block that
answers. -/
theorem lq_step_ne (B k : Int) (i j : Nat) (hi : i + 8 ≤ n + 34) (hj : j + 8 ≤ n + 34) (t : Nat)
    (ht : t < 8) (hne : quadrant[i + t]! ≠ quadrant[j + t]!) :
    (step E (lq (.mem kb ob) (.mem kq oq) (BitVec.ofNat 32 n) (.mem kd od) k i j t)).run
        (withBudget m kd od obd B) =
      .ok (.jump (eqExit t (BitVec.ofNat 16 quadrant[i + t]!) (BitVec.ofNat 16 quadrant[j + t]!)),
        withBudget m kd od obd B) := by
  have hb : (quadrant[i + t]! != quadrant[j + t]!) = true := bne_iff_ne.mpr hne
  interval_cases t <;> (try simp only [Nat.add_zero] at hb) <;>
  simp (disch := omega) only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, lq, eqExit, step, bb242, bb276, bb310, bb344, bb378, bb412, bb446,
    bb480, run_bind, Nat.add_zero, gep_quad h, load_quad h,
    bne_quad_at h, hb, ↓reduceIte, run_pure]

/-- `bb496`, the end of a round (`blocksort.c:460-466`), when the rounds go on: the places,
eight on, brought back into the block; `k - 8`; `*budget` lowered by one. -/
theorem lb_last_loop (B k : Int) (i j : Nat) (hi : i + 8 < 2 ^ 32) (hj : j + 8 < 2 ^ 32)
    (hk : 0 ≤ k - 8) (hk1 : k < 2 ^ 31) (hB0 : -2 ^ 31 ≤ B - 1) (hB1 : B < 2 ^ 31) :
    (step E (lb (.mem kb ob) (.mem kq oq) (BitVec.ofNat 32 n) (.mem kd od) k i j 8)).run
        (withBudget m kd od obd B) =
      .ok (.jump (lb (.mem kb ob) (.mem kq oq) (BitVec.ofNat 32 n) (.mem kd od) (k - 8)
        (wrapped n (i + 8)) (wrapped n (j + 8)) 0), withBudget m kd od obd (B - 1)) := by
  have hn := h.n_lt
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, lb, step, bb496, run_bind, run_add_plain, run_sub_plain, ofNat_add_one32,
    Nat.add_assoc, Nat.reduceAdd, run_sub_k _ k (by omega) hk1, load_bud h B,
    run_dec_budget _ B hB0 hB1, store_bud h B (B - 1),
    sle_zero_ofInt (k - 8) (by omega) (by omega), decide_eq_true_eq, hk, ↓reduceIte, run_pure]
  rw [wrap32 _ hi (by omega), wrap32 _ hj (by omega)]

/-- `bb496`, the end of a round, when the rounds end: "not greater" (`blocksort.c:468`), with
`*budget` lowered by one. -/
theorem lb_last_exit (B k : Int) (i j : Nat)
    (hk : k - 8 < 0) (hk0 : 0 ≤ k) (hk1 : k < 2 ^ 31) (hB0 : -2 ^ 31 ≤ B - 1) (hB1 : B < 2 ^ 31) :
    (step E (lb (.mem kb ob) (.mem kq oq) (BitVec.ofNat 32 n) (.mem kd od) k i j 8)).run
        (withBudget m kd od obd B) =
      .ok (.jump (.bb513 (ret8 false)), withBudget m kd od obd (B - 1)) := by
  have hn := h.n_lt
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, lb, step, bb496, run_bind, run_add_plain, run_sub_plain, ofNat_add_one32,
    Nat.add_assoc, Nat.reduceAdd, run_sub_k _ k hk0 hk1, load_bud h B,
    run_dec_budget _ B hB0 hB1, store_bud h B (B - 1),
    sle_zero_ofInt (k - 8) (by omega) (by omega), decide_eq_true_eq,
    show ¬ (0 ≤ k - 8) by omega, ↓reduceIte, run_pure]
  rfl

/-! ## The rounds -/

/-- A round, from its `t`-th comparison, `r = 8 - t` comparisons left: the run returns what
`rnd` says, given (`ih`) that the rounds after it do. It spends at most `2 * r + 3` blocks, and
the rounds after it at most `17 * (k / 8)`. -/
theorem round_run (B k : Int) (i j : Nat) (hi : i < n + 27) (hj : j < n + 27) (hk0 : 0 ≤ k)
    (hk1 : k < 2 ^ 31) (hB1 : B < 2 ^ 31)
    (ih : 0 ≤ k - 8 → ∀ (i' j' : Nat) (B' : Int), i' < n + 27 → j' < n + 27 → B' < 2 ^ 31 →
      -2 ^ 31 ≤ (verdict (roundsFrom block quadrant n (none, i', j', k - 8, B'))).2 →
      ∃ K, K ≤ 17 * ((k - 8).toNat / 8 + 1) + 2 ∧ ∀ fuel,
        (Step.run (step E) (fuel + K) (lb (.mem kb ob) (.mem kq oq) (BitVec.ofNat 32 n)
            (.mem kd od) (k - 8) i' j' 0)).run (withBudget m kd od obd B') =
          .ok (ret8 (verdict (roundsFrom block quadrant n (none, i', j', k - 8, B'))).1,
            withBudget m kd od obd
              (verdict (roundsFrom block quadrant n (none, i', j', k - 8, B'))).2)) :
    ∀ r t, t + r = 8 → -2 ^ 31 ≤ (rnd block quadrant n i j k B t).2 →
      ∃ K, K ≤ 2 * r + 3 + 17 * (k.toNat / 8) ∧ ∀ fuel,
        (Step.run (step E) (fuel + K) (lb (.mem kb ob) (.mem kq oq) (BitVec.ofNat 32 n)
            (.mem kd od) k i j t)).run (withBudget m kd od obd B) =
          .ok (ret8 (rnd block quadrant n i j k B t).1,
            withBudget m kd od obd (rnd block quadrant n i j k B t).2) := by
  have hn8 := h.n_ge
  have hn := h.n_lt
  intro r
  induction r with
  | zero =>
    intro t ht hV
    obtain rfl : t = 8 := by omega
    have hle : (rnd block quadrant n i j k B 8).2 ≤ B - 1 := by
      rw [rnd_last]
      split_ifs
      · exact Int.le_refl _
      · exact verdict_le block quadrant n _ _ _ _ _ rfl
    have hB0 : -2 ^ 31 ≤ B - 1 := by omega
    by_cases hk : k - 8 < 0
    · refine ⟨2, by omega, fun fuel => ?_⟩
      rw [show fuel + 2 = fuel + 1 + 1 by omega, run_step_succ,
        lb_last_exit E h B k i j hk hk0 hk1 hB0 hB1]
      dsimp only
      rw [run_step_succ, run_ret]
      dsimp only
      rw [rnd_last, ite_eq_left hk]
    · have hV' : -2 ^ 31 ≤ (verdict (roundsFrom block quadrant n
          (none, wrapped n (i + 8), wrapped n (j + 8), k - 8, B - 1))).2 := by
        rw [rnd_last, ite_eq_right hk] at hV; exact hV
      obtain ⟨K, hK, hrun⟩ := ih (by omega) (wrapped n (i + 8)) (wrapped n (j + 8)) (B - 1)
        (wrapped_lt hn8 i hi) (wrapped_lt hn8 j hj) (by omega) hV'
      refine ⟨K + 1, ?_, fun fuel => ?_⟩
      · have : (k - 8).toNat / 8 + 1 = k.toNat / 8 := by omega
        omega
      rw [show fuel + (K + 1) = fuel + K + 1 by omega, run_step_succ,
        lb_last_loop E h B k i j (by omega) (by omega) (by omega) hk1 hB0 hB1]
      dsimp only
      rw [hrun fuel, rnd_last, ite_eq_right hk]
  | succ r ihr =>
    intro t ht hV
    have ht8 : t < 8 := by omega
    by_cases hb : (block.get! (i + t)).toNat = (block.get! (j + t)).toNat
    · by_cases hq : quadrant[i + t]! = quadrant[j + t]!
      · have he : rnd block quadrant n i j k B t = rnd block quadrant n i j k B (t + 1) := by
          rw [rnd_step _ _ _ _ _ _ _ _ ht8, ite_eq_right (not_not.mpr hb),
            ite_eq_right (not_not.mpr hq)]
        obtain ⟨K, hK, hrun⟩ := ihr (t + 1) (by omega) (by rw [← he]; exact hV)
        refine ⟨K + 2, by omega, fun fuel => ?_⟩
        rw [show fuel + (K + 2) = fuel + K + 1 + 1 by omega, run_step_succ,
          lb_step_eq E h B k i j (by omega) (by omega) t ht8 hb]
        dsimp only
        rw [run_step_succ, lq_step_eq E h B k i j (by omega) (by omega) t ht8 hq]
        dsimp only
        rw [hrun fuel, he]
      · refine ⟨4, by omega, fun fuel => ?_⟩
        rw [show fuel + 4 = fuel + 1 + 1 + 1 + 1 by omega, run_step_succ,
          lb_step_eq E h B k i j (by omega) (by omega) t ht8 hb]
        dsimp only
        rw [run_step_succ, lq_step_ne E h B k i j (by omega) (by omega) t ht8 hq]
        dsimp only
        rw [run_step_succ, eqExit_step E _ t ht8 _ _ (h.quad_lt _ (by omega))
          (h.quad_lt _ (by omega))]
        dsimp only
        rw [run_step_succ, run_ret]
        dsimp only
        rw [rnd_step _ _ _ _ _ _ _ _ ht8, ite_eq_right (not_not.mpr hb), ite_eq_left hq]
    · refine ⟨3, by omega, fun fuel => ?_⟩
      rw [show fuel + 3 = fuel + 1 + 1 + 1 by omega, run_step_succ,
        lb_step_ne E h B k i j (by omega) (by omega) t ht8 hb]
      dsimp only
      rw [run_step_succ, ebExit_step E _ t ht8]
      dsimp only
      rw [run_step_succ, run_ret]
      dsimp only
      rw [rnd_step _ _ _ _ _ _ _ _ ht8, ite_eq_left hb]
      rfl

/-- The rounds, from the loop's head `bb226` (`blocksort.c:410`) with `k ≥ 0` and the places
`i` and `j`, below `nblock + 27`: the run returns what the Oracle's rounds give, the answer as
1 or 0, and leaves the budget at the Oracle's, having spent at most `17 * (k / 8 + 1) + 2`
blocks (17 per round, `k / 8 + 1` rounds at most). By induction on `k`. -/
theorem loop : ∀ (c : Nat) (k : Int) (i j : Nat) (B : Int), k.toNat = c → 0 ≤ k → k < 2 ^ 31 →
    i < n + 27 → j < n + 27 → B < 2 ^ 31 →
    -2 ^ 31 ≤ (verdict (roundsFrom block quadrant n (none, i, j, k, B))).2 →
    ∃ K, K ≤ 17 * (k.toNat / 8 + 1) + 2 ∧ ∀ fuel,
      (Step.run (step E) (fuel + K) (lb (.mem kb ob) (.mem kq oq) (BitVec.ofNat 32 n) (.mem kd od)
          k i j 0)).run (withBudget m kd od obd B) =
        .ok (ret8 (verdict (roundsFrom block quadrant n (none, i, j, k, B))).1,
          withBudget m kd od obd (verdict (roundsFrom block quadrant n (none, i, j, k, B))).2) := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ihc =>
    intro k i j B hc hk0 hk1 hi hj hB1 hV
    rw [verdict_eq_rnd] at hV ⊢
    obtain ⟨K, hK, hrun⟩ := round_run E h B k i j hi hj hk0 hk1 hB1
      (fun hk8 i' j' B' hi' hj' hB' hV' =>
        ihc (k - 8).toNat (by omega) (k - 8) i' j' B' rfl hk8 (by omega) hi' hj' hB' hV')
      8 0 rfl hV
    exact ⟨K, by omega, hrun⟩

/-! ## The first twelve comparisons -/

/-- The first twelve comparisons from the `t`-th on, `r = 12 - t` left, then the rounds: the
run returns what `pro12` says, having spent at most `r + 3 + 17 * (nblock / 8 + 2)` blocks. -/
theorem prologue (B : Int) (hB1 : B < 2 ^ 31) (a b : Nat) (ha : a < n + 15) (hb : b < n + 15) :
    ∀ r t, t + r = 12 → -2 ^ 31 ≤ (pro12 block quadrant n a b B t).2 →
      ∃ K, K ≤ r + 3 + 17 * (n / 8 + 2) ∧ ∀ fuel,
        (Step.run (step E) (fuel + K) (pro (.mem kb ob) (.mem kq oq) (BitVec.ofNat 32 n)
            (.mem kd od) a b t)).run (withBudget m kd od obd B) =
          .ok (ret8 (pro12 block quadrant n a b B t).1,
            withBudget m kd od obd (pro12 block quadrant n a b B t).2) := by
  have hn := h.n_lt
  intro r
  induction r with
  | zero =>
    intro t ht hV
    obtain rfl : t = 12 := by omega
    rw [pro12_last] at hV ⊢
    obtain ⟨K, hK, hrun⟩ := loop E h _ ((n : Int) + 8) (a + 12) (b + 12) B rfl (by omega)
      (by omega) (by omega) (by omega) hB1 hV
    refine ⟨K + 1, ?_, fun fuel => ?_⟩
    · have : ((n : Int) + 8).toNat / 8 + 1 = n / 8 + 2 := by omega
      omega
    rw [show fuel + (K + 1) = fuel + K + 1 by omega, run_step_succ, pro_last E B a b]
    dsimp only
    rw [hrun fuel]
  | succ r ihr =>
    intro t ht hV
    have ht12 : t < 12 := by omega
    by_cases hab : (block.get! (a + t)).toNat = (block.get! (b + t)).toNat
    · have he : pro12 block quadrant n a b B t = pro12 block quadrant n a b B (t + 1) := by
        rw [pro12_step _ _ _ _ _ _ _ ht12, ite_eq_right (not_not.mpr hab)]
      obtain ⟨K, hK, hrun⟩ := ihr (t + 1) (by omega) (by rw [← he]; exact hV)
      refine ⟨K + 1, by omega, fun fuel => ?_⟩
      rw [show fuel + (K + 1) = fuel + K + 1 by omega, run_step_succ,
        pro_step_eq E h B a b (by omega) (by omega) t ht12 hab]
      dsimp only
      rw [hrun fuel, he]
    · refine ⟨3, by omega, fun fuel => ?_⟩
      rw [show fuel + 3 = fuel + 1 + 1 + 1 by omega, run_step_succ,
        pro_step_ne E h B a b (by omega) (by omega) t ht12 hab]
      dsimp only
      rw [run_step_succ, proExit_step E _ t ht12]
      dsimp only
      rw [run_step_succ, run_ret]
      dsimp only
      rw [pro12_step _ _ _ _ _ _ _ ht12, ite_eq_left hab]
      rfl

end

end Bzip2.Bridge.Fn.mainGtU
