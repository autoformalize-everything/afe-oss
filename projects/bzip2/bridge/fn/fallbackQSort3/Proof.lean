import fn.fallbackQSort3.Lifted
import fn.fallbackQSort3.Mem
import fn.fallbackSimpleSort.Proof
import fn.fallbackSimpleSort.Spec
import Bzip2.Bridge.Proofs.Stack

/-!
# `fallbackQSort3`: the entry block, a pop of a small range, and the exit

Partial results toward L1 of `fallbackQSort3` (`blocksort.c:92-180`). They follow the lifted
code (`Lifted.lean`) block by block:

* `run_bb`: the entry block. With room for the two arrays (`StackRoom E m 832`) it allocates
  `stackLo` and `stackHi` (`blocksort.c:101-102`), does `fpush (loSt, hiSt)` (`blocksort.c:107`:
  word 0 of each array) and enters the loop with `r = 0`, `sp = 1` (`blocksort.c:104-107`). The
  memory is then `stk E m L H` (`Mem.lean`).
* `run_pop_small`: one iteration of the loop of `blocksort.c:109-117` that pops a range with
  `hi - lo < 10` (`FALLBACK_QSORT_SMALL_THRESH`). From `sp = k + 1` with `k + 1 < 99`, so the
  `AssertH (sp < FALLBACK_QSORT_STACK_SIZE - 1, 1004)` of `blocksort.c:111` holds and
  `BZ2_bz__AssertH__fail` is not called, it loads `lo = stackLo[k]` and `hi = stackHi[k]`,
  computes `hi - lo` (`sub nsw`: no signed overflow is a hypothesis), calls
  `fallbackSimpleSort (fmap, eclass, lo, hi)` (`blocksort.c:115`) and comes back to the loop head
  with `sp = k`, from whatever memory the call leaves.
* `run_empty`: the loop head with `sp = 0` returns (`blocksort.c:109`).
* `fallbackQSort3_small`: the three together. A call whose range has `hiSt - loSt < 10` (as an
  `Int32` subtraction that does not overflow) returns after 7 blocks, if the call of
  `fallbackSimpleSort` returns from any memory that has the caller's objects as they were.
* `fallbackQSort3_small_spec`: the same run, with the call's only assumption the callee's
  `fallbackSimpleSort.Spec` (`fn/fallbackSimpleSort/Spec.lean`), whose preconditions the proof
  meets at the call (`stk_room`, `stk_hyps`).

`run_bb`, `run_pop_small` and `run_empty` are the pieces the full L1 proof uses
(`Loop.lean`, `Safe.lean`); the partition and the pushes are in `Part.lean` and `Loop.lean`.
-/

namespace Bzip2.Bridge.Fn.fallbackQSort3

open Bzip2.Bridge

/-- A new 400-byte stack object is an array of 100 undefined words (`alloca_arr`). -/
theorem alloca400 (a : Nat) :
    ({ bytes := Array.replicate 400 .undef, kind := .stack, addr := some a } : Obj) =
      arr a 100 (fun _ => none) := alloca_arr a 100

/-- **The entry block** (`blocksort.c:104-107`): the two `alloca`s, `fpush (loSt, hiSt)`, and the
jump to the loop head with `r = 0` and `sp = 1`. -/
theorem run_bb (E : Env) (m : Mem) (fp ep : Ptr) (lo hi : BitVec 32) (hs : StackRoom E m 832) :
    (bb E fp ep lo hi).run m =
      .ok (.jump (.bb27 (Bits.ofBitVec 0) (Bits.ofBitVec 1) fp ep (.mem m.size 0)
          (.mem (m.size + 1) 0)),
        stk E m (upd (fun _ => none) 0 lo.toNat) (upd (fun _ => none) 0 hi.toNat)) := by
  have h1 : Mem.stackUse m + Mem.reserve 400 ≤ E.stack := by
    unfold StackRoom at hs; simp [Mem.reserve]; omega
  have h2 : Mem.stackUse (m.push (arr (aLo E m) 100 fun _ => none)) + Mem.reserve 400 ≤
      E.stack := by
    rw [Mem.stackUse_push_stack _ _ rfl rfl, arr_size]
    unfold StackRoom at hs; simp [Mem.reserve]; omega
  unfold bb
  rw [run_bind, run_alloca E 400 m h1, alloca400]
  dsimp only
  rw [run_bind, run_alloca E 400 _ h2, alloca400]
  rw [show ((m.push (arr (aLo E m) 100 fun _ => none)).push
      (arr (E.stackPlace (m.push (arr (aLo E m) 100 fun _ => none)) 400) 100 fun _ => none)) =
      stk E m (fun _ => none) (fun _ => none) from rfl]
  have z : (BitVec.signExtend 64 (0 : BitVec 32)).toInt * 4 = 0 := by decide
  have sz : (m.push (arr (aLo E m) 100 fun _ => none)).size = m.size + 1 := by simp
  have g1 := fun L H => run_gep_arr (M := stk E m L H) (stk_lo E m L H) 0 (by omega) (by omega)
  have g2 := fun L H => run_gep_arr (M := stk E m L H) (stk_hi E m L H) 0 (by omega) (by omega)
  have s1 := fun L H v => run_store_arr (M := stk E m L H) (stk_lo E m L H) 0 (by omega) v
  have s2 := fun L H v => run_store_arr (M := stk E m L H) (stk_hi E m L H) 0 (by omega) v
  simp only [Nat.cast_zero, zero_mul, stk_set_lo, stk_set_hi] at s1 s2
  simp only [run_bind, bits_simp, Bits.run_index, z, sz, g1, g2, s1, s2]
  rw [run_add_nsw (by decide)]
  rfl

/-- **A pop of a small range** (`blocksort.c:109-117`): from the loop head with `sp = k + 1`,
`k + 1 < 99`, and `stackLo[k] = lo`, `stackHi[k] = hi` with `hi - lo < 10` in `Int32` (no
overflow), four blocks call `fallbackSimpleSort (fmap, eclass, lo, hi)` and come back to the loop
head with `sp = k`. -/
theorem run_pop_small (E : Env) (fp ep : Ptr) (b1 b2 a1 a2 : Nat) (L H : Nat → Option Nat)
    (M : Mem) (h1 : M[b1]? = some (arr a1 100 L)) (h2 : M[b2]? = some (arr a2 100 H))
    (r : BitVec 32) (k : Nat) (hk : k + 1 < 99) (lo hi : BitVec 32)
    (hL : L k = some lo.toNat) (hH : H k = some hi.toNat)
    (hsub : BitVec.ssubOverflow hi lo = false) (hlt : BitVec.slt (hi - lo) 10 = true)
    (fuel : Nat) :
    (Step.run (step E) (fuel + 4)
        (.bb27 r (BitVec.ofNat 32 (k + 1)) fp ep (.mem b1 0) (.mem b2 0))).run M =
      (match (E.call "fallbackSimpleSort" [.ptr fp, .ptr ep, .int 32 lo, .int 32 hi]).run M with
        | .ok (_, M') => (Step.run (step E) fuel
            (.bb27 r (BitVec.ofNat 32 k) fp ep (.mem b1 0) (.mem b2 0))).run M'
        | .error e => .error e) := by
  have hk31 : k + 1 < 2 ^ 31 := by omega
  have c0 : BitVec.slt 0 (BitVec.ofNat 32 (k + 1)) = true := by
    rw [zero32, slt_ofNat32 0 (k + 1) (by omega) hk31]; simp
  have c1 : BitVec.slt (BitVec.ofNat 32 (k + 1)) 99 = true := by
    rw [show (99 : BitVec 32) = BitVec.ofNat 32 99 from rfl,
      slt_ofNat32 (k + 1) 99 hk31 (by omega)]; simp; omega
  have ix : ((BitVec.ofNat 32 k).signExtend 64).toInt = (k : Int) :=
    toInt_signExtend_ofNat32 k (by omega)
  have g1 := run_gep_arr h1 ((k : Int) * 4) (by omega) (by omega)
  have g2 := run_gep_arr h2 ((k : Int) * 4) (by omega) (by omega)
  have l1 := run_load_arr h1 k (by omega) _ hL
  have l2 := run_load_arr h2 k (by omega) _ hH
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at l1 l2
  rw [show fuel + 4 = fuel + 1 + 1 + 1 + 1 by rfl]
  simp only [run_step_succ, step, bb27, bb29, bb32, bb42, run_bind, bits_simp, Bits.run_branch,
    c0, c1, ↓reduceIte, run_pure]
  rw [show (k + 1 : Nat) = (k + 1 : Nat) from rfl]
  simp only [run_add_minus_one32 (k + 1) M (by omega) hk31, Nat.add_sub_cancel, bits_simp,
    Bits.run_index, ix, g1, g2, l1, l2, run_sub_nsw (by rw [hsub]; simp), hlt, Bits.run_branch,
    ↓reduceIte, run_pure]
  rw [run_bind]
  rcases (E.call "fallbackSimpleSort" _).run M with e | ⟨v, M'⟩ <;> rfl

/-- **The exit** (`blocksort.c:109`): the loop head with `sp = 0` returns. -/
theorem run_empty (E : Env) (fp ep p1 p2 : Ptr) (r : BitVec 32) (M : Mem) (fuel : Nat) :
    (Step.run (step E) (fuel + 2) (.bb27 r (0 : BitVec 32) fp ep p1 p2)).run M = .ok ((), M) := by
  simp only [run_step_succ, step, bb27, bb245, run_bind, bits_simp, Bits.run_branch,
    show BitVec.slt (0 : BitVec 32) 0 = false by decide, Bool.false_eq_true, ↓reduceIte, run_pure]

/-- **A call on a small range returns.** If `hiSt - loSt`, as an `Int32` subtraction, does not
overflow and is below 10, and the call `fallbackSimpleSort (fmap, eclass, loSt, hiSt)` returns
from every memory that has the caller's objects (those of `m`) as they were, then from any memory
with room for the two arrays the run returns after 7 blocks, for any fuel beyond that. -/
theorem fallbackQSort3_small (E : Env) (m : Mem) (fp ep : Ptr) (lo hi : BitVec 32)
    (hs : StackRoom E m 832)
    (hsub : BitVec.ssubOverflow hi lo = false) (hlt : BitVec.slt (hi - lo) 10 = true)
    (hcall : ∀ M : Mem, (∀ k < m.size, M[k]? = m[k]?) → ∃ v M',
      (E.call "fallbackSimpleSort" [.ptr fp, .ptr ep, .int 32 lo, .int 32 hi]).run M =
        .ok (v, M')) :
    ∃ k, ∀ fuel, ∃ m', (lifted E (fuel + k) fp ep lo hi).run m = .ok ((), m') := by
  refine ⟨7, fun fuel => ?_⟩
  obtain ⟨v, M', hM'⟩ := hcall (stk E m (upd (fun _ => none) 0 lo.toNat)
    (upd (fun _ => none) 0 hi.toNat)) (fun k hk => stk_old E m _ _ k hk)
  have hrun : (Step.run (step E) (fuel + 7) (.bb fp ep lo hi)).run m = .ok ((), M') := by
    rw [show fuel + 7 = fuel + 2 + 4 + 1 by rfl, run_step_succ, step, run_bb E m fp ep lo hi hs]
    dsimp only
    rw [show (1 : BitVec 32) = BitVec.ofNat 32 (0 + 1) from rfl,
      run_pop_small E fp ep _ _ _ _ _ _ _ (stk_lo E m _ _) (stk_hi E m _ _) 0 0 (by omega) lo hi
        (by simp [upd]) (by simp [upd]) hsub hlt, hM']
    exact run_empty E fp ep _ _ 0 M' fuel
  exact ⟨_, run_frame _ m () M' hrun⟩

/-- The empty interval `[0, -1]` returns when the dispatch of `fallbackSimpleSort` runs
its lifted entry with at least five block steps. Unlike `fallbackQSort3_small`, the callee's return
and unchanged memory are supplied by its proved `empty_zero_ge` theorem. -/
theorem fallbackQSort3_empty_zero (E calleeE : Env) (m : Mem) (fp ep : Ptr)
    (hs : StackRoom E m 832)
    (calleeFuel : Nat) (hcalleeFuel : 5 ≤ calleeFuel)
    (hdispatch : ∀ M : Mem,
      (E.call "fallbackSimpleSort" [.ptr fp, .ptr ep, .int 32 (0 : BitVec 32),
        .int 32 (BitVec.ofInt 32 (-1))]).run M =
        (fallbackSimpleSort.entry calleeE calleeFuel [.ptr fp, .ptr ep, .int 32 (0 : BitVec 32),
          .int 32 (BitVec.ofInt 32 (-1))]).run M) :
    ∃ k, ∀ fuel, ∃ m',
      (lifted E (fuel + k) fp ep (0 : BitVec 32) (BitVec.ofInt 32 (-1))).run m =
        .ok ((), m') := by
  apply fallbackQSort3_small E m fp ep 0 (BitVec.ofInt 32 (-1)) hs
    (by decide) (by decide)
  intro M _
  refine ⟨.void, M, ?_⟩
  rw [hdispatch]
  simp only [fallbackSimpleSort.entry, Val.asPtr, Val.asInt, ↓reduceDIte,
    pure_bind, run_bind, fallbackSimpleSort.empty_zero_ge calleeE M fp ep calleeFuel hcalleeFuel,
    run_pure]

/-- The two stack arrays take 832 bytes of the stack: what is left for the callee is what the
caller's `StackRoom E m 832` leaves over. -/
theorem stk_room (E : Env) (m : Mem) (L H : Nat → Option Nat) (hs : StackRoom E m 832) :
    StackRoom E (stk E m L H) 0 := by
  unfold StackRoom at hs ⊢
  rw [stk, Mem.stackUse_push_stack _ _ rfl rfl, Mem.stackUse_push_stack _ _ rfl rfl, arr_size,
    arr_size]
  simp only [Mem.reserve] at hs ⊢
  omega

/-- The callee's `Hyps` hold in the memory of the call: the two stack arrays are pushed after
the caller's objects, which stay as they were. -/
theorem stk_hyps {m : Mem} {bf be : Nat} {of oe : Obj} {hi : Int} {N : Nat}
    (h : fallbackSimpleSort.Hyps m bf be of oe hi N) (E : Env) (L H : Nat → Option Nat) :
    fallbackSimpleSort.Hyps (stk E m L H) bf be of oe hi N where
  f_obj := by rw [stk_old E m L H bf (fallbackSimpleSort.lt_size_of_get? h.f_obj)]; exact h.f_obj
  f_live := h.f_live
  f_writable := h.f_writable
  f_size := h.f_size
  e_obj := by rw [stk_old E m L H be (fallbackSimpleSort.lt_size_of_get? h.e_obj)]; exact h.e_obj
  e_live := h.e_live
  e_ne := h.e_ne
  e_size := h.e_size
  e_words := h.e_words
  N_le := h.N_le

/-- **A small range returns, under the callee's `Spec`.** A call
`fallbackQSort3 (fmap, eclass, loSt, hiSt)` with `0 ≤ loSt ≤ hiSt + 1`, `hiSt - loSt < 10` and
`hiSt + 4 < 2 ^ 31`, with `fmap`'s words `loSt .. hiSt` holding indices below `N` into
`eclass` (`fallbackSimpleSort.Hyps`, `fallbackSimpleSort.Win`), returns after at most 7 blocks
of its own, if `E.call "fallbackSimpleSort"` meets `fallbackSimpleSort.Spec`, which that
function's task proves of its lifted `entry` (`fallbackSimpleSort.entry_spec`). This is the
whole run when the first pop is small (`blocksort.c:113-117`): nothing is pushed. -/
theorem fallbackQSort3_small_spec (E : Env) (m : Mem) (hs : StackRoom E m 832)
    (hspec : fallbackSimpleSort.Spec E (E.call "fallbackSimpleSort"))
    (bf be : Nat) (of oe : Obj) (lo hi : Int) (N : Nat)
    (h : fallbackSimpleSort.Hyps m bf be of oe hi N) (h0 : 0 ≤ lo) (hlo : lo ≤ hi + 1)
    (hhi : hi + 4 < 2 ^ 31) (hsmall : hi - lo < 10) (hw : fallbackSimpleSort.Win of.bytes lo hi N) :
    ∃ k, ∀ fuel, ∃ m', (lifted E (fuel + k) (.mem bf 0) (.mem be 0) (BitVec.ofInt 32 lo)
        (BitVec.ofInt 32 hi)).run m = .ok ((), m') := by
  have tl := fallbackSimpleSort.toInt_ofInt32 lo (by omega) (by omega)
  have th := fallbackSimpleSort.toInt_ofInt32 hi (by omega) (by omega)
  have hsub : BitVec.ssubOverflow (BitVec.ofInt 32 hi) (BitVec.ofInt 32 lo) = false := by
    rw [BitVec.ssubOverflow, tl, th]
    simp only [decide_eq_false_iff_not, Bool.or_eq_false_iff]
    omega
  have hlt : BitVec.slt (BitVec.ofInt 32 hi - BitVec.ofInt 32 lo) 10 = true := by
    have e : BitVec.ofInt 32 hi - BitVec.ofInt 32 lo = BitVec.ofInt 32 (hi - lo) := by
      apply BitVec.eq_of_toInt_eq
      simp [BitVec.toInt_sub, BitVec.toInt_ofInt]
    rw [e, BitVec.slt, fallbackSimpleSort.toInt_ofInt32 (hi - lo) (by omega) (by omega)]
    simp only [decide_eq_true_eq]
    rw [show (10 : BitVec 32).toInt = 10 from rfl]
    omega
  refine ⟨7, fun fuel => ?_⟩
  let L := upd (fun _ => none) 0 (BitVec.ofInt 32 lo).toNat
  let H := upd (fun _ => none) 0 (BitVec.ofInt 32 hi).toNat
  obtain ⟨bs', -, -, -, -, -, hcall⟩ :=
    hspec (stk E m L H) bf be of oe lo hi N (stk_room E m L H hs)
      (stk_hyps h E L H) h0 hlo hhi hw
  have hrun : (Step.run (step E) (fuel + 7)
      (.bb (.mem bf 0) (.mem be 0) (BitVec.ofInt 32 lo) (BitVec.ofInt 32 hi))).run m =
        .ok ((), fallbackSimpleSort.fm (stk E m L H) bf of bs') := by
    rw [show fuel + 7 = fuel + 2 + 4 + 1 by rfl, run_step_succ, step,
      run_bb E m _ _ (BitVec.ofInt 32 lo) (BitVec.ofInt 32 hi) hs]
    dsimp only
    rw [show (1 : BitVec 32) = BitVec.ofNat 32 (0 + 1) from rfl,
      run_pop_small E _ _ _ _ _ _ _ _ _ (stk_lo E m _ _) (stk_hi E m _ _) 0 0 (by omega) _ _
        (by simp [upd]) (by simp [upd]) hsub hlt, hcall]
    exact run_empty E _ _ _ _ 0 _ fuel
  exact ⟨_, run_frame _ m () _ hrun⟩

end Bzip2.Bridge.Fn.fallbackQSort3
