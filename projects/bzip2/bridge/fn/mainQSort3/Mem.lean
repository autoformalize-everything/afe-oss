import fn.mainQSort3.Lifted
import fn.mainQSort3.Oracle
import fn.mainQSort3.Spec
import fn.mainSimpleSort.Mem
import fn.mmed3.Spec
import Bzip2.Bridge.Proofs.Stack

/-!
# `mainQSort3`: the memory during a run, and the calls

The memory during a run is `mm (stk E m S) L q B`: the caller's memory `m`, then the six local
arrays (`stk`: word `j` of the array `k` is `S k j`), with the rotation map `q` in `ptr`'s words and
`B` in the budget (`mainSimpleSort.mm`).

* `run_alloca_k`: the six `alloca`s of the entry block (`blocksort.c:633-639`), given room for them;
* `Hyps.base`: the memory part of `Hyps` as `mainSimpleSort.Hyps` of an empty range, so that the
  lemmas of `fn/mainSimpleSort/Mem.lean` about `ptr` and `budget` hold in every such memory;
* `gep_i`: `ptr` at a signed place; `gep_b`, `load_b`: a byte of the block;
* `gep_s`, `load_s`, `store_s`: the local arrays;
* `call_simple`, `call_med`: the calls, through the callees' `Spec`s. Their preconditions are proved
  here from what the loop keeps;
* `kill_stk`: what is left when the function returns.

`arr` and its lemmas are the local arrays of `fn/BZ2_hbMakeCodeLengths/Mem.lean` and
`fn/fallbackQSort3/Mem.lean`, with words given as `BitVec 32`; they belong in the shared library.
-/

namespace Bzip2.Bridge.Fn.mainQSort3

open Bzip2.Bridge
open Bzip2.Bridge.Fn.mainGtU (withBudget toInt_ofNat32 toInt_ofInt32 toInt_setWidth64
  writeBytes_size writeBytes_get! writeBytes_writeBytes readBytes_writeBytes
  decode_encode32 decode8_val encode32_length set!_set!_same lt_size_of_get?)
open Bzip2.Bridge.Fn.mainSimpleSort (Lay after mm mm_other mm_kp mm_kd mm_self mm_same gep_p load_p
  store_p load_d toInt_sext toInt_sext_int putWords putWords_size readBytes_putWords InWin
  simpleSort_small)
open private simpleSort quickSort med3 swap gaps from Bzip2.Oracle.Compress.MainSort

/-! ## The local arrays -/

theorem arr_size (a n : Nat) (f : Nat → Option (BitVec 32)) : (arr a n f).bytes.size = 4 * n := by
  simp [arr]

theorem arr_get! (a n : Nat) (f : Nat → Option (BitVec 32)) (i : Nat) (hi : i < 4 * n) :
    (arr a n f).bytes[i]! = wbyte (f (i / 4)) (i % 4) := by
  simp [arr, getElem!_pos, hi]

theorem arr_none (a n : Nat) :
    ({ bytes := Array.replicate (4 * n) .undef, kind := .stack, addr := some a } : Obj) =
      arr a n fun _ => none := by
  unfold arr
  congr 1
  apply Array.ext <;> simp [wbyte]

theorem run_load_arr {M : Mem} {a b n : Nat} {f : Nat → Option (BitVec 32)}
    (h : M[b]? = some (arr a n f)) (j : Nat) (hj : j < n) {v : BitVec 32} (hv : f j = some v) :
    (load 32 (.mem b ((j : Int) * 4)) 4).run M = .ok (Bits.ofBitVec v, M) := by
  apply run_load h rfl (by omega) (by rw [arr_size]; omega) (by omega)
  rw [show ((j : Int) * 4).toNat = 4 * j by omega, show 32 / 8 = 4 by rfl,
    readBytes_four _ _ (by rw [arr_size]; omega)]
  have g : ∀ i < 4, (arr a n f).bytes[4 * j + i]! = (encode 32 v)[i]! := by
    intro i hi
    rw [arr_get! _ _ _ _ (by omega), show (4 * j + i) / 4 = j by omega,
      show (4 * j + i) % 4 = i by omega, hv]
    rfl
  have g0 := g 0 (by omega)
  simp only [Nat.add_zero] at g0
  rw [g0, g 1 (by omega), g 2 (by omega), g 3 (by omega), ← decode_encode32 v]
  congr 1

/-- `f` with word `j` replaced by `v`. -/
def upd (f : Nat → Option (BitVec 32)) (j : Nat) (v : BitVec 32) : Nat → Option (BitVec 32) :=
  fun x => if x = j then some v else f x

theorem run_store_arr {M : Mem} {a b n : Nat} {f : Nat → Option (BitVec 32)}
    (h : M[b]? = some (arr a n f)) (j : Nat) (hj : j < n) (v : BitVec 32) :
    (store (Bits.ofBitVec v) (.mem b ((j : Int) * 4)) 4).run M =
      .ok ((), M.set! b (arr a n (upd f j v))) := by
  rw [run_store h rfl rfl (by omega) (by rw [arr_size]; omega) (by omega)]
  have e : ((j : Int) * 4).toNat = 4 * j := by omega
  rw [e]
  congr 3
  unfold arr
  congr 1
  apply ext!
  · simp [writeBytes_size]
  · intro i hi
    have hi' : i < 4 * n := by simpa [writeBytes_size] using hi
    have h1 := arr_get! a n f i hi'
    have h2 := arr_get! a n (upd f j v) i hi'
    unfold arr at h1 h2
    dsimp only at h1 h2
    rw [writeBytes_get! _ _ _ _ (by simpa using hi'), h1, h2, encode32_length]
    unfold upd
    by_cases hc : 4 * j ≤ i ∧ i < 4 * j + 4
    · rw [ite_pos hc, ite_pos (by omega), show i % 4 = i - 4 * j by omega]
      rfl
    · rw [ite_neg hc, ite_neg (by omega)]

/-- The contents of the six arrays. -/
abbrev Loc := Nat → Nat → Option (BitVec 32)

/-- The caller's memory with the six arrays after it. -/
def stk (E : Env) (m : Mem) (S : Loc) : Mem :=
  m ++ Array.ofFn (n := 6) fun k => arr (addr E m k) (len k) (S k)

/-- `S` with word `j` of the array `k` replaced by `v`. -/
def Loc.upd (S : Loc) (k j : Nat) (v : BitVec 32) : Loc :=
  fun x => if x = k then mainQSort3.upd (S k) j v else S x

theorem stk_size (E : Env) (m : Mem) (S : Loc) : (stk E m S).size = m.size + 6 := by simp [stk]

theorem stk_old (E : Env) (S : Loc) {m : Mem} {b : Nat} {o : Obj} (h : m[b]? = some o) :
    (stk E m S)[b]? = some o := by
  rw [stk, Array.getElem?_append_left (lt_size_of_get? h), h]

theorem stk_get (E : Env) (m : Mem) (S : Loc) (k : Nat) (hk : k < 6) :
    (stk E m S)[m.size + k]? = some (arr (addr E m k) (len k) (S k)) := by
  rw [stk, Array.getElem?_append_right (by omega), show m.size + k - m.size = k by omega]
  simp [hk]

theorem stk_set (E : Env) (m : Mem) (S : Loc) (k j : Nat) (v : BitVec 32) (hk : k < 6) :
    (stk E m S).set! (m.size + k) (arr (addr E m k) (len k) (mainQSort3.upd (S k) j v)) =
      stk E m (S.upd k j v) := by
  apply Array.ext_getElem?
  intro i
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, stk_size]
  by_cases hi : m.size + k = i
  · subst hi
    rw [ite_pos rfl, ite_pos (by omega), stk_get _ _ _ _ hk]
    simp [Loc.upd]
  · rw [ite_neg hi]
    by_cases h1 : i < m.size
    · simp [stk, Array.getElem?_append_left h1]
    · by_cases h2 : i < m.size + 6
      · obtain ⟨x, rfl⟩ : ∃ x, i = m.size + x := ⟨i - m.size, by omega⟩
        rw [stk_get _ _ _ _ (by omega), stk_get _ _ _ _ (by omega)]
        simp [Loc.upd, show x ≠ k by omega]
      · rw [Array.getElem?_eq_none (by rw [stk_size]; omega),
          Array.getElem?_eq_none (by rw [stk_size]; omega)]

/-! ## The entry block's `alloca`s -/

theorem fresh_size (E : Env) (m : Mem) (k : Nat) : (fresh E m k).size = m.size + k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [fresh, Array.size_push, ih]; rfl

theorem fresh_use (E : Env) (m : Mem) (k : Nat) (hk : k ≤ 6) :
    Mem.stackUse (fresh E m k) =
      Mem.stackUse m + (if k ≤ 3 then 416 * k else 1248 + 16 * (k - 3)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k < 6 := by omega
    rw [fresh, Mem.stackUse_push_stack _ _ rfl rfl, arr_size, ih (by omega)]
    interval_cases k <;> simp [len, Mem.reserve, Nat.add_assoc]

/-- The `alloca` of the array `k`, within the room of 1296 bytes. -/
theorem run_alloca_k (E : Env) (m : Mem) (hs : StackRoom E m 1296) (k N : Nat) (hk : k < 6)
    (hN : N = 4 * len k) :
    (alloca E N).run (fresh E m k) = .ok (.mem (m.size + k) 0, fresh E m (k + 1)) := by
  subst hN
  unfold StackRoom at hs
  rw [run_alloca E _ _ (by
    rw [fresh_use E m k (by omega)]
    interval_cases k <;> simp [len, Mem.reserve] <;> omega), arr_none, fresh_size]
  rfl

theorem fresh_stk (E : Env) (m : Mem) : fresh E m 6 = stk E m fun _ _ => none := by
  apply Array.ext_getElem?
  intro i
  by_cases h1 : i < m.size
  · simp only [stk, Array.getElem?_append_left h1]
    have : ∀ k, (fresh E m k)[i]? = m[i]? := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [fresh, Array.getElem?_push, ite_neg (by rw [fresh_size]; omega), ih]
    exact this 6
  · by_cases h2 : i < m.size + 6
    · obtain ⟨x, rfl⟩ : ∃ x, i = m.size + x := ⟨i - m.size, by omega⟩
      rw [stk_get _ _ _ _ (by omega)]
      have : ∀ k, x < k →
          (fresh E m k)[m.size + x]? = some (arr (addr E m x) (len x) fun _ => none) := by
        intro k
        induction k with
        | zero => exact fun h => absurd h (by omega)
        | succ k ih =>
          intro hx
          rw [fresh, Array.getElem?_push, fresh_size]
          by_cases e : x = k
          · subst e; rw [ite_pos rfl]; rfl
          · rw [ite_neg (by omega)]; exact ih (by omega)
      exact this 6 (by omega)
    · rw [Array.getElem?_eq_none (by rw [fresh_size]; omega),
        Array.getElem?_eq_none (by rw [stk_size]; omega)]

theorem stk_room (E : Env) (m : Mem) (S : Loc) (hs : StackRoom E m 1296) :
    StackRoom E (stk E m S) 0 := by
  have e : Mem.stackUse (stk E m S) = Mem.stackUse (stk E m fun _ _ => none) := by
    apply Mem.stackUse_congr
    intro b
    unfold Mem.stackSize
    by_cases h1 : b < m.size
    · simp [stk, Array.getElem?_append_left h1]
    · by_cases h2 : b < m.size + 6
      · obtain ⟨x, rfl⟩ : ∃ x, b = m.size + x := ⟨b - m.size, by omega⟩
        rw [stk_get _ _ _ _ (by omega), stk_get _ _ _ _ (by omega)]
        simp [arr]
      · rw [Array.getElem?_eq_none (by rw [stk_size]; omega),
          Array.getElem?_eq_none (by rw [stk_size]; omega)]
  unfold StackRoom at hs ⊢
  rw [e, ← fresh_stk, fresh_use E m 6 (by omega)]
  simp
  omega

/-! ## `Hyps`, as the lemmas of `mainSimpleSort` take it -/

section
variable {E : Env} {m M : Mem} {L : Lay} {p : Array Nat} {block : ByteArray} {quadrant : Array Nat}
  {n lo hi d : Nat} {budget : Int}

/-- The memory part of the hypotheses: `mainSimpleSort.Hyps` for an empty range. -/
abbrev Base (E : Env) (M : Mem) (L : Lay) (p : Array Nat) (block : ByteArray)
    (quadrant : Array Nat) (n : Nat) (budget : Int) : Prop :=
  mainSimpleSort.Hyps E.glob M L p block quadrant n 0 (-1) 0 budget

theorem Hyps.rinv (h : Hyps E.glob m L p block quadrant n lo hi d budget) :
    RInv p n lo hi p #[((lo : Int), (hi : Int), d)] := by
  have h1 := h.size_le
  have h2 := h.lo_le
  have h3 := h.d_le
  have e : (#[((lo : Int), (hi : Int), d)] : Array Range) =
      (#[] : Array Range).push (lo, hi, d) := rfl
  rw [e]
  refine RInv.push
    ⟨⟨rfl, h.ptr_lt⟩, fun j hj => absurd hj (by simp), fun j hj => absurd hj (by simp),
      by simp⟩
    ⟨Int.le_refl _, by dsimp only; omega, Int.le_refl _, h3⟩ ?_ (by simp)
  simp only [List.size_toArray, List.length_nil, Nat.pow_zero, Nat.mul_one]
  refine Nat.pow_le_pow_left ?_ 2
  unfold sz
  dsimp only
  omega

/-- The call only lowers the budget. -/
theorem Hyps.budget_le (h : Hyps E.glob m L p block quadrant n lo hi d budget) :
    (quickSort p block quadrant n lo hi d budget).2 ≤ budget := by
  rw [quickSort_eq]
  exact loopOut_le block quadrant h.hi_lt _ _ _ _ rfl h.rinv

theorem Hyps.base (h : Hyps E.glob m L p block quadrant n lo hi d budget) (S : Loc) :
    Base E (stk E m S) L p block quadrant n budget :=
  { ptr_obj := stk_old E S h.ptr_obj
    ptr_live := h.ptr_live
    ptr_writable := h.ptr_writable
    ptr_align := h.ptr_align
    ptr_size := h.ptr_size
    ptr_words := h.ptr_words
    blk_obj := stk_old E S h.blk_obj
    blk_live := h.blk_live
    blk_size := h.blk_size
    blk_bytes := h.blk_bytes
    quad_obj := stk_old E S h.quad_obj
    quad_live := h.quad_live
    quad_align := h.quad_align
    quad_size := h.quad_size
    quad_bytes := h.quad_bytes
    quad_lt := h.quad_lt
    bud_obj := stk_old E S h.bud_obj
    bud_live := h.bud_live
    bud_writable := h.bud_writable
    bud_align := h.bud_align
    bud_size := h.bud_size
    bud_bytes := h.bud_bytes
    incs_glob := h.incs_glob
    incs_obj := stk_old E S h.incs_obj
    incs_live := h.incs_live
    incs_size := h.incs_size
    incs_words := h.incs_words
    ptr_ne_blk := h.ptr_ne_blk
    ptr_ne_quad := h.ptr_ne_quad
    ptr_ne_bud := h.ptr_ne_bud
    ptr_ne_incs := h.ptr_ne_incs
    bud_ne_blk := h.bud_ne_blk
    bud_ne_quad := h.bud_ne_quad
    bud_ne_incs := h.bud_ne_incs
    n_ge := h.n_ge
    n_lt := h.n_lt
    lo_ge := by omega
    lo_lt := by omega
    hi_ge := by omega
    hi_lt := by omega
    hi_lt31 := by omega
    size_le := by omega
    ptr_lt := fun i h1 h2 => absurd h2 (by omega)
    d_le := by omega
    budget_lt := h.budget_lt
    budget_ge := by
      rw [simpleSort_small _ _ _ _ _ _ _ _ (by omega)]
      exact Int.le_trans h.budget_ge h.budget_le }

/-! ## The accesses -/

variable {q : Array Nat} {B : Int}

/-- `&ptr[j]`, for a signed place `j`. -/
theorem gep_i (h : Base E M L p block quadrant n budget) (hq : q.size = p.size) (j : Int)
    (h0 : 0 ≤ j) (hj : j < p.size) :
    (gep (.mem L.kp L.op) [j * 4]).run (mm M L q B) =
      .ok (.mem L.kp ((L.op + 4 * j.toNat : Nat) : Int), mm M L q B) := by
  have := gep_p h hq (B := B) j.toNat (by omega)
  rwa [show ((j.toNat : Nat) : Int) = j by omega] at this

/-- `block[a]`. -/
theorem gep_b (h : Base E M L p block quadrant n budget) (a : Nat) (ha : a < n + 34) :
    (gep (.mem L.kb L.ob) [(a : Int)]).run (mm M L q B) =
      .ok (.mem L.kb ((L.ob + a : Nat) : Int), mm M L q B) := by
  have hs := h.blk_size
  rw [run_gep (obj := L.obk) (by rw [mm_other h.ptr_ne_blk h.bud_ne_blk]; exact h.blk_obj)
    h.blk_live (by simp [inbounds]; omega)]
  simp

theorem load_b (h : Base E M L p block quadrant n budget) (a : Nat) (ha : a < n + 34) :
    (load 8 (.mem L.kb ((L.ob + a : Nat) : Int)) 1).run (mm M L q B) =
      .ok (Bits.ofBitVec (block.get! a).toBitVec, mm M L q B) := by
  have hs := h.blk_size
  apply run_load (obj := L.obk) (by rw [mm_other h.ptr_ne_blk h.bud_ne_blk]; exact h.blk_obj)
    h.blk_live (by omega) (by omega) (by omega)
  have hr : readBytes L.obk.bytes (L.ob + a) 1 = [L.obk.bytes[L.ob + a]!] := by
    apply List.ext_getElem
    · simp [readBytes]; omega
    · intro i h1 h2
      obtain rfl : i = 0 := by simpa using h2
      simp [readBytes, getElem!_pos, show L.ob + a < L.obk.bytes.size by omega]
  rw [show ((L.ob + a : Nat) : Int).toNat = L.ob + a by omega, show 8 / 8 = 1 by rfl, hr,
    h.blk_bytes a ha, decode8_val]

/-- The 64-bit index of `block[ptr[..] + d]` (`blocksort.c:667`). -/
theorem idx_b (v d : Nat) (h : v + d < 2 ^ 32) :
    ((BitVec.ofNat 32 v + BitVec.ofNat 32 d).setWidth 64).toInt = ((v + d : Nat) : Int) := by
  rw [← BitVec.ofNat_add, toInt_setWidth64 _ h]

theorem set!_comm {α : Type} (a : Array α) (i j : Nat) (x y : α) (h : i ≠ j) :
    (a.set! i x).set! j y = (a.set! j y).set! i x := by
  apply Array.ext_getElem?
  intro k
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, Array.size_setIfInBounds]
  by_cases hik : i = k <;> by_cases hjk : j = k <;> simp_all

variable {S : Loc}

/-- What the accesses to the arrays need: `ptr` and `budget` point to objects of the caller. -/
structure Own (m : Mem) (L : Lay) : Prop where
  kp : L.kp < m.size
  kd : L.kd < m.size

theorem Hyps.own (h : Hyps E.glob m L p block quadrant n lo hi d budget) : Own m L :=
  ⟨lt_size_of_get? h.ptr_obj, lt_size_of_get? h.bud_obj⟩

theorem mm_get (o : Own m L) (k : Nat) (hk : k < 6) :
    (mm (stk E m S) L q B)[m.size + k]? = some (arr (addr E m k) (len k) (S k)) := by
  have h1 := o.kp
  have h2 := o.kd
  rw [mm_other (by omega) (by omega), stk_get _ _ _ _ hk]

/-- `&array[j]`, up to one past the end. -/
theorem gep_s (o : Own m L) (k j : Nat) (hk : k < 6) (hj : j ≤ len k) :
    (gep (.mem (m.size + k) 0) [(j : Int) * 4]).run (mm (stk E m S) L q B) =
      .ok (.mem (m.size + k) ((j : Int) * 4), mm (stk E m S) L q B) := by
  rw [run_gep (mm_get o k hk) rfl (by simp [inbounds, arr_size]; omega)]
  simp

theorem load_s (o : Own m L) (k j : Nat) (hk : k < 6) (hj : j < len k) {v : BitVec 32}
    (hv : S k j = some v) :
    (load 32 (.mem (m.size + k) ((j : Int) * 4)) 4).run (mm (stk E m S) L q B) =
      .ok (Bits.ofBitVec v, mm (stk E m S) L q B) :=
  run_load_arr (mm_get o k hk) j hj hv

theorem store_s (o : Own m L) (k j : Nat) (hk : k < 6) (hj : j < len k) (v : BitVec 32) :
    (store (Bits.ofBitVec v) (.mem (m.size + k) ((j : Int) * 4)) 4).run (mm (stk E m S) L q B) =
      .ok ((), mm (stk E m (S.upd k j v)) L q B) := by
  have h1 := o.kp
  have h2 := o.kd
  rw [run_store_arr (mm_get o k hk) j hj v]
  simp only [mm, after, withBudget]
  rw [set!_comm _ _ _ _ _ (by omega), set!_comm _ L.kp _ _ _ (by omega), stk_set _ _ _ _ _ _ hk]

theorem gep_0 (o : Own m L) (k : Nat) (hk : k < 6) :
    (gep (.mem (m.size + k) 0) []).run (mm (stk E m S) L q B) =
      .ok (.mem (m.size + k) (((0 : Nat) : Int) * 4), mm (stk E m S) L q B) := by
  rw [run_gep (mm_get o k hk) rfl (by simp [inbounds, arr_size])]
  simp

theorem gep_4 (o : Own m L) (k : Nat) (hk : k < 6) :
    (gep (.mem (m.size + k) 0) [4]).run (mm (stk E m S) L q B) =
      .ok (.mem (m.size + k) (((1 : Nat) : Int) * 4), mm (stk E m S) L q B) :=
  gep_s o k 1 hk (by unfold len; split_ifs <;> omega)

theorem gep_8 (o : Own m L) (k : Nat) (hk : k < 6) :
    (gep (.mem (m.size + k) 0) [8]).run (mm (stk E m S) L q B) =
      .ok (.mem (m.size + k) (((2 : Nat) : Int) * 4), mm (stk E m S) L q B) :=
  gep_s o k 2 hk (by unfold len; split_ifs <;> omega)

/-- The room for the callees, which have no stack objects. -/
theorem mm_room (h : Base E (stk E m S) L p block quadrant n budget) (hs : StackRoom E m 1296) :
    StackRoom E (mm (stk E m S) L q B) 0 :=
  (stk_room E m S hs).of_same (mm_same h q B)

/-! ## The calls -/

/-- **`mainSimpleSort (ptr, block, quadrant, nblock, l, u, d, budget)`** (`blocksort.c:651`), by the
callee's `Spec`: the Oracle's rotation map and budget. Its precondition is met for a range `l .. u`
inside `lo .. hi`, whose entries are below `nblock`. -/
theorem call_simple (hc : mainSimpleSort.Spec E (E.call "mainSimpleSort"))
    (h : Base E M L p block quadrant n budget) (hs : StackRoom E (mm M L q B) 0)
    (hw : InWin p n lo hi q) (hhi : hi < p.size) (hhi' : hi < 2 ^ 30) {l u : Int} {d : Nat}
    (h1 : (lo : Int) ≤ l) (h2 : l ≤ u + 1) (h3 : u ≤ hi) (h4 : u - l + 1 ≤ 2391484) (h5 : d ≤ 15)
    (hB : B < 2 ^ 31) (hB' : -2 ^ 31 ≤ (simpleSort q block quadrant n l u d B).2) :
    (E.call "mainSimpleSort" [.ptr (.mem L.kp L.op), .ptr (.mem L.kb L.ob), .ptr (.mem L.kq L.oq),
        .int 32 (Bits.ofBitVec (BitVec.ofNat 32 n)), .int 32 (Bits.ofBitVec (BitVec.ofInt 32 l)),
        .int 32 (Bits.ofBitVec (BitVec.ofInt 32 u)), .int 32 (Bits.ofBitVec (BitVec.ofNat 32 d)),
        .ptr (.mem L.kd L.od)]).run (mm M L q B) =
      .ok (.void, mm M L (simpleSort q block quadrant n l u d B).1
        (simpleSort q block quadrant n l u d B).2) := by
  have hq := hw.size
  have hps := h.ptr_size
  have hds := h.bud_size
  let L' : Lay := { L with
    obp := { L.obp with bytes := putWords L.obp.bytes L.op q }
    obd := { L.obd with bytes := writeBytes L.obd.bytes L.od (encode 32 (BitVec.ofInt 32 B)) } }
  have hH : mainSimpleSort.Hyps E.glob (mm M L q B) L' q block quadrant n l u d B :=
    { ptr_obj := mm_kp h q B
      ptr_live := h.ptr_live
      ptr_writable := h.ptr_writable
      ptr_align := h.ptr_align
      ptr_size := by show _ ≤ (putWords _ _ _).size; rw [putWords_size, hq]; exact hps
      ptr_words := readBytes_putWords _ _ _ (by rw [hq]; exact hps)
      blk_obj := by rw [mm_other h.ptr_ne_blk h.bud_ne_blk]; exact h.blk_obj
      blk_live := h.blk_live
      blk_size := h.blk_size
      blk_bytes := h.blk_bytes
      quad_obj := by rw [mm_other h.ptr_ne_quad h.bud_ne_quad]; exact h.quad_obj
      quad_live := h.quad_live
      quad_align := h.quad_align
      quad_size := h.quad_size
      quad_bytes := h.quad_bytes
      quad_lt := h.quad_lt
      bud_obj := mm_kd h q B
      bud_live := h.bud_live
      bud_writable := h.bud_writable
      bud_align := h.bud_align
      bud_size := by show _ ≤ (writeBytes _ _ _).size; rw [writeBytes_size]; exact hds
      bud_bytes := by
        have := readBytes_writeBytes L.obd.bytes L.od (encode 32 (BitVec.ofInt 32 B))
          (by rw [encode32_length]; exact hds)
        rwa [encode32_length] at this
      incs_glob := h.incs_glob
      incs_obj := by rw [mm_other h.ptr_ne_incs h.bud_ne_incs]; exact h.incs_obj
      incs_live := h.incs_live
      incs_size := h.incs_size
      incs_words := h.incs_words
      ptr_ne_blk := h.ptr_ne_blk
      ptr_ne_quad := h.ptr_ne_quad
      ptr_ne_bud := h.ptr_ne_bud
      ptr_ne_incs := h.ptr_ne_incs
      bud_ne_blk := h.bud_ne_blk
      bud_ne_quad := h.bud_ne_quad
      bud_ne_incs := h.bud_ne_incs
      n_ge := h.n_ge
      n_lt := h.n_lt
      lo_ge := by omega
      lo_lt := by omega
      hi_ge := by omega
      hi_lt := by rw [hq]; omega
      hi_lt31 := by omega
      size_le := h4
      ptr_lt := fun i h6 h7 => hw.lt i (by omega) (by omega)
      d_le := h5
      budget_lt := hB
      budget_ge := hB' }
  obtain ⟨r, m', hrun, hpost⟩ := hc _ _ hs ⟨_, _, _, _, _, _, _, _, _, rfl, hH⟩
  obtain ⟨hr, hm⟩ := hpost _ _ _ _ _ _ _ _ _ rfl hH
  have hsz : (simpleSort q block quadrant n l u d B).1.size = q.size :=
    (simpleSort_win (p := q) block quadrant n (a := lo) (b := hi) q B l u d h1 h3 h4
      ⟨rfl, hw.lt⟩).size
  have hmm : after (mm M L q B) L'.kp L'.op L'.kd L'.od L'.obp L'.obd
      (simpleSort q block quadrant n l u d B) =
        mm M L (simpleSort q block quadrant n l u d B).1
          (simpleSort q block quadrant n l u d B).2 := by
    generalize simpleSort q block quadrant n l u d B = r at hsz ⊢
    have e1 : putWords (putWords L.obp.bytes L.op q) L.op r.1 = putWords L.obp.bytes L.op r.1 := by
      unfold putWords
      apply Array.ext
      · simp
      · intro i h1 h2
        simp only [Array.getElem_mapIdx, hsz]
        split_ifs <;> rfl
    simp only [L', mm, after, withBudget]
    rw [e1, writeBytes_writeBytes _ _ _ _ (by rw [encode32_length, encode32_length]),
      set!_comm _ L.kd L.kp _ _ (Ne.symm h.ptr_ne_bud), set!_set!_same, set!_set!_same]
  rw [hr, hm, hmm] at hrun
  exact hrun

/-- **`mmed3 (a, b, c)`** (`blocksort.c:656-659`), by the callee's `Spec`: the Oracle's `med3`. -/
theorem call_med (hc : mmed3.Spec E (E.call "mmed3")) (hs : StackRoom E M 0) (x y z : UInt8) :
    (E.call "mmed3" [.int 8 (Bits.ofBitVec x.toBitVec), .int 8 (Bits.ofBitVec y.toBitVec),
        .int 8 (Bits.ofBitVec z.toBitVec)]).run M =
      .ok (.int 8 (Bits.ofBitVec (BitVec.ofNat 8 (med3 x.toNat y.toNat z.toNat))), M) := by
  have hx := x.toBitVec.isLt
  have hy := y.toBitVec.isLt
  have hz := z.toBitVec.isLt
  obtain ⟨r, m', hrun, hm, hpost⟩ := hc _ M hs
    ⟨_, _, _, hx, hy, hz, mmed3.callArgs_ofBitVec x.toBitVec y.toBitVec z.toBitVec⟩
  rw [hrun, hm, hpost _ _ _ hx hy hz (mmed3.callArgs_ofBitVec _ _ _)]
  rfl

/-! ## When the function returns -/

theorem kill_stk (o : Own m L) (r : Array Nat × Int) :
    killStack m.size (mm (stk E m S) L r.1 r.2) =
      after m L.kp L.op L.kd L.od L.obp L.obd r ++ dead E m S := by
  have h1 := o.kp
  have h2 := o.kd
  apply Array.ext_getElem?
  intro i
  simp only [killStack, Array.getElem?_mapIdx]
  have hsz : (after m L.kp L.op L.kd L.od L.obp L.obd r).size = m.size := by
    simp [after, withBudget]
  by_cases hi : i < m.size
  · rw [Array.getElem?_append_left (by omega)]
    simp only [mm, after, withBudget, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
      Array.size_setIfInBounds, stk_size]
    have : (stk E m S)[i]? = m[i]? := by rw [stk, Array.getElem?_append_left hi]
    simp only [this, show L.kd < m.size + 6 by omega, show L.kp < m.size + 6 by omega, h1, h2,
      show ¬ m.size ≤ i by omega, false_and, ↓reduceIte, Option.map_id']
  · by_cases h3 : i < m.size + 6
    · obtain ⟨x, rfl⟩ : ∃ x, i = m.size + x := ⟨i - m.size, by omega⟩
      rw [mm_get o x (by omega), Array.getElem?_append_right (by omega), hsz]
      simp [dead, show x < 6 by omega, arr]
    · rw [Array.getElem?_eq_none (by simp [after, withBudget, stk_size]; omega),
        Array.getElem?_eq_none (by simp [hsz, dead]; omega)]
      rfl

end

end Bzip2.Bridge.Fn.mainQSort3
