import Bzip2.Bridge.Proofs.Ops

/-!
# `BZ2_hbMakeCodeLengths`: the memory while it runs

`BZ2_hbMakeCodeLengths (len, freq, alphaSize, maxLen)` (`huffman.c:63-148`) has three local arrays,
`heap[260]`, `weight[516]` and `parent[516]` (`huffman.c:75-77`): the lifted code's three
`alloca`s (`Lifted.lean`, block `bb`), which push three stack objects of 1040, 2064 and 2064
bytes after the caller's memory `m`, numbered `m.size`, `m.size + 1` and `m.size + 2`. It reads
`freq` (32-bit counts at byte `fo` of object `fb`) and writes `len` (bytes at byte `lo` of object
`lb`). So while it runs the memory is `St m lb ol LB H W P`:

* `m` with the object `lb` (`ol` in `m`) holding the bytes `LB`;
* the three stack arrays, each a 32-bit word array given as a function `Nat → Nat` of its
  words' unsigned values (`arr`): `H` for `heap`, `W` for `weight`, `P` for `parent`. A word
  written as `-1` is `2 ^ 32 - 1`.

The new objects' bytes are `E.junk`'s (`alloca`): `junk_arr` reads them as words. `killStack`
(`frame`, when the function returns) marks the three dead: `killStack_St`.

The operations on these objects, with no side conditions but the index's range, are the
`*_St` lemmas; `putLens` is the `len` object after the lengths are stored.
-/

namespace Bzip2.Bridge.Fn.BZ2_hbMakeCodeLengths

open Bzip2.Bridge

/-! ## `Int32` facts, as `Nat` facts -/

theorem toInt_ofNat32 (j : Nat) (h : j < 2 ^ 31) : (BitVec.ofNat 32 j).toInt = j := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  split <;> omega

theorem slt_ofNat32 (j a : Nat) (hj : j < 2 ^ 31) (ha : a < 2 ^ 31) :
    BitVec.slt (BitVec.ofNat 32 j) (BitVec.ofNat 32 a) = decide (j < a) := by
  rw [BitVec.slt, toInt_ofNat32 j hj, toInt_ofNat32 a ha]
  simp

theorem sle_ofNat32 (j a : Nat) (hj : j < 2 ^ 31) (ha : a < 2 ^ 31) :
    BitVec.sle (BitVec.ofNat 32 j) (BitVec.ofNat 32 a) = decide (j ≤ a) := by
  rw [BitVec.sle, toInt_ofNat32 j hj, toInt_ofNat32 a ha]
  simp

theorem toInt_signExtend_ofNat32 (j : Nat) (h : j < 2 ^ 31) :
    ((BitVec.ofNat 32 j).signExtend 64).toInt = j := by
  rw [BitVec.toInt_signExtend_of_le (by omega), toInt_ofNat32 j h]

theorem saddOverflow_ofNat32 (a b : Nat) (h : a + b < 2 ^ 31) :
    BitVec.saddOverflow (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = false := by
  rw [BitVec.saddOverflow, toInt_ofNat32 a (by omega), toInt_ofNat32 b (by omega)]
  simp
  omega

theorem ofNat_add32 (a b : Nat) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

theorem zero32 : (0 : BitVec 32) = BitVec.ofNat 32 0 := rfl

theorem one32 : (1 : BitVec 32) = BitVec.ofNat 32 1 := rfl

theorem zero8 : (0 : BitVec 8) = BitVec.ofNat 8 0 := rfl

theorem one8 : (1 : BitVec 8) = BitVec.ofNat 8 1 := rfl

/-- `-1` as a word: `2 ^ 32 - 1`. -/
theorem minus_one32 : BitVec.ofInt 32 (-1) = BitVec.ofNat 32 4294967295 := by decide

/-- `-2` as a word: `2 ^ 32 - 2`. -/
theorem minus_two32 : BitVec.ofInt 32 (-2) = BitVec.ofNat 32 4294967294 := by decide

theorem toNat_ofNat32 (a : Nat) (h : a < 2 ^ 32) : (BitVec.ofNat 32 a).toNat = a := by
  simp only [BitVec.toNat_ofNat]; omega

theorem sle_zero_minus_one : BitVec.sle (0 : BitVec 32) (BitVec.ofNat 32 4294967295) = false := by
  decide

theorem sle_zero_ofNat32 (a : Nat) (h : a < 2 ^ 31) :
    BitVec.sle (0 : BitVec 32) (BitVec.ofNat 32 a) = true := by
  rw [zero32, sle_ofNat32 0 a (by omega) h]
  simp

/-! ## The operations without undefined behaviour -/

theorem run_add (w : Nat) (a b : BitVec w) (m : Mem) :
    (add false false a b).run m = .ok (a + b, m) := rfl

theorem run_add_ofNat32 (a b : Nat) (m : Mem) (h : a + b < 2 ^ 31) :
    (add true false (BitVec.ofNat 32 a) (BitVec.ofNat 32 b)).run m =
      .ok (BitVec.ofNat 32 (a + b), m) := by
  rw [run_add_nsw (by rw [saddOverflow_ofNat32 a b h]; simp), ofNat_add32]

/-- `x - 1` for `x ≥ 1`, as `add nsw x, -1` (`huffman.c:101-102`, `nHeap--`). -/
theorem run_add_minus_one32 (a : Nat) (m : Mem) (h1 : 1 ≤ a) (h : a < 2 ^ 31) :
    (add true false (BitVec.ofNat 32 a) (BitVec.ofInt 32 (-1))).run m =
      .ok (BitVec.ofNat 32 (a - 1), m) := by
  have ho : BitVec.saddOverflow (BitVec.ofNat 32 a) (BitVec.ofInt 32 (-1)) = false := by
    rw [BitVec.saddOverflow, toInt_ofNat32 a h]
    have : (BitVec.ofInt 32 (-1)).toInt = -1 := by decide
    rw [this]
    simp only [Int.reduceNeg, decide_eq_false_iff_not, Bool.or_eq_false_iff]
    omega
  have e : BitVec.ofNat 32 a + BitVec.ofInt 32 (-1) = BitVec.ofNat 32 (a - 1) := by
    rw [minus_one32, ofNat_add32]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  rw [run_add_nsw (by rw [ho]; simp), e]

theorem run_sub_one32 (a : Nat) (m : Mem) (h1 : 1 ≤ a) (h : a < 2 ^ 31) :
    (sub true false (BitVec.ofNat 32 a) (1 : BitVec 32)).run m =
      .ok (BitVec.ofNat 32 (a - 1), m) := by
  have ho : BitVec.ssubOverflow (BitVec.ofNat 32 a) (1 : BitVec 32) = false := by
    rw [BitVec.ssubOverflow]
    have : (1 : BitVec 32).toInt = 1 := by decide
    rw [this, toInt_ofNat32 a h]
    simp
    omega
  simp only [sub, ho, Bool.false_eq_true, and_false, ↓reduceIte]
  show Except.ok (_, m) = _
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have : (1 : BitVec 32).toNat = 1 := rfl
  rw [this]
  omega

/-- `x >> 1` (`ashr`), for `0 ≤ x < 2 ^ 31`. -/
theorem run_ashr_one32 (a : Nat) (m : Mem) (h : a < 2 ^ 31) :
    (ashr (BitVec.ofNat 32 a) (1 : BitVec 32)).run m = .ok (BitVec.ofNat 32 (a / 2), m) := by
  simp only [ashr]
  have h1 : (1 : BitVec 32).toNat = 1 := rfl
  rw [h1, ite_neg (by omega)]
  show Except.ok (_, m) = _
  congr 2
  rw [BitVec.sshiftRight_eq_of_msb_false]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  · rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not, not_le]
    omega

/-- `x >> 8` (`ashr`), for `0 ≤ x < 2 ^ 31`. -/
theorem run_ashr_eight32 (a : Nat) (m : Mem) (h : a < 2 ^ 31) :
    (ashr (BitVec.ofNat 32 a) (8 : BitVec 32)).run m = .ok (BitVec.ofNat 32 (a / 256), m) := by
  simp only [ashr]
  have h1 : (8 : BitVec 32).toNat = 8 := rfl
  rw [h1, ite_neg (by omega)]
  show Except.ok (_, m) = _
  congr 2
  rw [BitVec.sshiftRight_eq_of_msb_false]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  · rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not, not_le]
    omega

/-- `x / 2` (`sdiv`), for `0 ≤ x < 2 ^ 31`. -/
theorem run_sdiv_two32 (a : Nat) (m : Mem) (h : a < 2 ^ 31) :
    (sdiv (BitVec.ofNat 32 a) (2 : BitVec 32)).run m = .ok (BitVec.ofNat 32 (a / 2), m) := by
  simp only [sdiv]
  have h2 : ¬ ((2 : BitVec 32) = 0) := by decide
  have h3 : ¬ (BitVec.ofNat 32 a = BitVec.intMin 32 ∧ (2 : BitVec 32) = -1) := fun h => by
    exact absurd h.2 (by decide)
  rw [ite_neg h2, ite_neg h3]
  show Except.ok (_, m) = _
  congr 2
  have hm : (BitVec.ofNat 32 a).msb = false := by
    rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not, not_le]
    omega
  have hm2 : (2 : BitVec 32).msb = false := by decide
  rw [BitVec.sdiv_eq, hm, hm2]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.udiv_eq, BitVec.toNat_udiv]
  simp only [BitVec.toNat_ofNat]
  have : (2 : BitVec 32).toNat = 2 := rfl
  rw [this]
  omega

/-- `x << k` (`shl`, no flags), for `x * 2 ^ k < 2 ^ 32`. -/
theorem run_shl_ofNat32 (a k : Nat) (m : Mem) (hk : k < 32) :
    (shl false false (BitVec.ofNat 32 a) (BitVec.ofNat 32 k)).run m =
      .ok (BitVec.ofNat 32 (a * 2 ^ k), m) := by
  rw [run_shl (by simp; omega)]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show k < 2 ^ 32 by omega)]
  rw [Nat.mod_mul_mod]

theorem eight32 : (8 : BitVec 32) = BitVec.ofNat 32 8 := rfl

theorem and_ofNat32 (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofNat 32 a &&& BitVec.ofNat 32 b = BitVec.ofNat 32 (a &&& b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_left ha)]

theorem or_ofNat32 (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofNat 32 a ||| BitVec.ofNat 32 b = BitVec.ofNat 32 (a ||| b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (Nat.or_lt_two_pow ha hb)]

theorem mask_hi32 : BitVec.ofInt 32 (-256) = BitVec.ofNat 32 0xffffff00 := rfl

theorem mask_lo32 : (255 : BitVec 32) = BitVec.ofNat 32 0xff := rfl

/-- `x == 0` on a word. -/
theorem beq_zero32 (a : Nat) (h : a < 2 ^ 32) :
    (BitVec.ofNat 32 a == (0 : BitVec 32)) = (a == 0) := by
  by_cases e : a = 0
  · subst e; rfl
  · have : ¬ BitVec.ofNat 32 a = 0#32 := by
      intro h'
      have := congrArg BitVec.toNat h'
      simp only [BitVec.toNat_ofNat] at this
      omega
    simp [this, e]

/-- `trunc i32 to i8`. -/
theorem setWidth_ofNat32 (a : Nat) : (BitVec.ofNat 32 a).setWidth 8 = BitVec.ofNat 8 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The `tooLong` flag `x != 0` on an `i8` that is 0 or 1. -/
theorem flag_ne (b : Bool) : (BitVec.ofNat 8 (if b then 1 else 0) != (0 : BitVec 8)) = b := by
  cases b <;> decide

/-! ## The stack arrays -/

/-- `f` with entry `j` replaced by `v`. -/
def upd (f : Nat → Nat) (j v : Nat) : Nat → Nat := fun x => if x = j then v else f x

/-- A stack object holding `n` 32-bit words, word `j` holding `f j`. -/
def arr (n : Nat) (f : Nat → Nat) : Obj :=
  { bytes := enc32 (Array.ofFn (n := n) fun j => f j.1), kind := .stack }

theorem ofFn_get! (n : Nat) (f : Nat → Nat) (j : Nat) (hj : j < n) :
    (Array.ofFn (n := n) fun i => f i.1)[j]! = f j := by
  rw [getElem!_pos _ j (by simpa using hj)]
  simp

theorem ofFn_set! (n : Nat) (f : Nat → Nat) (j v : Nat) :
    (Array.ofFn (n := n) fun i => f i.1).set! j v = Array.ofFn (n := n) fun i => upd f j v i.1 := by
  apply ext!
  · simp
  · intro i hi
    have hi' : i < n := by simpa using hi
    have hi2 : i < (Array.ofFn (n := n) fun i => f i.1).size := by simpa using hi'
    rw [get!_set! _ _ _ _ hi2, ofFn_get! n f i hi', ofFn_get! n (upd f j v) i hi']
    unfold upd
    by_cases h : j = i
    · subst h; simp
    · rw [ite_neg h, ite_neg (Ne.symm h)]

theorem arr_size (n : Nat) (f : Nat → Nat) : (arr n f).bytes.size = 4 * n := by
  simp [arr]

theorem run_gep_arr {M : Mem} {b n : Nat} {f : Nat → Nat} (h : M[b]? = some (arr n f))
    (d : Int) (h0 : 0 ≤ d) (hd : d ≤ 4 * n) :
    (gep (.mem b 0) [d]).run M = .ok (.mem b d, M) := by
  rw [run_gep h rfl (by simp [inbounds, arr_size]; omega)]
  simp

theorem run_load_arr {M : Mem} {b n : Nat} {f : Nat → Nat} (h : M[b]? = some (arr n f))
    (j : Nat) (hj : j < n) :
    (load 32 (.mem b ((j : Int) * 4)) 4).run M = .ok (BitVec.ofNat 32 (f j), M) := by
  rw [run_load h rfl (by omega) (by rw [arr_size]; omega) (by omega)]
  have e : ((j : Int) * 4).toNat = 4 * j := by omega
  rw [e]
  unfold arr
  rw [decode32_enc32 _ _ (by simpa using hj), ofFn_get! n f j hj]

theorem run_store_arr {M : Mem} {b n : Nat} {f : Nat → Nat} (h : M[b]? = some (arr n f))
    (j : Nat) (hj : j < n) (v : BitVec 32) :
    (store v (.mem b ((j : Int) * 4)) 4).run M =
      .ok ((), M.set! b (arr n (upd f j v.toNat))) := by
  rw [run_store h rfl rfl (by omega) (by rw [arr_size]; omega) (by omega)]
  have e : ((j : Int) * 4).toNat = 4 * j := by omega
  rw [e]
  unfold arr
  simp only
  rw [store32_enc32 _ _ _ (by simpa using hj), ofFn_set! n f j _]

/-- The memory while the function runs: `m` with object `lb` holding `LB`, then the stack
arrays `heap` (`H`), `weight` (`W`) and `parent` (`P`). -/
def St (m : Mem) (lb : Nat) (ol : Obj) (LB : Array Byte) (H W P : Nat → Nat) : Mem :=
  (((m.set! lb { ol with bytes := LB }).push (arr 260 H)).push (arr 516 W)).push (arr 516 P)

theorem set!_push_self {α : Type} (a : Array α) (x y : α) (i : Nat) (hi : i = a.size) :
    (a.push x).set! i y = a.push y := by
  subst hi
  apply Array.ext
  · simp [Array.set!]
  · intro i h1 h2
    simp only [Array.set!, Array.size_setIfInBounds, Array.size_push] at h1 h2 ⊢
    rw [Array.getElem_setIfInBounds (by simpa using h1)]
    split
    · subst_vars; simp
    · simp only [Array.getElem_push]
      split
      · rfl
      · omega

theorem set!_push_lt {α : Type} (a : Array α) (x y : α) (i : Nat) (h : i < a.size) :
    (a.push x).set! i y = (a.set! i y).push x := by
  apply Array.ext
  · simp [Array.set!]
  · intro j h1 h2
    simp only [Array.set!, Array.size_setIfInBounds, Array.size_push] at h1 h2 ⊢
    rw [Array.getElem_setIfInBounds (by simpa using h1)]
    simp only [Array.getElem_push, Array.size_setIfInBounds]
    split
    · subst_vars; simp [h]
    · split
      · rename_i hj hjs
        rw [Array.getElem_setIfInBounds hjs, ite_neg hj]
      · rfl

section St
variable {m : Mem} {lb : Nat} {ol : Obj} {LB : Array Byte} {H W P : Nat → Nat}

theorem St_size : (St m lb ol LB H W P).size = m.size + 3 := by
  simp [St]

theorem St_H : (St m lb ol LB H W P)[m.size]? = some (arr 260 H) := by
  have h1 : m.size ≠ m.size + 1 + 1 := by omega
  have h2 : m.size ≠ m.size + 1 := by omega
  simp only [St, Array.getElem?_push, Array.size_push, Array.size_set!, h1, h2, ↓reduceIte]

theorem St_W : (St m lb ol LB H W P)[m.size + 1]? = some (arr 516 W) := by
  have h1 : m.size + 1 ≠ m.size + 1 + 1 := by omega
  simp only [St, Array.getElem?_push, Array.size_push, Array.size_set!, h1, ↓reduceIte]

theorem St_P : (St m lb ol LB H W P)[m.size + 2]? = some (arr 516 P) := by
  simp only [St, Array.getElem?_push, Array.size_push, Array.size_set!, ↓reduceIte]

theorem St_lt {b : Nat} (hb : b < m.size) :
    (St m lb ol LB H W P)[b]? = (m.set! lb { ol with bytes := LB })[b]? := by
  have h1 : b ≠ m.size + 1 + 1 := by omega
  have h2 : b ≠ m.size + 1 := by omega
  have h3 : b ≠ m.size := by omega
  simp only [St, Array.getElem?_push, Array.size_push, Array.size_set!, h1, h2, h3, ↓reduceIte]

theorem St_lb (hlb : lb < m.size) :
    (St m lb ol LB H W P)[lb]? = some { ol with bytes := LB } := by
  rw [St_lt hlb]
  simp [Array.set!, hlb]

theorem St_ne {b : Nat} (hb : b < m.size) (hne : b ≠ lb) : (St m lb ol LB H W P)[b]? = m[b]? := by
  rw [St_lt hb]
  simp [Array.set!, Ne.symm hne]

theorem St_setH (H' : Nat → Nat) :
    (St m lb ol LB H W P).set! m.size (arr 260 H') = St m lb ol LB H' W P := by
  unfold St
  rw [set!_push_lt _ _ _ _ (by simp only [Array.size_push, Array.size_set!]; omega),
    set!_push_lt _ _ _ _ (by simp only [Array.size_push, Array.size_set!]; omega),
    set!_push_self _ _ _ _ (by simp only [Array.size_set!])]

theorem St_setW (W' : Nat → Nat) :
    (St m lb ol LB H W P).set! (m.size + 1) (arr 516 W') = St m lb ol LB H W' P := by
  unfold St
  rw [set!_push_lt _ _ _ _ (by simp only [Array.size_push, Array.size_set!]; omega),
    set!_push_self _ _ _ _ (by simp only [Array.size_push, Array.size_set!])]

theorem St_setP (P' : Nat → Nat) :
    (St m lb ol LB H W P).set! (m.size + 2) (arr 516 P') = St m lb ol LB H W P' := by
  unfold St
  rw [set!_push_self _ _ _ _ (by simp only [Array.size_push, Array.size_set!])]

theorem St_setL (hlb : lb < m.size) (LB' : Array Byte) :
    (St m lb ol LB H W P).set! lb { { ol with bytes := LB } with bytes := LB' } =
      St m lb ol LB' H W P := by
  unfold St
  rw [set!_push_lt _ _ _ _ (by simp only [Array.size_push, Array.size_set!]; omega),
    set!_push_lt _ _ _ _ (by simp only [Array.size_push, Array.size_set!]; omega),
    set!_push_lt _ _ _ _ (by simp only [Array.size_set!]; omega)]
  congr 3
  simp [Array.set!]

/-! ### The operations on the stack arrays -/

theorem gepH_St (j : Nat) (hj : j ≤ 260) :
    (gep (.mem m.size 0) [(j : Int) * 4]).run (St m lb ol LB H W P) =
      .ok (.mem m.size ((j : Int) * 4), St m lb ol LB H W P) :=
  run_gep_arr St_H _ (by omega) (by omega)

theorem gepW_St (j : Nat) (hj : j ≤ 516) :
    (gep (.mem (m.size + 1) 0) [(j : Int) * 4]).run (St m lb ol LB H W P) =
      .ok (.mem (m.size + 1) ((j : Int) * 4), St m lb ol LB H W P) :=
  run_gep_arr St_W _ (by omega) (by omega)

theorem gepP_St (j : Nat) (hj : j ≤ 516) :
    (gep (.mem (m.size + 2) 0) [(j : Int) * 4]).run (St m lb ol LB H W P) =
      .ok (.mem (m.size + 2) ((j : Int) * 4), St m lb ol LB H W P) :=
  run_gep_arr St_P _ (by omega) (by omega)

theorem loadH_St (j : Nat) (hj : j < 260) :
    (load 32 (.mem m.size ((j : Int) * 4)) 4).run (St m lb ol LB H W P) =
      .ok (BitVec.ofNat 32 (H j), St m lb ol LB H W P) :=
  run_load_arr St_H j hj

theorem loadW_St (j : Nat) (hj : j < 516) :
    (load 32 (.mem (m.size + 1) ((j : Int) * 4)) 4).run (St m lb ol LB H W P) =
      .ok (BitVec.ofNat 32 (W j), St m lb ol LB H W P) :=
  run_load_arr St_W j hj

theorem loadP_St (j : Nat) (hj : j < 516) :
    (load 32 (.mem (m.size + 2) ((j : Int) * 4)) 4).run (St m lb ol LB H W P) =
      .ok (BitVec.ofNat 32 (P j), St m lb ol LB H W P) :=
  run_load_arr St_P j hj

theorem storeH_St (j : Nat) (hj : j < 260) (v : BitVec 32) :
    (store v (.mem m.size ((j : Int) * 4)) 4).run (St m lb ol LB H W P) =
      .ok ((), St m lb ol LB (upd H j v.toNat) W P) := by
  rw [run_store_arr St_H j hj, St_setH]

theorem storeW_St (j : Nat) (hj : j < 516) (v : BitVec 32) :
    (store v (.mem (m.size + 1) ((j : Int) * 4)) 4).run (St m lb ol LB H W P) =
      .ok ((), St m lb ol LB H (upd W j v.toNat) P) := by
  rw [run_store_arr St_W j hj, St_setW]

theorem storeP_St (j : Nat) (hj : j < 516) (v : BitVec 32) :
    (store v (.mem (m.size + 2) ((j : Int) * 4)) 4).run (St m lb ol LB H W P) =
      .ok ((), St m lb ol LB H W (upd P j v.toNat)) := by
  rw [run_store_arr St_P j hj, St_setP]

end St

end Bzip2.Bridge.Fn.BZ2_hbMakeCodeLengths
