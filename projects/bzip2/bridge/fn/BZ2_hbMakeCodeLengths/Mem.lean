import Bzip2.Bridge.Proofs.Ops

/-!
# `BZ2_hbMakeCodeLengths`: the memory while it runs

`BZ2_hbMakeCodeLengths (len, freq, alphaSize, maxLen)` (`huffman.c:63-148`) has three local arrays,
`heap[260]`, `weight[516]` and `parent[516]` (`huffman.c:75-77`): the lifted code's three
`alloca`s (`Lifted.lean`, block `bb`), which push three stack objects of 1040, 2064 and 2064
bytes after the caller's memory `m`, numbered `m.size`, `m.size + 1` and `m.size + 2`. It reads
`freq` (32-bit counts at byte `fo` of object `fb`) and writes `len` (bytes at byte `lo` of object
`lb`). So while it runs the memory is `St E m lb ol LB H W P`:

* `m` with the object `lb` (`ol` in `m`) holding the bytes `LB`;
* the three stack arrays, each a 32-bit word array given as a function `Nat → Option Nat` of its
  words (`arr`): `H` for `heap`, `W` for `weight`, `P` for `parent`. A word is `some v`, `v` its
  unsigned value (a word written as `-1` is `2 ^ 32 - 1`), or `none`, four undefined bytes: a new
  object has no defined bit (`alloca`), so all three start as `fun _ => none`, and a word is
  read only after a store has given it a value (`loadH_St` and the others ask for it).

`killStack` (`frame`, when the function returns) marks the three dead: `killStack_St`.

The operations on these objects, with no side conditions but the index's range (and, for a load,
that the word was stored), are the `*_St` lemmas; `putLens` is the `len` object after the lengths
are stored.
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

theorem run_add_plain {w : Nat} (a b : BitVec w) (m : Mem) :
    (add false false (Bits.ofBitVec a) (Bits.ofBitVec b)).run m = .ok (Bits.ofBitVec (a + b), m) :=
  run_add (by simp) (by simp)

theorem run_add_ofNat32 (a b : Nat) (m : Mem) (h : a + b < 2 ^ 31) :
    (add true false (Bits.ofBitVec (BitVec.ofNat 32 a)) (Bits.ofBitVec (BitVec.ofNat 32 b))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (a + b)), m) := by
  rw [run_add_nsw (by rw [saddOverflow_ofNat32 a b h]; simp), ofNat_add32]

/-- `x - 1` for `x ≥ 1`, as `add nsw x, -1` (`huffman.c:101-102`, `nHeap--`). -/
theorem run_add_minus_one32 (a : Nat) (m : Mem) (h1 : 1 ≤ a) (h : a < 2 ^ 31) :
    (add true false (Bits.ofBitVec (BitVec.ofNat 32 a)) (Bits.ofBitVec (BitVec.ofInt 32 (-1)))).run
        m = .ok (Bits.ofBitVec (BitVec.ofNat 32 (a - 1)), m) := by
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
    (sub true false (Bits.ofBitVec (BitVec.ofNat 32 a)) (Bits.ofBitVec (1 : BitVec 32))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (a - 1)), m) := by
  have ho : BitVec.ssubOverflow (BitVec.ofNat 32 a) (1 : BitVec 32) = false := by
    rw [BitVec.ssubOverflow]
    have : (1 : BitVec 32).toInt = 1 := by decide
    rw [this, toInt_ofNat32 a h]
    simp
    omega
  have e : BitVec.ofNat 32 a - (1 : BitVec 32) = BitVec.ofNat 32 (a - 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have : (1 : BitVec 32).toNat = 1 := rfl
    rw [this]
    omega
  rw [run_sub_nsw (by rw [ho]; simp), e]

theorem sshiftRight_ofNat32 (a k : Nat) (h : a < 2 ^ 31) :
    (BitVec.ofNat 32 a).sshiftRight k = BitVec.ofNat 32 (a / 2 ^ k) := by
  rw [BitVec.sshiftRight_eq_of_msb_false]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    have : a / 2 ^ k ≤ a := Nat.div_le_self _ _
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not, not_le]
    omega

/-- `x >> 1` (`ashr`), for `0 ≤ x < 2 ^ 31`. -/
theorem run_ashr_one32 (a : Nat) (m : Mem) (h : a < 2 ^ 31) :
    (ashr (Bits.ofBitVec (BitVec.ofNat 32 a)) (Bits.ofBitVec (1 : BitVec 32))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (a / 2)), m) := by
  have h1 : (1 : BitVec 32).toNat = 1 := rfl
  rw [run_ashr (by rw [h1]; omega), h1, sshiftRight_ofNat32 a 1 h, Nat.pow_one]

/-- `x >> 8` (`ashr`), for `0 ≤ x < 2 ^ 31`. -/
theorem run_ashr_eight32 (a : Nat) (m : Mem) (h : a < 2 ^ 31) :
    (ashr (Bits.ofBitVec (BitVec.ofNat 32 a)) (Bits.ofBitVec (8 : BitVec 32))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (a / 256)), m) := by
  have h1 : (8 : BitVec 32).toNat = 8 := rfl
  rw [run_ashr (by rw [h1]; omega), h1, sshiftRight_ofNat32 a 8 h]
  rfl

/-- `x / 2` (`sdiv`), for `0 ≤ x < 2 ^ 31`. -/
theorem run_sdiv_two32 (a : Nat) (m : Mem) (h : a < 2 ^ 31) :
    (sdiv (Bits.ofBitVec (BitVec.ofNat 32 a)) (Bits.ofBitVec (2 : BitVec 32))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (a / 2)), m) := by
  have hm : (BitVec.ofNat 32 a).msb = false := by
    rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not, not_le]
    omega
  have hm2 : (2#32).msb = false := by decide
  have e : (BitVec.ofNat 32 a).sdiv (2#32) = BitVec.ofNat 32 (a / 2) := by
    rw [BitVec.sdiv_eq, hm, hm2]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.udiv_eq, BitVec.toNat_udiv]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  simp [sdiv, Bits.defd, Bits.mixed, Bits.ofBitVec, e]
  rfl

/-- `x << k` (`shl`, no flags), for `x * 2 ^ k < 2 ^ 32`. -/
theorem run_shl_ofNat32 (a k : Nat) (m : Mem) (hk : k < 32) :
    (shl false false (Bits.ofBitVec (BitVec.ofNat 32 a)) (Bits.ofBitVec (BitVec.ofNat 32 k))).run
        m = .ok (Bits.ofBitVec (BitVec.ofNat 32 (a * 2 ^ k)), m) := by
  have e : BitVec.ofNat 32 a <<< (BitVec.ofNat 32 k).toNat = BitVec.ofNat 32 (a * 2 ^ k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (show k < 2 ^ 32 by omega)]
    rw [Nat.mod_mul_mod]
  rw [run_shl (by simp; omega), e]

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

/-- `f` with word `j` replaced by the defined value `v`. -/
def upd (f : Nat → Option Nat) (j v : Nat) : Nat → Option Nat :=
  fun x => if x = j then some v else f x

/-- Byte `k` of a word: the `k`-th little-endian byte of a defined word, else an undefined
byte. -/
def wbyte (o : Option Nat) (k : Nat) : Byte :=
  match o with
  | some v => .val ((BitVec.ofNat 32 v).extractLsb' (8 * k) 8)
  | none => .undef

/-- The bytes of an array of words, each defined (`some v`) or not (`none`: four undefined
bytes). -/
def encW (c : Array (Option Nat)) : Array Byte :=
  Array.ofFn (n := 4 * c.size) fun i => wbyte c[i.1 / 4]! (i.1 % 4)

/-- A stack object holding `n` 32-bit words, word `j` holding `f j`, at address `a` (the one the
stack placement gave it: `Obj.addr`). -/
def arr (a n : Nat) (f : Nat → Option Nat) : Obj :=
  { bytes := encW (Array.ofFn (n := n) fun j => f j.1), kind := .stack, addr := some a }

@[simp] theorem encW_size (c : Array (Option Nat)) : (encW c).size = 4 * c.size := by
  simp [encW]

theorem encW_get! (c : Array (Option Nat)) (i : Nat) (hi : i < 4 * c.size) :
    (encW c)[i]! = wbyte c[i / 4]! (i % 4) := by
  simp [encW, getElem!_pos, hi]

theorem encW_get (c : Array (Option Nat)) (j k : Nat) (h : j < c.size) (hk : k < 4) :
    (encW c)[4 * j + k]! = wbyte c[j]! k := by
  have h1 : 4 * j + k < 4 * c.size := by omega
  have h2 : (4 * j + k) / 4 = j := by omega
  have h3 : (4 * j + k) % 4 = k := by omega
  rw [encW_get! c _ h1, h2, h3]

/-- A defined word reads back as its value. -/
theorem decode32_encW (c : Array (Option Nat)) (j : Nat) (h : j < c.size) (v : Nat)
    (hv : c[j]! = some v) :
    decode 32 (readBytes (encW c) (4 * j) 4) = some (BitVec.ofNat 32 v) := by
  rw [readBytes_four _ _ (by simp; omega)]
  have e := fun k hk => encW_get c j k h hk
  rw [show 4 * j = 4 * j + 0 by rfl, e 0 (by omega), e 1 (by omega), e 2 (by omega),
    e 3 (by omega), hv]
  simp only [wbyte, decode, decodeNat, Option.map_some, Option.some.injEq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

/-- Storing a 32-bit value in word `j`. -/
theorem store32_encW (c : Array (Option Nat)) (j : Nat) (v : BitVec 32) (h : j < c.size) :
    writeBytes (encW c) (4 * j) (encode 32 v) = encW (c.set! j (some v.toNat)) := by
  rw [encode32, writeBytes_four]
  apply ext!
  · simp
  · intro i hi
    have hi' : i < 4 * c.size := by simpa using hi
    rw [get!_set! _ _ _ _ (by simp; omega), get!_set! _ _ _ _ (by simp; omega),
      get!_set! _ _ _ _ (by simp; omega), get!_set! _ _ _ _ (by simp; omega),
      encW_get! _ _ hi', encW_get! _ _ (by simpa using hi')]
    by_cases hij : i / 4 = j
    · have hget : (c.set! j (some v.toNat))[i / 4]! = some v.toNat := by
        rw [hij, get!_set! _ _ _ _ h]; simp
      rw [hget]
      obtain ⟨k, hk, rfl⟩ : ∃ k, k < 4 ∧ i = 4 * j + k := ⟨i % 4, by omega, by omega⟩
      interval_cases k <;> simp [wbyte]
    · have hget : (c.set! j (some v.toNat))[i / 4]! = c[i / 4]! := by
        rw [get!_set! _ _ _ _ (by omega), ite_neg (by omega)]
      rw [hget, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega), ite_neg (by omega)]

theorem ofFn_get! (n : Nat) (f : Nat → Option Nat) (j : Nat) (hj : j < n) :
    (Array.ofFn (n := n) fun i => f i.1)[j]! = f j := by
  rw [getElem!_pos _ j (by simpa using hj)]
  simp

theorem ofFn_set! (n : Nat) (f : Nat → Option Nat) (j v : Nat) :
    (Array.ofFn (n := n) fun i => f i.1).set! j (some v) =
      Array.ofFn (n := n) fun i => upd f j v i.1 := by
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

theorem arr_size (a n : Nat) (f : Nat → Option Nat) : (arr a n f).bytes.size = 4 * n := by
  simp [arr]

/-- A new stack object of `4 * n` undefined bytes at address `a` (`alloca`) is the array of `n`
undefined words at `a`. -/
theorem alloca_arr (a n : Nat) :
    ({ bytes := Array.replicate (4 * n) .undef, kind := .stack, addr := some a } : Obj) =
      arr a n (fun _ => none) := by
  unfold arr
  congr 1
  apply ext!
  · simp
  · intro i hi
    have hi' : i < 4 * n := by simpa using hi
    have hi2 : i < 4 * (Array.ofFn (n := n) fun _ => (none : Option Nat)).size := by simpa using hi'
    rw [getElem!_pos _ i (by simpa using hi'), Array.getElem_replicate,
      encW_get! _ _ hi2, ofFn_get! n (fun _ => none) (i / 4) (by omega)]
    rfl

theorem run_gep_arr {M : Mem} {a b n : Nat} {f : Nat → Option Nat} (h : M[b]? = some (arr a n f))
    (d : Int) (h0 : 0 ≤ d) (hd : d ≤ 4 * n) :
    (gep (.mem b 0) [d]).run M = .ok (.mem b d, M) := by
  rw [run_gep h rfl (by simp [inbounds, arr_size]; omega)]
  simp

/-- Loading word `j`, which holds the value `v`. -/
theorem run_load_arr {M : Mem} {a b n : Nat} {f : Nat → Option Nat}
    (h : M[b]? = some (arr a n f))
    (j : Nat) (hj : j < n) (v : Nat) (hv : f j = some v) :
    (load 32 (.mem b ((j : Int) * 4)) 4).run M = .ok (Bits.ofBitVec (BitVec.ofNat 32 v), M) := by
  have e : ((j : Int) * 4).toNat = 4 * j := by omega
  refine run_load h rfl (by omega) (by rw [arr_size]; omega) (by omega) ?_
  rw [e]
  unfold arr
  exact decode32_encW _ _ (by simpa using hj) v (by rw [ofFn_get! n f j hj]; exact hv)

theorem run_store_arr {M : Mem} {a b n : Nat} {f : Nat → Option Nat}
    (h : M[b]? = some (arr a n f))
    (j : Nat) (hj : j < n) (v : BitVec 32) :
    (store (Bits.ofBitVec v) (.mem b ((j : Int) * 4)) 4).run M =
      .ok ((), M.set! b (arr a n (upd f j v.toNat))) := by
  rw [run_store h rfl rfl (by omega) (by rw [arr_size]; omega) (by omega)]
  have e : ((j : Int) * 4).toNat = 4 * j := by omega
  rw [e]
  unfold arr
  simp only
  rw [store32_encW _ _ _ (by simpa using hj), ofFn_set! n f j _]

/-- The addresses the stack placement gives the three arrays when the function runs from `m`:
`heap` is the first stack object, `weight` the second and `parent` the third, each placed in the
memory with the ones before it (`alloca`, `Env.stackPlace`). -/
abbrev aH (E : Env) (m : Mem) : Nat := E.stackPlace m 1040

/-- The address of `weight`: placed in `m` with `heap` (see `aH`). -/
abbrev aW (E : Env) (m : Mem) : Nat :=
  E.stackPlace (m.push (arr (aH E m) 260 fun _ => none)) 2064

/-- The address of `parent`: placed in `m` with `heap` and `weight` (see `aH`). -/
abbrev aP (E : Env) (m : Mem) : Nat :=
  E.stackPlace ((m.push (arr (aH E m) 260 fun _ => none)).push
    (arr (aW E m) 516 fun _ => none)) 2064

/-- The memory while the function runs: `m` with object `lb` holding `LB`, then the stack
arrays `heap` (`H`), `weight` (`W`) and `parent` (`P`), at the addresses the placement `E` gave
them (`aH`, `aW`, `aP`). -/
def St (E : Env) (m : Mem) (lb : Nat) (ol : Obj) (LB : Array Byte) (H W P : Nat → Option Nat) :
    Mem :=
  (((m.set! lb { ol with bytes := LB }).push (arr (aH E m) 260 H)).push
    (arr (aW E m) 516 W)).push (arr (aP E m) 516 P)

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
variable {E : Env} {m : Mem} {lb : Nat} {ol : Obj} {LB : Array Byte} {H W P : Nat → Option Nat}

theorem St_size : (St E m lb ol LB H W P).size = m.size + 3 := by
  simp [St]

theorem St_H : (St E m lb ol LB H W P)[m.size]? = some (arr (aH E m) 260 H) := by
  have h1 : m.size ≠ m.size + 1 + 1 := by omega
  have h2 : m.size ≠ m.size + 1 := by omega
  simp only [St, Array.getElem?_push, Array.size_push, Array.size_set!, h1, h2, ↓reduceIte]

theorem St_W : (St E m lb ol LB H W P)[m.size + 1]? = some (arr (aW E m) 516 W) := by
  have h1 : m.size + 1 ≠ m.size + 1 + 1 := by omega
  simp only [St, Array.getElem?_push, Array.size_push, Array.size_set!, h1, ↓reduceIte]

theorem St_P : (St E m lb ol LB H W P)[m.size + 2]? = some (arr (aP E m) 516 P) := by
  simp only [St, Array.getElem?_push, Array.size_push, Array.size_set!, ↓reduceIte]

theorem St_lt {b : Nat} (hb : b < m.size) :
    (St E m lb ol LB H W P)[b]? = (m.set! lb { ol with bytes := LB })[b]? := by
  have h1 : b ≠ m.size + 1 + 1 := by omega
  have h2 : b ≠ m.size + 1 := by omega
  have h3 : b ≠ m.size := by omega
  simp only [St, Array.getElem?_push, Array.size_push, Array.size_set!, h1, h2, h3, ↓reduceIte]

theorem St_lb (hlb : lb < m.size) :
    (St E m lb ol LB H W P)[lb]? = some { ol with bytes := LB } := by
  rw [St_lt hlb]
  simp [Array.set!, hlb]

theorem St_ne {b : Nat} (hb : b < m.size) (hne : b ≠ lb) :
    (St E m lb ol LB H W P)[b]? = m[b]? := by
  rw [St_lt hb]
  simp [Array.set!, Ne.symm hne]

theorem St_setH (H' : Nat → Option Nat) :
    (St E m lb ol LB H W P).set! m.size (arr (aH E m) 260 H') = St E m lb ol LB H' W P := by
  unfold St
  rw [set!_push_lt _ _ _ _ (by simp only [Array.size_push, Array.size_set!]; omega),
    set!_push_lt _ _ _ _ (by simp only [Array.size_push, Array.size_set!]; omega),
    set!_push_self _ _ _ _ (by simp only [Array.size_set!])]

theorem St_setW (W' : Nat → Option Nat) :
    (St E m lb ol LB H W P).set! (m.size + 1) (arr (aW E m) 516 W') = St E m lb ol LB H W' P := by
  unfold St
  rw [set!_push_lt _ _ _ _ (by simp only [Array.size_push, Array.size_set!]; omega),
    set!_push_self _ _ _ _ (by simp only [Array.size_push, Array.size_set!])]

theorem St_setP (P' : Nat → Option Nat) :
    (St E m lb ol LB H W P).set! (m.size + 2) (arr (aP E m) 516 P') = St E m lb ol LB H W P' := by
  unfold St
  rw [set!_push_self _ _ _ _ (by simp only [Array.size_push, Array.size_set!])]

theorem St_setL (hlb : lb < m.size) (LB' : Array Byte) :
    (St E m lb ol LB H W P).set! lb { { ol with bytes := LB } with bytes := LB' } =
      St E m lb ol LB' H W P := by
  unfold St
  rw [set!_push_lt _ _ _ _ (by simp only [Array.size_push, Array.size_set!]; omega),
    set!_push_lt _ _ _ _ (by simp only [Array.size_push, Array.size_set!]; omega),
    set!_push_lt _ _ _ _ (by simp only [Array.size_set!]; omega)]
  congr 3
  simp [Array.set!]

/-! ### The operations on the stack arrays -/

theorem gepH_St (j : Nat) (hj : j ≤ 260) :
    (gep (.mem m.size 0) [(j : Int) * 4]).run (St E m lb ol LB H W P) =
      .ok (.mem m.size ((j : Int) * 4), St E m lb ol LB H W P) :=
  run_gep_arr St_H _ (by omega) (by omega)

theorem gepW_St (j : Nat) (hj : j ≤ 516) :
    (gep (.mem (m.size + 1) 0) [(j : Int) * 4]).run (St E m lb ol LB H W P) =
      .ok (.mem (m.size + 1) ((j : Int) * 4), St E m lb ol LB H W P) :=
  run_gep_arr St_W _ (by omega) (by omega)

theorem gepP_St (j : Nat) (hj : j ≤ 516) :
    (gep (.mem (m.size + 2) 0) [(j : Int) * 4]).run (St E m lb ol LB H W P) =
      .ok (.mem (m.size + 2) ((j : Int) * 4), St E m lb ol LB H W P) :=
  run_gep_arr St_P _ (by omega) (by omega)

theorem loadH_St (j : Nat) (hj : j < 260) (v : Nat) (hv : H j = some v) :
    (load 32 (.mem m.size ((j : Int) * 4)) 4).run (St E m lb ol LB H W P) =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 v), St E m lb ol LB H W P) :=
  run_load_arr St_H j hj v hv

theorem loadW_St (j : Nat) (hj : j < 516) (v : Nat) (hv : W j = some v) :
    (load 32 (.mem (m.size + 1) ((j : Int) * 4)) 4).run (St E m lb ol LB H W P) =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 v), St E m lb ol LB H W P) :=
  run_load_arr St_W j hj v hv

theorem loadP_St (j : Nat) (hj : j < 516) (v : Nat) (hv : P j = some v) :
    (load 32 (.mem (m.size + 2) ((j : Int) * 4)) 4).run (St E m lb ol LB H W P) =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 v), St E m lb ol LB H W P) :=
  run_load_arr St_P j hj v hv

theorem storeH_St (j : Nat) (hj : j < 260) (v : BitVec 32) :
    (store (Bits.ofBitVec v) (.mem m.size ((j : Int) * 4)) 4).run (St E m lb ol LB H W P) =
      .ok ((), St E m lb ol LB (upd H j v.toNat) W P) := by
  rw [run_store_arr St_H j hj, St_setH]

theorem storeW_St (j : Nat) (hj : j < 516) (v : BitVec 32) :
    (store (Bits.ofBitVec v) (.mem (m.size + 1) ((j : Int) * 4)) 4).run (St E m lb ol LB H W P) =
      .ok ((), St E m lb ol LB H (upd W j v.toNat) P) := by
  rw [run_store_arr St_W j hj, St_setW]

theorem storeP_St (j : Nat) (hj : j < 516) (v : BitVec 32) :
    (store (Bits.ofBitVec v) (.mem (m.size + 2) ((j : Int) * 4)) 4).run (St E m lb ol LB H W P) =
      .ok ((), St E m lb ol LB H W (upd P j v.toNat)) := by
  rw [run_store_arr St_P j hj, St_setP]

end St

end Bzip2.Bridge.Fn.BZ2_hbMakeCodeLengths
