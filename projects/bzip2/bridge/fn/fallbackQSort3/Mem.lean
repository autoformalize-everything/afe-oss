import Bzip2.Bridge.Proofs.Ops

/-!
# `fallbackQSort3`: the two stack arrays

`fallbackQSort3 (fmap, eclass, loSt, hiSt)` (`blocksort.c:92-180`) has two local arrays,
`stackLo[100]` and `stackHi[100]` (`blocksort.c:101-102`): the lifted code's two `alloca E 400`
(`Lifted.lean`, block `bb`), which push two stack objects of 400 bytes after the caller's memory
`m`, numbered `m.size` and `m.size + 1`. Each is a 32-bit word array given as a function
`Nat → Option Nat` of its words (`arr`): `some v` is a stored word with unsigned value `v`, `none`
four undefined bytes. A new object has no defined bit (`alloca`), so both start as
`fun _ => none`.

The definitions and lemmas of this file (`upd`, `wbyte`, `encW`, `arr`, `alloca_arr`,
`run_gep_arr`, `run_load_arr`, `run_store_arr` and the `Int32` facts) are copied from
`fn/BZ2_hbMakeCodeLengths/Mem.lean`, which has the same kind of local arrays; they are not specific
to either function and belong in the shared library (`Bzip2/Bridge/Proofs/`), a follow-up.
-/

namespace Bzip2.Bridge.Fn.fallbackQSort3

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

/-- The address the stack placement gives `stackLo` when the function runs from `m`: the first
stack object, placed in `m` (`alloca`, `Env.stackPlace`). -/
abbrev aLo (E : Env) (m : Mem) : Nat := E.stackPlace m 400

/-- The address of `stackHi`: placed in `m` with a fresh `stackLo` pushed. -/
abbrev aHi (E : Env) (m : Mem) : Nat :=
  E.stackPlace (m.push (arr (aLo E m) 100 fun _ => none)) 400

/-- The memory while the function runs, before any call: the caller's `m`, then `stackLo` holding
`L` and `stackHi` holding `H`. -/
def stk (E : Env) (m : Mem) (L H : Nat → Option Nat) : Mem :=
  (m.push (arr (aLo E m) 100 L)).push (arr (aHi E m) 100 H)

theorem stk_size (E : Env) (m : Mem) (L H : Nat → Option Nat) :
    (stk E m L H).size = m.size + 2 := by
  simp [stk]

theorem stk_lo (E : Env) (m : Mem) (L H : Nat → Option Nat) :
    (stk E m L H)[m.size]? = some (arr (aLo E m) 100 L) := by
  rw [stk, Array.getElem?_push, ite_neg (by simp), Array.getElem?_push_size]

theorem stk_hi (E : Env) (m : Mem) (L H : Nat → Option Nat) :
    (stk E m L H)[m.size + 1]? = some (arr (aHi E m) 100 H) := by
  rw [stk, show m.size + 1 = (m.push (arr (aLo E m) 100 L)).size by simp,
    Array.getElem?_push_size]

/-- The caller's objects are as they were. -/
theorem stk_old (E : Env) (m : Mem) (L H : Nat → Option Nat) (k : Nat) (hk : k < m.size) :
    (stk E m L H)[k]? = m[k]? := by
  rw [stk, Array.getElem?_push, ite_neg (by simp; omega), Array.getElem?_push,
    ite_neg (by omega)]

theorem stk_set_lo (E : Env) (m : Mem) (L L' H : Nat → Option Nat) :
    (stk E m L H).set! m.size (arr (aLo E m) 100 L') = stk E m L' H := by
  apply Array.ext_getElem?
  intro i
  simp only [stk, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, Array.getElem?_push,
    Array.size_push]
  by_cases e : m.size = i
  · subst e; simp
  · have e' : i ≠ m.size := fun h => e h.symm
    simp only [↓reduceIte, e', e]

theorem stk_set_hi (E : Env) (m : Mem) (L H H' : Nat → Option Nat) :
    (stk E m L H).set! (m.size + 1) (arr (aHi E m) 100 H') = stk E m L H' := by
  apply Array.ext_getElem?
  intro i
  simp only [stk, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, Array.getElem?_push,
    Array.size_push]
  by_cases e : m.size + 1 = i
  · subst e; simp
  · have e' : i ≠ m.size + 1 := fun h => e h.symm
    simp only [↓reduceIte, e', e]

end Bzip2.Bridge.Fn.fallbackQSort3
