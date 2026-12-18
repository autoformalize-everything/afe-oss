import Bzip2.Bridge.Proofs.Ops
import Bzip2.Oracle.Compress.Huffman

/-!
# What a caller may assume of `BZ2_hbAssignCodes`

`BZ2_hbAssignCodes (code, length, minLen, maxLen, alphaSize)` (`huffman.c:152-166`) writes, for
each symbol `i < alphaSize` whose length `length[i]` is in `[minLen, maxLen]`, its canonical code
to `code[i]`, and writes nothing else (`huffman.c:161-163`). Its only caller, `sendMTFValues`,
passes `&(s->code[t][0])` and `&(s->len[t][0])` (`compress.c:490-491`): two rows inside the same
object, the `EState`. So the arrays here are anywhere inside any objects:

* `code` is byte `co` of object `cb`, and the 32-bit slot of symbol `i` is the bytes
  `co + 4 * i ..< co + 4 * i + 4`; its old contents do not matter (the C never reads them);
* `length` is byte `lo` of object `lb`, possibly the same object, and its `alphaSize` bytes from
  there hold the lengths `L` (so `alphaSize = L.size`, as in `trial/oracle-map.tsv`).

`putSlots` describes the code object after the call; `Spec E` is what `E.call "BZ2_hbAssignCodes"`
must do, from a memory with room for the function's stack objects (`StackRoom E m 0`: it has
none), proved of the lifted `entry` in `Proof.lean` (`entry_spec`).
-/

namespace Bzip2.Bridge.Fn.BZ2_hbAssignCodes

open Bzip2.Bridge
open Bzip2.Oracle.Compress.Huffman (assignCodes)

/-- The bytes `bs` with slot `i` (bytes `o + 4 * i ..< o + 4 * i + 4`) holding `v i` as a 32-bit
little-endian integer, for each `i < n` with `w i`; every other byte as in `bs`. -/
def putSlots (bs : Array Byte) (o n : Nat) (w : Nat → Bool) (v : Nat → Nat) : Array Byte :=
  bs.mapIdx fun p b =>
    if o ≤ p ∧ p < o + 4 * n ∧ w ((p - o) / 4) = true then
      .val ((BitVec.ofNat 32 (v ((p - o) / 4))).extractLsb' (8 * ((p - o) % 4)) 8)
    else b

/-- The arguments of the call: `code` at byte `co` of object `cb`, `length` at byte `lo` of
object `lb`, `minLen`, `maxLen`, and `alphaSize = L.size`. -/
def callArgs (cb co lb lo : Nat) (L : Array Nat) (mn mx : Nat) : List Val :=
  [.ptr (.mem cb co), .ptr (.mem lb lo), .int 32 (BitVec.ofNat 32 mn),
    .int 32 (BitVec.ofNat 32 mx), .int 32 (BitVec.ofNat 32 L.size)]

/-- The preconditions, for `code` at byte `co` of object `cb` (`oc` in `m`), `length` at byte
`lo` of object `lb` (`ol` in `m`), the lengths `L` (`alphaSize = L.size`), `minLen = mn` and
`maxLen = mx`. `sendMTFValues` meets each (`compress.c:481-491`). -/
structure Hyps (m : Mem) (cb co lb lo : Nat) (oc ol : Obj) (L : Array Nat) (mn mx : Nat) :
    Prop where
  /-- `code` points into the live, writable object `oc`, ... -/
  code_obj : m[cb]? = some oc
  code_live : oc.live = true
  code_writable : oc.writable = true
  /-- ... at a multiple of 4 (an `Int32`'s alignment), ... -/
  code_align : co % 4 = 0
  /-- ... with room for `alphaSize` 32-bit codes. -/
  code_size : co + 4 * L.size ≤ oc.bytes.size
  /-- `length` points into the live object `ol`, ... -/
  len_obj : m[lb]? = some ol
  len_live : ol.live = true
  /-- ... whose `alphaSize` bytes from there are the lengths `L`, ... -/
  len_bytes : ∀ i < L.size, ol.bytes[lo + i]? = some (.val (BitVec.ofNat 8 L[i]!))
  /-- ... each a byte (`UChar`). -/
  len_lt : ∀ i < L.size, L[i]! < 256
  /-- In the same object, the lengths and the codes do not overlap. -/
  disjoint : lb = cb → lo + L.size ≤ co ∨ co + 4 * L.size ≤ lo
  /-- `alphaSize ≤ BZ_MAX_ALPHA_SIZE`. -/
  alpha_le : L.size ≤ 258
  /-- `0 ≤ minLen` (as a signed `Int32`). -/
  min_lt : mn < 2 ^ 31
  /-- `maxLen ≤ 20`: with `alphaSize ≤ 258`, `vec` stays below `2 ^ 31`. -/
  max_le : mx ≤ 20

/-- The calls `Spec` speaks of: those whose arguments and memory meet `Hyps`. -/
def Pre (args : List Val) (m : Mem) : Prop :=
  ∃ (cb co lb lo : Nat) (oc ol : Obj) (L : Array Nat) (mn mx : Nat),
    args = callArgs cb co lb lo L mn mx ∧ Hyps m cb co lb lo oc ol L mn mx

/-- What such a call does: it returns `void` and changes only the code object, whose slot `i`
holds `Oracle.Compress.Huffman.assignCodes`'s code of symbol `i` for each `i < alphaSize` whose
length is in `[minLen, maxLen]`; every other byte is as before. -/
def Post (args : List Val) (m : Mem) (r : Val) (m' : Mem) : Prop :=
  ∀ (cb co lb lo : Nat) (oc ol : Obj) (L : Array Nat) (mn mx : Nat),
    args = callArgs cb co lb lo L mn mx → Hyps m cb co lb lo oc ol L mn mx →
    r = .void ∧ m' = m.set! cb { oc with bytes := (putSlots oc.bytes co L.size
      (fun i => decide (mn ≤ L[i]! ∧ L[i]! ≤ mx)) (fun i => (assignCodes L mn mx)[i]!)) }

/-- What a caller may assume of `E.call "BZ2_hbAssignCodes"`: from a memory with room for its
stack objects (`StackRoom E m 0`: it has none). -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ args m, StackRoom E m 0 → Pre args m →
    ∃ r m', (call args).run m = .ok (r, m') ∧ Post args m r m'

/-! ## Reading the slots back -/

@[simp] theorem putSlots_size (bs : Array Byte) (o n : Nat) (w : Nat → Bool) (v : Nat → Nat) :
    (putSlots bs o n w v).size = bs.size := by
  simp [putSlots]

theorem putSlots_get (bs : Array Byte) (o n : Nat) (w : Nat → Bool) (v : Nat → Nat) (p : Nat)
    (hp : p < bs.size) :
    (putSlots bs o n w v)[p]! =
      if o ≤ p ∧ p < o + 4 * n ∧ w ((p - o) / 4) = true then
        .val ((BitVec.ofNat 32 (v ((p - o) / 4))).extractLsb' (8 * ((p - o) % 4)) 8)
      else bs[p]! := by
  rw [getElem!_pos _ p (by simpa using hp), getElem!_pos bs p hp]
  simp [putSlots, Array.getElem_mapIdx]

/-- A byte outside the slots written is unchanged. -/
theorem putSlots_get_of_not (bs : Array Byte) (o n : Nat) (w : Nat → Bool) (v : Nat → Nat)
    (p : Nat) (h : ¬ (o ≤ p ∧ p < o + 4 * n ∧ w ((p - o) / 4) = true)) :
    (putSlots bs o n w v)[p]! = bs[p]! := by
  by_cases hp : p < bs.size
  · rw [putSlots_get bs o n w v p hp, ite_neg h]
  · rw [getElem!_neg _ p (by simpa using hp), getElem!_neg bs p hp]

/-- A slot written holds its value: a 32-bit load of slot `i` reads `v i`. -/
theorem decode32_putSlots (bs : Array Byte) (o n : Nat) (w : Nat → Bool) (v : Nat → Nat)
    (i : Nat) (hi : i < n) (hw : w i = true) (hn : o + 4 * n ≤ bs.size) :
    decode 32 (readBytes (putSlots bs o n w v) (o + 4 * i) 4) = some (BitVec.ofNat 32 (v i)) := by
  rw [readBytes_four _ _ (by simp; omega)]
  have e : ∀ k < 4, (putSlots bs o n w v)[o + 4 * i + k]! =
      .val ((BitVec.ofNat 32 (v i)).extractLsb' (8 * k) 8) := by
    intro k hk
    rw [putSlots_get bs o n w v _ (by omega),
      show (o + 4 * i + k - o) / 4 = i by omega, show (o + 4 * i + k - o) % 4 = k by omega,
      ite_pos ⟨by omega, by omega, hw⟩]
  rw [show o + 4 * i = o + 4 * i + 0 by rfl, e 0 (by omega), e 1 (by omega), e 2 (by omega),
    e 3 (by omega)]
  simp only [decode, decodeNat, Option.map_some, Option.some.injEq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

end Bzip2.Bridge.Fn.BZ2_hbAssignCodes
