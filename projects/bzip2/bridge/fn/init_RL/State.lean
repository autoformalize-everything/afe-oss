import Bzip2.Bridge.Proofs.Ops

/-!
# `init_RL`'s memory: what the call needs, and what it leaves

`init_RL (s)` (`bzlib.c:130-135`) does two stores into the `EState` `s` points at:
`s->state_in_ch = 256` (`bzlib.c:133`) and `s->state_in_len = 0` (`bzlib.c:134`). Lifted
(`Lifted.lean`, from the IR's `getelementptr`s), these are a 32-bit store of 256 at byte offset 92
(field 13 of `struct.EState`, `state_in_ch`, `bzlib_private.h:225`), with `align 4`, and a 32-bit
store of 0 at byte offset 96 (field 14, `state_in_len`, `bzlib_private.h:226`), with `align 8`.

* `Hyps m sb so o`: `s` is byte `so` of object `sb`, which is `o` in `m`, live and writable, `so`
  a multiple of 8 (so that `so + 96` meets `align 8`, and `so + 92` meets `align 4`), and the
  object has the bytes of both fields (`so + 100` of them). It says nothing about what the
  object holds: the function reads nothing.
* `newBytes B so`: the object's bytes `B` with the two fields written, `after m sb so o` the
  memory with them. `newBytes_size` and `newBytes_get` say it pointwise: bytes `so + 92` to
  `so + 95` hold 256 and bytes `so + 96` to `so + 99` hold 0, little-endian and fully defined;
  every other byte is `B`'s.

`writeBytes_size` and `writeBytes_get` are `fn/makeMaps_e/Mem.lean`'s (originally
`fn/makeMaps_d/Mem.lean`'s), which this function may not import: they belong in the shared
library, `Bzip2/Bridge/Proofs/Ops.lean`.
-/

namespace Bzip2.Bridge.Fn.init_RL

open Bzip2.Bridge

/-! ## Byte writes, pointwise (generic; copied, see the module doc) -/

theorem writeBytes_size : ∀ (bs : List Byte) (a : Array Byte) (o : Nat),
    (writeBytes a o bs).size = a.size
  | [], _, _ => rfl
  | b :: bs, a, o => by
    rw [writeBytes, writeBytes_size bs]
    simp

/-- A byte of `writeBytes a o bs`: `bs`'s inside `[o, o + bs.length)`, `a`'s outside. -/
theorem writeBytes_get : ∀ (bs : List Byte) (a : Array Byte) (o p : Nat), p < a.size →
    (writeBytes a o bs)[p]! = if o ≤ p ∧ p < o + bs.length then bs.getD (p - o) default else a[p]!
  | [], a, o, p, _ => by simp [writeBytes]
  | b :: bs, a, o, p, hp => by
    rw [writeBytes, writeBytes_get bs _ (o + 1) p (by simpa using hp), get!_set! _ _ _ _ hp]
    by_cases h1 : o = p
    · subst h1
      simp
    · by_cases h2 : o + 1 ≤ p ∧ p < o + 1 + bs.length
      · rw [ite_pos h2, ite_pos (by simp; omega)]
        obtain ⟨k, rfl⟩ : ∃ k, p = o + 1 + k := ⟨p - (o + 1), by omega⟩
        rw [show o + 1 + k - o = k + 1 by omega, show o + 1 + k - (o + 1) = k by omega]
        simp
      · rw [ite_neg h2, ite_neg h1, ite_neg (by simp; omega)]

theorem lt_size_of_get? {α : Type} {a : Array α} {i : Nat} {x : α} (h : a[i]? = some x) :
    i < a.size := by
  rcases Nat.lt_or_ge i a.size with h' | h'
  · exact h'
  · simp [Array.getElem?_eq_none h'] at h

/-! ## The precondition -/

/-- What a call `init_RL(s)` needs, with `s` at byte `so` of object `sb` of `m`: the object `o`
is live and writable, `so` is a multiple of 8 (the `align 8` of the store to `state_in_len`; the
`align 4` of the store to `state_in_ch` follows), and the object has the bytes of both fields,
up to `so + 100`. Nothing about the bytes it holds: the function reads none. -/
structure Hyps (m : Mem) (sb so : Nat) (o : Obj) : Prop where
  obj : m[sb]? = some o
  live : o.live = true
  writable : o.writable = true
  align : so % 8 = 0
  size : so + 100 ≤ o.bytes.size

/-! ## The memory after the call -/

/-- The `EState`'s bytes `B` (the `EState` at byte `so`) after `init_RL`: `state_in_ch` (bytes
`so + 92 ..< so + 96`) holds the 32-bit 256 and `state_in_len` (bytes `so + 96 ..< so + 100`) the
32-bit 0, in the order the lifted code stores them. -/
def newBytes (B : Array Byte) (so : Nat) : Array Byte :=
  writeBytes (writeBytes B (so + 92) (encode 32 (256 : BitVec 32))) (so + 96)
    (encode 32 (0 : BitVec 32))

/-- The memory after `init_RL(s)`, `s` at byte `so` of object `sb`, which is `o` in `m`: `o` with
its bytes `newBytes o.bytes so`, every other object as it was. -/
def after (m : Mem) (sb so : Nat) (o : Obj) : Mem :=
  m.set! sb { o with bytes := newBytes o.bytes so }

/-! ## The memory after the call, pointwise, for callers -/

@[simp] theorem newBytes_size (B : Array Byte) (so : Nat) : (newBytes B so).size = B.size := by
  simp [newBytes, writeBytes_size]

/-- A byte of `newBytes B so`: byte `i` of the little-endian 256 at `so + 92 + i`, byte `i` of
the 32-bit 0 at `so + 96 + i` (for `i < 4`), `B`'s elsewhere. -/
theorem newBytes_get (B : Array Byte) (so p : Nat) (hp : p < B.size) :
    (newBytes B so)[p]! =
      if so + 92 ≤ p ∧ p < so + 96 then
        .val ((256 : BitVec 32).extractLsb' (8 * (p - (so + 92))) 8)
      else if so + 96 ≤ p ∧ p < so + 100 then
        .val ((0 : BitVec 32).extractLsb' (8 * (p - (so + 96))) 8)
      else B[p]! := by
  have hp' : p < (writeBytes B (so + 92) (encode 32 (256 : BitVec 32))).size := by
    rw [writeBytes_size]; exact hp
  rw [newBytes, writeBytes_get _ _ _ _ hp', writeBytes_get _ _ _ _ hp]
  simp only [encode, List.length_map, List.length_range, Nat.reduceDiv]
  split_ifs <;> first
    | omega
    | rfl
    | (simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
       rw [List.getElem?_range (by omega)]
       rfl)

/-- The object `s` points into, after the call. -/
theorem after_sb {m : Mem} {sb so : Nat} {o : Obj} (h : Hyps m sb so o) :
    (after m sb so o)[sb]? = some { o with bytes := newBytes o.bytes so } := by
  simp [after, Array.set!, lt_size_of_get? h.obj]

/-- Every other object, after the call: as it was. -/
theorem after_ne {m : Mem} {sb so : Nat} {o : Obj} (b : Nat) (hb : b ≠ sb) :
    (after m sb so o)[b]? = m[b]? := by
  simp [after, Array.set!, Ne.symm hb]

/-- The call adds and removes no object. -/
@[simp] theorem after_size (m : Mem) (sb so : Nat) (o : Obj) : (after m sb so o).size = m.size := by
  simp [after]

end Bzip2.Bridge.Fn.init_RL
