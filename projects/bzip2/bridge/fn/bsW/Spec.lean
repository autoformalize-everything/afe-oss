import fn.bsW.Proof

/-!
# What a caller may assume of `bsW`

`bsW (s, n, v)` is called by `bsPutUInt32` (`compress.c:85-88`), `bsPutUChar` (`compress.c:96`),
`sendMTFValues` (`compress.c:505-586`) and `BZ2_compressBlock` (`compress.c:648`, `650`), each
with the `EState` pointer it was given; their lifted code passes
`[.ptr arg, .int 32 n, .int 32 v]`. `Spec E call` says what `E.call "bsW"` must do: called with
`callArgs sb so n v` on a memory that meets `Hyps` for some writer `(Z, buff, live)` and has room
for the function's stack objects (`StackRoom E m 0`: it has none), it returns `void` and leaves
`after`, the memory of `bsW_refines`. `entry_spec`: the lifted `entry` meets
it, with `fuelBound` (11) blocks of fuel or more.

`Post` holds for every reading of the arguments and the memory that meets `Hyps`: the run is one
run, so two readings leave the same memory.

For a caller's proof: `after_sb`, `after_zb` and `after_ne` say which objects changed,
`holds_after` that `after` holds the new writer `(Z', buff', live')` and `writer_after` that it is
`writeBits n v` of the old one, and `hyps_after` gives the next call's `Hyps` on `after`, from
that call's own conditions on room, `n` and `v`: a caller that writes several fields in a row
(`bsPutUInt32`'s four bytes) chains the calls with it.
-/

namespace Bzip2.Bridge.Fn.bsW

open Bzip2.Bridge
open Bzip2.Oracle.BitIO

/-- The bytes `bsW` leaves in `zbits[0..numZ)`: `Z`, then the `live / 8` whole bytes at the top
of `bsBuff` (`bsNEEDW`, `compress.c:60-66`). -/
def newZ (Z : List UInt8) (buff : BitVec 32) (live : Nat) : List UInt8 :=
  Z ++ topBytes buff (live / 8)

/-- What `bsW` leaves in `bsBuff` (`compress.c:64`, `76`). -/
def newBuff (buff : BitVec 32) (live n : Nat) (v : UInt32) : BitVec 32 :=
  buff <<< (8 * (live / 8)) ||| v.toBitVec <<< (32 - live % 8 - n)

/-- The memory `bsW` leaves (`bsW_refines`): `m` with the `EState`'s `numZ`, `bsBuff` and `bsLive`
holding `(newZ Z buff live).length`, `newBuff buff live n v` and `live % 8 + n`, and
`zbits[Z.length ..]` holding the `live / 8` top bytes of `buff`; every other byte unchanged. -/
def after (m : Mem) (sb so zb zo : Nat) (os oz : Obj) (Z : List UInt8) (buff : BitVec 32)
    (live n : Nat) (v : UInt32) : Mem :=
  (m.set! sb { os with bytes := (est os.bytes so (BitVec.ofNat 32 (newZ Z buff live).length)
      (newBuff buff live n v) (BitVec.ofNat 32 (live % 8 + n))) }).set! zb
    { oz with bytes := zbk oz.bytes zo Z.length (newZ Z buff live) }

/-- The arguments of a call: `s` at byte `so` of object `sb`, the width `n` and the value `v`. -/
def callArgs (sb so n : Nat) (v : UInt32) : List Val :=
  [.ptr (.mem sb so), .int 32 (BitVec.ofNat 32 n), .int 32 v.toBitVec]

/-- The calls `Spec` speaks of: those whose arguments and memory meet `Hyps`, for some writer
`(Z, buff, live)` the `EState` holds. -/
def Pre (args : List Val) (m : Mem) : Prop :=
  ∃ (sb so zb zo : Nat) (os oz : Obj) (Z : List UInt8) (buff : BitVec 32) (live n : Nat)
    (v : UInt32), args = callArgs sb so n v ∧ Hyps m sb so zb zo os oz Z buff live n v

/-- What such a call does: it returns `void` and leaves `after`. -/
def Post (args : List Val) (m : Mem) (r : Val) (m' : Mem) : Prop :=
  ∀ (sb so zb zo : Nat) (os oz : Obj) (Z : List UInt8) (buff : BitVec 32) (live n : Nat)
    (v : UInt32), args = callArgs sb so n v → Hyps m sb so zb zo os oz Z buff live n v →
      r = .void ∧ m' = after m sb so zb zo os oz Z buff live n v

/-- What a caller may assume of `E.call "bsW"`. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ args m, StackRoom E m 0 → Pre args m →
    ∃ r m', (call args).run m = .ok (r, m') ∧ Post args m r m'

section
variable {m : Mem} {sb so zb zo : Nat} {os oz : Obj} {Z : List UInt8} {buff : BitVec 32}
  {live n : Nat} {v : UInt32}

/-- `bsW_refines`'s memory is `after`. -/
theorem run_after (E : Env) (h : Hyps m sb so zb zo os oz Z buff live n v)
    (hstack : StackRoom E m 0) :
    ∃ k, k ≤ fuelBound ∧ ∀ fuel,
      (lifted E (fuel + k) (.mem sb so) (BitVec.ofNat 32 n) v.toBitVec).run m =
        .ok ((), after m sb so zb zo os oz Z buff live n v) := by
  obtain ⟨k, hk, m', Z', buff', live', hrun, hZ', hbuff', hlive', hm', -, -⟩ :=
    bsW_refines E h hstack
  subst hZ' hbuff' hlive' hm'
  exact ⟨k, hk, hrun⟩

/-- `entry`, as `Env.call` runs it, with the arguments of a call that meets `Hyps` and at least
`fuelBound` fuel: `bsW_refines`'s result. -/
theorem entry_run (E : Env) (h : Hyps m sb so zb zo os oz Z buff live n v)
    (hstack : StackRoom E m 0) (fuel : Nat) (hfuel : fuelBound ≤ fuel) :
    (entry E fuel (callArgs sb so n v)).run m =
      .ok (.void, after m sb so zb zo os oz Z buff live n v) := by
  obtain ⟨k, hk, hkf⟩ := run_after E h hstack
  have e := hkf (fuel - k)
  rw [show fuel - k + k = fuel by omega] at e
  simp only [entry, callArgs, Val.asPtr, Val.asInt, dite_true, pure_bind, run_bind, e, run_pure]

/-- **`entry` meets `Spec`** (what a caller may assume of `E.call "bsW"`), in any `Env`, given at
least `fuelBound` fuel. -/
theorem entry_spec (E : Env) (fuel : Nat) (hfuel : fuelBound ≤ fuel) :
    Spec E (entry E fuel) := by
  rintro args m hstack ⟨sb, so, zb, zo, os, oz, Z, buff, live, n, v, rfl, h⟩
  refine ⟨.void, _, entry_run E h hstack fuel hfuel, ?_⟩
  intro sb' so' zb' zo' os' oz' Z' buff' live' n' v' hargs h'
  refine ⟨rfl, ?_⟩
  have e := entry_run E h' hstack fuel hfuel
  rw [← hargs, entry_run E h hstack fuel hfuel] at e
  simpa using e

/-! ## Reading `after` -/

theorem after_eq_cur :
    after m sb so zb zo os oz Z buff live n v =
      cur m sb so os zb oz (BitVec.ofNat 32 (Z.length + (topBytes buff (live / 8)).length))
        (newBuff buff live n v) (BitVec.ofNat 32 (live % 8 + n))
        (zbk oz.bytes zo Z.length (Z ++ topBytes buff (live / 8))) := by
  simp only [after, cur, newZ, List.length_append]

theorem after_sb (h : Hyps m sb so zb zo os oz Z buff live n v) :
    (after m sb so zb zo os oz Z buff live n v)[sb]? = some { os with bytes :=
      (est os.bytes so (BitVec.ofNat 32 (newZ Z buff live).length) (newBuff buff live n v)
        (BitVec.ofNat 32 (live % 8 + n))) } := by
  rw [after_eq_cur, cur_sb h]
  simp [newZ]

theorem after_zb (h : Hyps m sb so zb zo os oz Z buff live n v) :
    (after m sb so zb zo os oz Z buff live n v)[zb]? =
      some { oz with bytes := zbk oz.bytes zo Z.length (newZ Z buff live) } := by
  rw [after_eq_cur, cur_zb h]
  rfl

/-- The other objects are as they were. -/
theorem after_ne {b : Nat} (h1 : b ≠ sb) (h2 : b ≠ zb) :
    (after m sb so zb zo os oz Z buff live n v)[b]? = m[b]? := by
  simp only [after, Array.set!, Array.getElem?_setIfInBounds_ne (Ne.symm h1),
    Array.getElem?_setIfInBounds_ne (Ne.symm h2)]

/-- `after` holds the writer `(newZ Z buff live, newBuff buff live n v, live % 8 + n)`. -/
theorem holds_after (h : Hyps m sb so zb zo os oz Z buff live n v) :
    Holds (after m sb so zb zo os oz Z buff live n v) sb so zb zo (newZ Z buff live)
      (newBuff buff live n v) (live % 8 + n) := by
  have := h.z_room
  rw [after_eq_cur]
  exact holds_cur h _ (by rw [length_topBytes]; omega) _ _

/-- The Oracle's writer of the state `bsW` leaves is `writeBits n v` of the old one's. -/
theorem writer_after (h : Hyps m sb so zb zo os oz Z buff live n v) :
    writer (newZ Z buff live) (newBuff buff live n v) (live % 8 + n) =
      (writer Z buff live).writeBits n v :=
  writer_bsW Z buff live n v h.live_le h.buff_low h.n_le h.v_lt

/-- **The next call.** On the memory a call leaves, a call `bsW (s, n', v')` meets `Hyps` with
the new writer, given that call's own conditions: room in `zbits` for the bytes it moves, `numZ`
below `2 ^ 31`, `1 ≤ live' % 8 + n' ≤ 32` and `v' < 2 ^ n'`, with `live' = live % 8 + n`. The
writer's invariant (`live' ≤ 32`, the bits of `bsBuff` below its live ones zero) is kept. -/
theorem hyps_after (h : Hyps m sb so zb zo os oz Z buff live n v) (n' : Nat) (v' : UInt32)
    (hroom : zo + (newZ Z buff live).length + (live % 8 + n) / 8 ≤ oz.bytes.size)
    (hlt : (newZ Z buff live).length + (live % 8 + n) / 8 < 2 ^ 31)
    (hn1 : 1 ≤ (live % 8 + n) % 8 + n') (hn2 : (live % 8 + n) % 8 + n' ≤ 32)
    (hv : v'.toNat < 2 ^ n') :
    Hyps (after m sb so zb zo os oz Z buff live n v) sb so zb zo
      { os with bytes := (est os.bytes so (BitVec.ofNat 32 (newZ Z buff live).length)
        (newBuff buff live n v) (BitVec.ofNat 32 (live % 8 + n))) }
      { oz with bytes := zbk oz.bytes zo Z.length (newZ Z buff live) }
      (newZ Z buff live) (newBuff buff live n v) (live % 8 + n) n' v' := by
  have hs := h.s_size
  have hl := h.live_le
  have hn := h.n_le
  obtain ⟨⟨os', hos', -, hptr, hnz, hbb, hbl⟩, ⟨oz', hoz', -, hz⟩⟩ := holds_after h
  rw [after_sb h] at hos'
  rw [after_zb h] at hoz'
  cases Option.some.inj hos'
  cases Option.some.inj hoz'
  exact {
    s_obj := after_sb h
    s_live := h.s_live
    s_writable := h.s_writable
    s_align := h.s_align
    s_size := by simp only [est_size]; omega
    zbits_ptr := hptr
    z_obj := after_zb h
    z_live := h.z_live
    z_writable := h.z_writable
    z_ne := h.z_ne
    numZ_bytes := hnz
    z_bytes := hz
    z_room := by simp only [zbk_size]; omega
    numZ_lt := hlt
    buff_bytes := hbb
    live_bytes := hbl
    live_le := by omega
    buff_low := low_or _ _ _ _ (by omega) (low_loop buff live hl h.buff_low)
    n_pos := hn1
    n_le := hn2
    v_lt := hv }

end

end Bzip2.Bridge.Fn.bsW
