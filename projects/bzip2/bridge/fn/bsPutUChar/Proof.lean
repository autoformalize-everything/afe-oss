import fn.bsPutUChar.Lifted
import fn.bsW.Spec
import Bzip2.Proofs.Compress.Parse

/-!
# `bsPutUChar` refines the Oracle's `BitWriter.writeByte` (L3), and meets the Spec's bit order (L4)

`bsPutUChar (EState* s, UChar c)` (`compress.c:93-97`) is one call:

```c
   bsW( s, 8, (UInt32)c );                        // compress.c:96
```

The lifted code (`fn/bsPutUChar/Lifted.lean`) is one block, `bb`: it zero-extends `c` to 32 bits
(`zext i8 %arg1 to i32`) and calls `E.call "bsW" [.ptr arg, .int 32 8, .int 32 i]`, then returns.

The proofs use of `bsW` only what its task proved a caller may assume, `Fn.bsW.Spec E (E.call
"bsW")` (`fn/bsW/Spec.lean`), never its code. They meet its precondition `Fn.bsW.Pre` at the call:
the arguments are `Fn.bsW.callArgs sb so 8 c.toUInt32` (`zext_eq`), and the memory meets
`Fn.bsW.Hyps m sb so zb zo os oz Z buff live 8 c.toUInt32`, which is this function's own
precondition. Of `Hyps`'s fields, the three about the width and the value (`n_pos`, `n_le`,
`v_lt`) hold for every byte `c` and every `live` (`byte_n_pos`, `byte_n_le`, `byte_v_lt`): what
is left is the `EState`'s bit writer (`Fn.bsW.Holds`, its invariant) and the room in `zbits`.

* `bsPutUChar_refines` (L2, by L3's method): the run returns without undefined behaviour in one
  block, and leaves `Fn.bsW.after m sb so zb zo os oz Z buff live 8 c.toUInt32`, the memory `bsW`'s
  `Spec` gives, which holds the writer `(Z', buff', live')`, and the Oracle's writer of that state
  is `BitWriter.writeByte c` of the Oracle's writer of the state the call started from
  (`Fn.bsW.writer`: the abstraction `trial/oracle-map.tsv` gives for `bsW` and `bsPutUChar`).
* `bsPutUChar_spec` (L4): chained with the project's `Oracle ⊑ Spec` theorem for `writeByte`,
  `Bzip2.Proofs.Compress.Writer.writes_writeByte`: the bits the state holds become those it held
  followed by the 8 bits of `c`, most significant first, which the Spec's reader
  `Bzip2.Spec.Format.readNat 8` reads back as `c`.
-/

namespace Bzip2.Bridge.Fn.bsPutUChar

open Bzip2.Bridge
open Bzip2.Oracle.BitIO Bzip2.Proofs.Compress.Writer Bzip2.Proofs.Huffman.Tables

/-! ## The width and the value always meet `bsW`'s conditions -/

theorem byte_n_pos (live : Nat) : 1 ≤ live % 8 + 8 := by omega

theorem byte_n_le (live : Nat) : live % 8 + 8 ≤ 32 := by omega

theorem byte_v_lt (c : UInt8) : c.toUInt32.toNat < 2 ^ 8 := by
  rw [UInt8.toNat_toUInt32]
  exact c.toNat_lt

/-- The `zext i8 %arg1 to i32` of the lifted code, of a byte `c`, is `c` as a `UInt32`, as
`(UInt32)c` (`compress.c:96`) is. -/
theorem zext_eq (c : UInt8) :
    (Bits.ofBitVec c.toBitVec).setWidth 32 = Bits.ofBitVec c.toUInt32.toBitVec := by
  rw [Bits.setWidth_ofBitVec, UInt8.toBitVec_toUInt32]

/-- The call the lifted code makes is `bsW` with `Fn.bsW.callArgs sb so 8 c.toUInt32`. -/
theorem call_args (sb so : Nat) (c : UInt8) :
    [Val.ptr (.mem sb so), .int 32 (Bits.ofBitVec (8 : BitVec 32)),
      .int 32 ((Bits.ofBitVec c.toBitVec).setWidth 32)] = Fn.bsW.callArgs sb so 8 c.toUInt32 := by
  rw [zext_eq]
  rfl

section
variable {m : Mem} {sb so zb zo : Nat} {os oz : Obj} {Z : List UInt8} {buff : BitVec 32}
  {live : Nat} {c : UInt8}
variable (E : Env)

/-- The run, from `bsW`'s `Spec`: one block, then the memory `bsW` leaves. -/
theorem run_eq (hbsW : Fn.bsW.Spec E (E.call "bsW"))
    (h : Fn.bsW.Hyps m sb so zb zo os oz Z buff live 8 c.toUInt32) (hstack : StackRoom E m 0)
    (fuel : Nat) :
    (lifted E (fuel + 1) (.mem sb so) c.toBitVec).run m =
      .ok ((), Fn.bsW.after m sb so zb zo os oz Z buff live 8 c.toUInt32) := by
  obtain ⟨r, m', hrun, hpost⟩ := hbsW (Fn.bsW.callArgs sb so 8 c.toUInt32) m hstack
    ⟨sb, so, zb, zo, os, oz, Z, buff, live, 8, c.toUInt32, rfl, h⟩
  obtain ⟨-, rfl⟩ := hpost sb so zb zo os oz Z buff live 8 c.toUInt32 rfl h
  unfold lifted
  rw [run_step_succ]
  simp only [step, bb, run_bind, call_args, hrun, run_pure]

/-- **`bsPutUChar` refines the Oracle's `BitWriter.writeByte`.** In any `Env` whose `bsW` meets
`bsW`'s `Spec`, from a memory where `s = .mem sb so` points at an `EState` that holds the C's bit
writer `(Z, buff, live)` with room in `zbits` for the bytes `bsW` moves (`Fn.bsW.Hyps` with
`n = 8` and `v = c`), and with room for the stack objects of the run (none), the lifted C returns
without undefined behaviour after one block, with any fuel on top, and leaves the memory `m'`,
given exactly: `bsW`'s `after`, which changes only `numZ`, `bsBuff`, `bsLive` and the bytes
`zbits[numZ .. numZ + live / 8)`. `m'` holds the writer `(Z', buff', live')`, and the Oracle's
writer of that state is `writeByte c` of the Oracle's writer of the state the call started
from. -/
theorem bsPutUChar_refines (hbsW : Fn.bsW.Spec E (E.call "bsW"))
    (h : Fn.bsW.Hyps m sb so zb zo os oz Z buff live 8 c.toUInt32) (hstack : StackRoom E m 0) :
    ∃ (m' : Mem) (Z' : List UInt8) (buff' : BitVec 32) (live' : Nat),
      (∀ fuel, (lifted E (fuel + 1) (.mem sb so) c.toBitVec).run m = .ok ((), m')) ∧
      Z' = Z ++ Fn.bsW.topBytes buff (live / 8) ∧
      buff' = (buff <<< (8 * (live / 8)) ||| c.toUInt32.toBitVec <<< (32 - live % 8 - 8)) ∧
      live' = live % 8 + 8 ∧
      m' = Fn.bsW.after m sb so zb zo os oz Z buff live 8 c.toUInt32 ∧
      Fn.bsW.Holds m' sb so zb zo Z' buff' live' ∧
      Fn.bsW.writer Z' buff' live' = (Fn.bsW.writer Z buff live).writeByte c :=
  ⟨_, _, _, _, run_eq E hbsW h hstack, rfl, rfl, rfl, rfl, Fn.bsW.holds_after h,
    Fn.bsW.writer_after h⟩

/-- **`bsPutUChar` meets the Spec's bit order (L4).** With the hypotheses of
`bsPutUChar_refines`, the lifted C returns without undefined behaviour and leaves the memory
`m'` of `bsPutUChar_refines`, given exactly, which holds the writer `(Z', buff', live')`; and the
bits that state holds, the bytes `zbits[0..numZ)` in the Spec's bit order
(`Bzip2.Spec.Format.bits`: each byte most significant bit first) followed by the top `bsLive`
bits of `bsBuff`, are the bits the state held before the call followed by the 8 bits of `c`,
most significant first (`written 8 c`), which the Spec's own reader of an 8-bit field,
`Bzip2.Spec.Format.readNat 8`, reads back as `c`. It chains `bsPutUChar_refines` with the
project's `Oracle ⊑ Spec` theorem for `writeByte`,
`Bzip2.Proofs.Compress.Writer.writes_writeByte`, and with
`Bzip2.Proofs.Compress.Parse.reads_readNat`. -/
theorem bsPutUChar_spec (hbsW : Fn.bsW.Spec E (E.call "bsW"))
    (h : Fn.bsW.Hyps m sb so zb zo os oz Z buff live 8 c.toUInt32) (hstack : StackRoom E m 0) :
    ∃ (m' : Mem) (Z' : List UInt8) (buff' : BitVec 32) (live' : Nat),
      (∀ fuel, (lifted E (fuel + 1) (.mem sb so) c.toBitVec).run m = .ok ((), m')) ∧
      Z' = Z ++ Fn.bsW.topBytes buff (live / 8) ∧
      buff' = (buff <<< (8 * (live / 8)) ||| c.toUInt32.toBitVec <<< (32 - live % 8 - 8)) ∧
      live' = live % 8 + 8 ∧
      m' = Fn.bsW.after m sb so zb zo os oz Z buff live 8 c.toUInt32 ∧
      Fn.bsW.Holds m' sb so zb zo Z' buff' live' ∧
      Bzip2.Spec.Format.bits Z' ++ written live' (buff'.toNat / 2 ^ (32 - live')) =
        Bzip2.Spec.Format.bits Z ++ written live (buff.toNat / 2 ^ (32 - live)) ++
          written 8 c.toNat ∧
      ∀ rest, (Bzip2.Spec.Format.readNat 8).run (written 8 c.toNat ++ rest) =
        .ok (c.toNat, rest) := by
  obtain ⟨m', Z', buff', live', hrun, hZ', hbuff', hlive', hm', hholds, hw⟩ :=
    bsPutUChar_refines E hbsW h hstack
  refine ⟨m', Z', buff', live', hrun, hZ', hbuff', hlive', hm', hholds, ?_,
    fun rest => Bzip2.Proofs.Compress.Parse.reads_readNat 8 c.toNat c.toNat_lt rest⟩
  have hspec := (writes_writeByte c (Fn.bsW.writer Z buff live) (Fn.bsW.wf_writer Z buff live)).2
  dsimp only at hspec
  rw [← hw, Fn.bsW.view_writer _ _ _ (by omega),
    Fn.bsW.view_writer _ _ _ h.live_le] at hspec
  exact hspec

end

end Bzip2.Bridge.Fn.bsPutUChar
