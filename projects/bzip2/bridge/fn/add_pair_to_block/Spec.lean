import fn.add_pair_to_block.Proof

/-!
# What a caller may assume of `add_pair_to_block`

`add_pair_to_block (s)` is called by `flush_RL` (`bzlib.c:254`) and by the macro
`ADD_CHAR_TO_BLOCK` (`bzlib.c:277-278`), which `copy_input_until_stop` uses at `bzlib.c:302` and
`bzlib.c:320`, each with the `EState` pointer it was given, and each only when
`state_in_ch < 256`. `Spec E call` says what `E.call "add_pair_to_block"` must do (the function
reads `BZ2_crc32Table`, so what it does depends on where that global is, `E.glob`): called with
`callArgs sb so` on a memory that meets `Hyps` for some Oracle state `S` and has room for the
function's stack objects (`StackRoom E m 0`: it has none), it returns `void` and leaves `after`,
the memory of `add_pair_to_block_refines`.
`entry_spec`: the lifted `entry` meets it, with `fuelBound` (515) blocks of fuel or more.

`Post` holds for every reading of the arguments that meets `Hyps`: the run is one run, so two
readings leave the same memory.

For a caller's proof: `after_sb`, `after_bk` and `after_ne` say which objects changed; `est_get!`,
`readBytes_est_nb`, `readBytes_est_crc`, `est_u`, `readBytes_est_low` (`Layout.lean`) read the
`EState`'s fields back, and `blk_get!` the block's bytes.
-/

namespace Bzip2.Bridge.Fn.add_pair_to_block

open Bzip2.Bridge
open Bzip2.Oracle Bzip2.Oracle.Compress.Blocks

/-- The memory `add_pair_to_block` leaves (`add_pair_to_block_refines`): `m` with the `EState`'s
`nblock`, `inUse[0 .. 255]` and `blockCRC` holding those of `addPairToBlock S`, and the block's
bytes from `block[S.block.size]` to `block[(addPairToBlock S).block.size - 1]` holding its
block's; every other byte unchanged. -/
def after (m : Mem) (sb so bk bo : Nat) (os ob : Obj) (S : State) : Mem :=
  (m.set! sb { os with bytes := (est os.bytes so (BitVec.ofNat 32 (addPairToBlock S).block.size)
      (fun i => (addPairToBlock S).inUse[i]!) (addPairToBlock S).crc.toBitVec) }).set! bk
    { ob with bytes := blk ob.bytes bo S.block.size (addPairToBlock S).block.data.toList }

/-- The arguments of a call: `s` at byte `so` of object `sb`. -/
def callArgs (sb so : Nat) : List Val := [.ptr (.mem sb so)]

/-- The calls `Spec` speaks of: those whose arguments and memory meet `Hyps`, for some Oracle
state `S` with the run of `c` pending. -/
def Pre (glob : String → Ptr) (args : List Val) (m : Mem) : Prop :=
  ∃ (sb so bk bo : Nat) (os ob : Obj) (S : State) (c : UInt8),
    args = callArgs sb so ∧ Hyps glob m sb so bk bo os ob S c

/-- What such a call does: it returns `void` and leaves `after`. -/
def Post (glob : String → Ptr) (args : List Val) (m : Mem) (r : Val) (m' : Mem) : Prop :=
  ∀ (sb so bk bo : Nat) (os ob : Obj) (S : State) (c : UInt8),
    args = callArgs sb so → Hyps glob m sb so bk bo os ob S c →
      r = .void ∧ m' = after m sb so bk bo os ob S

/-- What a caller may assume of `E.call "add_pair_to_block"`. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ args m, StackRoom E m 0 → Pre E.glob args m →
    ∃ r m', (call args).run m = .ok (r, m') ∧ Post E.glob args m r m'

section
variable {m : Mem} {sb so bk bo : Nat} {os ob : Obj} {S : State} {c : UInt8}

/-- `entry`, as `Env.call` runs it, with the arguments of a call that meets `Hyps` and at least
`fuelBound` fuel: `add_pair_to_block_refines`'s result. -/
theorem entry_run (E : Env) (h : Hyps E.glob m sb so bk bo os ob S c) (hroom : StackRoom E m 0)
    (fuel : Nat) (hfuel : fuelBound ≤ fuel) :
    (entry E fuel (callArgs sb so)).run m = .ok (.void, after m sb so bk bo os ob S) := by
  obtain ⟨k, hk, hkf⟩ := add_pair_to_block_refines E h hroom
  have e := hkf (fuel - k)
  rw [show fuel - k + k = fuel by omega] at e
  simp only [entry, callArgs, Val.asPtr, pure_bind, run_bind, e, run_pure]
  rfl

/-- **`entry` meets `Spec`** (what a caller may assume of `E.call "add_pair_to_block"`), in any
`Env`, given at least `fuelBound` fuel. -/
theorem entry_spec (E : Env) (fuel : Nat) (hfuel : fuelBound ≤ fuel) :
    Spec E (entry E fuel) := by
  rintro args m hroom ⟨sb, so, bk, bo, os, ob, S, c, rfl, h⟩
  refine ⟨.void, _, entry_run E h hroom fuel hfuel, ?_⟩
  intro sb' so' bk' bo' os' ob' S' c' hargs h'
  refine ⟨rfl, ?_⟩
  have e := entry_run E h' hroom fuel hfuel
  rw [← hargs, entry_run E h hroom fuel hfuel] at e
  simpa using e

/-! ## Reading `after` -/

theorem after_sb {glob : String → Ptr} (h : Hyps glob m sb so bk bo os ob S c) :
    (after m sb so bk bo os ob S)[sb]? = some { os with bytes := (est os.bytes so
      (BitVec.ofNat 32 (addPairToBlock S).block.size) (fun i => (addPairToBlock S).inUse[i]!)
      (addPairToBlock S).crc.toBitVec) } :=
  cur_sb h _ _ _ _

theorem after_bk {glob : String → Ptr} (h : Hyps glob m sb so bk bo os ob S c) :
    (after m sb so bk bo os ob S)[bk]? =
      some { ob with bytes := blk ob.bytes bo S.block.size (addPairToBlock S).block.data.toList } :=
  cur_bb h _ _ _ _

/-- The other objects are as they were. -/
theorem after_ne {b : Nat} (h1 : b ≠ sb) (h2 : b ≠ bk) :
    (after m sb so bk bo os ob S)[b]? = m[b]? := by
  simp only [after, Array.set!, Array.getElem?_setIfInBounds_ne (Ne.symm h1),
    Array.getElem?_setIfInBounds_ne (Ne.symm h2)]

end

end Bzip2.Bridge.Fn.add_pair_to_block
