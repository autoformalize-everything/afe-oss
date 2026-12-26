import fn.generateMTFValues.Encode
import fn.generateMTFValues.Stack
import fn.makeMaps_e.Proof
import fn.makeMaps_e.Stack

/-!
# A call on the block `abba`, and the stack bound of 272 bytes is tight

Object 0 is the `EState` (1704 bytes, from byte 0): `ptr` and `mtfv` point to object 1, `block`
to object 2, `nblock = 4`, `inUse` marks `a` and `b`; every other byte is undefined. Object 1 is
`arr1`, `ptr = [1, 2, 3, 0]`; object 2 is `arr2`, the block `abba`. `hyps` shows the call meets
`Hyps`, so `generateMTFValues_safe`, `generateMTFValues_refines` and, as `inUse` marks exactly
`a` and `b` (`exact`), `generateMTFValues_encode` apply to it (`safe`, `refines`, `encode`).

The `#guard`s run the lifted code. The BWT column `block[ptr[i] - 1]` (`compress.c:166`) is `abba`;
the run leaves `mtfv = [RUNA, 2, RUNA, 2, EOB]`, `nMTF = 5` and `mtfFreq = [2, 0, 2, 1]`: what the
Oracle's `generateMtf` gives for that column, as `refines` proves for every such call.

The last section is the stack: with exactly 272 bytes of room the run returns, with 256 it stops
with `Stop.stack` at the `alloca` of `yy`.
-/

namespace Bzip2.Bridge.Fn.generateMTFValues.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.generateMTFValues

/-- The byte of a little-endian `i32` `v` at `k`. -/
def w32 (v k : Nat) : Byte := .val ((BitVec.ofNat 32 v).extractLsb' (8 * k) 8)

/-- `inUse[i]`: `a` and `b`. -/
def u (i : Nat) : BitVec 8 := if i = 97 ∨ i = 98 then 1 else 0

/-- The `EState`'s bytes. -/
def sbyte (p : Nat) : Byte :=
  if 56 ≤ p ∧ p < 64 then .frag (.mem 1 0) (p - 56)
  else if 64 ≤ p ∧ p < 72 then .frag (.mem 2 0) (p - 64)
  else if 72 ≤ p ∧ p < 80 then .frag (.mem 1 0) (p - 72)
  else if 108 ≤ p ∧ p < 112 then w32 4 (p - 108)
  else if 128 ≤ p ∧ p < 384 then .val (u (p - 128))
  else .undef

/-- `ptr`. -/
def ptrv (i : Nat) : Nat := (i + 1) % 4

/-- `block`: `abba`. -/
def blk (j : Nat) : BitVec 8 := if j = 0 ∨ j = 3 then 97 else 98

/-- Object 0, the `EState`. -/
def oS : Obj where
  bytes := ((List.range 1704).map sbyte).toArray
  kind := .heap

/-- Object 1, `arr1`: `ptr[0 .. 4)`. -/
def oP : Obj where
  bytes := ((List.range 16).map fun p => w32 (ptrv (p / 4)) (p % 4)).toArray
  kind := .heap

/-- Object 2, `arr2`: `block[0 .. 4)`. -/
def oB : Obj where
  bytes := ((List.range 4).map fun p => .val (blk p)).toArray
  kind := .heap

def mem : Mem := #[oS, oP, oB]

/-- An `Env` with `stack` bytes of room that calls nothing. -/
def inner (stack : Nat) : Env where
  glob _ := .null
  call _ _ := ub "no call"
  arb _ := 0
  stack := stack

/-- An `Env` with `stack` bytes of room whose `makeMaps_e` is the lifted one (in an `Env` with
the same room), with 2000 blocks of fuel. -/
def env (stack : Nat) : Env where
  glob _ := .null
  call f args := if f = "makeMaps_e" then makeMaps_e.entry (inner stack) 2000 args
    else ub "no call"
  arb _ := 0
  stack := stack

/-- The default room, 8 MiB. -/
abbrev E0 : Env := env (8 * 2 ^ 20)

def ctx : Ctx where
  m := mem
  sb := 0
  so := 0
  pb := 1
  po := 0
  bb := 2
  bo := 0
  n := 4
  oS := oS
  oP := oP
  oB := oB
  u := u
  ptrv := ptrv
  blk := blk
  a := E0.stackPlace mem 256

theorem oS_get (p : Nat) (hp : p < 1704) : oS.bytes[p]! = sbyte p := by
  simp [oS, getElem!_pos, hp]

theorem oP_get (p : Nat) (hp : p < 16) : oP.bytes[p]! = w32 (ptrv (p / 4)) (p % 4) := by
  simp [oP, getElem!_pos, hp]

-- `addr` unfolds `ctx.a`, the placement over all of `mem`, by `rfl`.
set_option maxRecDepth 100000 in
/-- The call meets the preconditions. -/
theorem hyps : Hyps E0 ctx := by
  constructor
  case sobj => exact rfl
  case slive => exact rfl
  case swrit => exact rfl
  case salign => exact rfl
  case ssize => simp [ctx, oS]
  case inUse =>
    intro i hi
    simp only [ctx]
    rw [oS_get _ (by omega)]
    simp only [sbyte]
    rw [ite_neg (by omega), ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
      ite_pos (by omega), show 0 + 128 + i - 128 = i by omega]
  case fptr => decide +kernel
  case fblock => decide +kernel
  case fmtfv => decide +kernel
  case fnblock =>
    intro k hk
    simp only [ctx]
    rw [oS_get _ (by omega)]
    simp only [sbyte]
    rw [ite_neg (by omega), ite_neg (by omega), ite_neg (by omega), ite_pos (by omega),
      show 0 + 108 + k - 108 = k by omega]
    rfl
  case nlt => decide +kernel
  case pobj => exact rfl
  case plive => exact rfl
  case pwrit => exact rfl
  case palign => exact rfl
  case psize => simp [ctx, oP]
  case psize2 => simp [ctx, oP]
  case fptrv =>
    intro i hi k hk
    simp only [ctx] at hi ⊢
    rw [oP_get _ (by omega), show (0 + 4 * i + k) / 4 = i by omega,
      show (0 + 4 * i + k) % 4 = k by omega]
    rfl
  case ptrv_le =>
    intro i _
    simp only [ctx, ptrv]; omega
  case bobj => exact rfl
  case blive => exact rfl
  case bsize => simp [ctx, oB]
  case fblk =>
    intro j hj
    simp only [ctx] at hj ⊢
    simp [oB, getElem!_pos, hj]
  case blk_used =>
    intro j hj
    simp only [ctx] at hj ⊢
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  case sp => decide +kernel
  case sbb => decide +kernel
  case pbb => decide +kernel
  case addr => exact rfl
  case fits => decide +kernel

/-- `makeMaps_e` as `E0` calls it meets its `Spec`. -/
theorem mm : makeMaps_e.Spec E0 (E0.call "makeMaps_e") := by
  intro m sb so o u hr hh
  have e : E0.call "makeMaps_e" = makeMaps_e.entry (inner E0.stack) 2000 := by
    funext args; simp [env]
  rw [e]
  exact makeMaps_e.entry_spec _ 2000 (by decide +kernel) m sb so o u hr hh

/-- `generateMTFValues_safe` applies to the call. -/
theorem safe : ∃ k, ∀ fuel, ∃ r m',
    (lifted E0 (fuel + k) (.mem ctx.sb (ctx.so : Int))).run ctx.m = .ok (r, m') :=
  generateMTFValues_safe E0 mm ctx (by decide +kernel) hyps

/-- `generateMTFValues_refines` applies to the call. -/
example := generateMTFValues_refines E0 mm ctx (by decide +kernel) hyps

/-- Every byte marked in `inUse` (`a` and `b`) occurs in the column. -/
theorem exact : ∀ x < 256, ctx.u x ≠ 0 → ∃ i < ctx.n, (ctx.blk (jOf ctx i)).toNat = x := by
  intro x hx hu
  have hab : x = 97 ∨ x = 98 := by
    by_contra hne
    exact hu (by simp [ctx, u, hne])
  rcases hab with rfl | rfl
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩

/-- `generateMTFValues_encode` applies to the call. -/
example := generateMTFValues_encode E0 mm ctx (by decide +kernel) hyps exact

/-- The run of the lifted code in `E`, with enough fuel. -/
def runE (E : Env) : Except Stop (Unit × Mem) := (lifted E 10000 (.mem 0 0)).run mem

def after? (E : Env) : Option Mem :=
  match runE E with
  | .ok ((), m') => some m'
  | .error _ => none

def stop? (E : Env) : Option Stop :=
  match runE E with
  | .error e => some e
  | .ok _ => none

/-- The `UInt16` at byte `q` of `X`, if both bytes are defined. -/
def u16 (X : Array Byte) (q : Nat) : Option Nat := (decodeNat [X[q]!, X[q + 1]!])

/-- The `i32` at byte `q` of `X`, if its bytes are defined. -/
def i32 (X : Array Byte) (q : Nat) : Option Nat :=
  decodeNat [X[q]!, X[q + 1]!, X[q + 2]!, X[q + 3]!]

-- The run returns.
#guard (after? E0).isSome
-- `mtfv[0 .. 5)` over `ptr`: RUNA, 2, RUNA, 2, EOB = nInUse + 1 = 3.
#guard (after? E0).map (fun m => (List.range 5).map fun t => u16 m[1]!.bytes (2 * t)) ==
  some [some 0, some 2, some 0, some 2, some 3]
-- `nMTF = 5`, `mtfFreq[0 .. 4) = [2, 0, 2, 1]`, `nInUse = 2`.
#guard (after? E0).map (fun m => i32 m[0]!.bytes 668) == some (some 5)
#guard (after? E0).map (fun m => (List.range 4).map fun x => i32 m[0]!.bytes (672 + 4 * x)) ==
  some [some 2, some 0, some 2, some 1]
#guard (after? E0).map (fun m => i32 m[0]!.bytes 124) == some (some 2)
-- The Oracle on the BWT column `abba` with the same flags gives the same.
#guard (Bzip2.Oracle.Compress.Mtf.generateMtf (ByteArray.mk #[97, 98, 98, 97])
    (makeMaps_e.inUseOf u)).syms.toList.map UInt16.toNat == [0, 2, 0, 2, 3]
#guard (Bzip2.Oracle.Compress.Mtf.generateMtf (ByteArray.mk #[97, 98, 98, 97])
    (makeMaps_e.inUseOf u)).freq.toList == [2, 0, 2, 1]
-- `yy` is dead after the return, and nothing is live on the stack.
#guard (after? E0).map (fun m => (m.size, m[3]!.live, decide (m[3]!.kind = .stack))) ==
  some (4, false, true)
#guard (after? E0).map Mem.stackUse == some (Mem.stackUse mem)

/-! ## The stack bound is tight -/

/-- Exactly the room `generateMTFValues_stack` asks. -/
abbrev Eex : Env := env (Mem.stackUse mem + 272)

/-- One 16-byte step less. -/
abbrev Esh : Env := env (Mem.stackUse mem + 256)

theorem room_exact : StackRoom Eex mem 272 ∧ Mem.stackUse mem + 272 = Eex.stack :=
  ⟨by decide +kernel, rfl⟩

theorem room_short : ¬ StackRoom Esh mem 272 := by decide +kernel

/-- The call of `makeMaps_e` in `Eex` needs no stack of its own; every other call is UB. -/
theorem fits : Eex.CallsFit [("makeMaps_e", 0)] := by
  intro f Y hf args m hs
  have hf' : f = "makeMaps_e" ∧ Y = 0 := by simpa using hf
  obtain ⟨rfl, rfl⟩ := hf'
  have e : Eex.call "makeMaps_e" args = makeMaps_e.entry (inner Eex.stack) 2000 args := by
    simp [env]
  rw [e]
  obtain ⟨h1, h2⟩ := makeMaps_e.makeMaps_e_stack (inner Eex.stack) m args 2000 hs
  exact ⟨h1, fun r m' hr => (h2 r m' hr).2⟩

/-- What `generateMTFValues_stack` says of any run from `mem` in `Eex`. -/
theorem no_stop (args : List Val) (fuel : Nat) :
    (entry Eex fuel args).run mem ≠ .error .stack ∧
      ∀ r m', (entry Eex fuel args).run mem = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse mem ∧ Mem.Same mem m' :=
  generateMTFValues_stack Eex fits mem args fuel room_exact.1

-- With exactly 272 bytes the run returns, as with 8 MiB.
#guard (after? Eex).isSome
#guard after? Eex == after? E0
-- With 256 it stops with `Stop.stack`, never UB: `yy` takes `Mem.reserve 256 = 272`.
#guard stop? Esh == some .stack

end Bzip2.Bridge.Fn.generateMTFValues.Example
