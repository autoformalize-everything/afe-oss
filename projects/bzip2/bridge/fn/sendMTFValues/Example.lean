import fn.sendMTFValues.Spec
import fn.sendMTFValues.Stack
import fn.BZ2_hbAssignCodes.Lifted

/-!
# The block `"A"`, and the stack bound of 5312 bytes is tight

`sendMTFValues (s)` on what `generateMTFValues` leaves for the one-byte block `"A"`: one byte in
use (`nInUse = 1`, `inUse['A']`), so `alphaSize = 3`, and the symbols `RUNA, EOB` (`mtfv = [0, 2]`,
`nMTF = 2`, `mtfFreq = [1, 0, 1]`, `compress.c:120-231`). Object 0 is the `EState` (its fields as
`Hyps` asks, every other byte undefined), object 1 `mtfv`, object 2 `zbits`, with nothing written
yet (`numZ = bsBuff = bsLive = 0`). The `Env` runs the three callees as they are lifted
(`BZ2_hbMakeCodeLengths`, `BZ2_hbAssignCodes`, `bsW`); `BZ2_bz__AssertH__fail` and `fprintf`
are never reached.

The `#guard`s run the lifted code: it returns, and leaves what `sendMTFValues_refines` says. The
bytes in `zbits[0..numZ)` and the bits in `bsBuff`/`bsLive` are the Oracle's `blockWrite` with the
tables `choose mtfv 3`, all but the last symbol's bits out of the buffer (`blockLast`); `len`,
`code` and `selector` hold those tables; `mtfv` and `zbits`' other bytes are as they were; after
the caller's three objects, the four stack objects of the function (12, 24, 6 and 16 bytes) and
the callees' three of `BZ2_hbMakeCodeLengths`, for each of its calls, are dead.

The last section is the stack. The function's four objects take `16 + 32 + 16 + 32 = 96` bytes as
the layout reserves them, and `BZ2_hbMakeCodeLengths` 5216 more: the bound of
`sendMTFValues_stack` is 5312. It is the least: with exactly that room the run returns, and with
one 16-byte step less it stops with `Stop.stack`, in `BZ2_hbMakeCodeLengths`.
-/

namespace Bzip2.Bridge.Fn.sendMTFValues.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.sendMTFValues
open Bzip2.Oracle.Compress.Huffman (choose)

/-- The symbols of the block `"A"`: `RUNA` (the run of one `A`) and `EOB`. -/
def syms : Array UInt16 := #[0, 2]

/-- The byte in use: `'A'`. -/
def used (i : Nat) : Bool := i == 65

/-- The call: `s` is object 0, `mtfv` object 1, `zbits` object 2, nothing written yet. -/
def call : Call where
  sb := 0
  so := 0
  vb := 1
  vo := 0
  zb := 2
  zo := 0
  mtfv := syms
  nInUse := 1
  inUse := used
  verbosity := 0
  Z := []
  buff := 0
  live := 0

/-- A 32-bit word. -/
def word (v : Nat) : List Byte := encode 32 (BitVec.ofNat 32 v)

/-- The `EState`: the fields `sendMTFValues` reads (`State.lean`, `Hyps`), every other byte
undefined. -/
def sBytes : Array Byte :=
  let a := Array.replicate 55768 Byte.undef
  let a := writeBytes a 72 (encodePtr (.mem 1 0))       -- mtfv
  let a := writeBytes a 80 (encodePtr (.mem 2 0))       -- zbits
  let a := writeBytes a 116 (word 0)                    -- numZ
  let a := writeBytes a 124 (word 1)                    -- nInUse
  let a := writeBytes a 128 ((List.range 256).map fun i => .val (if used i then 1 else 0))
  let a := writeBytes a 640 (word 0)                    -- bsBuff
  let a := writeBytes a 644 (word 0)                    -- bsLive
  let a := writeBytes a 656 (word 0)                    -- verbosity
  let a := writeBytes a 668 (word 2)                    -- nMTF
  writeBytes a 672 (word 1 ++ word 0 ++ word 1)         -- mtfFreq

/-- The three objects of the caller. -/
def mem : Mem :=
  #[{ bytes := sBytes, kind := .heap },
    { bytes := (syms.toList.flatMap fun x => encode 16 x.toBitVec).toArray, kind := .heap },
    { bytes := Array.replicate 100 .undef, kind := .heap }]

/-- An `Env` for the callees, with `stack` bytes of stack: they call nothing that is reached. -/
def leaf (stack : Nat) : Env where
  glob _ := .null
  call _ _ := ub "no call"
  arb _ := 0
  stack := stack

/-- An `Env` with `stack` bytes of stack whose three callees are the lifted ones. -/
def env (stack : Nat) : Env where
  glob _ := .null
  call f args :=
    if f = "bsW" then Bzip2.Bridge.Fn.bsW.entry (leaf stack) 100 args
    else if f = "BZ2_hbMakeCodeLengths" then
      Bzip2.Bridge.Fn.BZ2_hbMakeCodeLengths.entry (leaf stack) 1000000 args
    else if f = "BZ2_hbAssignCodes" then
      Bzip2.Bridge.Fn.BZ2_hbAssignCodes.entry (leaf stack) 1000000 args
    else ub "no call"
  arb _ := 0
  stack := stack

/-- The run of the lifted code on the call in `E`, with enough fuel for it. -/
def run (E : Env) : Except Stop (Unit × Mem) := (lifted E 10000000 (.mem 0 0)).run mem

/-- The memory the run leaves, if it returns. -/
def after? (E : Env) : Option Mem :=
  match run E with
  | .ok ((), m') => some m'
  | .error _ => none

/-- How the run stops, if it does. -/
def stop? (E : Env) : Option Stop :=
  match run E with
  | .error e => some e
  | .ok _ => none

/-- The tables of the Oracle. -/
def T : Bzip2.Oracle.Compress.Huffman.Tables := choose syms 3

/-- The unsigned value of `n` bytes at `o` of object `b`. -/
def num (m : Mem) (b o n : Nat) : Option Nat := decodeNat (readBytes m[b]!.bytes o n)

/-- The writer the memory holds: `zbits[0..numZ)`, `bsBuff`, `bsLive`. -/
def writerOf (m : Mem) : Option (List UInt8 × BitVec 32 × Nat) := do
  let z ← num m 0 116 4
  let buff ← num m 0 640 4
  let live ← num m 0 644 4
  let Z ← (List.range z).mapM fun i => (num m 2 i 1).map Nat.toUInt8
  pure (Z, BitVec.ofNat 32 buff, live)

/-- The Oracle's writer after the call. -/
def oracle : Bzip2.Oracle.BitIO.BitWriter := blockWrite call T (bsW.writer [] 0 0)

/-- Two writers are the same: their bytes and their pending bits. -/
def sameWriter (a b : Bzip2.Oracle.BitIO.BitWriter) : Bool :=
  a.buf.data.toList == b.buf.data.toList && a.acc == b.acc && a.nbits == b.nbits

-- The Oracle's tables: two of them (`nGroups = 2` below 200 symbols), one selector.
#guard T.nGroups == 2 && T.selector.size == 1
-- The run returns.
#guard (after? (env 5312)).isSome
-- The writer in the memory is the Oracle's, with all but the last symbol's bits out of `bsBuff`.
#guard ((after? (env 5312)).bind writerOf).map (fun (Z, buff, live) =>
    sameWriter (bsW.writer Z buff live) oracle &&
      Z.length == (oracle.bitLen - blockLast call T) / 8 && decide (live ≤ 32)) == some true
-- `len`, `code` and `selector` hold the tables.
#guard (after? (env 5312)).map (fun m =>
    (List.range 2).all fun t => (List.range 3).all fun v =>
      m[0]!.bytes[37708 + 258 * t + v]! == .val (BitVec.ofNat 8 ((T.len[t]!)[v]!)) &&
        readBytes m[0]!.bytes (39256 + 1032 * t + 4 * v) 4 == word ((T.code[t]!)[v]!)) == some true
#guard (after? (env 5312)).map (fun m => m[0]!.bytes[1704]! == .val (BitVec.ofNat 8 T.selector[0]!))
  == some true
-- The fields `callWrites` does not name are as they were, and so is `mtfv`.
#guard (after? (env 5312)).map (fun m =>
    (List.range 1704).all fun i =>
      decide (116 ≤ i ∧ i < 120) || decide (640 ≤ i ∧ i < 648) ||
      m[0]!.bytes[i]! == sBytes[i]!) == some true
#guard (after? (env 5312)).map (fun m => m[1]! == mem[1]!) == some true
-- After the caller's three objects only dead stack objects: the function's four, first.
#guard (after? (env 5312)).map (fun m => (m.toList.drop 3).all fun o =>
    decide (o.kind = .stack) && !o.live) == some true
#guard (after? (env 5312)).map (fun m => (m.toList.drop 3).take 4 |>.map (·.bytes.size)) ==
  some [12, 24, 6, 16]
-- Nothing is live on the stack at the end.
#guard (after? (env 5312)).map Mem.stackUse == some (Mem.stackUse mem)

/-! ## The stack bound is tight -/

/-- The caller's memory has no stack object, so `env 5312` has exactly the room
`sendMTFValues_stack` asks: `StackRoom (env 5312) mem 5312` with nothing to spare. -/
theorem room_exact : StackRoom (env 5312) mem 5312 ∧ Mem.stackUse mem + 5312 = (env 5312).stack :=
  ⟨by decide, by decide⟩

/-- With 16 bytes less there is no room for 5312. -/
theorem room_short : ¬ StackRoom (env 5296) mem 5312 := by decide

-- With the room exactly, the run returns (above); with one 16-byte step less it stops with
-- `Stop.stack` (never with UB): the frame's 96 bytes fit, `BZ2_hbMakeCodeLengths`' 5216 do not.
#guard stop? (env 5296) == some .stack
-- And with 16 bytes more it leaves the same memory as with exactly the room.
#guard after? (env 5328) == after? (env 5312)

end Bzip2.Bridge.Fn.sendMTFValues.Example
