import fn.BZ2_compressBlock.Spec
import fn.BZ2_compressBlock.Stack
import fn.fallbackSort.Example
import fn.sendMTFValues.Example
import fn.makeMaps_e.Lifted

/-! # Runs of `BZ2_compressBlock`, and the stack bound of 5312 bytes is tight

The states are the Oracle's, reached from a new stream of level 1: a first block, a first block
that is empty, a later one, and a later one that is empty. `mem` lays each out as `Rep` asks
(`StateMem.lean`): the `EState`, the three workspaces with the sizes `BZ2_bzCompressInit` gives
them (`bzlib.c:177-179`), and nothing defined that the state does not define. The `Env` runs the
lifted callees.

`good` checks a run against `closeBlock`: `numZ` and `zbits`, `combinedCRC`, and `bsBuff` and
`bsLive`, which after the last block are 0 and minus the padding (`Drained`). `accounted` checks
what `Changed` says of the other bytes of the state, `arr1` and `arr2`.

The function has no stack object of its own. With exactly the 5312 bytes of `sendMTFValues` it
returns, and with one 16-byte step less it stops with `Stop.stack`.
-/

namespace Bzip2.Bridge.Fn.BZ2_compressBlock.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.BZ2_compressBlock
open Bzip2.Oracle.Stream.Compress (State)
open Bzip2.Oracle.Stream.Compress.Block (closeBlock)

/-! ## The states -/

/-- The state with the input `t` taken and the pending run flushed. -/
def fill (s : State) (t : String) : State := (s.copyInput t.toUTF8 0).2.flushRL

/-- A new stream of level 1 with the default work factor. -/
def start : State := { level := 1, workFactor := 30 }

def first : State := fill start "A"
def firstText : State := fill start "banana bandana"
/-- After a first block that was not the last: bits are pending. -/
def later : State := (firstText.compressBlock false).prepareNewBlock
def laterText : State := fill later "abracadabra"

#guard first.rl.block.size == 1 && firstText.rl.block.size == 14 && later.rl.block.size == 0
#guard later.blockNo == 2 && later.bits.bitLen != 0

/-! ## The memory -/

/-- Objects: 0 the stream, 1 the state, 2 `arr1`, 3 `arr2`, 4 `ftab`. -/
def layout : Layout where
  stream := ⟨0, 0⟩
  state := ⟨1, 0⟩
  arr1 := ⟨2, 0⟩
  arr2 := ⟨3, 0⟩
  ftab := ⟨4, 0⟩
  table := ⟨5, 0⟩
  free := "free"
  opaquePtr := .null
  verbosity := 0
  totalInLo := 0
  totalInHi := 0
  totalOutLo := 0
  totalOutHi := 0

/-- A 32-bit word. -/
def word (v : Nat) : List Byte := encode 32 (BitVec.ofNat 32 v)

/-- The bits pending at the call: at the first block `bsBuff` and `bsLive` are undefined
(`compress.c:622-627`). -/
def pending (s : State) : List (Nat × List Byte) :=
  if s.blockNo = 1 then [] else
    let w := s.bits
    let v := w.buf.data.toList.foldl (fun a b => a * 256 + b.toNat) 0 * 2 ^ w.nbits + w.acc.toNat
    [(640, word (v * 2 ^ (32 - w.bitLen))), (644, word w.bitLen)]

/-- The fields of the `EState` that the state defines, by offset. -/
def fields (s : State) : List (Nat × List Byte) :=
  [(0, encodePtr (.mem 0 0)), (8, word (modeCode s.mode)), (12, word 2),
    (24, encodePtr (.mem 2 0)), (32, encodePtr (.mem 3 0)), (40, encodePtr (.mem 4 0)),
    (56, encodePtr (.mem 2 0)), (64, encodePtr (.mem 3 0)), (72, encodePtr (.mem 2 0)),
    (88, word s.workFactor), (92, word (charCode s.rl.ch)), (96, word s.rl.len),
    (108, word s.rl.block.size),
    (112, word (Bzip2.Oracle.Compress.Blocks.nblockMax s.level)), (116, word 0),
    (120, word s.stateOutPos),
    (128, (List.range 256).map fun i => .val (if s.rl.inUse[i]! then 1 else 0)),
    (648, encode 32 s.rl.crc.toBitVec), (652, encode 32 s.combinedCRC.toBitVec), (656, word 0),
    (660, word s.blockNo), (664, word s.level)] ++ pending s

/-- `n` bytes of a new heap block, the first ones `a`. -/
def heap (n : Nat) (a : List (Nat × List Byte)) : Obj where
  bytes := a.foldl (fun b f => writeBytes b f.1 f.2) (Array.replicate n .undef)
  kind := .heap

/-- The memory that represents `s`, with no stream fields: the function reads none. -/
def mem (s : State) : Mem :=
  #[heap 80 [], heap 55768 (fields s), heap (4 * (100000 * s.level)) [],
    heap (capacity s.level) [(0, s.rl.block.data.toList.map fun b => .val b.toBitVec)],
    heap (4 * 65537) []]

/-! ## The callees -/

/-- An `Env` with the calls `call` and `stack` bytes of stack. -/
def env0 (stack : Nat) (call : String → List Val → M Val) : Env :=
  { glob := fun _ => .null, call := call, arb := fun _ => 0, stack := stack }

/-- Blocks for each call: more than any run here takes. -/
def fuel : Nat := 10 ^ 9

/-- The callees are the lifted functions. The blocks here are below 10000 bytes, so `BZ2_blockSort`
calls only `fallbackSort` (`blocksort.c:1044-1045`). -/
def env (stack : Nat) : Env :=
  let leaf := env0 stack fun _ _ => ub "no call"
  let bits := env0 stack fun f args =>
    if f = "bsW" then bsW.entry leaf fuel args else ub "no such function"
  let maps := env0 stack fun f args =>
    if f = "makeMaps_e" then makeMaps_e.entry leaf fuel args else ub "no such function"
  let sort := env0 stack fun f args =>
    if f = "fallbackSort" then fallbackSort.entry (fallbackSort.Example.env stack) fuel args
    else ub "no such function"
  env0 stack fun f args =>
    if f = "BZ2_blockSort" then BZ2_blockSort.entry sort fuel args
    else if f = "BZ2_bsInitWrite" then BZ2_bsInitWrite.entry leaf fuel args
    else if f = "bsPutUChar" then bsPutUChar.entry bits fuel args
    else if f = "bsPutUInt32" then bsPutUInt32.entry bits fuel args
    else if f = "bsW" then bsW.entry leaf fuel args
    else if f = "generateMTFValues" then generateMTFValues.entry maps fuel args
    else if f = "sendMTFValues" then
      sendMTFValues.entry (sendMTFValues.Example.env stack) fuel args
    else if f = "bsFinishWrite" then bsFinishWrite.entry leaf fuel args
    else ub "no such function"

/-- The memory after the call, or how it stops. -/
def run (stack : Nat) (s : State) (last : Bool) : Except Stop Mem :=
  match (entry (env stack) fuelBound (callArgs layout (if last then 1 else 0))).run (mem s) with
  | .ok (_, m') => .ok m'
  | .error e => .error e

/-- How the run stops, if it does. -/
def stop? (stack : Nat) (s : State) (last : Bool) : Option Stop :=
  match run stack s last with
  | .error e => some e
  | .ok _ => none

/-! ## The runs against the Oracle -/

/-- The unsigned value of the word at `o` of the state. -/
def num (m : Mem) (o : Nat) : Option Nat := decodeNat (readBytes m[1]!.bytes o 4)

/-- The run returns and leaves what `closeBlock` does. -/
def good (s : State) (last : Bool) : Bool :=
  match run 5312 s last with
  | .error _ => false
  | .ok m =>
    let c := closeBlock s.level s.workFactor s.blockNo s.combinedCRC s.bits s.rl last
    num m 116 == some c.zbits.size && num m 652 == some c.combinedCRC.toNat &&
    ((List.range c.zbits.size).all fun i =>
      m[3]!.bytes[s.rl.block.size + i]! == .val (c.zbits.get! i).toBitVec) &&
    (if last then
      let d := closeBlock s.level s.workFactor s.blockNo s.combinedCRC s.bits s.rl false
      let pad := 8 * c.zbits.size - (8 * d.zbits.size + d.bits.bitLen + 80)
      pad < 8 && num m 640 == some 0 && num m 644 == some ((2 ^ 32 - pad) % 2 ^ 32)
    else match num m 640, num m 644 with
      | some buff, some live =>
        let w := bsW.writer [] (BitVec.ofNat 32 buff) live
        w.buf.data.toList == c.bits.buf.data.toList && w.acc == c.bits.acc &&
          w.nbits == c.bits.nbits
      | _, _ => false)

/-- `stateWrites`, or for an empty block what `Untouched` lets change, as a test for the `EState`
at offset 0, with `nInUse` that of `blockSyms s`. -/
def written (s : State) (nInUse i : Nat) : Bool :=
  let within (d n : Nat) : Bool := d ≤ i && i < d + n
  if s.rl.block.size == 0 then within 80 8 || within 116 4 || within 640 8 else
    within 48 4 || within 80 8 || within 116 4 || within 124 4 ||
      (within 384 256 && s.rl.inUse[i - 384]!) || within 640 16 ||
      within 668 (4 + 4 * (nInUse + 2)) || within 1704 54064

/-- The run changes the state only where `Changed` says, and leaves there, in `arr1` and in
`arr2` before `zbits`, what it says. -/
def accounted (s : State) (last : Bool) : Bool :=
  match run 5312 s last with
  | .error _ => false
  | .ok m =>
    let m0 := mem s
    let a := m[1]!.bytes
    let a0 := m0[1]!.bytes
    let bw := Bzip2.Oracle.Compress.ExactBwt.bwt s.rl.block s.workFactor
    let map := (Bzip2.Oracle.Compress.Mtf.makeMaps s.rl.inUse).1
    let g := blockSyms s
    let syms := g.syms.toList.map UInt16.toNat
    let t := blockTables s
    let n := s.rl.block.size
    let e := s.rl.block
    let c := closeBlock s.level s.workFactor s.blockNo s.combinedCRC s.bits s.rl last
    ((List.range 55768).all fun i => written s g.nInUse i || a[i]! == a0[i]!) &&
    ((List.range n).all fun i => m[3]!.bytes[i]! == .val (e.get! i).toBitVec) &&
    (if n == 0 then
      m[2]!.bytes == m0[2]!.bytes && m[4]!.bytes == m0[4]!.bytes &&
        ((List.range (capacity s.level - c.zbits.size)).all fun i =>
          m[3]!.bytes[c.zbits.size + i]! == .undef)
    else
      let p := (List.range n).map fun i => (decodeNat (readBytes m[2]!.bytes (4 * i) 4)).getD n
      num m 648 == some (Bzip2.Oracle.Crc.finalise s.rl.crc).toNat &&
      num m 48 == some bw.2 &&
      num m 124 == some g.nInUse && num m 668 == some g.syms.size &&
      ((List.range 256).all fun x => !s.rl.inUse[x]! ||
        a[384 + x]! == .val (map[x]!).toBitVec) &&
      ((List.range (g.nInUse + 2)).all fun x =>
        num m (672 + 4 * x) == some (syms.count x)) &&
      ((List.range t.nGroups).all fun k => (List.range (g.nInUse + 2)).all fun v =>
        a[37708 + 258 * k + v]! == .val (BitVec.ofNat 8 ((t.len[k]!)[v]!)) &&
          num m (39256 + 1032 * k + 4 * v) == some ((t.code[k]!)[v]!)) &&
      ((List.range t.selector.size).all fun i =>
        a[1704 + i]! == .val (BitVec.ofNat 8 t.selector[i]!)) &&
      ((List.range g.syms.size).all fun i =>
        decodeNat (readBytes m[2]!.bytes (2 * i) 2) == some (g.syms[i]!).toNat) &&
      ((List.range n).all fun i => 2 * i < g.syms.size ||
        bw.1.get! i ==
          e.get! ((p[i]! + n - 1) % n)))

/-- The run adds objects, and all of them are dead (`Grown`). Those of `BZ2_blockSort` are among
them, so this checks `SortDead` for the blocks here. -/
def addsDead (s : State) (last : Bool) : Bool :=
  match run 5312 s last with
  | .error _ => false
  | .ok m =>
    let n := (mem s).size
    n < m.size && (List.range (m.size - n)).all fun i => !m[n + i]!.live

#guard addsDead first true
#guard addsDead firstText false
#guard addsDead laterText true

#guard accounted first true
#guard accounted firstText true
#guard accounted firstText false
#guard accounted start true
#guard accounted start false
#guard accounted laterText true
#guard accounted laterText false
#guard accounted later true
#guard accounted later false

-- The first block, the last of the stream or not.
#guard good first true
#guard good first false
#guard good firstText true
#guard good firstText false
-- The first block, empty: the header, and the trailer if it is the last.
#guard good start true
#guard good start false
-- A later block.
#guard good laterText true
#guard good laterText false
-- A later block, empty: nothing, or only the trailer.
#guard good later true
#guard good later false

/-! ## The stack bound is tight -/

/-- The caller's memory has no stack object, so `env 5312` has exactly the room that
`BZ2_compressBlock_stack` asks. -/
theorem room_exact (s : State) :
    StackRoom (env 5312) (mem s) 5312 ∧ Mem.stackUse (mem s) + 5312 = (env 5312).stack := by
  have h : Mem.stackUse (mem s) = 0 := by
    simp [Mem.stackUse, Mem.stackSize, mem, heap, List.range_succ]
  constructor
  · unfold StackRoom
    rw [h]
    decide
  · rw [h]
    rfl

-- With that room the runs above return. With 16 bytes less the run stops in `sendMTFValues`.
#guard stop? 5312 first true == none
#guard stop? 5296 first true == some .stack

end Bzip2.Bridge.Fn.BZ2_compressBlock.Example
