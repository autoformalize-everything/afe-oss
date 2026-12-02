import Bzip2.Oracle.Crc
import Bzip2.Oracle.Decompress.Block
import Bzip2.Oracle.Decompress.Huffman
import Bzip2.Oracle.Stream.Decompress.Machine

/-!
# Oracle: the resumable decompressor's parser

`run` is `BZ2_decompress` (`decompress.c:106-647`): it reads a stream's header, blocks and
trailer from the input of one call and stops where the input runs out, to go on from there on the
next call. The C function is a `switch` on `s->state` whose cases are the uses of `GET_BITS`
(`decompress.c:43-65`); `arm` is that `switch`, a function of the label to the label to go on at,
and `go` the fall-through from one case to the next. The state and the reader are
`Bzip2.Oracle.Stream.Decompress.Machine`. Each arm reads like the lines of C it follows,
checks included, in the same order: libbz2 returns `BZ_DATA_ERROR` as soon as the bits it has
read are wrong, before it asks for more, and the consumed count shows that.

What is settled here, beyond the C code's own order:
* The stream header `BZh` and the level (`decompress.c:197-209`): any other byte, or a level
  byte outside `1` to `9`, is `BZ_DATA_ERROR_MAGIC` at once; so `BX` is an error after two
  bytes. The block arrays are allocated right after the level byte (`decompress.c:211-220`),
  small mode's two before either is checked, and `BZ_MEM_ERROR` follows with the byte consumed.
* A byte is read where a block or the end of the stream starts (`decompress.c:222-225`): `0x17`
  leads to the end-of-stream magic, `0x31` to a block magic (`decompress.c:226-235`), anything
  else is `BZ_DATA_ERROR`.
* The header checks are `origPtr` against `10 + 100000 * level` (`decompress.c:263-264`), an empty
  symbol map (`decompress.c:283`), the number of tables (`decompress.c:288`), of selectors
  (`decompress.c:290`), a selector beyond the tables (`decompress.c:297`) and a code length outside
  `1` to `20` (`decompress.c:327`), each where the C code makes it. More than 18002 selectors
  are read and dropped (`decompress.c:299-306`).
* The decoding tables of a group are made when its last length is read, not after the last
  group's (`decompress.c:337-353`): reading takes no input, so the order cannot be seen.
* The symbols (`decompress.c:355-492`): the first symbol, and the one after each run or other
  symbol, is read by `GET_MTF_VAL` (`decompress.c:74-102`), whose first bits are `zn = minLen`
  and then one at a time. A new selector is taken when the group's 50 symbols are used up, and
  none left is `BZ_DATA_ERROR` before any bit is read (`decompress.c:78-79`). A run is
  checked against `nblockMAX` before each of its bytes is stored (`decompress.c:410`, `417`),
  which fails exactly when `nblock` plus its length is more than `nblockMAX`; a single byte is
  checked against the same (`decompress.c:427`), and `N` against 2 million (`decompress.c:396`).
* At the end-of-block symbol the checks of `decompress.c:497-522` run, and the block is set up
  for output (`decompress.c:524-584`): the links of the inverse transform, the first byte of the
  walk. The call returns with the block (`Ret.block`), which `Decompress.step` writes out
  before it asks the parser for more.
* After the last byte of the combined CRC the call returns `BZ_STREAM_END` (`decompress.c:611-612`);
  comparing the CRCs is the caller's (`bzlib.c:843-849`).

Choices: a fall-through of C is a function returning the next label (`M Pc`), with `go` as the
loop. `go` has a fuel, one pass per arm: every arm reads at least one bit, so a call takes
at most as many passes as the bits it can read, `bsLive` plus 8 per input byte, and one more
to stop; running out of fuel does not happen, and would only end the call with `BZ_OK`.
The state's big arrays are only touched through `modify`, so that Lean updates them in place.
-/

namespace Bzip2.Oracle.Stream.Decompress.Parser

open Bzip2.Oracle Bzip2.Oracle.Decompress.Block Bzip2.Oracle.Decompress.Huffman
  Bzip2.Oracle.Stream.Decompress.Machine

/-- `BZ_MAX_SELECTORS`: the selectors that are kept (`bzlib_private.h:125`). -/
def maxSelectors : Nat := 18002

/-- `BZ_G_SIZE`: the symbols coded with one selector (`bzlib_private.h:122`). -/
def groupSize : Nat := 50

/-- `GET_UCHAR(label, uc)` and the test `if (uc != want) RETURN(err)` that follows it
(`decompress.c:197-208`, `222-235`, `590-599`); the label to go on at. -/
def expect (label : Pc) (want : UInt32) (err : Ret) (next : Pc) : M Pc := do
  let uc ← getBits label 8
  if uc != want then stop err else pure next

/-- The block size byte and the allocation of the block arrays (`decompress.c:206-220`). -/
def levelByte : M Pc := do
  let v ← getBits .magic4 8
  -- `BZ_HDR_0` is `'0'` (`bzlib_private.h:111`)
  if v < 0x31 || v > 0x39 then stop .dataErrorMagic
  modify fun m => { m with blockSize100k := v.toNat - 0x30 }
  if (← gets (·.small)) then
    -- both arrays are allocated before either is checked (`decompress.c:212-216`)
    let ok ← modifyGet fun m =>
      let (ok16, a) := match m.alloc.take with
        | some a => (true, a)
        | none => (false, m.alloc.afterFailure)
      let (ok4, a) := match a.take with
        | some a => (true, a)
        | none => (false, a.afterFailure)
      (ok16 && ok4, { m with alloc := a, hasLl16 := ok16, hasLl4 := ok4 })
    if !ok then stop .memError
  else
    let ok ← modifyGet fun m =>
      match m.alloc.take with
      | some a => (true, { m with alloc := a, hasTt := true })
      | none => (false, { m with alloc := m.alloc.afterFailure, hasTt := false })
    if !ok then stop .memError
  pure .blkhdr1

/-- `GET_UCHAR(label, uc)` shifted into the block CRC (`decompress.c:242-249`). -/
def blockCrcByte (label next : Pc) : M Pc := do
  let uc ← getBits label 8
  modify fun m => { m with storedBlockCRC := (m.storedBlockCRC <<< 8) ||| uc }
  pure next

/-- `GET_UCHAR(label, uc)` shifted into `origPtr` (`decompress.c:254-259`). -/
def origPtrByte (label : Pc) : M Unit := do
  let uc ← getBits label 8
  modify fun m => { m with origPtr := m.origPtr * 256 + uc.toNat }

/-- `GET_UCHAR(label, uc)` shifted into the stored combined CRC (`decompress.c:602-609`). -/
def combinedCrcByte (label : Pc) : M Unit := do
  let uc ← getBits label 8
  modify fun m => { m with storedCombinedCRC := (m.storedCombinedCRC <<< 8) ||| uc }

/-- The first `i' ≥ i` with `inUse16[i']`, or 16: where the loops of `decompress.c:276-281`
read next. -/
def firstSet (inUse16 : Array Bool) (i : Nat) : Nat :=
  if i < 16 then (if inUse16[i]! then i else firstSet inUse16 (i + 1)) else 16
termination_by 16 - i

/-- After the symbol map is read: `nInUse == 0` is `BZ_DATA_ERROR` (`decompress.c:282-284`). -/
def mapDone : M Pc := do
  if (← gets (·.usedBytes.isEmpty)) then stop .dataError else pure .selector1

/-- The selectors with their move-to-front code undone (`decompress.c:308-320`). -/
def undoMtf (nGroups : Nat) (selectorMtf : Array Nat) : Array Nat := Id.run do
  let mut pos := Array.range nGroups
  let mut selector : Array Nat := Array.emptyWithCapacity selectorMtf.size
  for v in selectorMtf do
    let tmp := pos[v]!
    for k in [0:v] do
      pos := pos.set! (v - k) pos[v - k - 1]!
    pos := pos.set! 0 tmp
    selector := selector.push tmp
  return selector

/-- After the last selector (`decompress.c:305-320`): at most `BZ_MAX_SELECTORS` are kept, their
code undone; the tables follow. -/
def selectorsDone : M Pc := do
  modify fun m =>
    { m with
      nSelectors := min m.nSelectors maxSelectors, t := 0, tables := #[],
      selector := undoMtf m.nGroups m.selectorMtf }
  pure .coding1

/-- `if (curr < 1 || curr > 20) RETURN(BZ_DATA_ERROR)` and then the next bit
(`decompress.c:326-328`). -/
def codingCheck : M Pc := do
  let curr ← gets (·.curr)
  if curr < 1 || curr > longestCode then stop .dataError else pure .coding2

/-- Moves entry `k` of the move-to-front list to the front: entries `0 ..< k` shift up by one
(`decompress.c:427-487`). -/
def shiftUp (m : ByteArray) : Nat → ByteArray
  | 0 => m
  | k + 1 => shiftUp (m.set! (k + 1) (m.get! k)) k

/-- The list with entry `k` moved to the front, and that entry. -/
def moveToFront (m : ByteArray) (k : Nat) : UInt8 × ByteArray :=
  let b := m.get! k
  (b, (shiftUp m k).set! 0 b)

/-- Appends `n` copies of `b` to `tt` (`decompress.c:408-421`). -/
def pushRun (tt : Array UInt32) (b : UInt32) : Nat → Array UInt32
  | 0 => tt
  | n + 1 => pushRun (tt.push b) b n

/-- The head of `GET_MTF_VAL` (`decompress.c:76-88`): when the group is used up, the next
selector's table is taken, and none left is `BZ_DATA_ERROR`; then one symbol of the group is
taken and `zn` is the shortest code length. -/
def symHead : M Unit := do
  if (← gets (·.groupPos)) == 0 then
    if (← test fun m => m.groupsUsed ≥ m.nSelectors) then stop .dataError
    modify fun m =>
      { m with
        groupsUsed := m.groupsUsed + 1, groupPos := groupSize,
        gSel := m.selector[m.groupsUsed]! }
  modify fun m => { m with groupPos := m.groupPos - 1, zn := m.tables[m.gSel]!.minLen }

/-- The tail of `decompress.c:354-379`, once all the tables are read: the state of the symbol
loop, and the head of the first `GET_MTF_VAL`. -/
def startSymbols : M Pc := do
  modify fun m =>
    { m with
      nblockMAX := 100000 * m.blockSize100k, groupsUsed := 0, groupPos := 0,
      unzftab := Array.replicate 256 0, mtf := ByteArray.mk ((Array.range 256).map Nat.toUInt8),
      tt := Array.emptyWithCapacity (100000 * m.blockSize100k) }
  symHead
  pure .mtf1

/-- The end-of-block symbol: the checks and the set-up of `decompress.c:494-584`. The call
returns `BZ_OK` with the block, which is to be written out. -/
def finishBlock : M Pc := do
  let (nblock, origPtr) ← gets fun m => (m.tt.size, m.origPtr)
  if origPtr ≥ nblock then stop .dataError
  match cftab (← gets (·.unzftab)) nblock with
  | .error _ => stop .dataError
  | .ok c =>
    let tt ← modifyGet fun m => (m.tt, { m with tt := #[] })
    let tt := links tt c
    let randomised ← gets (·.blockRandomised)
    let w : Walk := { tPos := (tt[origPtr]! >>> 8).toNat, used := 0, rand := Rand.init }
    let (k0, w) := w.next tt randomised
    let storedCrc ← gets (·.storedBlockCRC)
    stop (.block
      { tt, randomised, nblock, walk := w, k0, stateOutLen := 0, stateOutCh := 0,
        crc := Crc.init, storedCrc })

/-- A run of `es + 1` copies of the front byte has been read: `decompress.c:404-423`. -/
def runEnd : M Unit := do
  let (es, nblock, nblockMAX, uc) ← gets fun m =>
    ((m.es + 1).toNat, m.tt.size, m.nblockMAX, m.usedBytes[(m.mtf.get! 0).toNat]!)
  if nblock + es > nblockMAX then stop .dataError
  modify fun m =>
    { m with
      unzftab := m.unzftab.modify uc.toNat (· + es.toUInt32),
      tt := pushRun m.tt uc.toUInt32 es }

/-- One symbol read is a byte of the move-to-front list: `decompress.c:427-487`. -/
def byteSym : M Pc := do
  let (nblock, nblockMAX) ← gets fun m => (m.tt.size, m.nblockMAX)
  if nblock ≥ nblockMAX then stop .dataError
  modify fun m =>
    let (i, mtf) := moveToFront m.mtf (m.nextSym - 1)
    let uc := m.usedBytes[i.toNat]!
    { m with mtf, unzftab := m.unzftab.modify uc.toNat (· + 1), tt := m.tt.push uc.toUInt32 }
  symHead
  pure .mtf5

/-- The first RUNA or RUNB of a run, or the next: `decompress.c:389-400`. -/
def runDigit : M Pc := do
  if (← test fun m => m.N ≥ 2 * 1024 * 1024) then stop .dataError
  modify fun m => { m with es := m.es + ((m.nextSym + 1) * m.N : Nat), N := m.N * 2 }
  symHead
  pure .mtf3

/-- The top of the `while (True)` over the symbols (`decompress.c:381-427`), with `nextSym`
read. -/
def topOfLoop : M Pc := do
  let (sym, eob) ← gets fun m => (m.nextSym, m.usedBytes.size + 1)
  if sym == eob then finishBlock
  else if sym < 2 then
    modify fun m => { m with es := -1, N := 1 }
    runDigit
  else byteSym

/-- A symbol has been decoded at the use of `GET_MTF_VAL` whose second label is `label2`
(`decompress.c:98-101`): after the first symbol and after a byte (`mtf2`, `mtf6`) the loop goes
on; after a symbol following RUNA or RUNB (`mtf4`) the run goes on or ends. -/
def afterSym (label2 : Pc) (sym : Nat) : M Pc := do
  modify fun m => { m with nextSym := sym }
  if label2 == .mtf4 then
    if sym < 2 then runDigit
    else
      runEnd
      topOfLoop
  else topOfLoop

/-- The loop of `GET_MTF_VAL` after the first bits (`decompress.c:90-101`): too long a code is
`BZ_DATA_ERROR`; a code that is at most the limit of its length is the symbol, else one more bit
is read, at `label2`. -/
def lookup (label2 : Pc) : M Pc := do
  let (zn, zvec, t) ← gets fun m => (m.zn, (m.zvec : Int), m.tables[m.gSel]!)
  if zn > longestCode then stop .dataError
  else if zvec ≤ t.limit[zn]! then
    let idx := zvec - t.base[zn]!
    if idx < 0 || idx ≥ maxAlphaSize then stop .dataError
    else afterSym label2 t.perm[idx.toNat]!
  else
    modify fun m => { m with zn := m.zn + 1 }
    pure label2

/-- `GET_BITS(label1, zvec, zn)` of `GET_MTF_VAL`: the first `zn` bits of a symbol
(`decompress.c:89`). -/
def symBits (label1 label2 : Pc) : M Pc := do
  let v ← getBits label1 (← gets (·.zn))
  modify fun m => { m with zvec := v.toNat }
  lookup label2

/-- `GET_BIT(label2, zj)` of `GET_MTF_VAL`: one more bit of a symbol (`decompress.c:95-96`). -/
def symBit (label2 : Pc) : M Pc := do
  let zj ← getBits label2 1
  modify fun m => { m with zvec := m.zvec * 2 + zj.toNat }
  lookup label2

/-- The lengths of a group are all read: its decoding tables (`decompress.c:338-353`); then the
next group, or the symbols. -/
def groupDone : M Pc := do
  modify fun m =>
    let minLen := m.row.foldl (fun a l => min a l.toNat) 32
    let maxLen := m.row.foldl (fun a l => max a l.toNat) 0
    { m with
      tables := m.tables.push (createDecodeTables m.row minLen maxLen), row := #[], t := m.t + 1 }
  if (← test fun m => m.t < m.nGroups) then pure .coding1 else startSymbols

/-- `BZ2_decompress`'s `switch` (`decompress.c:195`): the code of the label `pc`, up to the
next label. -/
def arm : Pc → M Pc
  | .magic1 => expect .magic1 0x42 .dataErrorMagic .magic2
  | .magic2 => expect .magic2 0x5a .dataErrorMagic .magic3
  | .magic3 => expect .magic3 0x68 .dataErrorMagic .magic4
  | .magic4 => levelByte
  | .blkhdr1 => do
    let uc ← getBits .blkhdr1 8
    if uc == 0x17 then pure .endhdr2
    else if uc != 0x31 then stop .dataError
    else pure .blkhdr2
  | .blkhdr2 => expect .blkhdr2 0x41 .dataError .blkhdr3
  | .blkhdr3 => expect .blkhdr3 0x59 .dataError .blkhdr4
  | .blkhdr4 => expect .blkhdr4 0x26 .dataError .blkhdr5
  | .blkhdr5 => expect .blkhdr5 0x53 .dataError .blkhdr6
  | .blkhdr6 => do
    let next ← expect .blkhdr6 0x59 .dataError .bcrc1
    modify fun m => { m with storedBlockCRC := 0 }
    pure next
  | .bcrc1 => blockCrcByte .bcrc1 .bcrc2
  | .bcrc2 => blockCrcByte .bcrc2 .bcrc3
  | .bcrc3 => blockCrcByte .bcrc3 .bcrc4
  | .bcrc4 => blockCrcByte .bcrc4 .randbit
  | .randbit => do
    let b ← getBits .randbit 1
    modify fun m => { m with blockRandomised := b == 1, origPtr := 0 }
    pure .origptr1
  | .origptr1 => do origPtrByte .origptr1; pure .origptr2
  | .origptr2 => do origPtrByte .origptr2; pure .origptr3
  | .origptr3 => do
    origPtrByte .origptr3
    if (← test fun m => m.origPtr > 10 + 100000 * m.blockSize100k) then stop .dataError
    modify fun m => { m with i := 0 }
    pure .mapping1
  | .mapping1 => do
    let uc ← getBits .mapping1 1
    modify fun m => { m with inUse16 := m.inUse16.set! m.i (uc == 1), i := m.i + 1 }
    if (← test fun m => m.i < 16) then pure .mapping1
    else
      modify fun m => { m with usedBytes := #[], i := firstSet m.inUse16 0, j := 0 }
      if (← test fun m => m.i < 16) then pure .mapping2 else mapDone
  | .mapping2 => do
    let uc ← getBits .mapping2 1
    modify fun m =>
      let usedBytes := if uc == 1 then m.usedBytes.push (m.i * 16 + m.j).toUInt8 else m.usedBytes
      if m.j + 1 == 16 then { m with usedBytes, i := firstSet m.inUse16 (m.i + 1), j := 0 }
      else { m with usedBytes, j := m.j + 1 }
    if (← test fun m => m.i < 16) then pure .mapping2 else mapDone
  | .selector1 => do
    let v ← getBits .selector1 3
    if v < 2 || v > 6 then stop .dataError
    modify fun m => { m with nGroups := v.toNat }
    pure .selector2
  | .selector2 => do
    let v ← getBits .selector2 15
    if v < 1 then stop .dataError
    modify fun m => { m with nSelectors := v.toNat, i := 0, j := 0, selectorMtf := #[] }
    pure .selector3
  | .selector3 => do
    let uc ← getBits .selector3 1
    if uc == 0 then
      modify fun m =>
        { m with
          i := m.i + 1, j := 0,
          selectorMtf := if m.i < maxSelectors then m.selectorMtf.push m.j else m.selectorMtf }
      if (← test fun m => m.i < m.nSelectors) then pure .selector3 else selectorsDone
    else
      modify fun m => { m with j := m.j + 1 }
      if (← test fun m => m.j ≥ m.nGroups) then stop .dataError
      pure .selector3
  | .coding1 => do
    let curr ← getBits .coding1 5
    modify fun m => { m with curr := curr.toNat, i := 0, row := #[] }
    codingCheck
  | .coding2 => do
    let uc ← getBits .coding2 1
    if uc == 0 then
      modify fun m => { m with row := m.row.push m.curr.toUInt8, i := m.i + 1 }
      if (← test fun m => m.i < m.usedBytes.size + 2) then codingCheck else groupDone
    else pure .coding3
  | .coding3 => do
    let uc ← getBits .coding3 1
    modify fun m => { m with curr := if uc == 0 then m.curr + 1 else m.curr - 1 }
    codingCheck
  | .mtf1 => symBits .mtf1 .mtf2
  | .mtf2 => symBit .mtf2
  | .mtf3 => symBits .mtf3 .mtf4
  | .mtf4 => symBit .mtf4
  | .mtf5 => symBits .mtf5 .mtf6
  | .mtf6 => symBit .mtf6
  | .endhdr2 => expect .endhdr2 0x72 .dataError .endhdr3
  | .endhdr3 => expect .endhdr3 0x45 .dataError .endhdr4
  | .endhdr4 => expect .endhdr4 0x38 .dataError .endhdr5
  | .endhdr5 => expect .endhdr5 0x50 .dataError .endhdr6
  | .endhdr6 => do
    let next ← expect .endhdr6 0x90 .dataError .ccrc1
    modify fun m => { m with storedCombinedCRC := 0 }
    pure next
  | .ccrc1 => do combinedCrcByte .ccrc1; pure .ccrc2
  | .ccrc2 => do combinedCrcByte .ccrc2; pure .ccrc3
  | .ccrc3 => do combinedCrcByte .ccrc3; pure .ccrc4
  | .ccrc4 => do combinedCrcByte .ccrc4; stop .streamEnd

/-- The arms from the label `pc` on, each into the next, for at most `fuel` arms. -/
def go : Nat → Pc → M Unit
  | 0, _ => stop .needInput
  | fuel + 1, pc => do
    let next ← arm pc
    go fuel next

/-- `BZ2_decompress` (`decompress.c:106-647`) on a state whose `inp` is the call's input and
`pos` is 0: how the call ends, and the state it leaves. -/
def run (m : State) : Ret × State :=
  let fuel := m.bsLive + 8 * (m.inp.size - m.pos) + 2
  let pc := m.pc
  let (r, m) := (go fuel pc).run.run m
  match r with
  | .error ret => (ret, m)
  | .ok _ => (.needInput, m)

end Bzip2.Oracle.Stream.Decompress.Parser
