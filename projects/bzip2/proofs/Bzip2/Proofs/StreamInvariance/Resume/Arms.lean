import Bzip2.Proofs.StreamInvariance.Resume.Sim

/-!
# Stream invariance: an arm is a read, then code that does not read

Every arm of `Parser.arm` (a case of the `switch` of `BZ2_decompress`, `decompress.c:195`)
starts with one `GET_BITS` (`decompress.c:43-65`) at its own label, of `nb pc m` bits, and goes
on with code that neither reads input nor touches the bit buffer: `cont pc`, the rest of the arm,
copied from `Bzip2.Oracle.Stream.Decompress.Parser`. `run_arm` says that the arm is the read
followed by `cont`. Everything about input and the cutting of it is then about `getBits`
alone (`run_getBits`, and `fill`, the loop that takes bytes).
-/

namespace Bzip2.Proofs.StreamInvariance.Resume.Arms

open Bzip2.Oracle Bzip2.Oracle.Stream.Decompress Bzip2.Oracle.Stream.Decompress.Machine
  Bzip2.Oracle.Stream.Decompress.Parser Bzip2.Proofs.StreamInvariance.Resume.Sim

/-- The number of bits the arm of `pc` reads first: `zn` for the first bits of a symbol, else
what its `GET_BITS` asks for. -/
def nb : Pc → State → Nat
  | .mtf1 | .mtf3 | .mtf5 => fun m => m.zn
  | .randbit | .mapping1 | .mapping2 | .selector3 | .coding2 | .coding3 | .mtf2 | .mtf4
  | .mtf6 => fun _ => 1
  | .selector1 => fun _ => 3
  | .selector2 => fun _ => 15
  | .coding1 => fun _ => 5
  | _ => fun _ => 8

/-- The test of `expect` once its byte is read. -/
def expectK (want : UInt32) (err : Ret) (next : Pc) (uc : UInt32) : M Pc :=
  if uc != want then stop err else pure next

/-- The arm of `pc` after its first read, of the value `v`: the code of `Parser.arm` after its
`getBits`. -/
def cont : Pc → UInt32 → M Pc
  | .magic1 => expectK 0x42 .dataErrorMagic .magic2
  | .magic2 => expectK 0x5a .dataErrorMagic .magic3
  | .magic3 => expectK 0x68 .dataErrorMagic .magic4
  | .magic4 => fun v => do
    if v < 0x31 || v > 0x39 then stop .dataErrorMagic
    modify fun m => { m with blockSize100k := v.toNat - 0x30 }
    if (← gets (·.small)) then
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
  | .blkhdr1 => fun uc =>
    if uc == 0x17 then pure .endhdr2
    else if uc != 0x31 then stop .dataError
    else pure .blkhdr2
  | .blkhdr2 => expectK 0x41 .dataError .blkhdr3
  | .blkhdr3 => expectK 0x59 .dataError .blkhdr4
  | .blkhdr4 => expectK 0x26 .dataError .blkhdr5
  | .blkhdr5 => expectK 0x53 .dataError .blkhdr6
  | .blkhdr6 => fun uc => do
    let next ← expectK 0x59 .dataError .bcrc1 uc
    modify fun m => { m with storedBlockCRC := 0 }
    pure next
  | .bcrc1 => fun uc => do
    modify fun m => { m with storedBlockCRC := (m.storedBlockCRC <<< 8) ||| uc }
    pure .bcrc2
  | .bcrc2 => fun uc => do
    modify fun m => { m with storedBlockCRC := (m.storedBlockCRC <<< 8) ||| uc }
    pure .bcrc3
  | .bcrc3 => fun uc => do
    modify fun m => { m with storedBlockCRC := (m.storedBlockCRC <<< 8) ||| uc }
    pure .bcrc4
  | .bcrc4 => fun uc => do
    modify fun m => { m with storedBlockCRC := (m.storedBlockCRC <<< 8) ||| uc }
    pure .randbit
  | .randbit => fun b => do
    modify fun m => { m with blockRandomised := b == 1, origPtr := 0 }
    pure .origptr1
  | .origptr1 => fun uc => do
    modify fun m => { m with origPtr := m.origPtr * 256 + uc.toNat }
    pure .origptr2
  | .origptr2 => fun uc => do
    modify fun m => { m with origPtr := m.origPtr * 256 + uc.toNat }
    pure .origptr3
  | .origptr3 => fun uc => do
    modify fun m => { m with origPtr := m.origPtr * 256 + uc.toNat }
    if (← test fun m => m.origPtr > 10 + 100000 * m.blockSize100k) then stop .dataError
    modify fun m => { m with i := 0 }
    pure .mapping1
  | .mapping1 => fun uc => do
    modify fun m => { m with inUse16 := m.inUse16.set! m.i (uc == 1), i := m.i + 1 }
    if (← test fun m => m.i < 16) then pure .mapping1
    else
      modify fun m => { m with usedBytes := #[], i := firstSet m.inUse16 0, j := 0 }
      if (← test fun m => m.i < 16) then pure .mapping2 else mapDone
  | .mapping2 => fun uc => do
    modify fun m =>
      let usedBytes := if uc == 1 then m.usedBytes.push (m.i * 16 + m.j).toUInt8 else m.usedBytes
      if m.j + 1 == 16 then { m with usedBytes, i := firstSet m.inUse16 (m.i + 1), j := 0 }
      else { m with usedBytes, j := m.j + 1 }
    if (← test fun m => m.i < 16) then pure .mapping2 else mapDone
  | .selector1 => fun v => do
    if v < 2 || v > 6 then stop .dataError
    modify fun m => { m with nGroups := v.toNat }
    pure .selector2
  | .selector2 => fun v => do
    if v < 1 then stop .dataError
    modify fun m => { m with nSelectors := v.toNat, i := 0, j := 0, selectorMtf := #[] }
    pure .selector3
  | .selector3 => fun uc => do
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
  | .coding1 => fun curr => do
    modify fun m => { m with curr := curr.toNat, i := 0, row := #[] }
    codingCheck
  | .coding2 => fun uc => do
    if uc == 0 then
      modify fun m => { m with row := m.row.push m.curr.toUInt8, i := m.i + 1 }
      if (← test fun m => m.i < m.usedBytes.size + 2) then codingCheck else groupDone
    else pure .coding3
  | .coding3 => fun uc => do
    modify fun m => { m with curr := if uc == 0 then m.curr + 1 else m.curr - 1 }
    codingCheck
  | .mtf1 => fun v => do
    modify fun m => { m with zvec := v.toNat }
    lookup .mtf2
  | .mtf2 => fun zj => do
    modify fun m => { m with zvec := m.zvec * 2 + zj.toNat }
    lookup .mtf2
  | .mtf3 => fun v => do
    modify fun m => { m with zvec := v.toNat }
    lookup .mtf4
  | .mtf4 => fun zj => do
    modify fun m => { m with zvec := m.zvec * 2 + zj.toNat }
    lookup .mtf4
  | .mtf5 => fun v => do
    modify fun m => { m with zvec := v.toNat }
    lookup .mtf6
  | .mtf6 => fun zj => do
    modify fun m => { m with zvec := m.zvec * 2 + zj.toNat }
    lookup .mtf6
  | .endhdr2 => expectK 0x72 .dataError .endhdr3
  | .endhdr3 => expectK 0x45 .dataError .endhdr4
  | .endhdr4 => expectK 0x38 .dataError .endhdr5
  | .endhdr5 => expectK 0x50 .dataError .endhdr6
  | .endhdr6 => fun uc => do
    let next ← expectK 0x90 .dataError .ccrc1 uc
    modify fun m => { m with storedCombinedCRC := 0 }
    pure next
  | .ccrc1 => fun uc => do
    modify fun m => { m with storedCombinedCRC := (m.storedCombinedCRC <<< 8) ||| uc }
    pure .ccrc2
  | .ccrc2 => fun uc => do
    modify fun m => { m with storedCombinedCRC := (m.storedCombinedCRC <<< 8) ||| uc }
    pure .ccrc3
  | .ccrc3 => fun uc => do
    modify fun m => { m with storedCombinedCRC := (m.storedCombinedCRC <<< 8) ||| uc }
    pure .ccrc4
  | .ccrc4 => fun uc => do
    modify fun m => { m with storedCombinedCRC := (m.storedCombinedCRC <<< 8) ||| uc }
    stop .streamEnd

/-- An arm is its first read, then `cont`. -/
theorem run_arm (pc : Pc) (m : State) :
    (arm pc).run.run m = (getBits pc (nb pc m) >>= cont pc).run.run m := by
  cases pc <;>
    first
    | rfl
    | (simp only [arm, expect, origPtrByte, combinedCrcByte, bind_assoc]; rfl)

end Bzip2.Proofs.StreamInvariance.Resume.Arms
