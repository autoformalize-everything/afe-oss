import Bzip2.Oracle.Stream
import Bzip2.Oracle.Decompress.Huffman
import Bzip2.Oracle.Stream.Decompress.Output

/-!
# Oracle: the resumable decompressor's parsing state

`BZ2_decompress` (`decompress.c:106-647`) reads a stream's headers, tables and symbols through
the macro `GET_BITS` (`decompress.c:43-65`), which can run out of input at any of its uses. The
C function is one `switch` on `s->state`, whose cases are the macro's uses, so that a later call
resumes at the use that ran out. This module is the state such a function has to keep (`State`:
`DState` and the save area `save_*`, `bzlib_private.h:345-438`, with the variables it keeps
between labels), the labels (`Pc`), the ways a call of it ends (`Ret`), and `getBits`, the macro.
The labels' code is `Bzip2.Oracle.Stream.Decompress.Parser`.

What is settled here:
* `GET_BITS` sets the state to its label first (`decompress.c:44`), so a call that runs out of
  input resumes there. It reads input only when fewer bits are live than it needs, and then a
  byte at a time (`decompress.c:46-62`); the bytes it has taken when the input runs out stay in
  the bit buffer and count as consumed (`avail_in`, `next_in`, `decompress.c:54-62`). So how
  much a call consumes depends on where the decoder is when the input ends, and not on how the
  headers are cut up into reads: `getBits` is exactly the macro, on the same `UInt32` buffer.
  After a read fewer than 8 bits are live, and no read needs more than 20 (`decompress.c:91`,
  `327`), so the buffer never overflows.
* The state is only exact between calls that end in `Ret.needInput`, `Ret.block` and
  `Ret.streamEnd`. After an error libbz2 goes on from wherever it was, with undefined behaviour
  (`docs/upstream-bugs/stream-vm-call-after-error.md`): the caller (`Decompress.step`) does not
  call again.
* A call can allocate, at the block size byte (`decompress.c:211-220`), through the caller's
  allocator (`State.alloc`); which of the block arrays exist is `hasTt`, `hasLl16`, `hasLl4`
  (`s->tt`, `s->ll16`, `s->ll4`: not `NULL`), as `BZ2_bzDecompressEnd` frees them
  (`bzlib.c:870-872`). Sizes are not modelled.

Choices: the C variables are the fields, under the C names (`nGroups`, `nSelectors`, `zn`,
`zvec`, ...). Where C keeps arrays that are filled while reading, the fields hold what has been
read so far (`usedBytes` is `seqToUnseq` up to `nInUse`; `row` is `len[t]` up to `i`;
`tables` holds the decoding tables of the groups whose lengths are complete). `groupsUsed` is
`groupNo + 1`, so that it is a `Nat`. `tt` is created empty with the capacity of the block when
its symbols start, and its size is `nblock`. The input of a call is a window of a buffer, the
fields `inp`, `pos` and `inEnd`, so that making it costs nothing whatever its length; the
machine is a state monad, so that the code reads like the C.
-/

namespace Bzip2.Oracle.Stream.Decompress.Machine

open Bzip2.Oracle.Decompress.Huffman (Tables)

/-- The labels of `BZ2_decompress`: the states `BZ_X_MAGIC_1` to `BZ_X_CCRC_4`
(`bzlib_private.h:294-334`), where a call resumes. `BZ_X_IDLE` and `BZ_X_OUTPUT` are not here:
they are the stages of `Decompress.step`. -/
inductive Pc where
  /-- The first byte of the stream header, `B`. -/
  | magic1
  /-- The second byte, `Z`. -/
  | magic2
  /-- The third byte, `h`. -/
  | magic3
  /-- The block size byte, `1` to `9`. -/
  | magic4
  /-- The first byte of a block magic or of the end-of-stream magic. -/
  | blkhdr1
  /-- The second byte of the block magic. -/
  | blkhdr2
  /-- The third byte of the block magic. -/
  | blkhdr3
  /-- The fourth byte of the block magic. -/
  | blkhdr4
  /-- The fifth byte of the block magic. -/
  | blkhdr5
  /-- The sixth byte of the block magic. -/
  | blkhdr6
  /-- The first byte of the block CRC. -/
  | bcrc1
  /-- The second byte of the block CRC. -/
  | bcrc2
  /-- The third byte of the block CRC. -/
  | bcrc3
  /-- The fourth byte of the block CRC. -/
  | bcrc4
  /-- The randomisation bit. -/
  | randbit
  /-- The first byte of `origPtr`. -/
  | origptr1
  /-- The second byte of `origPtr`. -/
  | origptr2
  /-- The third byte of `origPtr`. -/
  | origptr3
  /-- The bits of `inUse16`. -/
  | mapping1
  /-- The bits of `inUse`, of the 16 groups that are in use. -/
  | mapping2
  /-- The number of coding tables. -/
  | selector1
  /-- The number of selectors. -/
  | selector2
  /-- The bits of the selectors' unary codes. -/
  | selector3
  /-- The first code length of a table. -/
  | coding1
  /-- The first bit of a step of a code length. -/
  | coding2
  /-- The second bit of a step of a code length. -/
  | coding3
  /-- The first bits of the first symbol. -/
  | mtf1
  /-- A further bit of the first symbol. -/
  | mtf2
  /-- The first bits of a symbol after RUNA or RUNB. -/
  | mtf3
  /-- A further bit of a symbol after RUNA or RUNB. -/
  | mtf4
  /-- The first bits of a symbol after a symbol that is not RUNA or RUNB. -/
  | mtf5
  /-- A further bit of a symbol after a symbol that is not RUNA or RUNB. -/
  | mtf6
  /-- The second byte of the end-of-stream magic. -/
  | endhdr2
  /-- The third byte of the end-of-stream magic. -/
  | endhdr3
  /-- The fourth byte of the end-of-stream magic. -/
  | endhdr4
  /-- The fifth byte of the end-of-stream magic. -/
  | endhdr5
  /-- The sixth byte of the end-of-stream magic. -/
  | endhdr6
  /-- The first byte of the combined CRC. -/
  | ccrc1
  /-- The second byte of the combined CRC. -/
  | ccrc2
  /-- The third byte of the combined CRC. -/
  | ccrc3
  /-- The fourth byte of the combined CRC. -/
  | ccrc4
  deriving DecidableEq, Inhabited

/-- How a call of `BZ2_decompress` ends: its return value (`RETURN`, `decompress.c:40-41`), and for
`BZ_OK` whether it has decoded a block (`s->state` is `BZ_X_OUTPUT`, `decompress.c:527`, `584`). -/
inductive Ret where
  /-- `BZ_OK`: `GET_BITS` found no input left (`decompress.c:54`). -/
  | needInput
  /-- `BZ_OK` with a decoded block, ready to be written out. -/
  | block (o : Output.State)
  /-- `BZ_STREAM_END`: the combined CRC has been read (`decompress.c:611-612`). -/
  | streamEnd
  /-- `BZ_DATA_ERROR`. -/
  | dataError
  /-- `BZ_DATA_ERROR_MAGIC`. -/
  | dataErrorMagic
  /-- `BZ_MEM_ERROR`. -/
  | memError

/-- Everything `BZ2_decompress` keeps between calls, and the call it is in. -/
structure State where
  /-- The buffer the input of the call is in. Empty between calls. -/
  inp : ByteArray
  /-- Where in `inp` the next byte to take is: `next_in`, as an index. -/
  pos : Nat
  /-- Where in `inp` the input of the call ends: `next_in + avail_in`, as an index. -/
  inEnd : Nat
  /-- The caller's allocator, during the call (`bzalloc`, `bzfree`, `BZALLOC`,
  `bzlib_private.h:102`). -/
  alloc : Alloc
  /-- `s->state`: the label to resume at. -/
  pc : Pc
  /-- `s->bsBuff`: the bits taken from the input and not yet used are its low `bsLive` bits. -/
  bsBuff : UInt32
  /-- `s->bsLive`. -/
  bsLive : Nat
  /-- `s->smallDecompress`. -/
  small : Bool
  /-- `s->tt != NULL`. -/
  hasTt : Bool
  /-- `s->ll16 != NULL`. -/
  hasLl16 : Bool
  /-- `s->ll4 != NULL`. -/
  hasLl4 : Bool
  /-- `s->blockSize100k`, the stream's level. -/
  blockSize100k : Nat
  /-- `s->storedBlockCRC`. -/
  storedBlockCRC : UInt32
  /-- `s->storedCombinedCRC`. -/
  storedCombinedCRC : UInt32
  /-- `s->blockRandomised`. -/
  blockRandomised : Bool
  /-- `s->origPtr`. -/
  origPtr : Nat
  /-- The loop counter `i`, kept in `save_i`. -/
  i : Nat
  /-- The loop counter `j`, kept in `save_j`. -/
  j : Nat
  /-- The loop counter `t`, kept in `save_t`: the coding table being read. -/
  t : Nat
  /-- `s->inUse16`. -/
  inUse16 : Array Bool
  /-- The bytes in use, in increasing order: `s->seqToUnseq` up to `s->nInUse`. -/
  usedBytes : Array UInt8
  /-- `nGroups`: the number of coding tables. -/
  nGroups : Nat
  /-- `nSelectors`, capped at `BZ_MAX_SELECTORS` once all selectors are read. -/
  nSelectors : Nat
  /-- `curr`: the code length being adjusted. -/
  curr : Nat
  /-- `s->selectorMtf` up to `BZ_MAX_SELECTORS`. -/
  selectorMtf : Array Nat
  /-- `s->selector`. -/
  selector : Array Nat
  /-- `s->len[t]` up to `i`: the lengths of the table being read. -/
  row : Array UInt8
  /-- The decoding tables of the groups read so far (`limit`, `base`, `perm`, `minLens`). -/
  tables : Array Tables
  /-- `nblockMAX`. -/
  nblockMAX : Nat
  /-- `groupNo + 1`: the number of selectors taken up. -/
  groupsUsed : Nat
  /-- `groupPos`: symbols left of the current group. -/
  groupPos : Nat
  /-- `nextSym`. -/
  nextSym : Nat
  /-- `es`: the length of the run being read, less one. -/
  es : Int
  /-- `N`: the weight of the next RUNA or RUNB. -/
  N : Nat
  /-- `zn`: the length of the code being read. -/
  zn : Nat
  /-- `zvec`: the code being read. -/
  zvec : Nat
  /-- `gSel`: the table of the current group. -/
  gSel : Nat
  /-- The move-to-front list: entry `k` is the index into `usedBytes` that comes `k`-th
  (`mtfa`, `mtfbase`). -/
  mtf : ByteArray
  /-- `s->unzftab`: how often each byte occurs so far. -/
  unzftab : Array UInt32
  /-- The block's bytes so far, in transform order (`s->tt`, `s->ll16`); its size is `nblock`. -/
  tt : Array UInt32

/-- A decompressor state after `BZ2_bzDecompressInit` (`bzlib.c:508-525`): at the first byte, no
bits live, no block arrays. -/
def State.init (small : Bool) : State :=
  { inp := ByteArray.empty, pos := 0, inEnd := 0, alloc := {}, pc := .magic1, bsBuff := 0,
    bsLive := 0, small, hasTt := false, hasLl16 := false, hasLl4 := false, blockSize100k := 0,
    storedBlockCRC := 0, storedCombinedCRC := 0, blockRandomised := false, origPtr := 0, i := 0,
    j := 0, t := 0, inUse16 := Array.replicate 16 false, usedBytes := #[], nGroups := 0,
    nSelectors := 0, curr := 0, selectorMtf := #[], selector := #[], row := #[], tables := #[],
    nblockMAX := 0, groupsUsed := 0, groupPos := 0, nextSym := 0, es := 0, N := 0, zn := 0,
    zvec := 0, gSel := 0, mtf := ByteArray.empty, unzftab := #[], tt := #[] }

/-- The machine: the state, and the way the call ends as an exception, which is also how code
that reaches `RETURN` stops. -/
abbrev M := ExceptT Ret (StateM State)

/-- `RETURN(r)` (`decompress.c:40-41`). -/
def stop {α : Type} (r : Ret) : M α := throw r

/-- What `f` makes of the state. -/
@[inline] def gets {α : Type} (f : State → α) : M α := do pure (f (← get))

/-- Whether `p` holds of the state. -/
@[inline] def test (p : State → Prop) [DecidablePred p] : M Bool := gets fun m => decide (p m)

/-- The loop of `GET_BITS` before it takes bits: shifts bytes of the input into `bsBuff` while
fewer than `n` bits are live and input is left (`decompress.c:54-62`). -/
def fill (m : State) (n : Nat) : State :=
  if m.bsLive ≥ n ∨ m.inEnd ≤ m.pos then m
  else
    let byte := (m.inp.get! m.pos).toUInt32
    fill { m with bsBuff := (m.bsBuff <<< 8) ||| byte, bsLive := m.bsLive + 8, pos := m.pos + 1 } n
termination_by m.inEnd - m.pos
decreasing_by omega

/-- `GET_BITS(label, v, n)` (`decompress.c:43-65`): sets the state to `label`; returns the next
`n` bits, the first being the most significant, or ends the call with `BZ_OK` if the input has
run out first. -/
def getBits (label : Pc) (n : Nat) : M UInt32 := do
  let v? ← modifyGet fun m =>
    let m := fill { m with pc := label } n
    if m.bsLive ≥ n then
      (some ((m.bsBuff >>> (m.bsLive - n).toUInt32) &&& ((1 <<< n.toUInt32) - 1)),
        { m with bsLive := m.bsLive - n })
    else (none, m)
  match v? with
  | some v => pure v
  | none => stop .needInput

end Bzip2.Oracle.Stream.Decompress.Machine
