import Bzip2.Oracle.Crc
import Bzip2.Oracle.Decompress.Block

/-!
# Oracle: the resumable decompressor's output stage

`run` writes the bytes of a decoded block into the room one call has, and remembers where it
stopped. It is the part of `BZ2_bzDecompress` that runs in libbz2's `BZ_X_OUTPUT` state:
`unRLE_obuf_to_output_SMALL` (`bzlib.c:706-804`) and `unRLE_obuf_to_output_FAST`
(`bzlib.c:536-682`). Both walk the block's inverse BWT, undo the first run-length coding (four
equal bytes and a count byte, RLE1) and fill the CRC as they write. `Bzip2.Oracle.Decompress.Block`
does the same for a whole block at once, without a limit on the room; this module is that loop
with a limit, call for call.

What is settled here:
* One walk for both modes. The block lives in `tt` with the links of the inverse transform in
  its upper 24 bits (`decompress.c:566-570`), which is what fast mode walks (`BZ_GET_FAST`,
  `bzlib_private.h:444-449`). Small mode keeps the same walk in `ll16` and `ll4`
  (`decompress.c:532-561`) and finds each byte with `BZ2_indexIntoF` (`bzlib.c:687-698`,
  `BZ_GET_SMALL`, `bzlib_private.h:475-479`): the same bytes in the same order, so one array
  serves both and the allocations of the two modes are counted elsewhere. The bound checks of
  the walk (`bzlib_private.h:446`, `453`, `477`) cannot fail, as every link is below `nblock`
  (see `Bzip2.Oracle.Decompress.Block`).
* The C code has four loops: fast and small, for randomised blocks or not. The three of
  randomised-fast (`bzlib.c:540-587`), randomised-small (`bzlib.c:710-757`) and plain-small
  (`bzlib.c:759-803`) have one shape, `smallLoop`; the mask is `Walk.next`'s. Plain-fast
  (`bzlib.c:589-680`) is `fastLoop`.
* They differ in when they look at the room. `smallLoop` tests it first, at the top of its
  inner loop (`bzlib.c:715`, `764`): with no room it returns before it looks at the end of the
  block or reads ahead, and it checks for a cut-off run (`bzlib.c:730`, `779`) only once
  there is room. `fastLoop` reads the next run first (`bzlib.c:633-660`) and notices that
  there is no room only when it comes to write (`bzlib.c:613`, `623`); a cut-off run is found
  right after its last byte is written, whether or not any room is left (`bzlib.c:633-634`).
* They differ in what they report on corrupt data. `smallLoop` and the randomised fast loop
  advance `next_out` and `avail_out` as they write (`bzlib.c:550-551`, `720-721`, `769-770`),
  so the bytes written before the corruption is found are reported. `fastLoop` works on local
  copies and returns from inside the loop (`bzlib.c:633-634`) before it saves them
  (`bzlib.c:664-679`): the bytes are in the caller's buffer, but `avail_out` does not count
  them. `run` returns no bytes then, and the state as it was.
* A run of four equal bytes at the end of the block, whose count byte and the byte after it
  are read from past the end, is the one corruption the walk can find (`bzlib.c:560-561`,
  `633-634`, `730-731`, `779-780`): it is written first, and found after.
* `fastLoop` leaves `state_out_len` at 1 after the last byte of a run (`bzlib.c:621-630`) and
  sets it again before it is read; `Regs.len` follows it, so `State.stateOutLen` after a call
  is libbz2's.

Choices: the loops are written with the C code's variables as explicit registers (`Regs`),
tail-recursive in a fuel. Every pass that does not return reads at least one step of the walk,
and the walk is over after `nblock + 2` steps, so `nblock + 4` passes (`fastLoop`: three
entries to a pass) are enough. Writing a run is one call to `Block.emit` for as many bytes as
fit, not one pass per byte.
-/

namespace Bzip2.Oracle.Stream.Decompress.Output

open Bzip2.Oracle Bzip2.Oracle.Decompress.Block

/-- A decoded block being written out: the fields of libbz2's decompressor state that the output
loops read and write. -/
structure State where
  /-- The block's bytes with the links of the inverse transform in their upper 24 bits
  (`tt`; `ll16` and `ll4` in small mode). -/
  tt : Array UInt32
  /-- Whether the block is randomised (`blockRandomised`). -/
  randomised : Bool
  /-- The number of bytes in the block's transform (`save_nblock`). -/
  nblock : Nat
  /-- Where the walk is: `tPos`, `nblock_used` and the randomisation mask's state. -/
  walk : Walk
  /-- The byte read ahead and not yet written (`k0`). -/
  k0 : UInt8
  /-- How many copies of `stateOutCh` are still to be written (`state_out_len`). -/
  stateOutLen : Nat
  /-- The byte of the run being written (`state_out_ch`). -/
  stateOutCh : UInt8
  /-- The CRC of the bytes written so far, not yet finalised (`calculatedBlockCRC`). -/
  crc : UInt32
  /-- The CRC the block's header gave (`storedBlockCRC`). -/
  storedCrc : UInt32

/-- The state before any block is decoded: nothing to write. -/
def State.empty : State :=
  { tt := #[], randomised := false, nblock := 0,
    walk := { tPos := 0, used := 0, rand := Rand.init },
    k0 := 0, stateOutLen := 0, stateOutCh := 0, crc := Crc.init, storedCrc := 0 }

/-- Whether the whole block has been written: what `BZ2_bzDecompress` tests after the output
loop returns to go on to the block CRC (`bzlib.c:824`). -/
def State.finished (o : State) : Bool :=
  o.walk.used == o.nblock + 1 && o.stateOutLen == 0

/-- What one output call gives back. -/
structure Result where
  /-- The state to resume from. -/
  state : State
  /-- The bytes the call reports as written, in order. -/
  bytes : ByteArray
  /-- The room left (`avail_out`). -/
  avail : Nat
  /-- Whether the walk is found corrupt (the loop returns `True`): a run cut off by the end of
  the block. -/
  corrupt : Bool

/-- The loops' variables: the state's `stateOutLen`, `stateOutCh`, `k0`, walk and `crc`, the room
left, and the bytes written by this call. -/
structure Regs where
  /-- `state_out_len`, or `c_state_out_len` in `fastLoop`. -/
  len : Nat
  /-- `state_out_ch`. -/
  ch : UInt8
  /-- `k0`. -/
  k0 : UInt8
  /-- `tPos`, `nblock_used` and the mask. -/
  walk : Walk
  /-- `calculatedBlockCRC`. -/
  crc : UInt32
  /-- `avail_out`. -/
  avail : Nat
  /-- The bytes written by this call. -/
  out : ByteArray

/-- Writes `n ≤ len` copies of the run's byte and `n ≤ avail` (`bzlib.c:547-553`, `615-619`). -/
@[inline] def Regs.write (r : Regs) (n : Nat) : Regs :=
  let (out, crc) := emit r.out r.crc r.ch n
  { r with out, crc, len := r.len - n, avail := r.avail - n }

/-- The loop of plain-small, randomised-small and randomised-fast (`bzlib.c:712-757`,
`761-801`), for a block of `nb` bytes; `rnd` says whether the block is randomised. Returns the
registers where the C function returns, and whether it returns `True`. -/
def smallLoop (tt : Array UInt32) (rnd : Bool) (nb : Nat) : Nat → Regs → Regs × Bool
  | 0, r => (r, false)
  | fuel + 1, r =>
    -- the inner loop, `bzlib.c:714-722`: write the run, the room permitting, and stop at once
    -- when there is none left
    let r := r.write (min r.len r.avail)
    if r.avail == 0 then (r, false)
    else if r.walk.used == nb + 1 then (r, false)
    else if r.walk.used > nb + 1 then (r, true)
    else
      -- a new run, `bzlib.c:733-756`: up to three bytes equal to `k0`, then the count
      let r := { r with len := 1, ch := r.k0 }
      let (k1, w) := r.walk.next tt rnd
      let r := { r with walk := w }
      if w.used == nb + 1 then smallLoop tt rnd nb fuel r
      else if k1 != r.k0 then smallLoop tt rnd nb fuel { r with k0 := k1 }
      else
        let r := { r with len := 2 }
        let (k1, w) := r.walk.next tt rnd
        let r := { r with walk := w }
        if w.used == nb + 1 then smallLoop tt rnd nb fuel r
        else if k1 != r.k0 then smallLoop tt rnd nb fuel { r with k0 := k1 }
        else
          let r := { r with len := 3 }
          let (k1, w) := r.walk.next tt rnd
          let r := { r with walk := w }
          if w.used == nb + 1 then smallLoop tt rnd nb fuel r
          else if k1 != r.k0 then smallLoop tt rnd nb fuel { r with k0 := k1 }
          else
            let (k1, w) := r.walk.next tt rnd
            let (k0, w) := w.next tt rnd
            smallLoop tt rnd nb fuel { r with len := k1.toNat + 4, k0, walk := w }

/-- The places `fastLoop` is entered at: the loop of `bzlib.c:608-661` has two labels. -/
inductive Entry where
  /-- The top of the `while (True)`, `bzlib.c:610-611`. -/
  | top
  /-- `s_state_out_len_eq_one`, the write of the last byte of a run, `bzlib.c:621-630`. -/
  | oneLeft
  /-- After the block that finishes the existing run, `bzlib.c:632`. -/
  | newRun

/-- The loop of plain-fast (`bzlib.c:608-661`), for a block of `nb` bytes. Returns the registers
at `return_notr` (`bzlib.c:663`), and whether it returns `True` (`bzlib.c:633-634`). -/
def fastLoop (tt : Array UInt32) (nb : Nat) : Nat → Entry → Regs → Regs × Bool
  | 0, _, r => (r, false)
  | fuel + 1, .top, r =>
    if r.len > 0 then
      -- `bzlib.c:612-620`: all of the run but its last byte
      let r := r.write (min (r.len - 1) r.avail)
      if r.avail == 0 then (r, false) else fastLoop tt nb fuel .oneLeft r
    else fastLoop tt nb fuel .newRun r
  | fuel + 1, .oneLeft, r =>
    -- `bzlib.c:621-630`: the last byte, which does not change the length
    if r.avail == 0 then ({ r with len := 1 }, false)
    else
      let (out, crc) := emit r.out r.crc r.ch 1
      fastLoop tt nb fuel .newRun { r with out, crc, avail := r.avail - 1 }
  | fuel + 1, .newRun, r =>
    if r.walk.used > nb + 1 then (r, true)
    else if r.walk.used == nb + 1 then ({ r with len := 0 }, false)
    else
      -- a new run, `bzlib.c:640-660`
      let r := { r with ch := r.k0 }
      let (k1, w) := r.walk.next tt false
      let r := { r with walk := w }
      if k1 != r.k0 then fastLoop tt nb fuel .oneLeft { r with k0 := k1 }
      else if w.used == nb + 1 then fastLoop tt nb fuel .oneLeft r
      else
        let r := { r with len := 2 }
        let (k1, w) := r.walk.next tt false
        let r := { r with walk := w }
        if w.used == nb + 1 then fastLoop tt nb fuel .top r
        else if k1 != r.k0 then fastLoop tt nb fuel .top { r with k0 := k1 }
        else
          let r := { r with len := 3 }
          let (k1, w) := r.walk.next tt false
          let r := { r with walk := w }
          if w.used == nb + 1 then fastLoop tt nb fuel .top r
          else if k1 != r.k0 then fastLoop tt nb fuel .top { r with k0 := k1 }
          else
            let (k1, w) := r.walk.next tt false
            let (k0, w) := w.next tt false
            fastLoop tt nb fuel .top { r with len := k1.toNat + 4, k0, walk := w }

/-- The state with the registers `r` saved (`bzlib.c:664-679`). -/
def State.save (o : State) (r : Regs) : State :=
  { o with walk := r.walk, k0 := r.k0, stateOutLen := r.len, stateOutCh := r.ch, crc := r.crc }

/-- One call of the output loop: `unRLE_obuf_to_output_SMALL` when `small`, else
`unRLE_obuf_to_output_FAST`, on the block `o` with `avail` bytes of room (`bzlib.c:820-823`).
Randomised blocks take the small loop in either mode; see the module doc. -/
def run (small : Bool) (o : State) (avail : Nat) : Result :=
  let r : Regs :=
    { len := o.stateOutLen, ch := o.stateOutCh, k0 := o.k0, walk := o.walk, crc := o.crc,
      avail, out := ByteArray.empty }
  if small || o.randomised then
    let (r, corrupt) := smallLoop o.tt o.randomised o.nblock (o.nblock + 4) r
    { state := o.save r, bytes := r.out, avail := r.avail, corrupt }
  else
    let (r, corrupt) := fastLoop o.tt o.nblock (3 * o.nblock + 12) .top r
    if corrupt then { state := o, bytes := ByteArray.empty, avail, corrupt }
    else { state := o.save r, bytes := r.out, avail := r.avail, corrupt }

end Bzip2.Oracle.Stream.Decompress.Output
