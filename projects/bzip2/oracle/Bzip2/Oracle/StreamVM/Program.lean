import Bzip2.Oracle.Stream

/-!
# Oracle: the stream VM's wire format

How `fuzz/stream_vm.c` reads its input as a program (`fuzz/VM_FORMAT.md`, "Input"): the optional
header `"BZ2VM" 0x01 0x00` and a little-endian operation count, then operations, each an id
and its operands. `ops` decodes a whole input into the operations the VM runs, in order; the
machine (`Bzip2.Oracle.StreamVM`) only executes them. The C VM decodes as it goes (`dec_init`,
`dec_u8`, `dec_modn`, `dec_size`, `dec_slice` and the operand reads of `run` and the `op_*`
functions); decoding first gives the same operations, because executing one never changes how
the next is read.

What is settled here:
* The header. An input that does not begin with the seven magic bytes is all program, choosing
  among `legacyNops` operations. One that does is empty when the count is cut short or outside
  1..256; else the program follows the count. An id at or above `nops` (possible only with a
  header count above `nops`) is `Op.unknown`, which has no operands.
* Running out. Every read takes the next byte; when none is left the program ends there, also in
  the middle of an operation, and the operation cut off is not in `ops` (it has no effect). A
  slice whose length byte is read but whose bytes are not all there ends the program too.
* At most `maxSteps` operations are decoded; the bytes after them are never read.
* Sizes (`Size`). One byte, `class = b >> 5`, `low = b & 31`, as in the table of "Sizes";
  classes 6 and 7 are `Size.all`, "everything available". The operation decides what that is,
  and `Size.clamp` cuts a size to what is available.

Choices: an operation keeps its operands decoded but not interpreted (`Size` rather than a
number of bytes, the lane as its index), since what they come to depends on the state; the
slices of `plain_bytes` and `raw_bytes` are copied out of the input.
-/

namespace Bzip2.Oracle.StreamVM.Program

open Bzip2.Oracle.Stream (Action)

/-- The header's magic, `WIRE_MAGIC` in `fuzz/stream_vm.c`. -/
def magic : ByteArray := ⟨#[0x42, 0x5A, 0x32, 0x56, 0x4D, 0x01, 0x00]⟩

/-- The operations of this version, `NOPS`: ids 0 to 11. -/
def nops : Nat := 12

/-- The operations an input without the header chooses among, `LEGACY_NOPS`. -/
def legacyNops : Nat := 12

/-- The most operations a program runs, `MAX_STEPS`; the closing steps are numbered this. -/
def maxSteps : Nat := 256

/-- A decoded size operand: a number of bytes, or everything available (`ALL`). -/
inductive Size where
  /-- This many bytes. -/
  | bytes (n : Nat)
  /-- Everything available (classes 6 and 7). -/
  | all
  deriving BEq, Repr, Inhabited

/-- The size a byte encodes (`fuzz/VM_FORMAT.md`, "Sizes"). -/
def Size.ofByte (b : UInt8) : Size :=
  let low := (b &&& 31).toNat
  match (b >>> 5).toNat with
  | 0 => .bytes low
  | 1 => .bytes (32 + 8 * low)
  | 2 => .bytes (512 + 128 * low)
  | 3 => .bytes (4096 + 2048 * low)
  | 4 => .bytes (2 ^ min low 20)
  | 5 => .bytes (99970 + low)
  | _ => .all

/-- The size cut to `avail` bytes, `clamp` in `fuzz/stream_vm.c`: `all` is all of them. -/
def Size.clamp (s : Size) (avail : Nat) : Nat :=
  match s with
  | .bytes n => min n avail
  | .all => avail

/-- The size with `all` standing for `n` bytes (`plain_run` and `plain_noise` do this). -/
def Size.orElse (s : Size) (n : Nat) : Size :=
  match s with
  | .bytes k => .bytes k
  | .all => .bytes n

/-- One operation with its operands (`fuzz/VM_FORMAT.md`, "Operations"). -/
inductive Op where
  /-- 0, `plain_bytes`: append the bytes to `plain`. -/
  | plainBytes (bytes : ByteArray)
  /-- 1, `plain_run`: append copies of `byte` to `plain`. -/
  | plainRun (byte : UInt8) (n : Size)
  /-- 2, `c_init`: `BZ2_bzCompressInit(c, level, 0, workFactor)`. -/
  | cInit (level workFactor : Nat)
  /-- 3, `c_step`: `BZ2_bzCompress(c, action)` with this much input and room. -/
  | cStep (action : Action) (inSize outSize : Size)
  /-- 4, `c_end`: `BZ2_bzCompressEnd(c)`. -/
  | cEnd
  /-- 5, `d_init`: copy `comp` (`raw = false`) or `raw` to `src`, then Init both `d` lanes. -/
  | dInit (raw : Bool)
  /-- 6, `d_step`: `BZ2_bzDecompress` on both `d` lanes with this much input and room. -/
  | dStep (inSize outSize : Size)
  /-- 7, `d_end`: `BZ2_bzDecompressEnd` on both `d` lanes. -/
  | dEnd
  /-- 8, `raw_bytes`: append the bytes to `raw`. -/
  | rawBytes (bytes : ByteArray)
  /-- 9, `flip`: xor `x` into byte `(lo + 256·hi) % len` of `comp` (`raw = false`) or `raw`. -/
  | flip (raw : Bool) (lo hi x : UInt8)
  /-- 10, `oom`: lane `lane` (0 `c`, 1 `d0`, 2 `d1`) fails its allocation after the next `n`. -/
  | oom (lane n : Nat)
  /-- 11, `plain_noise`: append `n` pseudo-random bytes from `seed`, masked with `mask`. -/
  | plainNoise (seed mask : UInt8) (n : Size)
  /-- An id this version does not have (12 and up): no operands, no effect. -/
  | unknown (id : Nat)
  deriving BEq, Inhabited

/-- The decoder (`struct dec`): the input, the next byte to read and the operations to choose
among. -/
structure Dec where
  /-- The whole input. -/
  data : ByteArray
  /-- The next byte to read. -/
  pos : Nat
  /-- How many operation ids there are: `legacyNops`, or the header's count. -/
  nops : Nat

/-- The decoder at the first operation, or `none` if the input is empty as a program: it has the
header and its count is cut short or outside 1..256 (`dec_init`). -/
def Dec.start (data : ByteArray) : Option Dec :=
  if magic.size ≤ data.size && data.extract 0 magic.size == magic then
    if data.size < magic.size + 2 then none
    else
      let n := data[magic.size]!.toNat + 256 * data[magic.size + 1]!.toNat
      if n < 1 || 256 < n then none else some { data, pos := magic.size + 2, nops := n }
  else some { data, pos := 0, nops := legacyNops }

/-- A read: the value and the decoder after it, or `none` when the input has run out. -/
abbrev Read := StateT Dec Option

/-- `u8`: the next byte (`dec_u8`). -/
def u8 : Read UInt8 := fun d =>
  if h : d.pos < d.data.size then some (d.data[d.pos], { d with pos := d.pos + 1 }) else none

/-- `modn(m)`: the next byte modulo `m`, `0` if `m = 0` (`dec_modn`). -/
def modn (m : Nat) : Read Nat := do
  let b ← u8
  return if m == 0 then 0 else b.toNat % m

/-- `size`: the next byte as a `Size` (`dec_size`). -/
def size : Read Size := Size.ofByte <$> u8

/-- `slice(max)`: a length `modn(max + 1)`, then that many bytes; the input runs out if fewer
are left (`dec_slice`). -/
def slice (max : Nat) : Read ByteArray := do
  let n ← modn (max + 1)
  let d ← get
  if d.data.size - d.pos < n then failure
  set { d with pos := d.pos + n }
  return d.data.extract d.pos (d.pos + n)

/-- The action of `c_step`'s operand: `BZ_RUN`, `BZ_FLUSH`, `BZ_FINISH`, or 99. -/
def action (k : Nat) : Action :=
  match k with
  | 0 => .run
  | 1 => .flush
  | 2 => .finish
  | _ => .invalid

/-- One operation: its id, `modn(nops)`, then its operands in the order of the table. -/
def op : Read Op := do
  let d ← get
  match ← modn d.nops with
  | 0 => .plainBytes <$> slice 255
  | 1 => return .plainRun (← u8) (← size)
  | 2 => return .cInit (← modn 11) (← modn 256)
  | 3 => return .cStep (action (← modn 4)) (← size) (← size)
  | 4 => return .cEnd
  | 5 => return .dInit ((← modn 2) == 1)
  | 6 => return .dStep (← size) (← size)
  | 7 => return .dEnd
  | 8 => .rawBytes <$> slice 255
  | 9 => return .flip ((← modn 2) == 1) (← u8) (← u8) (← u8)
  | 10 => return .oom (← modn 3) (← modn 8)
  | 11 => return .plainNoise (← u8) (← u8) (← size)
  | id => return .unknown id

/-- The operations after `d`, at most `fuel` more, appended to `acc`. -/
def opsFrom (d : Dec) (acc : Array Op) : Nat → Array Op
  | 0 => acc
  | fuel + 1 =>
    match op d with
    | some (o, d) => opsFrom d (acc.push o) fuel
    | none => acc

/-- The program an input holds: the operations the VM runs, in order, at most `maxSteps`. -/
def ops (data : ByteArray) : Array Op :=
  match Dec.start data with
  | some d => opsFrom d #[] maxSteps
  | none => #[]

end Bzip2.Oracle.StreamVM.Program
