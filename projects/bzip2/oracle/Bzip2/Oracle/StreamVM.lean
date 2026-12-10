import Bzip2.Oracle.Stream
import Bzip2.Oracle.Stream.Compress
import Bzip2.Oracle.Stream.Decompress
import Bzip2.Oracle.StreamVM.Crc32
import Bzip2.Oracle.StreamVM.Program

/-!
# Oracle: the stream VM

`fuzz/stream_vm.c` runs a byte-coded program against libbz2's streaming API and prints one
fingerprint line per step when `AFE_VM_TRACE=1`; `fuzz/VM_FORMAT.md` is its contract. `trace`
runs the same program on the resumable compressor (`Bzip2.Oracle.Stream.Compress`) and
decompressor (`Bzip2.Oracle.Stream.Decompress`) and returns the same lines, for every program
on which the C VM's self-checks pass. The checks themselves (`AFE-FUZZ`) are not modelled, nor
is the one-shot reference that `d_init` computes for them: it is not printed. The program is
decoded by `Bzip2.Oracle.StreamVM.Program`, the hash is `Bzip2.Oracle.StreamVM.Crc32`.

What the machine settles, following `fuzz/stream_vm.c` where `fuzz/VM_FORMAT.md` is brief:
* **State.** `plain`, `raw`, `comp` (with `c`'s cursor into `plain`), `src`, and the lanes `c`,
  `d0` (`small` 0) and `d1` (`small` 1), all empty at the start. Appends are cut at the
  capacities (`plainCap`, `rawCap`), and `comp` and a `d` lane's output cannot outgrow theirs
  (`compCap`, `doutCap`) because the room offered is clamped to what is left.
* **Lanes without a stream.** A lane whose Init never succeeded or that was ended has no state.
  libbz2 sets `strm->state` only once an Init has made all its allocations (`bzlib.c:203`,
  `bzlib.c:511`) and clears it at End (`bzlib.c:481`, `bzlib.c:875`), and every call on a stream
  without state is `BZ_PARAM_ERROR` (`bzlib.c:413`, `bzlib.c:473`, `bzlib.c:814`,
  `bzlib.c:867`), consuming and producing nothing. The VM makes those calls, and so does `trace`.
* **The allocator is the lane's.** Each lane has one `Alloc` for its whole life: `oom` sets its
  `failIn`, and the count carries across End and the next Init: `stream_vm.c` changes `fail_in`
  only in `oom`, at the start of an input and in its allocator (`vm_alloc`, which counts it down
  and clears it when it fails an allocation). An injected failure has happened in a
  call when `failIn` was `some` before it and is `none` after (`Alloc.take` only counts down).
* **`c`.** `c_init` on a lane with state prints `skip:reinit` and makes no call. A successful
  Init starts a stream whose bytes are `comp` from its current length on; until the stream ends
  (`BZ_STREAM_END`) or `c_end`, `flip` on `comp` leaves those bytes alone. The cursor into
  `plain` is never reset, so a new stream compresses the bytes after the last one's.
* **`d0`, `d1`.** `d_init` on either lane with state prints `skip:reinit`. Else `src` becomes a
  copy of `comp` or `raw`, and each lane gets cursor 0, empty output, no error and a fresh Init.
  A lane that has answered `BZ_DATA_ERROR`, `BZ_DATA_ERROR_MAGIC` or `BZ_MEM_ERROR` since the
  last such `d_init` (`Status.stopsDecompress`, not `Status.isError`: `BZ_PARAM_ERROR` and
  `BZ_SEQUENCE_ERROR` do not count) is not called by `d_step`: it repeats that status with
  nothing consumed or produced, and the line's name is `d_step:skip:after-error`. That lasts
  through `d_end` until the next `d_init` that makes its calls.
* **Lockstep.** The `d` lanes are in lockstep from a `d_init` that makes its calls, unless an
  injected failure hit either lane there, until one hits either lane in a `d_step`. A `d` line
  shows one value for both lanes when they are in lockstep, their outputs are equally long and
  the call's status, input and output counts agree; else both, with `skip:oom-path` when the
  lanes are out of lockstep and `quirk:unreported-output` when they are not (the only ways they
  then differ are fast mode leaving its last output of a corrupt block unreported, and fast mode
  reporting `BZ_DATA_ERROR` for a cut-off run in an earlier call than small mode does,
  `bzlib.c:633-634`, which `Decompress.Output` models). If `d_end` comes before small mode has
  found such a run, each later `d_step` up to the next `d_init` that makes its calls shows
  `BZ_DATA_ERROR/BZ_PARAM_ERROR`: `d0` is skipped, `d1` has no stream.
* **The end.** After at most 256 operations, steps numbered 256 end `c` if it has state and
  then the `d` lanes if either has.
* **Lines.** With every field at its widest (a `d_step:skip:after-error` line with both
  values, `BZ_DATA_ERROR_MAGIC`, the capacities as counts) a line has 180 characters, under the
  223 that `stream_vm.c`'s line buffer keeps, so no line is cut.

Choices: the machine is a structure updated by one function per operation (`exec`), each of
which returns its line without the `step=` prefix, which `trace` adds. `comp` and the `d` lanes'
outputs keep their CRC-32 register next to their bytes (`Buffer`), extended as they grow, so
a line costs nothing in the length of the buffer; a `flip` in `comp` hashes it again.
-/

namespace Bzip2.Oracle.StreamVM

open Bzip2.Oracle.Stream
open Program (Op Size)

/-- `plain`'s capacity, `PLAIN_CAP`: 256 KiB. -/
def plainCap : Nat := 262144

/-- `raw`'s capacity, `RAW_CAP`: 64 KiB. -/
def rawCap : Nat := 65536

/-- `comp`'s capacity, `COMP_CAP`: twice `plainCap` and 256 KiB. -/
def compCap : Nat := 786432

/-- A `d` lane's output capacity, `DOUT_CAP`: 2 MiB. -/
def doutCap : Nat := 2097152

/-- A buffer that only grows (or has a byte flipped), with the open CRC-32 register of its
bytes. -/
structure Buffer where
  /-- The bytes. -/
  bytes : ByteArray := .empty
  /-- `Crc32.update Crc32.init bytes`. -/
  crc : UInt32 := Crc32.init

/-- The buffer with `more` appended. -/
def Buffer.append (b : Buffer) (more : ByteArray) : Buffer :=
  let { bytes, crc } := b
  { bytes := bytes ++ more, crc := Crc32.update crc more }

/-- The buffer with byte `pos` xored with `x`. -/
def Buffer.xorAt (b : Buffer) (pos : Nat) (x : UInt8) : Buffer :=
  let bytes := b.bytes
  let bytes := bytes.set! pos (bytes[pos]! ^^^ x)
  { bytes, crc := Crc32.update Crc32.init bytes }

/-- The buffer's CRC-32, as the lines print it. -/
def Buffer.hash (b : Buffer) : UInt32 := Crc32.finalise b.crc

/-- The compressing lane `c`. -/
structure CLane where
  /-- The stream, if it has one: from a successful Init to End. -/
  state : Option Compress.State := none
  /-- The lane's allocator. -/
  alloc : Alloc := {}
  /-- Bytes of `plain` consumed, by all its streams. -/
  cursor : Nat := 0

/-- A decompressing lane, `d0` or `d1`. -/
structure DLane where
  /-- The stream, if it has one: from a successful Init to End. -/
  state : Option Decompress.State := none
  /-- The lane's allocator. -/
  alloc : Alloc := {}
  /-- An injected allocation failure has hit the lane since its last Init. -/
  oomHit : Bool := false
  /-- The status that stopped decompression since the last Init, if one did. -/
  failed : Option Status := none
  /-- Bytes of `src` consumed since the last Init. -/
  cursor : Nat := 0
  /-- What the lane has produced since the last Init. -/
  out : Buffer := {}

/-- The VM's state (`struct vm` in `fuzz/stream_vm.c`), without what only its checks use. -/
structure Machine where
  /-- The bytes to compress. -/
  plain : ByteArray := .empty
  /-- The bytes to decompress as they are. -/
  raw : ByteArray := .empty
  /-- What `c` produced, all its streams. -/
  comp : Buffer := {}
  /-- The `d` lanes' input, copied at `d_init`. -/
  src : ByteArray := .empty
  /-- The compressor. -/
  c : CLane := {}
  /-- `c` has a stream that has not returned `BZ_STREAM_END`. -/
  cWriting : Bool := false
  /-- Where in `comp` `c`'s latest stream begins. -/
  cComp0 : Nat := 0
  /-- The fast decompressor (`small` 0). -/
  d0 : DLane := {}
  /-- The small decompressor (`small` 1). -/
  d1 : DLane := {}
  /-- The `d` lanes are in lockstep: no injected failure has hit either since `d_init`. -/
  lockstep : Bool := true

/-- `n` as lowercase hex digits, at least `width` of them. -/
def hex (width n : Nat) : String :=
  let digits := Nat.toDigits 16 n
  String.ofList (List.replicate (width - digits.length) '0' ++ digits)

/-- An injected failure happened between allocators `before` and `after` of one lane. -/
def injected (before after : Alloc) : Bool := before.failIn.isSome && after.failIn.isNone

/-- The line of a call on `c`, after `op=`. -/
def cLine (m : Machine) (name : String) (status : Status) (consumed produced : Nat) : String :=
  s!"op={name} lane=c ret={status.name} in={consumed} out={produced} " ++
    s!"crc={hex 8 m.comp.hash.toNat} allocs={m.c.alloc.live}"

/-- What one call on a `d` lane showed: status, input consumed, output produced. -/
abbrev Shown := Status × Nat × Nat

/-- The line of a call on both `d` lanes, after `op=`: one value for both while they agree,
else both. -/
def dLine (m : Machine) (name : String) (r0 r1 : Shown) : String :=
  let (s0, i0, o0) := r0
  let (s1, i1, o1) := r1
  let allocs := s!"allocs={m.d0.alloc.live}/{m.d1.alloc.live}"
  if m.lockstep && m.d0.out.bytes.size == m.d1.out.bytes.size && s0 == s1 && i0 == i1 &&
      o0 == o1 then
    s!"op={name} lane=d ret={s0.name} in={i0} out={o0} crc={hex 8 m.d0.out.hash.toNat} {allocs}"
  else
    s!"op={name} lane=d ret={s0.name}/{s1.name} in={i0}/{i1} out={o0}/{o1} " ++
      s!"crc={hex 8 m.d0.out.hash.toNat}/{hex 8 m.d1.out.hash.toNat} {allocs} " ++
      (if m.lockstep then "quirk:unreported-output" else "skip:oom-path")

/-- `plain_bytes`: append the slice to `plain`, cut at its capacity. -/
def plainBytes (m : Machine) (bytes : ByteArray) : Machine × String :=
  let { plain, .. } := m
  let n := min bytes.size (plainCap - plain.size)
  let plain := plain ++ bytes.extract 0 n
  ({ m with plain }, s!"op=plain_bytes len={n} total={plain.size}")

/-- `raw_bytes`: append the slice to `raw`, cut at its capacity. -/
def rawBytes (m : Machine) (bytes : ByteArray) : Machine × String :=
  let { raw, .. } := m
  let n := min bytes.size (rawCap - raw.size)
  let raw := raw ++ bytes.extract 0 n
  ({ m with raw }, s!"op=raw_bytes len={n} total={raw.size}")

/-- `plain_run`: append `n` copies of `byte` (`all` is 300). -/
def plainRun (m : Machine) (byte : UInt8) (n : Size) : Machine × String :=
  let { plain, .. } := m
  let len := (n.orElse 300).clamp (plainCap - plain.size)
  let plain := plain ++ ⟨Array.replicate len byte⟩
  ({ m with plain }, s!"op=plain_run byte={hex 2 byte.toNat} len={len} total={plain.size}")

/-- `plain_noise`: append `n` bytes (`all` is 150000) of the generator `x := x·1103515245 + 12345`
from `x = seed`, each `(x >> 24) & mask`. -/
def plainNoise (m : Machine) (seed mask : UInt8) (n : Size) : Machine × String := Id.run do
  let { plain, .. } := m
  let len := (n.orElse 150000).clamp (plainCap - plain.size)
  let mut plain := plain
  let mut x : UInt32 := seed.toUInt32
  for _ in [0:len] do
    x := x * 1103515245 + 12345
    plain := plain.push ((x >>> 24).toUInt8 &&& mask)
  return ({ m with plain },
    s!"op=plain_noise seed={hex 2 seed.toNat} mask={hex 2 mask.toNat} len={len} " ++
      s!"total={plain.size}")

/-- `flip`: xor `x` into byte `(lo + 256·hi) % len` of `comp` or `raw`, where `comp`'s `len`
leaves out the stream `c` is writing. -/
def flip (m : Machine) (raw : Bool) (lo hi x : UInt8) : Machine × String :=
  let len :=
    if raw then m.raw.size else if m.cWriting then m.cComp0 else m.comp.bytes.size
  if len == 0 then (m, "op=flip skip:empty")
  else
    let pos := (lo.toNat + 256 * hi.toNat) % len
    let line := s!"op=flip target={if raw then "raw" else "comp"} pos={pos} xor={hex 2 x.toNat}"
    if raw then
      let { raw, .. } := m
      ({ m with raw := raw.set! pos (raw[pos]! ^^^ x) }, line)
    else
      let { comp, .. } := m
      ({ m with comp := comp.xorAt pos x }, line)

/-- `oom`: lane 0 (`c`), 1 (`d0`) or 2 (`d1`) lets `n` allocations succeed, then fails one. -/
def oom (m : Machine) (lane n : Nat) : Machine × String :=
  let set (a : Alloc) : Alloc := { a with failIn := some n }
  match lane with
  | 0 => ({ m with c := { m.c with alloc := set m.c.alloc } }, s!"op=oom lane=c n={n}")
  | 1 => ({ m with d0 := { m.d0 with alloc := set m.d0.alloc } }, s!"op=oom lane=d0 n={n}")
  | _ => ({ m with d1 := { m.d1 with alloc := set m.d1.alloc } }, s!"op=oom lane=d1 n={n}")

/-- `c_init`: `BZ2_bzCompressInit(c, level, 0, workFactor)`, unless `c` has a stream. -/
def cInit (m : Machine) (level workFactor : Nat) : Machine × String :=
  match m.c.state with
  | some _ => (m, "op=c_init lane=c skip:reinit")
  | none =>
    let (status, state, alloc) := Compress.init level workFactor m.c.alloc
    let m := { m with c := { m.c with state, alloc } }
    let m := if state.isSome then { m with cWriting := true, cComp0 := m.comp.bytes.size } else m
    (m, cLine m "c_init" status 0 0)

/-- The line name of `c_step` with this action. -/
def actionName : Action → String
  | .run => "c_step:run"
  | .flush => "c_step:flush"
  | .finish => "c_step:finish"
  | .invalid => "c_step:bad"

/-- `c_step`: one `BZ2_bzCompress` with `next_in` at `c`'s cursor in `plain` and `next_out` at
the end of `comp`, both sizes clamped to what is there. -/
def cStep (m : Machine) (action : Action) (inSize outSize : Size) : Machine × String :=
  let { plain, raw, comp, src, c, cWriting, cComp0, d0, d1, lockstep } := m
  let availIn := inSize.clamp (plain.size - c.cursor)
  let availOut := outSize.clamp (compCap - comp.bytes.size)
  match c.state with
  | none =>
    let m := { plain, raw, comp, src, c, cWriting, cComp0, d0, d1, lockstep }
    (m, cLine m (actionName action) .paramError 0 0)
  | some s =>
    let input := plain.extract c.cursor (c.cursor + availIn)
    let (r, s, alloc) := Compress.step s action input availOut c.alloc
    let c := { state := some s, alloc, cursor := c.cursor + r.consumed }
    let comp := comp.append r.produced
    let cWriting := cWriting && r.status != .streamEnd
    let m := { plain, raw, comp, src, c, cWriting, cComp0, d0, d1, lockstep }
    (m, cLine m (actionName action) r.status r.consumed r.produced.size)

/-- `c_end`: `BZ2_bzCompressEnd(c)`. -/
def cEnd (m : Machine) : Machine × String :=
  let (status, alloc) := match m.c.state with
    | some s => (Status.ok, Compress.close s m.c.alloc)
    | none => (.paramError, m.c.alloc)
  let m := { m with c := { m.c with state := none, alloc }, cWriting := false }
  (m, cLine m "c_end" status 0 0)

/-- `BZ2_bzDecompressInit(l, 0, small)` on a lane after `d_init` has reset it. -/
def DLane.init (l : DLane) (small : Bool) : Status × DLane :=
  let (status, state, alloc) := Decompress.init small l.alloc
  (status, { state, alloc, oomHit := injected l.alloc alloc })

/-- `d_init`: `src` from `comp` or `raw`, and both lanes initialised, unless either has a
stream. -/
def dInit (m : Machine) (raw : Bool) : Machine × String :=
  if m.d0.state.isSome || m.d1.state.isSome then (m, "op=d_init lane=d skip:reinit")
  else
    let src := if raw then m.raw else m.comp.bytes
    let (s0, d0) := m.d0.init false
    let (s1, d1) := m.d1.init true
    let m := { m with src, d0, d1, lockstep := !(d0.oomHit || d1.oomHit) }
    (m, dLine m (if raw then "d_init:raw" else "d_init:comp") (s0, 0, 0) (s1, 0, 0))

/-- One lane's call in `d_step`: what it showed, whether it was skipped after an error, and the
lane after it. -/
def DLane.step (l : DLane) (src : ByteArray) (inSize outSize : Size) :
    Shown × Bool × DLane :=
  match l.failed with
  | some status => ((status, 0, 0), true, l)
  | none =>
    match l.state with
    | none => ((.paramError, 0, 0), false, l)
    | some s =>
      let { alloc, oomHit, cursor, out, .. } := l
      let availIn := inSize.clamp (src.size - cursor)
      let availOut := outSize.clamp (doutCap - out.bytes.size)
      let (r, s, alloc') := Decompress.stepAt s src cursor availIn availOut alloc
      ((r.status, r.consumed, r.produced.size), false,
        { state := some s, alloc := alloc', oomHit := oomHit || injected alloc alloc',
          failed := if r.status.stopsDecompress then some r.status else none,
          cursor := cursor + r.consumed, out := out.append r.produced })

/-- `d_step`: one `BZ2_bzDecompress` on each lane not stopped by an error, with `next_in` at
the lane's cursor in `src` and `next_out` at the end of its output, sizes clamped. -/
def dStep (m : Machine) (inSize outSize : Size) : Machine × String :=
  let { plain, raw, comp, src, c, cWriting, cComp0, d0, d1, lockstep } := m
  let (r0, skip0, d0) := d0.step src inSize outSize
  let (r1, skip1, d1) := d1.step src inSize outSize
  let lockstep := lockstep && !(d0.oomHit || d1.oomHit)
  let m := { plain, raw, comp, src, c, cWriting, cComp0, d0, d1, lockstep }
  (m, dLine m (if skip0 || skip1 then "d_step:skip:after-error" else "d_step") r0 r1)

/-- `BZ2_bzDecompressEnd` on one lane. -/
def DLane.close (l : DLane) : Status × DLane :=
  match l.state with
  | some s => (.ok, { l with state := none, alloc := Decompress.close s l.alloc })
  | none => (.paramError, l)

/-- `d_end`: `BZ2_bzDecompressEnd` on both lanes. -/
def dEnd (m : Machine) : Machine × String :=
  let (s0, d0) := m.d0.close
  let (s1, d1) := m.d1.close
  let m := { m with d0, d1 }
  (m, dLine m "d_end" (s0, 0, 0) (s1, 0, 0))

/-- One operation: the machine after it and its line, without the `step=` prefix. -/
def exec (m : Machine) : Op → Machine × String
  | .plainBytes bytes => plainBytes m bytes
  | .plainRun byte n => plainRun m byte n
  | .cInit level workFactor => cInit m level workFactor
  | .cStep action inSize outSize => cStep m action inSize outSize
  | .cEnd => cEnd m
  | .dInit raw => dInit m raw
  | .dStep inSize outSize => dStep m inSize outSize
  | .dEnd => dEnd m
  | .rawBytes bytes => rawBytes m bytes
  | .flip raw lo hi x => flip m raw lo hi x
  | .oom lane n => oom m lane n
  | .plainNoise seed mask n => plainNoise m seed mask n
  | .unknown _ => (m, "op=unknown skip:unknown-op")

/-- The fingerprint lines of the program `data`, as `fuzz/stream_vm.c` prints them with
`AFE_VM_TRACE=1`: one per operation, then the closing `c_end` and `d_end` (step 256) for the
lanes that still have a stream. -/
def trace (data : ByteArray) : Array String := Id.run do
  let ops := Program.ops data
  let mut m : Machine := {}
  let mut lines : Array String := #[]
  for h : k in [0:ops.size] do
    let (m', line) := exec m ops[k]
    m := m'
    lines := lines.push s!"step={k} {line}"
  let last := s!"step={Program.maxSteps} "
  if m.c.state.isSome then
    let (m', line) := cEnd m
    m := m'
    lines := lines.push (last ++ line)
  if m.d0.state.isSome || m.d1.state.isSome then
    let (_, line) := dEnd m
    lines := lines.push (last ++ line)
  return lines

end Bzip2.Oracle.StreamVM
