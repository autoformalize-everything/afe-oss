import Bzip2.Oracle.Compress
import Bzip2.Oracle.Decompress
import Bzip2.Oracle.Stream.Compress

/-!
# Resumable compressor tests: random chunkings

A few small inputs, cut into calls at random (a linear congruential generator, so the cases are
the same on every run), and three things that must hold however the calls cut the input and the
room for output:

* With `BZ_FINISH` only, the stream is `compress`'s (`Bzip2.Oracle.compress`), for the input the
  first call offered (`bzlib.c:434-437`). The sizes involved are far below `nblockMAX`
  (`bzlib.c:194`), so the cut cannot move a block boundary.
* With `BZ_RUN` and `BZ_FINISH`, the same, for the bytes consumed in all.
* With `BZ_RUN`, `BZ_FLUSH` and `BZ_FINISH`, the stream decompresses (`decompressStream`) to the
  bytes consumed, and is exactly one stream. A flush closes a block, so the stream is not
  `compress`'s.

`drive` calls `Compress.step` itself and keeps to the rules libbz2 has for the actions: after
`BZ_FLUSH_OK` or `BZ_FINISH_OK` the same action is called again, with the `avail_in` that remains
of what the first call offered (`bzlib.c:444-445`, `bzlib.c:454-455`). `Compress.run` makes
calls that do not keep to them, `wild` below, and almost all of those are sequence or parameter
errors; the check is that a stream they happen to end decompresses to what was consumed.
-/

open Bzip2.Oracle Bzip2.Oracle.Stream

namespace Bzip2.Test.StreamCompressChunks

/-- The next state of a linear congruential generator. -/
def next (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648

/-- A number below `bound` (positive) from the generator in state `s`, and the next state. -/
def draw (s bound : Nat) : Nat × Nat :=
  let s := next s
  ((s / 65536) % bound, s)

/-- `len` bytes from the generator: the values `base` to `base + alpha - 1`. -/
def sample (seed len alpha base : Nat) : ByteArray := Id.run do
  let mut s := seed
  let mut b := ByteArray.empty
  for _ in [0:len] do
    s := (s * 1103515245 + 12345) % 2147483648
    b := b.push (base + (s / 65536) % alpha).toUInt8
  return b

/-- Runs of 3, 4, 5, 255, 256 and 259 equal bytes, and a last single byte: the lengths where the
run-length stage changes how it writes a run (`bzlib.c:224-246`, `bzlib.c:276`). -/
def runs : ByteArray :=
  ByteArray.mk (List.replicate 3 (65 : UInt8) ++ List.replicate 4 66 ++ List.replicate 5 67 ++
    List.replicate 255 68 ++ List.replicate 256 69 ++ List.replicate 259 70 ++ [71]).toArray

/-- The inputs: empty, one byte, text, two random ones and the runs. -/
def inputs : Array ByteArray :=
  #[.empty, "a".toUTF8,
    "the quick brown fox jumps over the lazy dog, the quick brown fox".toUTF8,
    sample 1 300 4 97, sample 2 200 2 120, runs]

/-- The block size and work factor for the `i`-th case. -/
def params (i : Nat) : Nat × Nat := [(1, 0), (5, 30), (9, 1), (2, 250)][i % 4]!

/-- `n` amounts of room for output, from 0 to `maxOut`, from the generator. -/
def rooms (seed n maxOut : Nat) : List Nat := Id.run do
  let mut g := seed
  let mut out := []
  for _ in [0:n] do
    let (v, g') := draw g (maxOut + 1)
    g := g'
    out := v :: out
  return out

/-- The requests of a chunking with `BZ_FINISH` only: the first call offers `offered` bytes of
the input, the later ones none, and the room for output of each is drawn; the last has room for
everything. -/
def finishRequests (seed offered n : Nat) : List (Action × Nat × Nat) :=
  match rooms seed n 40 with
  | [] => [(.finish, offered, 100000)]
  | o :: os => (.finish, offered, o) :: (os.map fun o => (.finish, 0, o)) ++
      [(.finish, 0, 100000)]

/-- Whether the stream that `finishRequests` makes is `compress`'s for the bytes it offered. -/
def finishOk (level workFactor : Nat) (input : ByteArray) (seed : Nat) : Bool :=
  let offered := (draw seed (input.size + 1)).1
  let steps := Compress.run level workFactor input (finishRequests seed offered 60)
  steps.any (·.status == .streamEnd) && used steps == offered &&
    match compress level (input.extract 0 offered) with
    | .ok z => z == output steps
    | .error _ => false

#guard (List.range 6).all fun seed =>
  (inputs.toList.zipIdx).all fun (input, i) =>
    finishOk (params (i + seed)).1 (params (i + seed)).2 input (seed * 7 + i)

#guard (inputs.toList.zipIdx).all fun (input, i) =>
  finishOk 1 0 input 1000 && finishOk 9 0 input (i + 1) && finishOk 3 100 input (i + 5)

/-- A random driver of `Compress.step` for at most `fuel` calls that keeps to libbz2's rules. It
makes `BZ_RUN` calls and, if `flushes`, `BZ_FLUSH` calls, offering any part of the input that is
left; from the middle of `fuel` on, and now and then before, it finishes, offering all of what is
left or a part. Returns the steps, up to `BZ_STREAM_END`. -/
def drive (level workFactor : Nat) (input : ByteArray) (seed fuel : Nat) (flushes : Bool) :
    Array Step := Id.run do
  let (_, some s0, a0) := Compress.init level workFactor {} | return #[]
  let mut s := s0
  let mut alloc := a0
  let mut g := seed
  let mut pos := 0
  let mut pending : Option (Action × Nat) := none
  let mut steps : Array Step := #[]
  for i in [0:fuel] do
    let (r, g1) := draw g 100
    let (room, g2) := draw g1 31
    let (part, g3) := draw g2 (input.size - pos + 1)
    g := g3
    let (action, availIn) := match pending with
      | some call => call
      | none =>
        if fuel / 2 ≤ i || 92 ≤ r then
          (Action.finish, if r % 2 == 0 then input.size - pos else part)
        else if flushes && 70 ≤ r then (Action.flush, part)
        else (Action.run, part)
    let (step, s', alloc') :=
      Compress.step s action (input.extract pos (pos + availIn)) room alloc
    s := s'
    alloc := alloc'
    steps := steps.push step
    pos := pos + step.consumed
    pending := match action, step.status with
      | .flush, .flushOk => some (.flush, availIn - step.consumed)
      | .finish, .streamEnd => none
      | .finish, _ => some (.finish, availIn - step.consumed)
      | _, _ => none
    if step.status == .streamEnd then break
  return steps

/-- Whether `drive` ended the stream, with the allocator showing the four allocations of Init
all along, and with a stream that decompresses to the bytes consumed and is exactly one stream;
with `oneShot`, `compress`'s stream for those bytes. -/
def driveOk (level workFactor : Nat) (input : ByteArray) (seed : Nat) (flushes oneShot : Bool) :
    Bool :=
  let steps := (drive level workFactor input seed 400 flushes).toList
  let out := output steps
  steps.getLast?.map Step.status == some .streamEnd && steps.all (·.allocs == 4) &&
    (match decompressStream out with
      | .ok (back, size) => back == input.extract 0 (used steps) && size == out.size
      | .error _ => false) &&
    (!oneShot || match compress level (input.extract 0 (used steps)) with
      | .ok z => z == out
      | .error _ => false)

#guard (List.range 6).all fun seed =>
  (inputs.toList.zipIdx).all fun (input, i) =>
    driveOk (params (i + seed)).1 (params (i + seed)).2 input (seed * 13 + i) false true

#guard (List.range 6).all fun seed =>
  (inputs.toList.zipIdx).all fun (input, i) =>
    driveOk (params (i + seed)).1 (params (i + seed)).2 input (seed * 17 + i) true false

/-- `n` random requests of any kind, with any sizes, then three that finish with room for
everything. -/
def wild (seed n : Nat) : List (Action × Nat × Nat) := Id.run do
  let mut g := seed
  let mut out := []
  for _ in [0:n] do
    let (a, g1) := draw g 10
    let (i, g2) := draw g1 50
    let (o, g3) := draw g2 50
    g := g3
    let action := if a < 5 then Action.run else if a < 7 then .flush else if a < 9 then .finish
      else .invalid
    out := (action, if i < 5 then 1000000 else i, if o < 5 then 1000000 else o) :: out
  return out.reverse ++ [(.finish, 1000000, 1000000), (.finish, 1000000, 1000000),
    (.finish, 0, 1000000)]

/-- Whether every stretch of the calls of `run` that ends in `BZ_STREAM_END` has made a stream that
decompresses to the bytes consumed. -/
def wildOk (level workFactor : Nat) (input : ByteArray) (seed : Nat) : Bool :=
  let steps := Compress.run level workFactor input (wild seed 25)
  (List.range (steps.length + 1)).all fun k =>
    let part := steps.take k
    part.getLast?.map Step.status != some .streamEnd ||
      match decompressStream (output part) with
      | .ok (back, size) => back == input.extract 0 (used part) && size == (output part).size
      | .error _ => false

#guard (inputs.toList.zipIdx).all fun (input, i) =>
  (List.range 5).all fun seed =>
    wildOk (params (i + seed)).1 (params (i + seed)).2 input (seed + 40 * i)

end Bzip2.Test.StreamCompressChunks
