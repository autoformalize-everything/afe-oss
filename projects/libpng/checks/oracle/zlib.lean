import Png.Oracle.Zlib

/-!
What task `libpng/oracle/zlib` provides: zlib's `inflate` as the oracle sees it, an abstract incremental
inflate (`Impl`) and a reference for streams of stored blocks. The numbers in the `#guard`s are what zlib
1.2.13's `inflate(strm, Z_SYNC_FLUSH)` returns for the same input and output room (`z_stream` fields
`avail_in`, `avail_out`, `msg`, return code), measured with a C program.
-/

open Png.Oracle.Zlib

#check @Code
#check @Step
#check @Impl
#check (stored : Impl)
#check (Step.code : Step → Code)
#check (Step.used : Step → Nat)
#check (Step.out : Step → ByteArray)
#check (Step.msg : Step → Option String)
#check (stored.init : stored.State)
#check (stored.reset : stored.State → stored.State)
#check (stored.inflate : stored.State → ByteArray → Nat → Step × stored.State)

/- A zlib stream of one stored block, six bytes of data, and its Adler-32. -/
def z : ByteArray := ⟨#[120, 1, 1, 6, 0, 249, 255, 0, 16, 32, 0, 48, 64, 1, 118, 0, 161]⟩

/- The same with a wrong Adler-32. -/
def bad : ByteArray :=
  ⟨#[120, 1, 1, 6, 0, 249, 255, 0, 16, 32, 0, 48, 64, 0x12, 0x34, 0x56, 0x78]⟩

/- One `inflate` call on a new stream: this input, this much room for output. -/
def once (i : ByteArray) (room : Nat) : Step := (stored.inflate stored.init i room).1

#guard (once z 100).code == .streamEnd && (once z 100).used == 17 && (once z 100).out.size == 6
#guard (once z 6).code == .streamEnd && (once z 6).used == 17
#guard (once z 3).code == .ok && (once z 3).used == 10 && (once z 3).out.toList == [0, 16, 32]
#guard (once bad 100).code == .dataError && (once bad 100).used == 17 &&
  (once bad 100).out.size == 6 && (once bad 100).msg == some "incorrect data check"
#guard (once (z.extract 0 13) 100).code == .ok && (once (z.extract 0 13) 100).used == 13 &&
  (once (z.extract 0 13) 100).out.size == 6
#guard (once (z.extract 0 15) 100).code == .ok && (once (z.extract 0 15) 100).used == 15
#guard (once ByteArray.empty 100).code == .bufError && (once ByteArray.empty 100).used == 0
#guard (once (z.push 9) 100).code == .streamEnd && (once (z.push 9) 100).used == 17
#guard (once ⟨#[0x78, 0x00, 1, 0, 0, 255, 255]⟩ 100).code == .dataError &&
  (once ⟨#[0x78, 0x00, 1, 0, 0, 255, 255]⟩ 100).used == 2 &&
  (once ⟨#[0x78, 0x00, 1, 0, 0, 255, 255]⟩ 100).msg == some "incorrect header check"
#guard (once ⟨#[0x88, 0x1c, 1, 0, 0, 255, 255]⟩ 100).msg == some "invalid window size"
#guard (once ⟨#[0x78, 0x01, 1, 6, 0, 0, 0]⟩ 100).used == 7 &&
  (once ⟨#[0x78, 0x01, 1, 6, 0, 0, 0]⟩ 100).msg == some "invalid stored block lengths"
#guard (once ⟨#[0x78, 0x20, 0, 0, 0, 0, 0]⟩ 100).code == .needDict &&
  (once ⟨#[0x78, 0x20, 0, 0, 0, 0, 0]⟩ 100).used == 6

/- Two calls on one stream: output room for three bytes, then for the rest. -/
def twice : Step × Step :=
  let r := stored.inflate stored.init (z.extract 0 10) 3
  (r.1, (stored.inflate r.2 (z.extract 10 17) 100).1)

#guard twice.1.code == .ok && twice.1.used == 10 && twice.1.out.toList == [0, 16, 32]
#guard twice.2.code == .streamEnd && twice.2.used == 7 && twice.2.out.toList == [0, 48, 64]

/- `reset` is `inflateReset2`: the stream starts again. -/
#guard (stored.inflate (stored.reset (stored.inflate stored.init z 100).2) z 100).1.code == .streamEnd
