import Png.Oracle.Vm

/-!
What task `libpng/oracle/vm` provides: the oracle side of the stateful fuzzer. A program is a byte string of
instructions that drive `png_process_data` with a chosen chunking and a few configuration calls; `run`
executes it on the oracle and returns the events of the whole run (what the application's callbacks saw);
`encodeTrace` writes the events as bytes, the same bytes the C harness (`libpng/fuzz/push-vm`) writes for
libpng, and the two are compared. The byte formats are specified in `docs/PLAN.md`, "The VM". The traces in the
`#guard`s were measured on libpng 1.6.59.
-/

open Png.Oracle.Zlib (stored)
open Png.Oracle.State Png.Oracle.Vm

#check @Op
#check (decodeProgram : ByteArray → List Op)
#check (encodeProgram : List Op → ByteArray)
#check (run : (I : Png.Oracle.Zlib.Impl) → List Op → ByteArray → List Event)
#check (encodeTrace : List Event → ByteArray)
#check (chunked : Nat → Nat → List Op)
#check (filterWarnings : List Event → List Event)

/- Programs: one opcode byte and its operands (`docs/PLAN.md`); `decodeProgram` stops at `END` and at a byte
that is no opcode, and is the inverse of `encodeProgram`. -/
#guard encodeProgram [Op.feed 5, Op.feedAll] == ⟨#[0x01, 5, 0, 0x02, 0x00]⟩
#guard encodeProgram [Op.setInterlace true, Op.feed 258] == ⟨#[0x03, 1, 0x01, 2, 1, 0x00]⟩
#guard decodeProgram ⟨#[0x01, 5, 0, 0x02, 0x00, 0x01, 9, 0]⟩ == [Op.feed 5, Op.feedAll]
#guard decodeProgram ⟨#[0x01, 5, 0, 0xEE, 0x02]⟩ == [Op.feed 5]

def sample : List Op :=
  [Op.setCrc 3 4, Op.setBenign false, Op.setLimits 7 9, Op.resume true,
   Op.setChunkCache 5, Op.setChunkMalloc 99, Op.feed 1]

#guard decodeProgram (encodeProgram sample) == sample
#guard chunked 2 5 == [Op.feed 2, Op.feed 2, Op.feed 2] && chunked 1 0 == []

def baseList : List UInt8 :=
  [137, 80, 78, 71, 13, 10, 26, 10, 0, 0, 0, 13, 73, 72, 68, 82, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0,
   0, 0, 87, 221, 82, 248, 0, 0, 0, 17, 73, 68, 65, 84, 120, 1, 1, 6, 0, 249, 255, 0, 16, 32, 0,
   48, 64, 1, 118, 0, 161, 159, 112, 134, 228, 0, 0, 0, 0, 73, 69, 78, 68, 174, 66, 96, 130]

def base : ByteArray := ⟨baseList.toArray⟩

def done : List Event :=
  [Event.info 2 2 8 0 0, Event.row 0 0 (some #[16, 32]), Event.row 1 0 (some #[48, 64]),
   Event.finish #[] none]

/- A run is its events; the chunking does not change them here, and `FEED` past the end feeds what is left.
Ten bytes are the signature and part of the IHDR header: nothing happens yet. -/
#guard run stored [Op.feedAll] base == done
#guard run stored (chunked 1 74) base == done
#guard run stored [Op.feed 10, Op.feed 1000] base == done
#guard (run stored [Op.feed 10] base).length == 0

/- The trace as bytes: info, two rows, the end (`docs/PLAN.md`, "The VM"). -/
def doneTrace : List UInt8 :=
  [1, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 16, 32, 2, 0, 0, 0, 1, 0,
   1, 0, 0, 0, 2, 48, 64, 3, 0, 0, 0, 0, 0]

#guard (encodeTrace done).toList == doneTrace
#guard encodeTrace [Event.warning "x", Event.error "yz"] == ⟨#[4, 0, 1, 120, 5, 0, 2, 121, 122]⟩
#guard encodeTrace [Event.row 3 5 none] == ⟨#[2, 0, 0, 0, 3, 5, 0]⟩
#guard encodeTrace [Event.finish #[(1, 2, 3)] (some #[7])] ==
  ⟨#[3, 0, 0, 0, 1, 1, 2, 3, 1, 0, 0, 0, 1, 7]⟩

/- The warnings the fuzzers compare are those of the chunks the oracle mirrors: a warning that names another
known chunk (`gAMA: duplicate`) is dropped from both sides, and all the others are kept. -/
#guard filterWarnings [Event.warning "gAMA: duplicate", Event.warning "tRNS: duplicate",
    Event.warning "Extra compression data in IDAT", Event.warning "tEXt: CRC error",
    Event.error "IHDR: out of place"] ==
  [Event.warning "tRNS: duplicate", Event.warning "Extra compression data in IDAT",
   Event.error "IHDR: out of place"]

/- The 3x3 interlaced image, pass by pass: the rows of each pass as `png_push_process_row` hands them to the
callback, and with `png_set_interlace_handling` the rows expanded (each pixel of the pass repeated
`png_pass_inc` times), with `none` for the rows that have no data in the current pass. -/
def interlacedList : List UInt8 :=
  [137, 80, 78, 71, 13, 10, 26, 10, 0, 0, 0, 13, 73, 72, 68, 82, 0, 0, 0, 3, 0, 0, 0, 3, 8, 0, 0,
   0, 1, 4, 68, 218, 245, 0, 0, 0, 26, 73, 68, 65, 84, 120, 1, 1, 15, 0, 240, 255, 0, 10, 0, 20, 0,
   30, 31, 0, 40, 0, 41, 0, 50, 51, 52, 6, 227, 1, 70, 5, 64, 119, 15, 0, 0, 0, 0, 73, 69, 78, 68,
   174, 66, 96, 130]

def interlaced : ByteArray := ⟨interlacedList.toArray⟩

def plain : List Event :=
  [Event.info 3 3 8 0 1, Event.row 0 0 (some #[10]), Event.row 0 3 (some #[20]),
    Event.row 0 4 (some #[30, 31]), Event.row 0 5 (some #[40]), Event.row 1 5 (some #[41]),
    Event.row 0 6 (some #[50, 51, 52]), Event.finish #[] none]

def handled : List Event :=
  [Event.info 3 3 8 0 1, Event.row 0 0 (some #[10, 10, 10, 10, 10, 10, 10, 10]),
    Event.row 1 0 (some #[10, 10, 10, 10, 10, 10, 10, 10]),
    Event.row 2 0 (some #[10, 10, 10, 10, 10, 10, 10, 10]), Event.row 0 2 none, Event.row 1 2 none,
    Event.row 2 2 none, Event.row 0 3 (some #[20, 20, 20, 20]),
    Event.row 1 3 (some #[20, 20, 20, 20]), Event.row 2 3 (some #[20, 20, 20, 20]),
    Event.row 0 4 none, Event.row 1 4 none, Event.row 2 4 (some #[30, 30, 31, 31]),
    Event.row 0 5 (some #[40, 40]), Event.row 1 5 (some #[40, 40]), Event.row 2 5 (some #[41, 41]),
    Event.row 0 6 none, Event.row 1 6 (some #[50, 51, 52]), Event.row 2 6 none,
    Event.finish #[] none]

#guard run stored [Op.feedAll] interlaced == plain
#guard run stored (chunked 1 83) interlaced == plain
#guard run stored [Op.setInterlace true, Op.feedAll] interlaced == handled
#guard run stored (Op.setInterlace true :: chunked 3 83) interlaced == handled

/- An error ends the run (`resume` is off); the error event is the last. -/
#guard run stored [Op.feedAll] ⟨#[104, 101, 108, 108, 111, 32, 119, 111]⟩ == [Event.error "Not a PNG file"]
