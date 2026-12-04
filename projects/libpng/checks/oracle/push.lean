import Png.Oracle.Push

/-!
What task `libpng/oracle/push` provides: the progressive reader's top level, `png_process_data` and the
modes it switches between (signature, chunks, IDAT): `png_process_some_data`, `png_push_read_sig`,
`png_push_read_chunk`. The traces in the `#guard`s are what libpng 1.6.59 does with the same input,
measured with a reference application that records its callbacks.
-/

open Png.Oracle.Zlib (stored)
open Png.Oracle.State Png.Oracle.Push

#check (processData : ByteArray → M stored Unit)
#check (processSomeData : M stored Unit)
#check (pushReadSig : M stored Unit)
#check (pushReadChunk : M stored Unit)

def base : List UInt8 :=
  [137, 80, 78, 71, 13, 10, 26, 10, 0, 0, 0, 13, 73, 72, 68, 82, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0,
   0, 0, 87, 221, 82, 248, 0, 0, 0, 17, 73, 68, 65, 84, 120, 1, 1, 6, 0, 249, 255, 0, 16, 32, 0,
   48, 64, 1, 118, 0, 161, 159, 112, 134, 228, 0, 0, 0, 0, 73, 69, 78, 68, 174, 66, 96, 130]
def bad : List UInt8 :=
  [137, 80, 78, 71, 13, 10, 26, 10, 0, 0, 0, 13, 73, 72, 68, 82, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0,
   0, 0, 87, 221, 82, 248, 0, 0, 0, 17, 73, 68, 65, 84, 120, 1, 1, 6, 0, 249, 255, 0, 16, 32, 0,
   48, 64, 18, 52, 86, 120, 189, 44, 183, 153, 0, 0, 0, 0, 73, 69, 78, 68, 174, 66, 96, 130]

/- The application calls `png_process_data` once for each piece of the input and stops at the first error. -/
def feedPieces (pieces : List (List UInt8)) : Array Event × Option String :=
  let r := run (pieces.forM (fun p => processData ⟨p.toArray⟩)) (PngStruct.init stored {})
  (r.2.events, match r.1 with | .error f => some f.msg | .ok _ => none)

def cut (n : Nat) (bytes : List UInt8) : List (List UInt8) :=
  if n = 0 then [bytes] else
    (List.range ((bytes.length + n - 1) / n)).map fun i => (bytes.drop (i * n)).take n

def done : Array Event :=
  #[Event.info 2 2 8 0 0, Event.row 0 0 (some #[16, 32]), Event.row 1 0 (some #[48, 64]),
    Event.finish #[] none]

/- The input in one call, in two, and a byte at a time: the same events. -/
#guard (feedPieces [base]).1 == done && (feedPieces [base]).2 == none
#guard (feedPieces (cut 2 base)).1 == done
#guard (feedPieces (cut 7 base)).1 == done
#guard (feedPieces (cut 1 base)).1 == done

/- Chunking changes what a bad Adler-32 does (`oracle/idat`), seen from the top. -/
#guard (feedPieces [bad]).1 == #[Event.info 2 2 8 0 0, Event.row 0 0 (some #[16, 32]),
  Event.warning "IDAT: IDAT: ADLER32 checksum mismatch", Event.finish #[] none]
#guard (feedPieces (cut 1 bad)).1 == #[Event.info 2 2 8 0 0, Event.row 0 0 (some #[16, 32]),
  Event.row 1 0 (some #[48, 64]), Event.warning "Truncated compressed data in IDAT", Event.finish #[] none]

/- The signature (`pngpread.c:147-178`): what is not a PNG, and what looks like text-mode damage. -/
#guard (feedPieces [[104, 101, 108, 108, 111, 32, 119, 111, 114, 108, 100]]).2 == some "Not a PNG file"
#guard (feedPieces [[137, 80, 78, 71, 10, 26, 10, 0, 0, 0, 0]]).2 ==
  some "PNG file corrupted by ASCII conversion"
#guard (feedPieces (cut 1 [137, 80, 78, 88, 13, 10, 26, 10])).2 == some "Not a PNG file"

/- Chunk checks at the top (`pngpread.c:194-288`): an IHDR with a wrong length, IDAT before IHDR. -/
def sig : List UInt8 := [137, 80, 78, 71, 13, 10, 26, 10]
def shortIhdr : List UInt8 :=
  [0, 0, 0, 12, 73, 72, 68, 82, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43, 15, 254, 91]
def idatFirst : List UInt8 :=
  [0, 0, 0, 17, 73, 68, 65, 84, 120, 1, 1, 6, 0, 249, 255, 0, 16, 32, 0, 48, 64, 1, 118, 0, 161,
   159, 112, 134, 228]

#guard (feedPieces [sig ++ shortIhdr]).2 == some "Invalid IHDR length"
#guard (feedPieces [sig ++ idatFirst]).2 == some "Missing IHDR before IDAT"
#guard (feedPieces (cut 1 (sig ++ idatFirst))).2 == some "Missing IHDR before IDAT"
