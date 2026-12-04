import Png.Oracle.State

/-! Unit tests of `Png.Oracle.State`: the state `png_create_read_struct_2` leaves
(`pngread.c:40-80`, `png.c:258-362`), what `Config` changes in it, the wrap-around of the C types,
`png_format_buffer`'s name and cut (`pngerror.c:379-420`) and the order of events around an
error. -/

namespace Png.Test.OracleState

open Png.Oracle.Zlib (stored)
open Png.Oracle.State

/-- A new read struct with the default configuration. -/
def fresh : PngStruct stored := PngStruct.init stored {}

/- The initial values: zero except the mode, the benign-error flags and the library's limits
(`png.c:275-293`; `PNG_USER_*_MAX` of the prebuilt `pnglibconf.h`). -/
#guard fresh.mode == 0x8000
#guard fresh.flags == 0x300000
#guard fresh.processMode == 0
#guard fresh.userWidthMax == 1000000 && fresh.userHeightMax == 1000000
#guard fresh.userChunkCacheMax == 1000 && fresh.userChunkMallocMax == 8000000
#guard fresh.bufferSize == 0 && fresh.saveBufferSize == 0 && fresh.currentBufferSize == 0
#guard fresh.chunkName == 0 && fresh.crc == 0 && fresh.idatSize == 0 && fresh.zowner == 0
#guard fresh.width == 0 && fresh.rowbytes == 0 && fresh.transformations == 0 && fresh.valid == 0
#guard fresh.palette.isEmpty && fresh.infoTransAlpha.isEmpty && fresh.events.isEmpty

/-- A configuration that sets every limit. -/
def limits : Config := { maxWidth := 5, maxHeight := 6, chunkCacheMax := 7, chunkMallocMax := 8 }

/-- A configuration that sets CRC actions of both kinds, and a critical bit of the other kind. -/
def crcs : Config :=
  { crcCritical := Flag.crcCriticalUse ||| Flag.crcCriticalIgnore ||| Flag.crcAncillaryUse,
    crcAncillary := Flag.crcAncillaryNowarn ||| Flag.crcCriticalUse }

/- What the application chose: the limits, and the CRC action bits (only the ones of their kind). -/
#guard (PngStruct.init stored limits).userWidthMax == 5
#guard (PngStruct.init stored limits).userHeightMax == 6
#guard (PngStruct.init stored limits).userChunkCacheMax == 7
#guard (PngStruct.init stored limits).userChunkMallocMax == 8
#guard (PngStruct.init stored crcs).flags == (0x300000 ||| 0xC00 ||| 0x200)

/- `png_set_benign_errors(1)` adds the third flag; `(0)` clears all three. -/
#guard (PngStruct.init stored { benignErrors := some true }).flags == 0x700000
#guard (PngStruct.init stored { benignErrors := some false }).flags == 0

/- The C types wrap: `num_to_check - 4` of `pngpread.c:165`, with `size_t` of 64 bits, and a
`png_byte` count. -/
#guard (({ fresh with bufferSize := 2 } : PngStruct stored).bufferSize - 4) == 0xFFFFFFFFFFFFFFFE
#guard (({ fresh with sigBytes := 255 } : PngStruct stored).sigBytes + 1) == 0

/- The names of the chunks, and `png_format_buffer`'s name: a byte that is not a letter, or in the
gap between the capitals and the lower-case letters, is in brackets. -/
#guard Name.PLTE == 0x504C5445 && Name.tRNS == 0x74524E53
#guard chunkNameString Name.tRNS == "tRNS"
#guard chunkNameString 0 == "[00][00][00][00]"
#guard chunkNameString 0x5B5C5D5E == "[5B][5C][5D][5E]"
#guard chunkNameString 0x40417A7B == "[40]Az[7B]"
#guard chunkNameString 0x5A5F6061 == "Z[5F][60]a"
#guard chunkNameString 0xFF0A1B2C == "[FF][0A][1B][2C]"

/- A chunk message is cut after 195 characters (`pngerror.c:415`); a plain one is not. -/
/-- A message of 300 characters. -/
def long : String := String.ofList (List.replicate 300 'x')
#guard match run (chunkError long : M stored Unit) { fresh with chunkName := Name.IDAT } with
  | (.error f, s) => f.msg == "IDAT: " ++ String.ofList (List.replicate 195 'x') &&
      s.events == #[Event.error f.msg]
  | _ => false
#guard (run (warning long) fresh).2.events == #[Event.warning long]
#guard (run (chunkWarning long) fresh).2.events.size == 1

/- A chunk error with no chunk read yet still gives the four brackets of the zero name. -/
#guard (run (chunkWarning "x") fresh).2.events == #[Event.warning "[00][00][00][00]: x"]

/- A benign error in a struct that is not a read struct has no chunk name (`pngerror.c:309-313`). -/
#guard (run (benignError "x") { fresh with chunkName := Name.IHDR, mode := 0 }).2.events ==
  #[Event.warning "x"]
#guard match run (benignError "x" : M stored Unit)
    { fresh with chunkName := Name.IHDR, flags := 0 } with
  | (.error f, s) => f.msg == "IHDR: x" && s.events == #[Event.error "IHDR: x"]
  | _ => false
#guard match run (benignError "x" : M stored Unit) { fresh with flags := 0 } with
  | (.error f, s) => f.msg == "x" && s.events == #[Event.error "x"]
  | _ => false

/- An error stops what follows it, and keeps what came before it and the state changes of the
steps before it. -/
#guard match run (do modify fun s => { s with crc := 7 }; error "a"; warning "never"
    : M stored Unit) fresh with
  | (.error f, s) => f.msg == "a" && s.crc == 7 && s.events == #[Event.error "a"]
  | _ => false
#guard match run (do warning "a"; chunkWarning "b"; pure 5 : M stored Nat) fresh with
  | (.ok 5, s) => s.events == #[Event.warning "a", Event.warning "[00][00][00][00]: b"]
  | _ => false

/- An error is caught by `tryCatch`, with the state as it was at the `png_error`. -/
#guard match run (tryCatch (do warning "w"; error "e") (fun _ => warning "caught") : M stored Unit)
    fresh with
  | (.ok (), s) => s.events == #[Event.warning "w", Event.error "e", Event.warning "caught"]
  | _ => false

/- `HandleResult` and `RowInfo`: the enumerators of `pngpriv.h:1788-1791`. -/
#guard HandleResult.ok.toNat == 3 && HandleResult.saved.toNat == 2
#guard HandleResult.error != HandleResult.ok
#guard (RowInfo.mk 3 9 2 8 3 24).rowbytes == 9

/- The events compare by what they hold. -/
#guard Event.row 1 0 none != Event.row 1 0 (some #[])
#guard Event.finish #[⟨1, 2, 3⟩] (some #[255]) == Event.finish #[⟨1, 2, 3⟩] (some #[255])

end Png.Test.OracleState
