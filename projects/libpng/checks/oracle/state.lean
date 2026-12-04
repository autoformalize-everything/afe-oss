import Png.Oracle.State

/-!
What task `libpng/oracle/state` provides: libpng's `png_struct` as far as the progressive reader uses it,
the events of a run (the application's callbacks and its warning and error functions), and the way errors
work: `png_error` is a `longjmp`, so it is an exception that leaves the state as it was at the time.
-/

open Png.Oracle.Zlib (stored)
open Png.Oracle.State

#check @Failure
#check @Event
#check @Config
#check @PngStruct
#check @RowInfo
#check @HandleResult
example : PngStruct stored := PngStruct.init stored {}
#check @M
#check (run : M stored Unit → PngStruct stored → Except Failure Unit × PngStruct stored)
#check (error : String → M stored Unit)
#check (warning : String → M stored Unit)
#check (chunkError : String → M stored Unit)
#check (chunkWarning : String → M stored Unit)
#check (benignError : String → M stored Unit)
#check (chunkBenignError : String → M stored Unit)
#check (appError : String → M stored Unit)
#check (appWarning : String → M stored Unit)
#check (chunkNameString : UInt32 → String)

example (s : PngStruct stored) : UInt32 := s.mode
example (s : PngStruct stored) : UInt32 := s.flags
example (s : PngStruct stored) : UInt32 := s.chunkName
example (s : PngStruct stored) : Array Event := s.events

/- The names of the five chunks the reader handles itself (`png_IHDR` and the others, `pngpriv.h`). -/
#guard Name.IHDR == 0x49484452 && Name.PLTE == 0x504C5445 && Name.IDAT == 0x49444154
#guard Name.IEND == 0x49454E44 && Name.tRNS == 0x74524E53

/- `png_format_buffer` (`pngerror.c:379-420`): the name, `": "`, the message; a byte that is not a letter
is written as its hex value in brackets. -/
#guard chunkNameString Name.IHDR == "IHDR"
#guard chunkNameString 0x74653174 == "te[31]t"

/- The `png_struct` that `png_create_read_struct` makes (`pngread.c:50-70`): a read struct whose benign
errors are warnings, in the state that expects the signature. -/
#guard (PngStruct.init stored {}).mode == Mode.isReadStruct
#guard (PngStruct.init stored {}).flags &&& Flag.benignErrorsWarn != 0
#guard (PngStruct.init stored {}).processMode == ProcessMode.sig
#guard (PngStruct.init stored {}).events.size == 0

#guard Mode.haveIhdr == 0x01 && Mode.havePlte == 0x02 && Mode.haveIdat == 0x04
#guard Mode.afterIdat == 0x08 && Mode.haveIend == 0x10 && Mode.haveChunkHeader == 0x100
#guard Mode.havePngSignature == 0x1000 && Mode.haveChunkAfterIdat == 0x2000
#guard Mode.isReadStruct == 0x8000
#guard Flag.zstreamInitialized == 0x2 && Flag.zstreamEnded == 0x8 && Flag.rowInit == 0x40
#guard Flag.crcAncillaryUse == 0x100 && Flag.crcAncillaryNowarn == 0x200
#guard Flag.crcCriticalUse == 0x400 && Flag.crcCriticalIgnore == 0x800
#guard Flag.benignErrorsWarn == 0x100000 && Flag.appWarningsWarn == 0x200000 && Flag.appErrorsWarn == 0x400000
#guard Transformation.interlace == 0x2 && Transformation.packswap == 0x10000
#guard HandleResult.error.toNat == 0 && HandleResult.discarded.toNat == 1
#guard HandleResult.saved.toNat == 2 && HandleResult.ok.toNat == 3
#guard ProcessMode.sig == 0 && ProcessMode.chunk == 1 && ProcessMode.idat == 2 && ProcessMode.done == 6

/- A read struct that has just read an IHDR chunk header. -/
def inIhdr : PngStruct stored := { PngStruct.init stored {} with chunkName := Name.IHDR }

/- A warning goes to the warning callback; a chunk warning has the chunk's name in front. -/
#guard (run (warning "x") inIhdr).2.events == #[Event.warning "x"]
#guard (run (chunkWarning "CRC error") inIhdr).2.events == #[Event.warning "IHDR: CRC error"]

/- A benign error is a warning in a read struct (`pngerror.c:307-335`), with the chunk name when there is one;
with the flag off it is an error. -/
#guard (run (benignError "Too many IDATs found") inIhdr).2.events ==
  #[Event.warning "IHDR: Too many IDATs found"]
#guard (run (benignError "x") { inIhdr with chunkName := 0 }).2.events == #[Event.warning "x"]
#guard (run (chunkBenignError "x") inIhdr).2.events == #[Event.warning "IHDR: x"]
#guard match run (chunkBenignError "x" : M stored Unit) { inIhdr with flags := inIhdr.flags &&& ~~~Flag.benignErrorsWarn } with
  | (.error f, s) => f.msg == "IHDR: x" && s.events == #[Event.error "IHDR: x"]
  | _ => false

/- `png_set_benign_errors` (`pngset.c:1925-1943`) sets or clears three flags together. A new read struct has the first
(`pngread.c:61-62`) and, as this is a stable build, the second (`pngread.c:64-69`, `PNG_RELEASE_BUILD`,
`pngpriv.h:446-448`), not the third: so an application error (`png_app_error`, `pngerror.c:350-361`) is an error until the
application has called `png_set_benign_errors(1)`, and an application warning (`pngerror.c:337-348`) is a warning. -/
#guard (PngStruct.init stored {}).flags &&& Flag.appWarningsWarn != 0
#guard (PngStruct.init stored {}).flags &&& Flag.appErrorsWarn == 0
#guard (PngStruct.init stored { benignErrors := some true }).flags &&& Flag.appErrorsWarn != 0
#guard (PngStruct.init stored { benignErrors := some false }).flags &&&
    (Flag.benignErrorsWarn ||| Flag.appWarningsWarn ||| Flag.appErrorsWarn) == 0
#guard (run (appError "x" : M stored Unit) (PngStruct.init stored {})).2.events == #[Event.error "x"]
#guard (run (appError "x" : M stored Unit) (PngStruct.init stored { benignErrors := some true })).2.events ==
  #[Event.warning "x"]
#guard (run (appWarning "x" : M stored Unit) (PngStruct.init stored {})).2.events == #[Event.warning "x"]
#guard (run (appWarning "x" : M stored Unit) (PngStruct.init stored { benignErrors := some false })).2.events ==
  #[Event.error "x"]

/- An error is an exception that the callback has seen first; the state at that time stays. -/
#guard match run (do warning "w"; error "Not a PNG file" : M stored Unit) (PngStruct.init stored {}) with
  | (.error f, s) => f.msg == "Not a PNG file" && s.events == #[Event.warning "w", Event.error "Not a PNG file"]
  | _ => false
#guard match run (chunkError "bad header (invalid type)" : M stored Unit) { inIhdr with chunkName := 0x74457374 } with
  | (.error f, _) => f.msg == "tEst: bad header (invalid type)"
  | _ => false
