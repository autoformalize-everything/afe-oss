/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnSound
public import ProofLib.VDec.Lift.FnCert
public import Bzip2ProofLib.Atoms.Compress

/-!
# Decompiled `LowIR` + Translation Certificate for `generateMTFValues` (`.text.generateMTFValues`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.generateMTFValues

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Compress

-- SymId 0: atom:makeMaps_eAtomId (1 args -> 0 rets)
-- SymId 1: memset (3 args -> 1 rets)

private def generateMTFValues_blkBytes_0 : List (BitVec 8) :=
  [0xff#8, 0x03#8, 0x05#8, 0xd1#8, 0xfc#8, 0x5f#8, 0x11#8, 0xa9#8, 0xf6#8, 0x57#8, 0x12#8, 0xa9#8, 0x16#8, 0xdc#8, 0x43#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x13#8, 0xa9#8, 0x14#8, 0x24#8, 0x40#8, 0xf9#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0xfd#8, 0x7b#8, 0x10#8, 0xa9#8, 0xfd#8, 0x03#8, 0x04#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x75#8, 0x7e#8, 0x40#8, 0xb9#8, 0xbf#8, 0x06#8, 0x00#8, 0x31#8, 0xcb#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def generateMTFValues_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .addSubImm .W64 .SUB (.sp) (.sp) 320#12 false },
      { inst := .stp .W64 (.gpr 28#5) (.gpr 23#5) (.Offset (.sp) 0x110#64) },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x120#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 23#5) (.Offset (.gpr 0#5) 0x38#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x130#64) },
      { inst := .ldr .W64 .X64 false (.gpr 20#5) (.Offset (.gpr 0#5) 0x48#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x100#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 256#12 false },
      { inst := .bl 0x0#64, reloc := .call26 0 (.atom makeMaps_eAtomId 0) 1 0 },
      { inst := .ldr .W32 .W32 false (.gpr 21#5) (.Offset (.gpr 19#5) 0x7c#64) },
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 21#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x38#64 } }

private def generateMTFValues_blkBytes_1 : List (BitVec 8) :=
  [0xa8#8, 0x0a#8, 0x00#8, 0x11#8, 0x60#8, 0x82#8, 0x0a#8, 0x91#8, 0xe1#8, 0x03#8, 0x1f#8, 0x2a#8, 0x02#8, 0x7d#8, 0x7e#8, 0xd3#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xbf#8, 0x06#8, 0x00#8, 0x71#8, 0xeb#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def generateMTFValues_blk_1 : FnMachBlock :=
  { startOff := 52,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 21#5) 2#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 19#5) 672#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .bitfield .W64 .UBFM (.gpr 2#5) (.gpr 8#5) 62 31 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "memset" false) 3 1 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x1c#64 } }

private def generateMTFValues_blkBytes_2 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe9#8, 0x03#8, 0x00#8, 0x91#8]

@[expose] def generateMTFValues_blk_2 : FnMachBlock :=
  { startOff := 80,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.sp) 0#12 false }
    ],
    term := none }

private def generateMTFValues_blkBytes_3 : List (BitVec 8) :=
  [0x28#8, 0x69#8, 0x28#8, 0x38#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8, 0xbf#8, 0x02#8, 0x08#8, 0xeb#8, 0xa1#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def generateMTFValues_blk_3 : FnMachBlock :=
  { startOff := 88,
    insts := [
      { inst := .str .B8 (.gpr 8#5) (.RegOffset (.gpr 9#5) (.gpr 8#5) .UXTX 0) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 21#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0xfffffffffffffff4#64 } }

private def generateMTFValues_blkBytes_4 : List (BitVec 8) :=
  [0x70#8, 0x6e#8, 0x40#8, 0xb9#8, 0x1f#8, 0x06#8, 0x00#8, 0x71#8, 0x0b#8, 0x0b#8, 0x00#8, 0x54#8]

@[expose] def generateMTFValues_blk_4 : FnMachBlock :=
  { startOff := 104,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 16#5) (.Offset (.gpr 19#5) 0x6c#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 16#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x160#64 } }

private def generateMTFValues_blkBytes_5 : List (BitVec 8) :=
  [0xef#8, 0x03#8, 0x40#8, 0x39#8, 0xe9#8, 0x03#8, 0x1f#8, 0xaa#8, 0xee#8, 0x03#8, 0x1f#8, 0x2a#8, 0xe8#8, 0x03#8, 0x1f#8, 0x2a#8, 0x6a#8, 0x02#8, 0x06#8, 0x91#8, 0x6b#8, 0x82#8, 0x0a#8, 0x91#8, 0xec#8, 0x03#8, 0x00#8, 0x91#8, 0xed#8, 0x03#8, 0x0f#8, 0x2a#8, 0x0d#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def generateMTFValues_blk_5 : FnMachBlock :=
  { startOff := 116,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 15#5) (.Offset (.sp) 0x0#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.gpr 19#5) 384#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 11#5) (.gpr 19#5) 672#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 12#5) (.sp) 0#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 13#5) (.xzr) (.gpr 15#5) .LSL 0 }
    ],
    term := some { inst := .b 0x34#64 } }

private def generateMTFValues_blkBytes_6 : List (BitVec 8) :=
  [0xef#8, 0x01#8, 0x0c#8, 0x4b#8, 0xef#8, 0x05#8, 0x00#8, 0x11#8, 0x8f#8, 0xda#8, 0x28#8, 0x78#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8, 0x70#8, 0xd9#8, 0x6f#8, 0xb8#8, 0x10#8, 0x06#8, 0x00#8, 0x11#8, 0x70#8, 0xd9#8, 0x2f#8, 0xb8#8, 0xef#8, 0x03#8, 0x0d#8, 0x2a#8, 0x70#8, 0x6e#8, 0x40#8, 0xb9#8]

@[expose] def generateMTFValues_blk_6 : FnMachBlock :=
  { startOff := 152,
    insts := [
      { inst := .addSubShift .W32 .SUB (.gpr 15#5) (.gpr 15#5) (.gpr 12#5) .LSL 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 15#5) (.gpr 15#5) 1#12 false },
      { inst := .str .H16 (.gpr 15#5) (.RegOffset (.gpr 20#5) (.gpr 8#5) .SXTW 1) },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 16#5) (.RegOffset (.gpr 11#5) (.gpr 15#5) .SXTW 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 16#5) (.gpr 16#5) 1#12 false },
      { inst := .str .W32 (.gpr 16#5) (.RegOffset (.gpr 11#5) (.gpr 15#5) .SXTW 2) },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 13#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 16#5) (.Offset (.gpr 19#5) 0x6c#64) }
    ],
    term := none }

private def generateMTFValues_blkBytes_7 : List (BitVec 8) :=
  [0x29#8, 0x05#8, 0x00#8, 0x91#8, 0x3f#8, 0xc1#8, 0x30#8, 0xeb#8, 0xca#8, 0x05#8, 0x00#8, 0x54#8]

@[expose] def generateMTFValues_blk_7 : FnMachBlock :=
  { startOff := 188,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .addSubExt .W64 .SUBS (.xzr) (.gpr 9#5) (.gpr 16#5) .SXTW 0 }
    ],
    term := some { inst := .bCond .GE 0xb8#64 } }

private def generateMTFValues_blkBytes_8 : List (BitVec 8) :=
  [0xd1#8, 0x7a#8, 0x69#8, 0xb8#8, 0x31#8, 0x06#8, 0x00#8, 0x51#8, 0x12#8, 0x7e#8, 0x91#8, 0x0a#8, 0x51#8, 0x02#8, 0x11#8, 0x0b#8, 0xf2#8, 0x03#8, 0x0d#8, 0x2a#8, 0xf1#8, 0xca#8, 0x71#8, 0x38#8, 0x4d#8, 0x69#8, 0x71#8, 0x38#8, 0x5f#8, 0x02#8, 0x0d#8, 0x6b#8, 0x61#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def generateMTFValues_blk_8 : FnMachBlock :=
  { startOff := 200,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 17#5) (.RegOffset (.gpr 22#5) (.gpr 9#5) .UXTX 2) },
      { inst := .addSubImm .W32 .SUB (.gpr 17#5) (.gpr 17#5) 1#12 false },
      { inst := .logicalShift .W32 .AND (.gpr 18#5) (.gpr 16#5) (.gpr 17#5) .ASR 31 },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 18#5) (.gpr 17#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 13#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 17#5) (.RegOffset (.gpr 23#5) (.gpr 17#5) .SXTW 0) },
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.RegOffset (.gpr 10#5) (.gpr 17#5) .UXTX 0) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 18#5) (.gpr 13#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0xc#64 } }

private def generateMTFValues_blkBytes_9 : List (BitVec 8) :=
  [0xce#8, 0x05#8, 0x00#8, 0x11#8, 0xf3#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def generateMTFValues_blk_9 : FnMachBlock :=
  { startOff := 236,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false }
    ],
    term := some { inst := .b 0xffffffffffffffcc#64 } }

private def generateMTFValues_blkBytes_10 : List (BitVec 8) :=
  [0xd0#8, 0x05#8, 0x00#8, 0x71#8, 0xab#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def generateMTFValues_blk_10 : FnMachBlock :=
  { startOff := 244,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.gpr 16#5) (.gpr 14#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x54#64 } }

private def generateMTFValues_blkBytes_11 : List (BitVec 8) :=
  [0x8e#8, 0xc6#8, 0x28#8, 0x8b#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8, 0xd0#8, 0x00#8, 0x00#8, 0x37#8]

@[expose] def generateMTFValues_blk_11 : FnMachBlock :=
  { startOff := 252,
    insts := [
      { inst := .addSubExt .W64 .ADD (.gpr 14#5) (.gpr 20#5) (.gpr 8#5) .SXTW 1 },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .tbz .W32 true (.gpr 16#5) 0 0x18#64 } }

private def generateMTFValues_blkBytes_12 : List (BitVec 8) :=
  [0x72#8, 0x01#8, 0x40#8, 0xb9#8, 0xf1#8, 0x03#8, 0x1f#8, 0x2a#8, 0x52#8, 0x06#8, 0x00#8, 0x11#8, 0x72#8, 0x01#8, 0x00#8, 0xb9#8, 0x05#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def generateMTFValues_blk_12 : FnMachBlock :=
  { startOff := 264,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 18#5) (.Offset (.gpr 11#5) 0x0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 18#5) (.gpr 18#5) 1#12 false },
      { inst := .str .W32 (.gpr 18#5) (.Offset (.gpr 11#5) 0x0#64) }
    ],
    term := some { inst := .b 0x14#64 } }

private def generateMTFValues_blkBytes_13 : List (BitVec 8) :=
  [0x71#8, 0xa6#8, 0x42#8, 0xb9#8, 0x31#8, 0x06#8, 0x00#8, 0x11#8, 0x71#8, 0xa6#8, 0x02#8, 0xb9#8, 0x31#8, 0x00#8, 0x80#8, 0x52#8]

@[expose] def generateMTFValues_blk_13 : FnMachBlock :=
  { startOff := 284,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 17#5) (.Offset (.gpr 19#5) 0x2a4#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 17#5) (.gpr 17#5) 1#12 false },
      { inst := .str .W32 (.gpr 17#5) (.Offset (.gpr 19#5) 0x2a4#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 17#5) 0x1#16 0 }
    ],
    term := none }

private def generateMTFValues_blkBytes_14 : List (BitVec 8) :=
  [0x10#8, 0x0a#8, 0x00#8, 0x71#8, 0xd1#8, 0x25#8, 0x00#8, 0x78#8, 0xab#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def generateMTFValues_blk_14 : FnMachBlock :=
  { startOff := 300,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.gpr 16#5) (.gpr 16#5) 2#12 false },
      { inst := .str .H16 (.gpr 17#5) (.PostIndex (.gpr 14#5) 0x2#64) }
    ],
    term := some { inst := .bCond .LT 0x14#64 } }

private def generateMTFValues_blkBytes_15 : List (BitVec 8) :=
  [0x10#8, 0x7e#8, 0x01#8, 0x53#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8, 0xf0#8, 0xfe#8, 0x07#8, 0x37#8]

@[expose] def generateMTFValues_blk_15 : FnMachBlock :=
  { startOff := 312,
    insts := [
      { inst := .bitfield .W32 .UBFM (.gpr 16#5) (.gpr 16#5) 1 31 },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .tbz .W32 true (.gpr 16#5) 0 0xffffffffffffffdc#64 } }

private def generateMTFValues_blkBytes_16 : List (BitVec 8) :=
  [0xf1#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def generateMTFValues_blk_16 : FnMachBlock :=
  { startOff := 324,
    insts := [
    ],
    term := some { inst := .b 0xffffffffffffffc4#64 } }

private def generateMTFValues_blkBytes_17 : List (BitVec 8) :=
  [0xee#8, 0x03#8, 0x1f#8, 0x2a#8]

@[expose] def generateMTFValues_blk_17 : FnMachBlock :=
  { startOff := 328,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := none }

private def generateMTFValues_blkBytes_18 : List (BitVec 8) :=
  [0xf0#8, 0x07#8, 0x40#8, 0x39#8, 0xef#8, 0x07#8, 0x00#8, 0x39#8, 0x8f#8, 0x01#8, 0x40#8, 0xb2#8, 0xbf#8, 0x01#8, 0x10#8, 0x6b#8, 0xe0#8, 0xf9#8, 0xff#8, 0x54#8]

@[expose] def generateMTFValues_blk_18 : FnMachBlock :=
  { startOff := 332,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 16#5) (.Offset (.sp) 0x1#64) },
      { inst := .str .B8 (.gpr 15#5) (.Offset (.sp) 0x1#64) },
      { inst := .logicalImm .W64 .ORR (.gpr 15#5) (.gpr 12#5) 0x1#64 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 13#5) (.gpr 16#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0xffffffffffffff3c#64 } }

private def generateMTFValues_blkBytes_19 : List (BitVec 8) :=
  [0x8f#8, 0x01#8, 0x40#8, 0xb2#8]

@[expose] def generateMTFValues_blk_19 : FnMachBlock :=
  { startOff := 352,
    insts := [
      { inst := .logicalImm .W64 .ORR (.gpr 15#5) (.gpr 12#5) 0x1#64 }
    ],
    term := none }

private def generateMTFValues_blkBytes_20 : List (BitVec 8) :=
  [0xf1#8, 0x03#8, 0x10#8, 0x2a#8, 0xf0#8, 0x1d#8, 0x40#8, 0x38#8, 0xf1#8, 0x01#8, 0x00#8, 0x39#8, 0xbf#8, 0x01#8, 0x10#8, 0x6b#8, 0x81#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def generateMTFValues_blk_20 : FnMachBlock :=
  { startOff := 356,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 16#5) (.PreIndex (.gpr 15#5) 0x1#64) },
      { inst := .str .B8 (.gpr 17#5) (.Offset (.gpr 15#5) 0x0#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 13#5) (.gpr 16#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0xfffffffffffffff0#64 } }

private def generateMTFValues_blkBytes_21 : List (BitVec 8) :=
  [0xc8#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def generateMTFValues_blk_21 : FnMachBlock :=
  { startOff := 376,
    insts := [
    ],
    term := some { inst := .b 0xffffffffffffff20#64 } }

private def generateMTFValues_blkBytes_22 : List (BitVec 8) :=
  [0xca#8, 0x05#8, 0x00#8, 0x71#8, 0xab#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def generateMTFValues_blk_22 : FnMachBlock :=
  { startOff := 380,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.gpr 10#5) (.gpr 14#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x54#64 } }

private def generateMTFValues_blkBytes_23 : List (BitVec 8) :=
  [0x89#8, 0xc6#8, 0x28#8, 0x8b#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8, 0xca#8, 0x00#8, 0x00#8, 0x37#8]

@[expose] def generateMTFValues_blk_23 : FnMachBlock :=
  { startOff := 388,
    insts := [
      { inst := .addSubExt .W64 .ADD (.gpr 9#5) (.gpr 20#5) (.gpr 8#5) .SXTW 1 },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .tbz .W32 true (.gpr 10#5) 0 0x18#64 } }

private def generateMTFValues_blkBytes_24 : List (BitVec 8) :=
  [0x6c#8, 0xa2#8, 0x42#8, 0xb9#8, 0xeb#8, 0x03#8, 0x1f#8, 0x2a#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x6c#8, 0xa2#8, 0x02#8, 0xb9#8, 0x05#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def generateMTFValues_blk_24 : FnMachBlock :=
  { startOff := 400,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 19#5) 0x2a0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 19#5) 0x2a0#64) }
    ],
    term := some { inst := .b 0x14#64 } }

private def generateMTFValues_blkBytes_25 : List (BitVec 8) :=
  [0x6b#8, 0xa6#8, 0x42#8, 0xb9#8, 0x6b#8, 0x05#8, 0x00#8, 0x11#8, 0x6b#8, 0xa6#8, 0x02#8, 0xb9#8, 0x2b#8, 0x00#8, 0x80#8, 0x52#8]

@[expose] def generateMTFValues_blk_25 : FnMachBlock :=
  { startOff := 420,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 19#5) 0x2a4#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 11#5) (.gpr 11#5) 1#12 false },
      { inst := .str .W32 (.gpr 11#5) (.Offset (.gpr 19#5) 0x2a4#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 11#5) 0x1#16 0 }
    ],
    term := none }

private def generateMTFValues_blkBytes_26 : List (BitVec 8) :=
  [0x4a#8, 0x09#8, 0x00#8, 0x71#8, 0x2b#8, 0x25#8, 0x00#8, 0x78#8, 0xcb#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def generateMTFValues_blk_26 : FnMachBlock :=
  { startOff := 436,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.gpr 10#5) (.gpr 10#5) 2#12 false },
      { inst := .str .H16 (.gpr 11#5) (.PostIndex (.gpr 9#5) 0x2#64) }
    ],
    term := some { inst := .bCond .LT 0x18#64 } }

private def generateMTFValues_blkBytes_27 : List (BitVec 8) :=
  [0x4a#8, 0x7d#8, 0x01#8, 0x53#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8, 0xea#8, 0xfe#8, 0x07#8, 0x37#8]

@[expose] def generateMTFValues_blk_27 : FnMachBlock :=
  { startOff := 448,
    insts := [
      { inst := .bitfield .W32 .UBFM (.gpr 10#5) (.gpr 10#5) 1 31 },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .tbz .W32 true (.gpr 10#5) 0 0xffffffffffffffdc#64 } }

private def generateMTFValues_blkBytes_28 : List (BitVec 8) :=
  [0xf1#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def generateMTFValues_blk_28 : FnMachBlock :=
  { startOff := 460,
    insts := [
    ],
    term := some { inst := .b 0xffffffffffffffc4#64 } }

private def generateMTFValues_blkBytes_29 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x1f#8, 0x2a#8]

@[expose] def generateMTFValues_blk_29 : FnMachBlock :=
  { startOff := 464,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := none }

private def generateMTFValues_blkBytes_30 : List (BitVec 8) :=
  [0xa9#8, 0x06#8, 0x00#8, 0x11#8, 0x89#8, 0xda#8, 0x28#8, 0x78#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8, 0x69#8, 0xca#8, 0x29#8, 0x8b#8, 0x68#8, 0x9e#8, 0x02#8, 0xb9#8, 0xf4#8, 0x4f#8, 0x53#8, 0xa9#8, 0x2a#8, 0xa1#8, 0x42#8, 0xb9#8, 0xf6#8, 0x57#8, 0x52#8, 0xa9#8, 0xfc#8, 0x5f#8, 0x51#8, 0xa9#8, 0xfd#8, 0x7b#8, 0x50#8, 0xa9#8, 0x4a#8, 0x05#8, 0x00#8, 0x11#8, 0x2a#8, 0xa1#8, 0x02#8, 0xb9#8, 0xff#8, 0x03#8, 0x05#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def generateMTFValues_blk_30 : FnMachBlock :=
  { startOff := 468,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 21#5) 1#12 false },
      { inst := .str .H16 (.gpr 9#5) (.RegOffset (.gpr 20#5) (.gpr 8#5) .SXTW 1) },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubExt .W64 .ADD (.gpr 9#5) (.gpr 19#5) (.gpr 9#5) .SXTW 2 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x29c#64) },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x130#64) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x2a0#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x120#64) },
      { inst := .ldp .W64 false (.gpr 28#5) (.gpr 23#5) (.Offset (.sp) 0x110#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x100#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .str .W32 (.gpr 10#5) (.Offset (.gpr 9#5) 0x2a0#64) },
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 320#12 false }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def generateMTFValuesMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.atom makeMaps_eAtomId 0, 1, 0), (.sym "memset" false, 3, 1)],
    blocks := (List.append [generateMTFValues_blk_0, generateMTFValues_blk_1, generateMTFValues_blk_2, generateMTFValues_blk_3, generateMTFValues_blk_4, generateMTFValues_blk_5, generateMTFValues_blk_6, generateMTFValues_blk_7, generateMTFValues_blk_8, generateMTFValues_blk_9, generateMTFValues_blk_10, generateMTFValues_blk_11, generateMTFValues_blk_12, generateMTFValues_blk_13, generateMTFValues_blk_14] [generateMTFValues_blk_15, generateMTFValues_blk_16, generateMTFValues_blk_17, generateMTFValues_blk_18, generateMTFValues_blk_19, generateMTFValues_blk_20, generateMTFValues_blk_21, generateMTFValues_blk_22, generateMTFValues_blk_23, generateMTFValues_blk_24, generateMTFValues_blk_25, generateMTFValues_blk_26, generateMTFValues_blk_27, generateMTFValues_blk_28, generateMTFValues_blk_29, generateMTFValues_blk_30]) }

@[expose] def generateMTFValues_blockIns_c0 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-320), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-320), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-320), symLocs := [(.gpr 9#5, .entrySp (-320)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-320), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-320), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 16#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-320), symLocs := [(.gpr 12#5, .entrySp (-320)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 15#5, .i64), (.gpr 20#5, .i64), (.gpr 8#5, .i64), (.gpr 11#5, .i64), (.gpr 13#5, .i64), (.gpr 19#5, .i64), (.gpr 9#5, .i64), (.gpr 14#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 10#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-320), symLocs := [(.gpr 12#5, .entrySp (-320)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 16#5, .i64), (.gpr 14#5, .i64), (.gpr 22#5, .i64), (.gpr 13#5, .i64), (.gpr 23#5, .i64), (.gpr 10#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 15#5, .i64), (.gpr 11#5, .i64)], hasFlags := false },
  { spOff := (-320), symLocs := [(.gpr 12#5, .entrySp (-320)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 9#5, .i64), (.gpr 16#5, .i64), (.gpr 13#5, .i64), (.gpr 23#5, .i64), (.gpr 10#5, .i64), (.gpr 14#5, .i64), (.gpr 15#5, .i64), (.gpr 20#5, .i64), (.gpr 8#5, .i64), (.gpr 11#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-320), symLocs := [(.gpr 12#5, .entrySp (-320)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 14#5, .i64), (.gpr 9#5, .i64), (.gpr 16#5, .i64), (.gpr 22#5, .i64), (.gpr 13#5, .i64), (.gpr 23#5, .i64), (.gpr 10#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 15#5, .i64), (.gpr 11#5, .i64)], hasFlags := false },
  { spOff := (-320), symLocs := [(.gpr 12#5, .entrySp (-320)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 14#5, .i64), (.gpr 15#5, .i64), (.gpr 13#5, .i64), (.gpr 20#5, .i64), (.gpr 8#5, .i64), (.gpr 11#5, .i64), (.gpr 19#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 10#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-320), symLocs := [(.gpr 12#5, .entrySp (-320)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 8#5, .i64), (.gpr 16#5, .i64), (.gpr 19#5, .i64), (.gpr 11#5, .i64), (.gpr 15#5, .i64), (.gpr 13#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 10#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-320), symLocs := [(.gpr 12#5, .entrySp (-320)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 11#5, .i64), (.gpr 16#5, .i64), (.gpr 14#5, .i64), (.gpr 8#5, .i64), (.gpr 15#5, .i64), (.gpr 13#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 10#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-320), symLocs := [(.gpr 12#5, .entrySp (-320)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 16#5, .i64), (.gpr 14#5, .i64), (.gpr 8#5, .i64), (.gpr 15#5, .i64), (.gpr 13#5, .i64), (.gpr 20#5, .i64), (.gpr 11#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 10#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-320), symLocs := [(.gpr 12#5, .entrySp (-320)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 16#5, .i64), (.gpr 14#5, .i64), (.gpr 17#5, .i64), (.gpr 8#5, .i64), (.gpr 15#5, .i64), (.gpr 13#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 11#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 10#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-320), symLocs := [(.gpr 12#5, .entrySp (-320)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 16#5, .i64), (.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 14#5, .i64), (.gpr 11#5, .i64), (.gpr 15#5, .i64), (.gpr 13#5, .i64), (.gpr 20#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 10#5, .i64), (.gpr 21#5, .i64)], hasFlags := false }
]

@[expose] def generateMTFValues_blockIns_c1 : List FnBlockInHint := [
  { spOff := (-320), symLocs := [(.gpr 12#5, .entrySp (-320)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 11#5, .i64), (.gpr 16#5, .i64), (.gpr 14#5, .i64), (.gpr 8#5, .i64), (.gpr 15#5, .i64), (.gpr 13#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 10#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-320), symLocs := [(.gpr 12#5, .entrySp (-320)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 15#5, .i64), (.gpr 13#5, .i64), (.gpr 20#5, .i64), (.gpr 8#5, .i64), (.gpr 11#5, .i64), (.gpr 19#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 10#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-320), symLocs := [(.gpr 12#5, .entrySp (-320)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 15#5, .i64), (.gpr 13#5, .i64), (.gpr 20#5, .i64), (.gpr 8#5, .i64), (.gpr 11#5, .i64), (.gpr 19#5, .i64), (.gpr 9#5, .i64), (.gpr 14#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 10#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-320), symLocs := [(.gpr 12#5, .entrySp (-320)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 16#5, .i64), (.gpr 13#5, .i64), (.gpr 20#5, .i64), (.gpr 8#5, .i64), (.gpr 11#5, .i64), (.gpr 19#5, .i64), (.gpr 9#5, .i64), (.gpr 14#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 10#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-320), symLocs := [(.gpr 12#5, .entrySp (-320)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 16#5, .i64), (.gpr 15#5, .i64), (.gpr 13#5, .i64), (.gpr 20#5, .i64), (.gpr 8#5, .i64), (.gpr 11#5, .i64), (.gpr 19#5, .i64), (.gpr 9#5, .i64), (.gpr 14#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 10#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-320), symLocs := [(.gpr 12#5, .entrySp (-320)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 15#5, .i64), (.gpr 20#5, .i64), (.gpr 8#5, .i64), (.gpr 11#5, .i64), (.gpr 13#5, .i64), (.gpr 19#5, .i64), (.gpr 9#5, .i64), (.gpr 14#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 10#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-320), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 14#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 8#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-320), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 8#5, .i64), (.gpr 10#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-320), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := (-320), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := (-320), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 11#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 8#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-320), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 9#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-320), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := (-320), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-320), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 8#5, .i64), (.gpr 19#5, .i64)], hasFlags := false }
]

@[expose] def generateMTFValuesHints : FnHints :=
  { layout := {
      frameSize := 320,
      maxCalleeStack := 0,
      regions := [.alloca 0 0 256, .slot 0 256 8, .slot 1 264 8, .slot 2 272 8, .slot 3 280 8, .slot 4 288 8, .slot 5 296 8, .slot 6 304 8, .slot 7 312 8] },
    blockIns := (List.append generateMTFValues_blockIns_c0 generateMTFValues_blockIns_c1),
    retRegs := [] }

-- Block 0 (%0=x0)
@[expose] def generateMTFValues_ir_0 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x38#64) [],  -- %1
      .pure .add64 [1, 0],  -- %2
      .loadPair64 0,  -- %3..%4
      .pure (.const64 0x48#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .X64 false true 0,  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8],  -- %9
      .call 0 [9] 0,  -- call (void)
      .pure (.const64 0x7c#64) [],  -- %10
      .pure .add64 [1, 0],  -- %11
      .load .W32 false false 0,  -- %12
      .pure (.const32 0x1#32) [],  -- %13
      .pure .add32 [1, 0],  -- %14
      .pure .addFlags32 [2, 1],  -- %15
      .pure .zext32to64 [3],  -- %16
      .pure .zext32to64 [4]  -- %17
    ],
    term := .condBr (.flags .LT 2) 4 [8, 1, 10, 14, 13] 1 [0, 8, 10, 14, 13] }

-- Block 1 (%0=x21, %1=x19, %2=x20, %3=x22, %4=x23)
@[expose] def generateMTFValues_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [4],  -- %5
      .pure (.const32 0x2#32) [],  -- %6
      .pure .add32 [1, 0],  -- %7
      .pure (.const64 0x2a0#64) [],  -- %8
      .pure .add64 [7, 0],  -- %9
      .pure (.const32 0x0#32) [],  -- %10
      .pure (.const32 0x0#32) [],  -- %11
      .pure .or32 [1, 0],  -- %12
      .pure .zext32to64 [5],  -- %13
      .pure (.ubfm64 62 31) [0],  -- %14
      .pure .zext32to64 [2],  -- %15
      .call 1 [6, 0, 1] 1,  -- %16
      .pure .trunc64to32 [16],  -- %17
      .pure (.const32 0x1#32) [],  -- %18
      .pure .sub32 [1, 0],  -- %19
      .pure .subFlags32 [2, 1]  -- %20
    ],
    term := .condBr (.flags .LT 0) 4 [19, 20, 18, 17, 16] 2 [20, 19, 18, 17, 16] }

-- Block 2 (%0=x21, %1=x19, %2=x20, %3=x22, %4=x23)
@[expose] def generateMTFValues_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %5
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [1, 0]  -- %7
    ],
    term := .jump 3 [0, 7, 6, 5, 4, 3] }

-- Block 3 (%0=x8, %1=x21, %2=x19, %3=x20, %4=x22, %5=x23)
@[expose] def generateMTFValues_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %6
      .pure .add64 [0, 6],  -- %7
      .pure .trunc64to32 [7],  -- %8
      .store .B8 1 0,  -- effect
      .pure (.const64 0x1#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .pure .sub64 [9, 0],  -- %11
      .pure .subFlags64 [10, 1]  -- %12
    ],
    term := .condBr (.flags .NE 0) 3 [2, 11, 10, 9, 8, 7] 4 [10, 11, 9, 8, 7] }

-- Block 4 (%0=x19, %1=x21, %2=x20, %3=x22, %4=x23)
@[expose] def generateMTFValues_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x6c#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .W32 false false 0,  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure .sub32 [1, 0],  -- %9
      .pure .subFlags32 [2, 1],  -- %10
      .pure .zext32to64 [3]  -- %11
    ],
    term := .condBr (.flags .LT 1) 29 [10, 9, 11] 5 [11, 8, 0, 7, 9, 10] }

-- Block 5 (%0=x19, %1=x22, %2=x16, %3=x23, %4=x20, %5=x21)
@[expose] def generateMTFValues_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %6
      .load .B8 false false 0,  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [1, 0],  -- %10
      .pure (.const32 0x0#32) [],  -- %11
      .pure (.const32 0x0#32) [],  -- %12
      .pure .or32 [1, 0],  -- %13
      .pure (.const32 0x0#32) [],  -- %14
      .pure (.const32 0x0#32) [],  -- %15
      .pure .or32 [1, 0],  -- %16
      .pure (.const64 0x180#64) [],  -- %17
      .pure .add64 [17, 0],  -- %18
      .pure (.const64 0x2a0#64) [],  -- %19
      .pure .add64 [19, 0],  -- %20
      .pure (.const32 0x0#32) [],  -- %21
      .pure .or32 [0, 14],  -- %22
      .pure .zext32to64 [0],  -- %23
      .pure .zext32to64 [10],  -- %24
      .pure .zext32to64 [17],  -- %25
      .pure .zext32to64 [9]  -- %26
    ],
    term := .jump 8 [25, 16, 24, 3, 23, 8, 2, 1, 22, 0, 6, 26, 21] }

-- Block 6 (%0=x15, %1=x20, %2=x8, %3=x11, %4=x13, %5=x19, %6=x9, %7=x14, %8=x22, %9=x23, %10=x10, %11=x21)
@[expose] def generateMTFValues_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [11],  -- %12
      .pure (.allocaAddr 0 0) [],  -- %13
      .pure .trunc64to32 [0],  -- %14
      .pure .sub32 [2, 0],  -- %15
      .pure (.const32 0x1#32) [],  -- %16
      .pure .add32 [1, 0],  -- %17
      .pure .trunc64to32 [15],  -- %18
      .pure .sext32to64 [0],  -- %19
      .pure (.shl64Imm 1) [0],  -- %20
      .pure .add64 [19, 0],  -- %21
      .store .H16 0 4,  -- effect
      .pure .trunc64to32 [19],  -- %22
      .pure (.const32 0x1#32) [],  -- %23
      .pure .add32 [1, 0],  -- %24
      .pure .sext32to64 [7],  -- %25
      .pure (.shl64Imm 2) [0],  -- %26
      .pure .add64 [23, 0],  -- %27
      .load .W32 false false 0,  -- %28
      .pure (.const32 0x1#32) [],  -- %29
      .pure .add32 [1, 0],  -- %30
      .pure .sext32to64 [13],  -- %31
      .pure (.shl64Imm 2) [0],  -- %32
      .pure .add64 [29, 0],  -- %33
      .store .W32 0 3,  -- effect
      .pure (.const32 0x0#32) [],  -- %34
      .pure .trunc64to32 [30],  -- %35
      .pure .or32 [1, 0],  -- %36
      .pure (.const64 0x6c#64) [],  -- %37
      .pure .add64 [32, 0],  -- %38
      .load .W32 false false 0,  -- %39
      .pure .zext32to64 [0],  -- %40
      .pure .zext32to64 [16],  -- %41
      .pure .zext32to64 [5]  -- %42
    ],
    term := .jump 7 [36, 2, 35, 34, 38, 33, 32, 31, 41, 1, 37, 0, 39] }

-- Block 7 (%0=x9, %1=x16, %2=x14, %3=x22, %4=x13, %5=x23, %6=x10, %7=x21, %8=x20, %9=x8, %10=x19, %11=x15, %12=x11)
@[expose] def generateMTFValues_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %13
      .pure .add64 [13, 0],  -- %14
      .pure .trunc64to32 [13],  -- %15
      .pure .sext32to64 [0],  -- %16
      .pure .sub64 [2, 0],  -- %17
      .pure .subFlags64 [3, 1]  -- %18
    ],
    term := .condBr (.flags .GE 0) 22 [16, 11, 10, 9, 8] 8 [15, 4, 17, 14, 13, 12, 16, 7, 10, 9, 6, 8, 11] }

-- Block 8 (%0=x22, %1=x9, %2=x16, %3=x13, %4=x23, %5=x10, %6=x14, %7=x15, %8=x20, %9=x8, %10=x11, %11=x19, %12=x21)
@[expose] def generateMTFValues_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [11],  -- %13
      .pure .add64 [13, 0],  -- %14
      .load .W32 false false 0,  -- %15
      .pure (.const32 0x1#32) [],  -- %16
      .pure .sub32 [1, 0],  -- %17
      .pure .trunc64to32 [15],  -- %18
      .pure (.asr32Imm 31) [1],  -- %19
      .pure .and32 [1, 0],  -- %20
      .pure .add32 [0, 3],  -- %21
      .pure (.const32 0x0#32) [],  -- %22
      .pure .trunc64to32 [19],  -- %23
      .pure .or32 [1, 0],  -- %24
      .pure .sext32to64 [3],  -- %25
      .pure .add64 [21, 0],  -- %26
      .load .B8 false false 0,  -- %27
      .pure .zext32to64 [0],  -- %28
      .pure .add64 [23, 0],  -- %29
      .load .B8 false false 0,  -- %30
      .pure .sub32 [6, 0],  -- %31
      .pure .subFlags32 [7, 1],  -- %32
      .pure .zext32to64 [2],  -- %33
      .pure .zext32to64 [3]  -- %34
    ],
    term := .condBr (.flags .NE 2) 10 [28, 27, 1, 26, 25, 24, 23, 33, 34, 30, 29, 22] 9 [28, 33, 32, 34, 0, 30, 29, 22, 26, 25, 23, 27, 24] }

-- Block 9 (%0=x14, %1=x9, %2=x16, %3=x22, %4=x13, %5=x23, %6=x10, %7=x21, %8=x20, %9=x8, %10=x19, %11=x15, %12=x11)
@[expose] def generateMTFValues_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [12],  -- %13
      .pure (.const32 0x1#32) [],  -- %14
      .pure .add32 [1, 0],  -- %15
      .pure .zext32to64 [0]  -- %16
    ],
    term := .jump 7 [15, 14, 0, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

-- Block 10 (%0=x14, %1=x15, %2=x13, %3=x20, %4=x8, %5=x11, %6=x19, %7=x9, %8=x22, %9=x23, %10=x10, %11=x21)
@[expose] def generateMTFValues_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [11],  -- %12
      .pure (.const32 0x1#32) [],  -- %13
      .pure .sub32 [1, 0],  -- %14
      .pure .subFlags32 [2, 1],  -- %15
      .pure .zext32to64 [1]  -- %16
    ],
    term := .condBr (.flags .LT 1) 18 [15, 14, 13, 12, 11, 10, 9, 16, 8, 7, 6, 5] 11 [13, 12, 0, 10, 11, 15, 14, 9, 8, 7, 6, 5] }

-- Block 11 (%0=x20, %1=x8, %2=x16, %3=x19, %4=x11, %5=x15, %6=x13, %7=x9, %8=x22, %9=x23, %10=x10, %11=x21)
@[expose] def generateMTFValues_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [10],  -- %12
      .pure .sext32to64 [0],  -- %13
      .pure (.shl64Imm 1) [0],  -- %14
      .pure .add64 [14, 0],  -- %15
      .pure .trunc64to32 [14],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure .add32 [1, 0],  -- %18
      .pure .zext32to64 [0],  -- %19
      .pure .zext32to64 [1]  -- %20
    ],
    term := .condBr (.bitOne64 18 0) 13 [17, 18, 5, 1, 15, 14, 20, 16, 13, 12, 11, 10, 9] 12 [16, 18, 5, 0, 15, 14, 17, 20, 13, 12, 11, 10, 9] }

-- Block 12 (%0=x11, %1=x16, %2=x14, %3=x8, %4=x15, %5=x13, %6=x19, %7=x20, %8=x9, %9=x22, %10=x23, %11=x10, %12=x21)
@[expose] def generateMTFValues_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .W32 false false 12,  -- %13
      .pure (.const32 0x0#32) [],  -- %14
      .pure (.const32 0x0#32) [],  -- %15
      .pure .or32 [1, 0],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure .add32 [4, 0],  -- %18
      .store .W32 18 0,  -- effect
      .pure .zext32to64 [2]  -- %19
    ],
    term := .jump 14 [18, 17, 0, 16, 15, 14, 13, 12, 19, 11, 10, 9, 8, 7] }

-- Block 13 (%0=x19, %1=x16, %2=x14, %3=x8, %4=x15, %5=x13, %6=x20, %7=x11, %8=x9, %9=x22, %10=x23, %11=x10, %12=x21)
@[expose] def generateMTFValues_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x2a4#64) [],  -- %13
      .pure .add64 [13, 0],  -- %14
      .load .W32 false false 0,  -- %15
      .pure (.const32 0x1#32) [],  -- %16
      .pure .add32 [1, 0],  -- %17
      .pure (.const64 0x2a4#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .store .W32 0 2,  -- effect
      .pure (.const32 0x1#32) [],  -- %20
      .pure .zext32to64 [0]  -- %21
    ],
    term := .jump 14 [20, 19, 0, 18, 17, 16, 21, 15, 14, 13, 12, 11, 10, 9] }

-- Block 14 (%0=x16, %1=x14, %2=x17, %3=x8, %4=x15, %5=x13, %6=x19, %7=x20, %8=x11, %9=x9, %10=x22, %11=x23, %12=x10, %13=x21)
@[expose] def generateMTFValues_ir_14 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [13],  -- %14
      .pure (.const32 0x2#32) [],  -- %15
      .pure .sub32 [1, 0],  -- %16
      .pure .subFlags32 [2, 1],  -- %17
      .pure (.const64 0x2#64) [],  -- %18
      .pure .add64 [17, 0],  -- %19
      .pure .trunc64to32 [17],  -- %20
      .store .H16 19 0,  -- effect
      .pure .zext32to64 [4]  -- %21
    ],
    term := .condBr (.flags .LT 4) 17 [17, 16, 14, 18, 13, 15, 12, 11, 10, 9, 8] 15 [0, 18, 15, 2, 13, 17, 16, 14, 12, 11, 10, 9, 8] }

-- Block 15 (%0=x16, %1=x8, %2=x19, %3=x14, %4=x11, %5=x15, %6=x13, %7=x20, %8=x9, %9=x22, %10=x23, %11=x10, %12=x21)
@[expose] def generateMTFValues_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [12],  -- %13
      .pure (.lsr32Imm 1) [0],  -- %14
      .pure .trunc64to32 [13],  -- %15
      .pure (.const32 0x1#32) [],  -- %16
      .pure .add32 [1, 0],  -- %17
      .pure .zext32to64 [3],  -- %18
      .pure .zext32to64 [4],  -- %19
      .pure .zext32to64 [2],  -- %20
      .pure .zext32to64 [6],  -- %21
      .pure .zext32to64 [4]  -- %22
    ],
    term := .condBr (.bitOne64 4 0) 13 [20, 3, 19, 2, 17, 16, 15, 18, 14, 13, 12, 11, 10] 16 [18, 1, 19, 0, 17, 16, 20, 15, 14, 13, 12, 11, 10] }

-- Block 16 (%0=x11, %1=x16, %2=x14, %3=x8, %4=x15, %5=x13, %6=x19, %7=x20, %8=x9, %9=x22, %10=x23, %11=x10, %12=x21)
@[expose] def generateMTFValues_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 12 [12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }

-- Block 17 (%0=x15, %1=x13, %2=x20, %3=x8, %4=x11, %5=x19, %6=x9, %7=x22, %8=x23, %9=x10, %10=x21)
@[expose] def generateMTFValues_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %11
      .pure (.const32 0x0#32) [],  -- %12
      .pure .or32 [1, 0],  -- %13
      .pure .zext32to64 [0]  -- %14
    ],
    term := .jump 18 [14, 13, 12, 11, 10, 9, 8, 0, 7, 6, 5, 4] }

-- Block 18 (%0=x15, %1=x13, %2=x20, %3=x8, %4=x11, %5=x19, %6=x9, %7=x14, %8=x22, %9=x23, %10=x10, %11=x21)
@[expose] def generateMTFValues_ir_18 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %12
      .pure (.const64 0x1#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .load .B8 false false 0,  -- %15
      .pure (.allocaAddr 0 0) [],  -- %16
      .pure (.const64 0x1#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .pure .trunc64to32 [18],  -- %19
      .store .B8 1 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %20
      .pure (.const64 0x1#64) [],  -- %21
      .pure .or64 [1, 0],  -- %22
      .pure .trunc64to32 [21],  -- %23
      .pure .sub32 [0, 8],  -- %24
      .pure .subFlags32 [1, 9],  -- %25
      .pure .zext32to64 [10]  -- %26
    ],
    term := .condBr (.flags .EQ 1) 6 [4, 24, 23, 22, 25, 21, 20, 19, 18, 17, 16, 15] 19 [0, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15] }

-- Block 19 (%0=x16, %1=x13, %2=x20, %3=x8, %4=x11, %5=x19, %6=x9, %7=x14, %8=x22, %9=x23, %10=x10, %11=x21)
@[expose] def generateMTFValues_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %12
      .pure (.const64 0x1#64) [],  -- %13
      .pure .or64 [1, 0]  -- %14
    ],
    term := .jump 20 [14, 0, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3] }

-- Block 20 (%0=x16, %1=x15, %2=x13, %3=x20, %4=x8, %5=x11, %6=x19, %7=x9, %8=x14, %9=x22, %10=x23, %11=x10, %12=x21)
@[expose] def generateMTFValues_ir_20 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %13
      .pure .trunc64to32 [13],  -- %14
      .pure .or32 [1, 0],  -- %15
      .pure (.const64 0x1#64) [],  -- %16
      .pure .add64 [15, 0],  -- %17
      .load .B8 false false 0,  -- %18
      .store .B8 1 3,  -- effect
      .pure .trunc64to32 [16],  -- %19
      .pure .sub32 [0, 1],  -- %20
      .pure .subFlags32 [1, 2],  -- %21
      .pure .zext32to64 [3]  -- %22
    ],
    term := .condBr (.flags .NE 1) 20 [0, 5, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10] 21 [5, 19, 18, 17, 20, 16, 15, 14, 13, 12, 11, 10] }

-- Block 21 (%0=x15, %1=x20, %2=x8, %3=x11, %4=x13, %5=x19, %6=x9, %7=x14, %8=x22, %9=x23, %10=x10, %11=x21)
@[expose] def generateMTFValues_ir_21 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 6 [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }

-- Block 22 (%0=x14, %1=x21, %2=x20, %3=x8, %4=x19)
@[expose] def generateMTFValues_ir_22 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [4],  -- %5
      .pure (.const32 0x1#32) [],  -- %6
      .pure .sub32 [1, 0],  -- %7
      .pure .subFlags32 [2, 1],  -- %8
      .pure .zext32to64 [1]  -- %9
    ],
    term := .condBr (.flags .LT 1) 30 [8, 7, 6, 5] 23 [7, 6, 0, 5, 8] }

-- Block 23 (%0=x20, %1=x8, %2=x10, %3=x19, %4=x21)
@[expose] def generateMTFValues_ir_23 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [3],  -- %5
      .pure .sext32to64 [0],  -- %6
      .pure (.shl64Imm 1) [0],  -- %7
      .pure .add64 [7, 0],  -- %8
      .pure .trunc64to32 [7],  -- %9
      .pure (.const32 0x1#32) [],  -- %10
      .pure .add32 [1, 0],  -- %11
      .pure .zext32to64 [0],  -- %12
      .pure .zext32to64 [1]  -- %13
    ],
    term := .condBr (.bitOne64 11 0) 25 [10, 11, 5, 9, 13, 1] 24 [10, 11, 5, 9, 13, 0] }

-- Block 24 (%0=x19, %1=x10, %2=x9, %3=x21, %4=x20, %5=x8)
@[expose] def generateMTFValues_ir_24 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x2a0#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .load .W32 false false 0,  -- %8
      .pure (.const32 0x0#32) [],  -- %9
      .pure (.const32 0x0#32) [],  -- %10
      .pure .or32 [1, 0],  -- %11
      .pure (.const32 0x1#32) [],  -- %12
      .pure .add32 [4, 0],  -- %13
      .pure (.const64 0x2a0#64) [],  -- %14
      .pure .add64 [14, 0],  -- %15
      .store .W32 0 2,  -- effect
      .pure .zext32to64 [4]  -- %16
    ],
    term := .jump 26 [15, 14, 0, 13, 12, 11, 16] }

-- Block 25 (%0=x19, %1=x10, %2=x9, %3=x21, %4=x20, %5=x8)
@[expose] def generateMTFValues_ir_25 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x2a4#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .load .W32 false false 0,  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .add32 [1, 0],  -- %10
      .pure (.const64 0x2a4#64) [],  -- %11
      .pure .add64 [11, 0],  -- %12
      .store .W32 0 2,  -- effect
      .pure (.const32 0x1#32) [],  -- %13
      .pure .zext32to64 [0]  -- %14
    ],
    term := .jump 26 [13, 12, 0, 11, 10, 9, 14] }

-- Block 26 (%0=x10, %1=x9, %2=x11, %3=x21, %4=x20, %5=x8, %6=x19)
@[expose] def generateMTFValues_ir_26 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [6],  -- %7
      .pure (.const32 0x2#32) [],  -- %8
      .pure .sub32 [1, 0],  -- %9
      .pure .subFlags32 [2, 1],  -- %10
      .pure (.const64 0x2#64) [],  -- %11
      .pure .add64 [10, 0],  -- %12
      .pure .trunc64to32 [10],  -- %13
      .store .H16 12 0,  -- effect
      .pure .zext32to64 [4]  -- %14
    ],
    term := .condBr (.flags .LT 4) 30 [11, 10, 9, 8] 27 [0, 9, 8, 2, 11, 10] }

-- Block 27 (%0=x10, %1=x8, %2=x19, %3=x9, %4=x21, %5=x20)
@[expose] def generateMTFValues_ir_27 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5],  -- %6
      .pure (.lsr32Imm 1) [0],  -- %7
      .pure .trunc64to32 [6],  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .add32 [1, 0],  -- %10
      .pure .zext32to64 [3],  -- %11
      .pure .zext32to64 [4],  -- %12
      .pure .zext32to64 [2],  -- %13
      .pure .zext32to64 [6],  -- %14
      .pure .zext32to64 [4]  -- %15
    ],
    term := .condBr (.bitOne64 4 0) 25 [13, 3, 12, 11, 10, 2] 28 [13, 1, 12, 11, 10, 0] }

-- Block 28 (%0=x19, %1=x10, %2=x9, %3=x21, %4=x20, %5=x8)
@[expose] def generateMTFValues_ir_28 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 24 [5, 4, 3, 2, 1, 0] }

-- Block 29 (%0=x21, %1=x20, %2=x19)
@[expose] def generateMTFValues_ir_29 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %3
      .pure (.const32 0x0#32) [],  -- %4
      .pure .or32 [1, 0],  -- %5
      .pure .zext32to64 [0]  -- %6
    ],
    term := .jump 30 [6, 5, 0, 4] }

-- Block 30 (%0=x21, %1=x20, %2=x8, %3=x19)
@[expose] def generateMTFValues_ir_30 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [3],  -- %4
      .pure (.const32 0x1#32) [],  -- %5
      .pure .add32 [1, 0],  -- %6
      .pure .trunc64to32 [4],  -- %7
      .pure .sext32to64 [0],  -- %8
      .pure (.shl64Imm 1) [0],  -- %9
      .pure .add64 [8, 0],  -- %10
      .store .H16 0 4,  -- effect
      .pure .trunc64to32 [8],  -- %11
      .pure (.const32 0x1#32) [],  -- %12
      .pure .add32 [1, 0],  -- %13
      .pure .sext32to64 [7],  -- %14
      .pure (.shl64Imm 2) [0],  -- %15
      .pure .add64 [12, 0],  -- %16
      .pure (.const64 0x29c#64) [],  -- %17
      .pure .add64 [14, 0],  -- %18
      .store .W32 0 5,  -- effect
      .pure (.const64 0x2a0#64) [],  -- %19
      .pure .add64 [3, 0],  -- %20
      .load .W32 false false 0,  -- %21
      .pure (.const32 0x1#32) [],  -- %22
      .pure .add32 [1, 0],  -- %23
      .pure (.const64 0x2a0#64) [],  -- %24
      .pure .add64 [8, 0],  -- %25
      .store .W32 0 2  -- effect
    ],
    term := .ret [] }

@[expose] def generateMTFValuesIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64],
    retTys := [],
    allocas := [256],
    blocks := (List.append [generateMTFValues_ir_0, generateMTFValues_ir_1, generateMTFValues_ir_2, generateMTFValues_ir_3, generateMTFValues_ir_4, generateMTFValues_ir_5, generateMTFValues_ir_6, generateMTFValues_ir_7, generateMTFValues_ir_8, generateMTFValues_ir_9, generateMTFValues_ir_10, generateMTFValues_ir_11, generateMTFValues_ir_12, generateMTFValues_ir_13, generateMTFValues_ir_14] [generateMTFValues_ir_15, generateMTFValues_ir_16, generateMTFValues_ir_17, generateMTFValues_ir_18, generateMTFValues_ir_19, generateMTFValues_ir_20, generateMTFValues_ir_21, generateMTFValues_ir_22, generateMTFValues_ir_23, generateMTFValues_ir_24, generateMTFValues_ir_25, generateMTFValues_ir_26, generateMTFValues_ir_27, generateMTFValues_ir_28, generateMTFValues_ir_29, generateMTFValues_ir_30]) }

private def generateMTFValuesBlockOffs : List Nat := (List.append [0, 52, 80, 88, 104, 116, 152, 188, 200, 236, 244, 252, 264, 284, 300] [312, 324, 328, 332, 352, 356, 376, 380, 388, 400, 420, 436, 448, 460, 464, 468])

private def generateMTFValuesChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append [([], generateMTFValues_blkBytes_0), ([], generateMTFValues_blkBytes_1), ([], generateMTFValues_blkBytes_2), ([], generateMTFValues_blkBytes_3), ([], generateMTFValues_blkBytes_4), ([], generateMTFValues_blkBytes_5), ([], generateMTFValues_blkBytes_6), ([], generateMTFValues_blkBytes_7), ([], generateMTFValues_blkBytes_8), ([], generateMTFValues_blkBytes_9), ([], generateMTFValues_blkBytes_10), ([], generateMTFValues_blkBytes_11), ([], generateMTFValues_blkBytes_12), ([], generateMTFValues_blkBytes_13), ([], generateMTFValues_blkBytes_14)] [([], generateMTFValues_blkBytes_15), ([], generateMTFValues_blkBytes_16), ([], generateMTFValues_blkBytes_17), ([], generateMTFValues_blkBytes_18), ([], generateMTFValues_blkBytes_19), ([], generateMTFValues_blkBytes_20), ([], generateMTFValues_blkBytes_21), ([], generateMTFValues_blkBytes_22), ([], generateMTFValues_blkBytes_23), ([], generateMTFValues_blkBytes_24), ([], generateMTFValues_blkBytes_25), ([], generateMTFValues_blkBytes_26), ([], generateMTFValues_blkBytes_27), ([], generateMTFValues_blkBytes_28), ([], generateMTFValues_blkBytes_29), ([], generateMTFValues_blkBytes_30)])

private def generateMTFValuesTail : List (BitVec 8) := []

private theorem generateMTFValues_meta_ok :
    checkFnCertMeta generateMTFValuesAtom generateMTFValuesMachCFG generateMTFValuesHints generateMTFValuesIR generateMTFValuesChunks generateMTFValuesTail generateMTFValuesBlockOffs = true := by
  decide +kernel

private theorem generateMTFValues_blk0_mach :
    checkFnMachBlockBytes generateMTFValuesAtom.relocs generateMTFValues_blkBytes_0 generateMTFValues_blk_0 = true := by
  decide +kernel
private theorem generateMTFValues_blk0_lift :
    (liftFnBlockFast generateMTFValuesBlockOffs generateMTFValuesHints 0 generateMTFValues_blk_0 == some generateMTFValues_ir_0) = true := by
  decide +kernel
private theorem generateMTFValues_blk1_mach :
    checkFnMachBlockBytes generateMTFValuesAtom.relocs generateMTFValues_blkBytes_1 generateMTFValues_blk_1 = true := by
  decide +kernel
private theorem generateMTFValues_blk1_lift :
    (liftFnBlockFast generateMTFValuesBlockOffs generateMTFValuesHints 1 generateMTFValues_blk_1 == some generateMTFValues_ir_1) = true := by
  decide +kernel
private theorem generateMTFValues_blk2_mach :
    checkFnMachBlockBytes generateMTFValuesAtom.relocs generateMTFValues_blkBytes_2 generateMTFValues_blk_2 = true := by
  decide +kernel
private theorem generateMTFValues_blk2_lift :
    (liftFnBlockFast generateMTFValuesBlockOffs generateMTFValuesHints 2 generateMTFValues_blk_2 == some generateMTFValues_ir_2) = true := by
  decide +kernel
private theorem generateMTFValues_blk3_mach :
    checkFnMachBlockBytes generateMTFValuesAtom.relocs generateMTFValues_blkBytes_3 generateMTFValues_blk_3 = true := by
  decide +kernel
private theorem generateMTFValues_blk3_lift :
    (liftFnBlockFast generateMTFValuesBlockOffs generateMTFValuesHints 3 generateMTFValues_blk_3 == some generateMTFValues_ir_3) = true := by
  decide +kernel
private theorem generateMTFValues_blk4_mach :
    checkFnMachBlockBytes generateMTFValuesAtom.relocs generateMTFValues_blkBytes_4 generateMTFValues_blk_4 = true := by
  decide +kernel
private theorem generateMTFValues_blk4_lift :
    (liftFnBlockFast generateMTFValuesBlockOffs generateMTFValuesHints 4 generateMTFValues_blk_4 == some generateMTFValues_ir_4) = true := by
  decide +kernel
private theorem generateMTFValues_blk5_mach :
    checkFnMachBlockBytes generateMTFValuesAtom.relocs generateMTFValues_blkBytes_5 generateMTFValues_blk_5 = true := by
  decide +kernel
private theorem generateMTFValues_blk5_lift :
    (liftFnBlockFast generateMTFValuesBlockOffs generateMTFValuesHints 5 generateMTFValues_blk_5 == some generateMTFValues_ir_5) = true := by
  decide +kernel
private theorem generateMTFValues_blk6_mach :
    checkFnMachBlockBytes generateMTFValuesAtom.relocs generateMTFValues_blkBytes_6 generateMTFValues_blk_6 = true := by
  decide +kernel
private theorem generateMTFValues_blk6_lift :
    (liftFnBlockFast generateMTFValuesBlockOffs generateMTFValuesHints 6 generateMTFValues_blk_6 == some generateMTFValues_ir_6) = true := by
  decide +kernel
private theorem generateMTFValues_blk7_mach :
    checkFnMachBlockBytes generateMTFValuesAtom.relocs generateMTFValues_blkBytes_7 generateMTFValues_blk_7 = true := by
  decide +kernel
private theorem generateMTFValues_blk7_lift :
    (liftFnBlockFast generateMTFValuesBlockOffs generateMTFValuesHints 7 generateMTFValues_blk_7 == some generateMTFValues_ir_7) = true := by
  decide +kernel
private theorem generateMTFValues_blk8_mach :
    checkFnMachBlockBytes generateMTFValuesAtom.relocs generateMTFValues_blkBytes_8 generateMTFValues_blk_8 = true := by
  decide +kernel
private theorem generateMTFValues_blk8_lift :
    (liftFnBlockFast generateMTFValuesBlockOffs generateMTFValuesHints 8 generateMTFValues_blk_8 == some generateMTFValues_ir_8) = true := by
  decide +kernel
private theorem generateMTFValues_blk9_mach :
    checkFnMachBlockBytes generateMTFValuesAtom.relocs generateMTFValues_blkBytes_9 generateMTFValues_blk_9 = true := by
  decide +kernel
private theorem generateMTFValues_blk9_lift :
    (liftFnBlockFast generateMTFValuesBlockOffs generateMTFValuesHints 9 generateMTFValues_blk_9 == some generateMTFValues_ir_9) = true := by
  decide +kernel
private theorem generateMTFValues_blk10_mach :
    checkFnMachBlockBytes generateMTFValuesAtom.relocs generateMTFValues_blkBytes_10 generateMTFValues_blk_10 = true := by
  decide +kernel
private theorem generateMTFValues_blk10_lift :
    (liftFnBlockFast generateMTFValuesBlockOffs generateMTFValuesHints 10 generateMTFValues_blk_10 == some generateMTFValues_ir_10) = true := by
  decide +kernel
private theorem generateMTFValues_blk11_mach :
    checkFnMachBlockBytes generateMTFValuesAtom.relocs generateMTFValues_blkBytes_11 generateMTFValues_blk_11 = true := by
  decide +kernel
private theorem generateMTFValues_blk11_lift :
    (liftFnBlockFast generateMTFValuesBlockOffs generateMTFValuesHints 11 generateMTFValues_blk_11 == some generateMTFValues_ir_11) = true := by
  decide +kernel
private theorem generateMTFValues_blk12_mach :
    checkFnMachBlockBytes generateMTFValuesAtom.relocs generateMTFValues_blkBytes_12 generateMTFValues_blk_12 = true := by
  decide +kernel
private theorem generateMTFValues_blk12_lift :
    (liftFnBlockFast generateMTFValuesBlockOffs generateMTFValuesHints 12 generateMTFValues_blk_12 == some generateMTFValues_ir_12) = true := by
  decide +kernel
private theorem generateMTFValues_blk13_mach :
    checkFnMachBlockBytes generateMTFValuesAtom.relocs generateMTFValues_blkBytes_13 generateMTFValues_blk_13 = true := by
  decide +kernel
private theorem generateMTFValues_blk13_lift :
    (liftFnBlockFast generateMTFValuesBlockOffs generateMTFValuesHints 13 generateMTFValues_blk_13 == some generateMTFValues_ir_13) = true := by
  decide +kernel
private theorem generateMTFValues_blk14_mach :
    checkFnMachBlockBytes generateMTFValuesAtom.relocs generateMTFValues_blkBytes_14 generateMTFValues_blk_14 = true := by
  decide +kernel
private theorem generateMTFValues_blk14_lift :
    (liftFnBlockFast generateMTFValuesBlockOffs generateMTFValuesHints 14 generateMTFValues_blk_14 == some generateMTFValues_ir_14) = true := by
  decide +kernel
private theorem generateMTFValues_blk15_mach :
    checkFnMachBlockBytes generateMTFValuesAtom.relocs generateMTFValues_blkBytes_15 generateMTFValues_blk_15 = true := by
  decide +kernel
private theorem generateMTFValues_blk15_lift :
    (liftFnBlockFast generateMTFValuesBlockOffs generateMTFValuesHints 15 generateMTFValues_blk_15 == some generateMTFValues_ir_15) = true := by
  decide +kernel
private theorem generateMTFValues_blk16_mach :
    checkFnMachBlockBytes generateMTFValuesAtom.relocs generateMTFValues_blkBytes_16 generateMTFValues_blk_16 = true := by
  decide +kernel
private theorem generateMTFValues_blk16_lift :
    (liftFnBlockFast generateMTFValuesBlockOffs generateMTFValuesHints 16 generateMTFValues_blk_16 == some generateMTFValues_ir_16) = true := by
  decide +kernel
private theorem generateMTFValues_blk17_mach :
    checkFnMachBlockBytes generateMTFValuesAtom.relocs generateMTFValues_blkBytes_17 generateMTFValues_blk_17 = true := by
  decide +kernel
private theorem generateMTFValues_blk17_lift :
    (liftFnBlockFast generateMTFValuesBlockOffs generateMTFValuesHints 17 generateMTFValues_blk_17 == some generateMTFValues_ir_17) = true := by
  decide +kernel
private theorem generateMTFValues_blk18_mach :
    checkFnMachBlockBytes generateMTFValuesAtom.relocs generateMTFValues_blkBytes_18 generateMTFValues_blk_18 = true := by
  decide +kernel
private theorem generateMTFValues_blk18_lift :
    (liftFnBlockFast generateMTFValuesBlockOffs generateMTFValuesHints 18 generateMTFValues_blk_18 == some generateMTFValues_ir_18) = true := by
  decide +kernel
private theorem generateMTFValues_blk19_mach :
    checkFnMachBlockBytes generateMTFValuesAtom.relocs generateMTFValues_blkBytes_19 generateMTFValues_blk_19 = true := by
  decide +kernel
private theorem generateMTFValues_blk19_lift :
    (liftFnBlockFast generateMTFValuesBlockOffs generateMTFValuesHints 19 generateMTFValues_blk_19 == some generateMTFValues_ir_19) = true := by
  decide +kernel
private theorem generateMTFValues_blk20_mach :
    checkFnMachBlockBytes generateMTFValuesAtom.relocs generateMTFValues_blkBytes_20 generateMTFValues_blk_20 = true := by
  decide +kernel
private theorem generateMTFValues_blk20_lift :
    (liftFnBlockFast generateMTFValuesBlockOffs generateMTFValuesHints 20 generateMTFValues_blk_20 == some generateMTFValues_ir_20) = true := by
  decide +kernel
private theorem generateMTFValues_blk21_mach :
    checkFnMachBlockBytes generateMTFValuesAtom.relocs generateMTFValues_blkBytes_21 generateMTFValues_blk_21 = true := by
  decide +kernel
private theorem generateMTFValues_blk21_lift :
    (liftFnBlockFast generateMTFValuesBlockOffs generateMTFValuesHints 21 generateMTFValues_blk_21 == some generateMTFValues_ir_21) = true := by
  decide +kernel
private theorem generateMTFValues_blk22_mach :
    checkFnMachBlockBytes generateMTFValuesAtom.relocs generateMTFValues_blkBytes_22 generateMTFValues_blk_22 = true := by
  decide +kernel
private theorem generateMTFValues_blk22_lift :
    (liftFnBlockFast generateMTFValuesBlockOffs generateMTFValuesHints 22 generateMTFValues_blk_22 == some generateMTFValues_ir_22) = true := by
  decide +kernel
private theorem generateMTFValues_blk23_mach :
    checkFnMachBlockBytes generateMTFValuesAtom.relocs generateMTFValues_blkBytes_23 generateMTFValues_blk_23 = true := by
  decide +kernel
private theorem generateMTFValues_blk23_lift :
    (liftFnBlockFast generateMTFValuesBlockOffs generateMTFValuesHints 23 generateMTFValues_blk_23 == some generateMTFValues_ir_23) = true := by
  decide +kernel
private theorem generateMTFValues_blk24_mach :
    checkFnMachBlockBytes generateMTFValuesAtom.relocs generateMTFValues_blkBytes_24 generateMTFValues_blk_24 = true := by
  decide +kernel
private theorem generateMTFValues_blk24_lift :
    (liftFnBlockFast generateMTFValuesBlockOffs generateMTFValuesHints 24 generateMTFValues_blk_24 == some generateMTFValues_ir_24) = true := by
  decide +kernel
private theorem generateMTFValues_blk25_mach :
    checkFnMachBlockBytes generateMTFValuesAtom.relocs generateMTFValues_blkBytes_25 generateMTFValues_blk_25 = true := by
  decide +kernel
private theorem generateMTFValues_blk25_lift :
    (liftFnBlockFast generateMTFValuesBlockOffs generateMTFValuesHints 25 generateMTFValues_blk_25 == some generateMTFValues_ir_25) = true := by
  decide +kernel
private theorem generateMTFValues_blk26_mach :
    checkFnMachBlockBytes generateMTFValuesAtom.relocs generateMTFValues_blkBytes_26 generateMTFValues_blk_26 = true := by
  decide +kernel
private theorem generateMTFValues_blk26_lift :
    (liftFnBlockFast generateMTFValuesBlockOffs generateMTFValuesHints 26 generateMTFValues_blk_26 == some generateMTFValues_ir_26) = true := by
  decide +kernel
private theorem generateMTFValues_blk27_mach :
    checkFnMachBlockBytes generateMTFValuesAtom.relocs generateMTFValues_blkBytes_27 generateMTFValues_blk_27 = true := by
  decide +kernel
private theorem generateMTFValues_blk27_lift :
    (liftFnBlockFast generateMTFValuesBlockOffs generateMTFValuesHints 27 generateMTFValues_blk_27 == some generateMTFValues_ir_27) = true := by
  decide +kernel
private theorem generateMTFValues_blk28_mach :
    checkFnMachBlockBytes generateMTFValuesAtom.relocs generateMTFValues_blkBytes_28 generateMTFValues_blk_28 = true := by
  decide +kernel
private theorem generateMTFValues_blk28_lift :
    (liftFnBlockFast generateMTFValuesBlockOffs generateMTFValuesHints 28 generateMTFValues_blk_28 == some generateMTFValues_ir_28) = true := by
  decide +kernel
private theorem generateMTFValues_blk29_mach :
    checkFnMachBlockBytes generateMTFValuesAtom.relocs generateMTFValues_blkBytes_29 generateMTFValues_blk_29 = true := by
  decide +kernel
private theorem generateMTFValues_blk29_lift :
    (liftFnBlockFast generateMTFValuesBlockOffs generateMTFValuesHints 29 generateMTFValues_blk_29 == some generateMTFValues_ir_29) = true := by
  decide +kernel
private theorem generateMTFValues_blk30_mach :
    checkFnMachBlockBytes generateMTFValuesAtom.relocs generateMTFValues_blkBytes_30 generateMTFValues_blk_30 = true := by
  decide +kernel
private theorem generateMTFValues_blk30_lift :
    (liftFnBlockFast generateMTFValuesBlockOffs generateMTFValuesHints 30 generateMTFValues_blk_30 == some generateMTFValues_ir_30) = true := by
  decide +kernel

theorem generateMTFValues_decompiled :
    checkFnDecompiled generateMTFValuesAtom generateMTFValuesMachCFG generateMTFValuesHints generateMTFValuesIR = true :=
  checkFnDecompiled_of_perBlock generateMTFValuesChunks generateMTFValuesTail generateMTFValuesBlockOffs generateMTFValues_meta_ok
    (ListForall2.append (.cons generateMTFValues_blk0_mach (.cons generateMTFValues_blk1_mach (.cons generateMTFValues_blk2_mach (.cons generateMTFValues_blk3_mach (.cons generateMTFValues_blk4_mach (.cons generateMTFValues_blk5_mach (.cons generateMTFValues_blk6_mach (.cons generateMTFValues_blk7_mach (.cons generateMTFValues_blk8_mach (.cons generateMTFValues_blk9_mach (.cons generateMTFValues_blk10_mach (.cons generateMTFValues_blk11_mach (.cons generateMTFValues_blk12_mach (.cons generateMTFValues_blk13_mach (.cons generateMTFValues_blk14_mach .nil))))))))))))))) (.cons generateMTFValues_blk15_mach (.cons generateMTFValues_blk16_mach (.cons generateMTFValues_blk17_mach (.cons generateMTFValues_blk18_mach (.cons generateMTFValues_blk19_mach (.cons generateMTFValues_blk20_mach (.cons generateMTFValues_blk21_mach (.cons generateMTFValues_blk22_mach (.cons generateMTFValues_blk23_mach (.cons generateMTFValues_blk24_mach (.cons generateMTFValues_blk25_mach (.cons generateMTFValues_blk26_mach (.cons generateMTFValues_blk27_mach (.cons generateMTFValues_blk28_mach (.cons generateMTFValues_blk29_mach (.cons generateMTFValues_blk30_mach .nil)))))))))))))))))
    (ListForall2.append_zipIdx 15 (.cons generateMTFValues_blk0_lift (.cons generateMTFValues_blk1_lift (.cons generateMTFValues_blk2_lift (.cons generateMTFValues_blk3_lift (.cons generateMTFValues_blk4_lift (.cons generateMTFValues_blk5_lift (.cons generateMTFValues_blk6_lift (.cons generateMTFValues_blk7_lift (.cons generateMTFValues_blk8_lift (.cons generateMTFValues_blk9_lift (.cons generateMTFValues_blk10_lift (.cons generateMTFValues_blk11_lift (.cons generateMTFValues_blk12_lift (.cons generateMTFValues_blk13_lift (.cons generateMTFValues_blk14_lift .nil))))))))))))))) (.cons generateMTFValues_blk15_lift (.cons generateMTFValues_blk16_lift (.cons generateMTFValues_blk17_lift (.cons generateMTFValues_blk18_lift (.cons generateMTFValues_blk19_lift (.cons generateMTFValues_blk20_lift (.cons generateMTFValues_blk21_lift (.cons generateMTFValues_blk22_lift (.cons generateMTFValues_blk23_lift (.cons generateMTFValues_blk24_lift (.cons generateMTFValues_blk25_lift (.cons generateMTFValues_blk26_lift (.cons generateMTFValues_blk27_lift (.cons generateMTFValues_blk28_lift (.cons generateMTFValues_blk29_lift (.cons generateMTFValues_blk30_lift .nil)))))))))))))))))

theorem generateMTFValues_all64 : generateMTFValuesHints.allBlockIn64 = true := by
  decide +kernel

theorem generateMTFValues_relocs_eq : generateMTFValuesAtom.relocs = [{ offset := 0x24, kind := .call26, target := .atom makeMaps_eAtomId 0, addend := 0 }, { offset := 0x44, kind := .call26, target := .sym "memset" false, addend := 0 }] := rfl

-- Call/tail-call relocation offsets by target:
--   .atom makeMaps_eAtomId 0 => [0x24]
--   .sym "memset" false => [0x44]
theorem generateMTFValues_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x24, 0x44], pl.veneerAt generateMTFValuesAtom.id off = none) :
    ∀ r ∈ generateMTFValuesAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt generateMTFValuesAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (generateMTFValuesAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x24, 0x44].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem generateMTFValues_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt generateMTFValuesAtom.id off = none)
    (hoffs : (generateMTFValuesAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ generateMTFValuesAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt generateMTFValuesAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.generateMTFValues
