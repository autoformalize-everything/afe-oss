/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnCert
public import Bzip2ProofLib.Atoms.Compress
public import fn.sendMTFValues.Decomp.Meta

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.sendMTFValues

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Compress

@[expose] def sendMTFValues_blkBytes_85 : List (BitVec 8) :=
  [0x5f#8, 0x01#8, 0x09#8, 0x6b#8, 0xcb#8, 0x65#8, 0x3b#8, 0x9b#8, 0x8c#8, 0xc7#8, 0x2a#8, 0x8b#8, 0x4e#8, 0xc1#8, 0x89#8, 0x1a#8, 0xca#8, 0x01#8, 0x0a#8, 0x4b#8, 0x4a#8, 0x05#8, 0x00#8, 0x11#8]

@[expose] def sendMTFValues_blk_85 : FnMachBlock :=
  { startOff := 3852,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 10#5) (.gpr 9#5) .LSL 0 },
      { inst := .dataProc3 .W64 .SMADDL (.gpr 11#5) (.gpr 14#5) (.gpr 27#5) (.gpr 25#5) },
      { inst := .addSubExt .W64 .ADD (.gpr 12#5) (.gpr 28#5) (.gpr 10#5) .SXTW 1 },
      { inst := .condSelect .W32 .CSEL (.gpr 14#5) (.gpr 10#5) (.gpr 9#5) .GT },
      { inst := .addSubShift .W32 .SUB (.gpr 10#5) (.gpr 14#5) (.gpr 10#5) .LSL 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := none }

-- Block 85 (%0=x10, %1=x9, %2=x14, %3=x27, %4=x25, %5=x28, %6=x19, %7=x13, %8=x8, %9=x22, %10=x7, %11=x24, %12=x4, %13=x5, %14=x6, %15=x21, %16=x20, %17=x30, %18=x23, %19=slot1, %20=slot3, %21=slot0)
@[expose] def sendMTFValues_ir_85 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [21],  -- %22
      .pure .trunc64to32 [21],  -- %23
      .pure .sub32 [1, 0],  -- %24
      .pure .subFlags32 [2, 1],  -- %25
      .pure .trunc64to32 [23],  -- %26
      .pure .trunc64to32 [23],  -- %27
      .pure .smaddl [1, 0, 23],  -- %28
      .pure .trunc64to32 [28],  -- %29
      .pure .sext32to64 [0],  -- %30
      .pure (.shl64Imm 1) [0],  -- %31
      .pure .add64 [26, 0],  -- %32
      .pure .trunc64to32 [32],  -- %33
      .pure .trunc64to32 [32],  -- %34
      .pure (.csel32 .GT) [1, 0, 9],  -- %35
      .pure .trunc64to32 [35],  -- %36
      .pure .sub32 [1, 0],  -- %37
      .pure (.const32 0x1#32) [],  -- %38
      .pure .add32 [1, 0],  -- %39
      .pure .zext32to64 [0]  -- %40
    ],
    term := .jump 86 [8, 0, 12, 34, 39, 33, 32, 31, 30, 35, 29, 28, 27, 26, 25, 24, 36, 23, 22, 37, 21, 20, 19] }

theorem sendMTFValues_blk85_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_85 sendMTFValues_blk_85 = true := by
  decide +kernel

theorem sendMTFValues_blk85_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 85 sendMTFValues_blk_85 == some sendMTFValues_ir_85) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_86 : List (BitVec 8) :=
  [0x8e#8, 0x25#8, 0x40#8, 0x78#8, 0x4a#8, 0x05#8, 0x00#8, 0x71#8, 0x6f#8, 0x79#8, 0x6e#8, 0xb8#8, 0xef#8, 0x05#8, 0x00#8, 0x11#8, 0x6f#8, 0x79#8, 0x2e#8, 0xb8#8, 0x61#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def sendMTFValues_blk_86 : FnMachBlock :=
  { startOff := 3876,
    insts := [
      { inst := .ldr .W32 .H16 false (.gpr 14#5) (.PostIndex (.gpr 12#5) 0x2#64) },
      { inst := .addSubImm .W32 .SUBS (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 15#5) (.RegOffset (.gpr 11#5) (.gpr 14#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 15#5) (.gpr 15#5) 1#12 false },
      { inst := .str .W32 (.gpr 15#5) (.RegOffset (.gpr 11#5) (.gpr 14#5) .UXTX 2) }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffec#64 } }

-- Block 86 (%0=x12, %1=x10, %2=x11, %3=x19, %4=x9, %5=x13, %6=x8, %7=x22, %8=x7, %9=x28, %10=x24, %11=x4, %12=x5, %13=x6, %14=x21, %15=x20, %16=x25, %17=x30, %18=x23, %19=x27, %20=slot1, %21=slot3, %22=slot0)
@[expose] def sendMTFValues_ir_86 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x2#64) [],  -- %23
      .pure .add64 [23, 0],  -- %24
      .load .H16 false false 24,  -- %25
      .pure .trunc64to32 [24],  -- %26
      .pure (.const32 0x1#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1],  -- %29
      .pure .zext32to64 [4],  -- %30
      .pure (.shl64Imm 2) [0],  -- %31
      .pure .add64 [29, 0],  -- %32
      .load .W32 false false 0,  -- %33
      .pure (.const32 0x1#32) [],  -- %34
      .pure .add32 [1, 0],  -- %35
      .pure .zext32to64 [10],  -- %36
      .pure (.shl64Imm 2) [0],  -- %37
      .pure .add64 [35, 0],  -- %38
      .store .W32 0 3,  -- effect
      .pure .zext32to64 [10]  -- %39
    ],
    term := .condBr (.flags .NE 10) 86 [15, 0, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17] 87 [36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17] }

theorem sendMTFValues_blk86_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_86 sendMTFValues_blk_86 = true := by
  decide +kernel

theorem sendMTFValues_blk86_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 86 sendMTFValues_blk_86 == some sendMTFValues_ir_86) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_87 : List (BitVec 8) :=
  [0x2d#8, 0xfe#8, 0xff#8, 0x17#8]

@[expose] def sendMTFValues_blk_87 : FnMachBlock :=
  { startOff := 3900,
    insts := [
    ],
    term := some { inst := .b 0xfffffffffffff8b4#64 } }

-- Block 87 (%0=x19, %1=x9, %2=x13, %3=x8, %4=x22, %5=x7, %6=x28, %7=x24, %8=x4, %9=x5, %10=x6, %11=x21, %12=x20, %13=x25, %14=x30, %15=x23, %16=x27, %17=slot1, %18=slot3, %19=slot0)
@[expose] def sendMTFValues_ir_87 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 59 [19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }

theorem sendMTFValues_blk87_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_87 sendMTFValues_blk_87 = true := by
  decide +kernel

theorem sendMTFValues_blk87_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 87 sendMTFValues_blk_87 == some sendMTFValues_ir_87) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_88 : List (BitVec 8) :=
  [0x03#8, 0x7d#8, 0x03#8, 0x53#8, 0x03#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def sendMTFValues_blk_88 : FnMachBlock :=
  { startOff := 3904,
    insts := [
      { inst := .bitfield .W32 .UBFM (.gpr 3#5) (.gpr 8#5) 3 31 }
    ],
    term := some { inst := .b 0xc#64 } }

-- Block 88 (%0=x8, %1=x19, %2=x4, %3=x5, %4=x6, %5=x7, %6=x21, %7=x20, %8=x25, %9=x22, %10=slot1, %11=slot3, %12=x24, %13=x28, %14=x27, %15=slot0)
@[expose] def sendMTFValues_ir_88 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [15],  -- %16
      .pure (.lsr32Imm 3) [0],  -- %17
      .pure .zext32to64 [0]  -- %18
    ],
    term := .jump 90 [17, 0, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3] }

theorem sendMTFValues_blk88_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_88 sendMTFValues_blk_88 = true := by
  decide +kernel

theorem sendMTFValues_blk88_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 88 sendMTFValues_blk_88 == some sendMTFValues_ir_88) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_89 : List (BitVec 8) :=
  [0xf6#8, 0x03#8, 0x1f#8, 0x2a#8, 0xe3#8, 0x03#8, 0x1f#8, 0x2a#8]

@[expose] def sendMTFValues_blk_89 : FnMachBlock :=
  { startOff := 3912,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 22#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := none }

-- Block 89 (%0=x19, %1=x7, %2=x21, %3=x20, %4=x25, %5=slot1, %6=slot3, %7=x24, %8=x28, %9=x27, %10=slot0)
@[expose] def sendMTFValues_ir_89 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %11
      .pure (.const32 0x0#32) [],  -- %12
      .pure .or32 [1, 0],  -- %13
      .pure (.const32 0x0#32) [],  -- %14
      .pure (.const32 0x0#32) [],  -- %15
      .pure .or32 [1, 0],  -- %16
      .pure .zext32to64 [0],  -- %17
      .undef64,  -- %18
      .undef64,  -- %19
      .undef64,  -- %20
      .pure .zext32to64 [7]  -- %21
    ],
    term := .jump 90 [21, 4, 3, 2, 1, 20, 19, 18, 17, 0, 16, 15, 14, 13, 12, 11] }

theorem sendMTFValues_blk89_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_89 sendMTFValues_blk_89 = true := by
  decide +kernel

theorem sendMTFValues_blk89_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 89 sendMTFValues_blk_89 == some sendMTFValues_ir_89) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_90 : List (BitVec 8) :=
  [0x68#8, 0x92#8, 0x42#8, 0xb9#8, 0xf7#8, 0x1b#8, 0x40#8, 0xf9#8, 0x1f#8, 0x0d#8, 0x00#8, 0x71#8, 0x4a#8, 0x07#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_90 : FnMachBlock :=
  { startOff := 3920,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x290#64) },
      { inst := .ldr .W64 .X64 false (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 3#12 false }
    ],
    term := some { inst := .bCond .GE 0xe8#64 } }

-- Block 90 (%0=x19, %1=x3, %2=x4, %3=x5, %4=x6, %5=x7, %6=x21, %7=x20, %8=x25, %9=x22, %10=slot1, %11=slot3, %12=x24, %13=x28, %14=x27, %15=slot0)
@[expose] def sendMTFValues_ir_90 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x290#64) [],  -- %16
      .pure .add64 [16, 0],  -- %17
      .load .W32 false false 0,  -- %18
      .pure (.allocaAddr 0 28) [],  -- %19
      .load .X64 false true 0,  -- %20
      .pure (.const32 0x3#32) [],  -- %21
      .pure .sub32 [3, 0],  -- %22
      .pure .subFlags32 [4, 1]  -- %23
    ],
    term := .condBr (.flags .GE 0) 97 [22, 21, 20, 19, 18, 17, 16, 15, 23, 14, 13, 12, 11, 10, 9, 8] 91 [3, 16, 15, 23, 17, 14, 13, 12, 11, 10, 9, 8] }

theorem sendMTFValues_blk90_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_90 sendMTFValues_blk_90 = true := by
  decide +kernel

theorem sendMTFValues_blk90_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 90 sendMTFValues_blk_90 == some sendMTFValues_ir_90) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_91 : List (BitVec 8) :=
  [0xe2#8, 0x0a#8, 0x00#8, 0x11#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0xe1#8, 0x03#8, 0x19#8, 0xaa#8, 0x23#8, 0x02#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xc8#8, 0x89#8, 0x92#8, 0x52#8, 0xe2#8, 0x0a#8, 0x00#8, 0x11#8, 0x23#8, 0x02#8, 0x80#8, 0x52#8, 0x60#8, 0x02#8, 0x08#8, 0x8b#8, 0x08#8, 0xb2#8, 0x96#8, 0x52#8, 0x61#8, 0x02#8, 0x08#8, 0x8b#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xbf#8, 0x0a#8, 0x00#8, 0x71#8, 0xc0#8, 0x9b#8, 0xff#8, 0x54#8]

@[expose] def sendMTFValues_blk_91 : FnMachBlock :=
  { startOff := 3936,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 2#5) (.gpr 23#5) 2#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 3#5) 0x11#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "BZ2_hbMakeCodeLengths" false) 4 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x944e#16 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 2#5) (.gpr 23#5) 2#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 3#5) 0x11#16 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 19#5) (.gpr 8#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0xb590#16 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 1#5) (.gpr 19#5) (.gpr 8#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "BZ2_hbMakeCodeLengths" false) 4 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 2#12 false }
    ],
    term := some { inst := .bCond .EQ 0xfffffffffffff378#64 } }

-- Block 91 (%0=x23, %1=x20, %2=x25, %3=x19, %4=x21, %5=x22, %6=slot1, %7=slot3, %8=x24, %9=x28, %10=x27, %11=slot0)
@[expose] def sendMTFValues_ir_91 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [11],  -- %12
      .pure (.const32 0x2#32) [],  -- %13
      .pure .add32 [1, 0],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 14],  -- %16
      .pure (.const64 0x0#64) [],  -- %17
      .pure .or64 [0, 15],  -- %18
      .pure (.const32 0x11#32) [],  -- %19
      .pure .zext32to64 [5],  -- %20
      .pure .zext32to64 [1],  -- %21
      .call 2 [5, 3, 1, 0] 0,  -- call (void)
      .pure (.const32 0x944e#32) [],  -- %22
      .pure .trunc64to32 [22],  -- %23
      .pure (.const32 0x2#32) [],  -- %24
      .pure .add32 [1, 0],  -- %25
      .pure (.const32 0x11#32) [],  -- %26
      .pure .zext32to64 [4],  -- %27
      .pure .add64 [24, 0],  -- %28
      .pure (.const32 0xb590#32) [],  -- %29
      .pure .zext32to64 [0],  -- %30
      .pure .add64 [27, 0],  -- %31
      .pure .zext32to64 [6],  -- %32
      .pure .zext32to64 [6],  -- %33
      .call 2 [5, 2, 1, 0] 0,  -- call (void)
      .pure .trunc64to32 [29],  -- %34
      .pure (.const32 0x2#32) [],  -- %35
      .pure .sub32 [1, 0],  -- %36
      .pure .subFlags32 [2, 1]  -- %37
    ],
    term := .condBr (.flags .EQ 0) 31 [34, 32, 33, 35, 36, 31, 30, 28, 29, 27, 26] 92 [37, 34, 33, 32, 35, 29, 36, 31, 30, 28, 27, 26] }

theorem sendMTFValues_blk91_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_91 sendMTFValues_blk_91 = true := by
  decide +kernel

theorem sendMTFValues_blk91_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 91 sendMTFValues_blk_91 == some sendMTFValues_ir_91) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_92 : List (BitVec 8) :=
  [0x08#8, 0xaa#8, 0x92#8, 0x52#8, 0xe2#8, 0x0a#8, 0x00#8, 0x11#8, 0x23#8, 0x02#8, 0x80#8, 0x52#8, 0x60#8, 0x02#8, 0x08#8, 0x8b#8, 0x08#8, 0x33#8, 0x97#8, 0x52#8, 0x61#8, 0x02#8, 0x08#8, 0x8b#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xbf#8, 0x0e#8, 0x00#8, 0x71#8, 0xa0#8, 0x9a#8, 0xff#8, 0x54#8]

@[expose] def sendMTFValues_blk_92 : FnMachBlock :=
  { startOff := 3992,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x9550#16 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 2#5) (.gpr 23#5) 2#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 3#5) 0x11#16 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 19#5) (.gpr 8#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0xb998#16 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 1#5) (.gpr 19#5) (.gpr 8#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "BZ2_hbMakeCodeLengths" false) 4 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 3#12 false }
    ],
    term := some { inst := .bCond .EQ 0xfffffffffffff354#64 } }

-- Block 92 (%0=x23, %1=x19, %2=x21, %3=x22, %4=x25, %5=x24, %6=x20, %7=slot1, %8=slot3, %9=x28, %10=x27, %11=slot0)
@[expose] def sendMTFValues_ir_92 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x9550#32) [],  -- %12
      .pure .trunc64to32 [12],  -- %13
      .pure (.const32 0x2#32) [],  -- %14
      .pure .add32 [1, 0],  -- %15
      .pure (.const32 0x11#32) [],  -- %16
      .pure .zext32to64 [4],  -- %17
      .pure .add64 [16, 0],  -- %18
      .pure (.const32 0xb998#32) [],  -- %19
      .pure .zext32to64 [0],  -- %20
      .pure .add64 [19, 0],  -- %21
      .pure .zext32to64 [6],  -- %22
      .pure .zext32to64 [6],  -- %23
      .call 2 [5, 2, 1, 0] 0,  -- call (void)
      .pure .trunc64to32 [21],  -- %24
      .pure (.const32 0x3#32) [],  -- %25
      .pure .sub32 [1, 0],  -- %26
      .pure .subFlags32 [2, 1]  -- %27
    ],
    term := .condBr (.flags .EQ 0) 31 [26, 24, 25, 23, 21, 20, 19, 18, 22, 17, 16] 93 [27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16] }

theorem sendMTFValues_blk92_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_92 sendMTFValues_blk_92 = true := by
  decide +kernel

theorem sendMTFValues_blk92_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 92 sendMTFValues_blk_92 == some sendMTFValues_ir_92) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_93 : List (BitVec 8) :=
  [0x48#8, 0xca#8, 0x92#8, 0x52#8, 0xe2#8, 0x0a#8, 0x00#8, 0x11#8, 0x23#8, 0x02#8, 0x80#8, 0x52#8, 0x60#8, 0x02#8, 0x08#8, 0x8b#8, 0x08#8, 0xb4#8, 0x97#8, 0x52#8, 0x61#8, 0x02#8, 0x08#8, 0x8b#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xbf#8, 0x12#8, 0x00#8, 0x71#8, 0x80#8, 0x99#8, 0xff#8, 0x54#8]

@[expose] def sendMTFValues_blk_93 : FnMachBlock :=
  { startOff := 4028,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x9652#16 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 2#5) (.gpr 23#5) 2#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 3#5) 0x11#16 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 19#5) (.gpr 8#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0xbda0#16 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 1#5) (.gpr 19#5) (.gpr 8#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "BZ2_hbMakeCodeLengths" false) 4 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 4#12 false }
    ],
    term := some { inst := .bCond .EQ 0xfffffffffffff330#64 } }

-- Block 93 (%0=x23, %1=x19, %2=x21, %3=x22, %4=x25, %5=x24, %6=x20, %7=slot1, %8=slot3, %9=x28, %10=x27, %11=slot0)
@[expose] def sendMTFValues_ir_93 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x9652#32) [],  -- %12
      .pure .trunc64to32 [12],  -- %13
      .pure (.const32 0x2#32) [],  -- %14
      .pure .add32 [1, 0],  -- %15
      .pure (.const32 0x11#32) [],  -- %16
      .pure .zext32to64 [4],  -- %17
      .pure .add64 [16, 0],  -- %18
      .pure (.const32 0xbda0#32) [],  -- %19
      .pure .zext32to64 [0],  -- %20
      .pure .add64 [19, 0],  -- %21
      .pure .zext32to64 [6],  -- %22
      .pure .zext32to64 [6],  -- %23
      .call 2 [5, 2, 1, 0] 0,  -- call (void)
      .pure .trunc64to32 [21],  -- %24
      .pure (.const32 0x4#32) [],  -- %25
      .pure .sub32 [1, 0],  -- %26
      .pure .subFlags32 [2, 1]  -- %27
    ],
    term := .condBr (.flags .EQ 0) 31 [26, 24, 25, 23, 21, 20, 19, 18, 22, 17, 16] 94 [27, 26, 25, 24, 22, 23, 21, 20, 19, 18, 17, 16] }

theorem sendMTFValues_blk93_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_93 sendMTFValues_blk_93 = true := by
  decide +kernel

theorem sendMTFValues_blk93_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 93 sendMTFValues_blk_93 == some sendMTFValues_ir_93) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_94 : List (BitVec 8) :=
  [0x88#8, 0xea#8, 0x92#8, 0x52#8, 0xe2#8, 0x0a#8, 0x00#8, 0x11#8, 0x23#8, 0x02#8, 0x80#8, 0x52#8, 0x60#8, 0x02#8, 0x08#8, 0x8b#8, 0x08#8, 0x35#8, 0x98#8, 0x52#8, 0x61#8, 0x02#8, 0x08#8, 0x8b#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xbf#8, 0x16#8, 0x00#8, 0x71#8, 0x60#8, 0x98#8, 0xff#8, 0x54#8]

@[expose] def sendMTFValues_blk_94 : FnMachBlock :=
  { startOff := 4064,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x9754#16 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 2#5) (.gpr 23#5) 2#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 3#5) 0x11#16 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 19#5) (.gpr 8#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0xc1a8#16 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 1#5) (.gpr 19#5) (.gpr 8#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "BZ2_hbMakeCodeLengths" false) 4 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 5#12 false }
    ],
    term := some { inst := .bCond .EQ 0xfffffffffffff30c#64 } }

-- Block 94 (%0=x23, %1=x19, %2=x21, %3=x22, %4=x24, %5=x25, %6=x20, %7=slot1, %8=slot3, %9=x28, %10=x27, %11=slot0)
@[expose] def sendMTFValues_ir_94 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x9754#32) [],  -- %12
      .pure .trunc64to32 [12],  -- %13
      .pure (.const32 0x2#32) [],  -- %14
      .pure .add32 [1, 0],  -- %15
      .pure (.const32 0x11#32) [],  -- %16
      .pure .zext32to64 [4],  -- %17
      .pure .add64 [16, 0],  -- %18
      .pure (.const32 0xc1a8#32) [],  -- %19
      .pure .zext32to64 [0],  -- %20
      .pure .add64 [19, 0],  -- %21
      .pure .zext32to64 [6],  -- %22
      .pure .zext32to64 [6],  -- %23
      .call 2 [5, 2, 1, 0] 0,  -- call (void)
      .pure .trunc64to32 [21],  -- %24
      .pure (.const32 0x5#32) [],  -- %25
      .pure .sub32 [1, 0],  -- %26
      .pure .subFlags32 [2, 1]  -- %27
    ],
    term := .condBr (.flags .EQ 0) 31 [26, 24, 25, 22, 21, 20, 19, 18, 23, 17, 16] 95 [27, 26, 25, 23, 24, 22, 21, 20, 19, 18, 17, 16] }

theorem sendMTFValues_blk94_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_94 sendMTFValues_blk_94 = true := by
  decide +kernel

theorem sendMTFValues_blk94_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 94 sendMTFValues_blk_94 == some sendMTFValues_ir_94) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_95 : List (BitVec 8) :=
  [0xc8#8, 0x0a#8, 0x93#8, 0x52#8, 0xe2#8, 0x0a#8, 0x00#8, 0x11#8, 0x23#8, 0x02#8, 0x80#8, 0x52#8, 0x60#8, 0x02#8, 0x08#8, 0x8b#8, 0x08#8, 0xb6#8, 0x98#8, 0x52#8, 0x61#8, 0x02#8, 0x08#8, 0x8b#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xbf#8, 0x1a#8, 0x00#8, 0x71#8, 0x40#8, 0x97#8, 0xff#8, 0x54#8]

@[expose] def sendMTFValues_blk_95 : FnMachBlock :=
  { startOff := 4100,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x9856#16 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 2#5) (.gpr 23#5) 2#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 3#5) 0x11#16 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 19#5) (.gpr 8#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0xc5b0#16 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 1#5) (.gpr 19#5) (.gpr 8#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "BZ2_hbMakeCodeLengths" false) 4 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 6#12 false }
    ],
    term := some { inst := .bCond .EQ 0xfffffffffffff2e8#64 } }

-- Block 95 (%0=x23, %1=x19, %2=x21, %3=x24, %4=x22, %5=x25, %6=x20, %7=slot1, %8=slot3, %9=x28, %10=x27, %11=slot0)
@[expose] def sendMTFValues_ir_95 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x9856#32) [],  -- %12
      .pure .trunc64to32 [12],  -- %13
      .pure (.const32 0x2#32) [],  -- %14
      .pure .add32 [1, 0],  -- %15
      .pure (.const32 0x11#32) [],  -- %16
      .pure .zext32to64 [4],  -- %17
      .pure .add64 [16, 0],  -- %18
      .pure (.const32 0xc5b0#32) [],  -- %19
      .pure .zext32to64 [0],  -- %20
      .pure .add64 [19, 0],  -- %21
      .pure .zext32to64 [6],  -- %22
      .pure .zext32to64 [6],  -- %23
      .call 2 [5, 2, 1, 0] 0,  -- call (void)
      .pure .trunc64to32 [21],  -- %24
      .pure (.const32 0x6#32) [],  -- %25
      .pure .sub32 [1, 0],  -- %26
      .pure .subFlags32 [2, 1]  -- %27
    ],
    term := .condBr (.flags .EQ 0) 31 [26, 23, 25, 22, 21, 20, 19, 18, 24, 17, 16] 96 [27, 24, 26, 23, 25, 22, 21, 20, 19, 18, 17, 16] }

theorem sendMTFValues_blk95_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_95 sendMTFValues_blk_95 = true := by
  decide +kernel

theorem sendMTFValues_blk95_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 95 sendMTFValues_blk_95 == some sendMTFValues_ir_95) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_96 : List (BitVec 8) :=
  [0x08#8, 0x2b#8, 0x93#8, 0x52#8, 0xe2#8, 0x0a#8, 0x00#8, 0x11#8, 0xe1#8, 0x03#8, 0x18#8, 0xaa#8, 0x60#8, 0x02#8, 0x08#8, 0x8b#8, 0x23#8, 0x02#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xb3#8, 0xfc#8, 0xff#8, 0x17#8]

@[expose] def sendMTFValues_blk_96 : FnMachBlock :=
  { startOff := 4136,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x9958#16 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 2#5) (.gpr 23#5) 2#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 19#5) (.gpr 8#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 3#5) 0x11#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "BZ2_hbMakeCodeLengths" false) 4 0 }
    ],
    term := some { inst := .b 0xfffffffffffff2cc#64 } }

-- Block 96 (%0=x23, %1=x24, %2=x19, %3=x22, %4=x21, %5=x25, %6=x20, %7=slot1, %8=slot3, %9=x28, %10=x27, %11=slot0)
@[expose] def sendMTFValues_ir_96 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x9958#32) [],  -- %12
      .pure .trunc64to32 [12],  -- %13
      .pure (.const32 0x2#32) [],  -- %14
      .pure .add32 [1, 0],  -- %15
      .pure (.const64 0x0#64) [],  -- %16
      .pure .or64 [0, 15],  -- %17
      .pure .zext32to64 [5],  -- %18
      .pure .add64 [16, 0],  -- %19
      .pure (.const32 0x11#32) [],  -- %20
      .pure .zext32to64 [5],  -- %21
      .pure .zext32to64 [1],  -- %22
      .call 2 [3, 5, 1, 0] 0  -- call (void)
    ],
    term := .jump 31 [20, 19, 18, 17, 16, 15, 14, 13, 21, 12, 11] }

theorem sendMTFValues_blk96_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_96 sendMTFValues_blk_96 = true := by
  decide +kernel

theorem sendMTFValues_blk96_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 96 sendMTFValues_blk_96 == some sendMTFValues_ir_96) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_97 : List (BitVec 8) :=
  [0x17#8, 0x00#8, 0x00#8, 0x90#8, 0xe8#8, 0x23#8, 0x40#8, 0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x90#8, 0x21#8, 0x00#8, 0x00#8, 0x91#8, 0xe0#8, 0x02#8, 0x40#8, 0xf9#8, 0x02#8, 0x05#8, 0x00#8, 0x11#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x02#8, 0x40#8, 0xf9#8, 0xa2#8, 0x83#8, 0x5d#8, 0xb8#8, 0x17#8, 0x00#8, 0x00#8, 0x90#8, 0xf7#8, 0x02#8, 0x00#8, 0x91#8, 0xe1#8, 0x03#8, 0x17#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0xa2#8, 0xc3#8, 0x5d#8, 0xb8#8, 0xe1#8, 0x03#8, 0x17#8, 0xaa#8, 0x00#8, 0x01#8, 0x40#8, 0xf9#8, 0xf7#8, 0x03#8, 0x08#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xbf#8, 0x0a#8, 0x00#8, 0x71#8, 0xc1#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_97 : FnMachBlock :=
  { startOff := 4164,
    insts := [
      { inst := .adr true (.gpr 23#5) 0x0#64, reloc := .adrpPage 7 (.sym "stderr" false) (0) (.gpr 23#5) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.sp) 0x20#64) },
      { inst := .nop, reloc := .adrpAdd 9 (.atom str1_1_offddAtomId 0) 0 (.gpr 1#5) },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 23#5) 0x0#64), reloc := .ldstLo12 7 (.sym "stderr" false) (0) .ldst64Lo12 },
      { inst := .addSubImm .W32 .ADD (.gpr 2#5) (.gpr 8#5) 1#12 false },
      { inst := .bl 0x0#64, reloc := .call26 4 (.sym "fprintf" false) 8 0 0x0#8 0 1 0 },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 23#5) 0x0#64), reloc := .ldstLo12 7 (.sym "stderr" false) (0) .ldst64Lo12 },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd8#64) },
      { inst := .nop, reloc := .adrpAdd 10 (.atom str1_1_off106AtomId 0) 0 (.gpr 23#5) },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 4 (.sym "fprintf" false) 8 0 0x0#8 0 1 0 },
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 7 (.sym "stderr" false) (0) (.gpr 8#5) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffdc#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 8#5) 0x0#64), reloc := .ldstLo12 7 (.sym "stderr" false) (0) .ldst64Lo12 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 4 (.sym "fprintf" false) 8 0 0x0#8 0 1 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 2#12 false }
    ],
    term := some { inst := .bCond .NE 0x18#64 } }

-- Block 97 (%0=x3, %1=x4, %2=x5, %3=x6, %4=x7, %5=x21, %6=x20, %7=x25, %8=x19, %9=x22, %10=slot1, %11=slot3, %12=x24, %13=x28, %14=x27, %15=slot0)
@[expose] def sendMTFValues_ir_97 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 12) [],  -- %16
      .load .W32 false false 0,  -- %17
      .pure (.symAddr 9 0) [],  -- %18
      .pure (.symAddr 7 0) [],  -- %19
      .load .X64 false true 0,  -- %20
      .pure (.const32 0x1#32) [],  -- %21
      .pure .add32 [4, 0],  -- %22
      .pure .zext32to64 [0],  -- %23
      .undef64,  -- %24
      .undef64,  -- %25
      .pure .fmovDFrom64 [1],  -- %26
      .pure .fmovHiDFrom64 [0, 1],  -- %27
      .call 4 [7, 9, 4, 27, 26, 25, 24, 23, 0] 0,  -- call (void)
      .pure (.symAddr 7 0) [],  -- %28
      .load .X64 false true 0,  -- %29
      .pure (.allocaAddr 0 52) [],  -- %30
      .load .W32 false false 0,  -- %31
      .pure (.symAddr 10 0) [],  -- %32
      .pure (.const64 0x0#64) [],  -- %33
      .pure .or64 [0, 1],  -- %34
      .pure .zext32to64 [3],  -- %35
      .undef64,  -- %36
      .undef64,  -- %37
      .undef64,  -- %38
      .undef64,  -- %39
      .undef64,  -- %40
      .undef64,  -- %41
      .undef64,  -- %42
      .pure .fmovDFrom64 [1],  -- %43
      .pure .fmovHiDFrom64 [0, 1],  -- %44
      .call 4 [15, 10, 9, 8, 7, 6, 5, 4, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 56) [],  -- %45
      .load .W32 false false 0,  -- %46
      .pure (.const64 0x0#64) [],  -- %47
      .pure .or64 [0, 15],  -- %48
      .pure (.symAddr 7 0) [],  -- %49
      .load .X64 false true 0,  -- %50
      .pure .zext32to64 [4],  -- %51
      .undef64,  -- %52
      .undef64,  -- %53
      .undef64,  -- %54
      .undef64,  -- %55
      .undef64,  -- %56
      .undef64,  -- %57
      .undef64,  -- %58
      .pure .fmovDFrom64 [1],  -- %59
      .pure .fmovHiDFrom64 [0, 1],  -- %60
      .call 4 [10, 12, 9, 8, 7, 6, 5, 4, 0] 0,  -- call (void)
      .pure .trunc64to32 [55],  -- %61
      .pure (.const32 0x2#32) [],  -- %62
      .pure .sub32 [1, 0],  -- %63
      .pure .subFlags32 [2, 1]  -- %64
    ],
    term := .condBr (.flags .NE 0) 99 [59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49] 98 [58, 57, 56, 59, 55, 54, 53, 52, 51, 50, 49] }

theorem sendMTFValues_blk97_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_97 sendMTFValues_blk_97 = true := by
  decide +kernel

theorem sendMTFValues_blk97_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 97 sendMTFValues_blk_97 == some sendMTFValues_ir_97) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_98 : List (BitVec 8) :=
  [0xe1#8, 0x02#8, 0x40#8, 0xf9#8, 0x40#8, 0x01#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf7#8, 0x1b#8, 0x40#8, 0xf9#8, 0xae#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def sendMTFValues_blk_98 : FnMachBlock :=
  { startOff := 4248,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.gpr 23#5) 0x0#64), reloc := .ldstLo12 7 (.sym "stderr" false) (0) .ldst64Lo12 },
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0xa#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 5 (.sym "fputc" false) 2 1 },
      { inst := .ldr .W64 .X64 false (.gpr 23#5) (.Offset (.sp) 0x30#64) }
    ],
    term := some { inst := .b 0xfffffffffffffeb8#64 } }

-- Block 98 (%0=x20, %1=x25, %2=x19, %3=x21, %4=x22, %5=slot1, %6=slot3, %7=x24, %8=x28, %9=x27, %10=slot0)
@[expose] def sendMTFValues_ir_98 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.symAddr 7 0) [],  -- %11
      .load .X64 false true 0,  -- %12
      .pure (.const32 0xa#32) [],  -- %13
      .pure .zext32to64 [0],  -- %14
      .call 5 [0, 2] 1,  -- %15
      .pure (.allocaAddr 0 28) [],  -- %16
      .load .X64 false true 0  -- %17
    ],
    term := .jump 91 [0, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem sendMTFValues_blk98_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_98 sendMTFValues_blk_98 = true := by
  decide +kernel

theorem sendMTFValues_blk98_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 98 sendMTFValues_blk_98 == some sendMTFValues_ir_98) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_99 : List (BitVec 8) :=
  [0xe0#8, 0x02#8, 0x40#8, 0xf9#8, 0xa2#8, 0x03#8, 0x5e#8, 0xb8#8, 0x01#8, 0x00#8, 0x00#8, 0x90#8, 0x21#8, 0x00#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xbf#8, 0x0e#8, 0x00#8, 0x71#8, 0xa0#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def sendMTFValues_blk_99 : FnMachBlock :=
  { startOff := 4268,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 23#5) 0x0#64), reloc := .ldstLo12 7 (.sym "stderr" false) (0) .ldst64Lo12 },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe0#64) },
      { inst := .nop, reloc := .adrpAdd 10 (.atom str1_1_off106AtomId 0) 0 (.gpr 1#5) },
      { inst := .bl 0x0#64, reloc := .call26 4 (.sym "fprintf" false) 8 0 0x0#8 0 1 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 3#12 false }
    ],
    term := some { inst := .bCond .EQ 0xffffffffffffffd4#64 } }

-- Block 99 (%0=x21, %1=x20, %2=x25, %3=x19, %4=x22, %5=slot1, %6=slot3, %7=x24, %8=x28, %9=x27, %10=slot0)
@[expose] def sendMTFValues_ir_99 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.symAddr 7 0) [],  -- %11
      .load .X64 false true 0,  -- %12
      .pure (.allocaAddr 0 60) [],  -- %13
      .load .W32 false false 0,  -- %14
      .pure (.symAddr 10 0) [],  -- %15
      .pure .zext32to64 [1],  -- %16
      .undef64,  -- %17
      .undef64,  -- %18
      .undef64,  -- %19
      .undef64,  -- %20
      .undef64,  -- %21
      .undef64,  -- %22
      .undef64,  -- %23
      .pure .fmovDFrom64 [1],  -- %24
      .pure .fmovHiDFrom64 [0, 1],  -- %25
      .call 4 [13, 10, 9, 8, 7, 6, 5, 4, 0] 0,  -- call (void)
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x3#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1]  -- %29
    ],
    term := .condBr (.flags .EQ 0) 98 [28, 27, 26, 29, 25, 24, 23, 22, 21, 20, 19] 100 [29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19] }

theorem sendMTFValues_blk99_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_99 sendMTFValues_blk_99 = true := by
  decide +kernel

theorem sendMTFValues_blk99_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 99 sendMTFValues_blk_99 == some sendMTFValues_ir_99) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_100 : List (BitVec 8) :=
  [0xe0#8, 0x02#8, 0x40#8, 0xf9#8, 0xa2#8, 0x43#8, 0x5e#8, 0xb8#8, 0x01#8, 0x00#8, 0x00#8, 0x90#8, 0x21#8, 0x00#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xbf#8, 0x12#8, 0x00#8, 0x71#8, 0xc0#8, 0xfd#8, 0xff#8, 0x54#8]

@[expose] def sendMTFValues_blk_100 : FnMachBlock :=
  { startOff := 4296,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 23#5) 0x0#64), reloc := .ldstLo12 7 (.sym "stderr" false) (0) .ldst64Lo12 },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe4#64) },
      { inst := .nop, reloc := .adrpAdd 10 (.atom str1_1_off106AtomId 0) 0 (.gpr 1#5) },
      { inst := .bl 0x0#64, reloc := .call26 4 (.sym "fprintf" false) 8 0 0x0#8 0 1 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 4#12 false }
    ],
    term := some { inst := .bCond .EQ 0xffffffffffffffb8#64 } }

-- Block 100 (%0=x21, %1=x20, %2=x25, %3=x19, %4=x22, %5=slot1, %6=slot3, %7=x24, %8=x28, %9=x27, %10=slot0)
@[expose] def sendMTFValues_ir_100 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.symAddr 7 0) [],  -- %11
      .load .X64 false true 0,  -- %12
      .pure (.allocaAddr 0 64) [],  -- %13
      .load .W32 false false 0,  -- %14
      .pure (.symAddr 10 0) [],  -- %15
      .pure .zext32to64 [1],  -- %16
      .undef64,  -- %17
      .undef64,  -- %18
      .undef64,  -- %19
      .undef64,  -- %20
      .undef64,  -- %21
      .undef64,  -- %22
      .undef64,  -- %23
      .pure .fmovDFrom64 [1],  -- %24
      .pure .fmovHiDFrom64 [0, 1],  -- %25
      .call 4 [13, 10, 9, 8, 7, 6, 5, 4, 0] 0,  -- call (void)
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x4#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1]  -- %29
    ],
    term := .condBr (.flags .EQ 0) 98 [28, 27, 26, 29, 25, 24, 23, 22, 21, 20, 19] 101 [29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19] }

theorem sendMTFValues_blk100_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_100 sendMTFValues_blk_100 = true := by
  decide +kernel

theorem sendMTFValues_blk100_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 100 sendMTFValues_blk_100 == some sendMTFValues_ir_100) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_101 : List (BitVec 8) :=
  [0xe0#8, 0x02#8, 0x40#8, 0xf9#8, 0xa2#8, 0x83#8, 0x5e#8, 0xb8#8, 0x01#8, 0x00#8, 0x00#8, 0x90#8, 0x21#8, 0x00#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xbf#8, 0x16#8, 0x00#8, 0x71#8, 0xe0#8, 0xfc#8, 0xff#8, 0x54#8]

@[expose] def sendMTFValues_blk_101 : FnMachBlock :=
  { startOff := 4324,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 23#5) 0x0#64), reloc := .ldstLo12 7 (.sym "stderr" false) (0) .ldst64Lo12 },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe8#64) },
      { inst := .nop, reloc := .adrpAdd 10 (.atom str1_1_off106AtomId 0) 0 (.gpr 1#5) },
      { inst := .bl 0x0#64, reloc := .call26 4 (.sym "fprintf" false) 8 0 0x0#8 0 1 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 5#12 false }
    ],
    term := some { inst := .bCond .EQ 0xffffffffffffff9c#64 } }

-- Block 101 (%0=x21, %1=x20, %2=x25, %3=x19, %4=x22, %5=slot1, %6=slot3, %7=x24, %8=x28, %9=x27, %10=slot0)
@[expose] def sendMTFValues_ir_101 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.symAddr 7 0) [],  -- %11
      .load .X64 false true 0,  -- %12
      .pure (.allocaAddr 0 68) [],  -- %13
      .load .W32 false false 0,  -- %14
      .pure (.symAddr 10 0) [],  -- %15
      .pure .zext32to64 [1],  -- %16
      .undef64,  -- %17
      .undef64,  -- %18
      .undef64,  -- %19
      .undef64,  -- %20
      .undef64,  -- %21
      .undef64,  -- %22
      .undef64,  -- %23
      .pure .fmovDFrom64 [1],  -- %24
      .pure .fmovHiDFrom64 [0, 1],  -- %25
      .call 4 [13, 10, 9, 8, 7, 6, 5, 4, 0] 0,  -- call (void)
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x5#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1]  -- %29
    ],
    term := .condBr (.flags .EQ 0) 98 [28, 27, 26, 29, 25, 24, 23, 22, 21, 20, 19] 102 [29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19] }

theorem sendMTFValues_blk101_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_101 sendMTFValues_blk_101 = true := by
  decide +kernel

theorem sendMTFValues_blk101_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 101 sendMTFValues_blk_101 == some sendMTFValues_ir_101) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_102 : List (BitVec 8) :=
  [0xe0#8, 0x02#8, 0x40#8, 0xf9#8, 0xa2#8, 0xc3#8, 0x5e#8, 0xb8#8, 0x01#8, 0x00#8, 0x00#8, 0x90#8, 0x21#8, 0x00#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xbf#8, 0x1a#8, 0x00#8, 0x71#8, 0x00#8, 0xfc#8, 0xff#8, 0x54#8]

@[expose] def sendMTFValues_blk_102 : FnMachBlock :=
  { startOff := 4352,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 23#5) 0x0#64), reloc := .ldstLo12 7 (.sym "stderr" false) (0) .ldst64Lo12 },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffec#64) },
      { inst := .nop, reloc := .adrpAdd 10 (.atom str1_1_off106AtomId 0) 0 (.gpr 1#5) },
      { inst := .bl 0x0#64, reloc := .call26 4 (.sym "fprintf" false) 8 0 0x0#8 0 1 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 6#12 false }
    ],
    term := some { inst := .bCond .EQ 0xffffffffffffff80#64 } }

-- Block 102 (%0=x21, %1=x20, %2=x25, %3=x19, %4=x22, %5=slot1, %6=slot3, %7=x24, %8=x28, %9=x27, %10=slot0)
@[expose] def sendMTFValues_ir_102 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.symAddr 7 0) [],  -- %11
      .load .X64 false true 0,  -- %12
      .pure (.allocaAddr 0 72) [],  -- %13
      .load .W32 false false 0,  -- %14
      .pure (.symAddr 10 0) [],  -- %15
      .pure .zext32to64 [1],  -- %16
      .undef64,  -- %17
      .undef64,  -- %18
      .undef64,  -- %19
      .undef64,  -- %20
      .undef64,  -- %21
      .undef64,  -- %22
      .undef64,  -- %23
      .pure .fmovDFrom64 [1],  -- %24
      .pure .fmovHiDFrom64 [0, 1],  -- %25
      .call 4 [13, 10, 9, 8, 7, 6, 5, 4, 0] 0,  -- call (void)
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x6#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1]  -- %29
    ],
    term := .condBr (.flags .EQ 0) 98 [28, 27, 26, 29, 25, 24, 23, 22, 21, 20, 19] 103 [28, 27, 26, 29, 25, 24, 23, 22, 21, 20, 19] }

theorem sendMTFValues_blk102_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_102 sendMTFValues_blk_102 = true := by
  decide +kernel

theorem sendMTFValues_blk102_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 102 sendMTFValues_blk_102 == some sendMTFValues_ir_102) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_103 : List (BitVec 8) :=
  [0xe0#8, 0x02#8, 0x40#8, 0xf9#8, 0xa2#8, 0x03#8, 0x5f#8, 0xb8#8, 0x01#8, 0x00#8, 0x00#8, 0x90#8, 0x21#8, 0x00#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xda#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def sendMTFValues_blk_103 : FnMachBlock :=
  { startOff := 4380,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 23#5) 0x0#64), reloc := .ldstLo12 7 (.sym "stderr" false) (0) .ldst64Lo12 },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .nop, reloc := .adrpAdd 10 (.atom str1_1_off106AtomId 0) 0 (.gpr 1#5) },
      { inst := .bl 0x0#64, reloc := .call26 4 (.sym "fprintf" false) 8 0 0x0#8 0 1 0 }
    ],
    term := some { inst := .b 0xffffffffffffff68#64 } }

-- Block 103 (%0=x20, %1=x25, %2=x19, %3=x21, %4=x22, %5=slot1, %6=slot3, %7=x24, %8=x28, %9=x27, %10=slot0)
@[expose] def sendMTFValues_ir_103 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.symAddr 7 0) [],  -- %11
      .load .X64 false true 0,  -- %12
      .undef64,  -- %13
      .pure .trunc64to32 [0],  -- %14
      .pure (.symAddr 10 0) [],  -- %15
      .pure .zext32to64 [1],  -- %16
      .undef64,  -- %17
      .undef64,  -- %18
      .undef64,  -- %19
      .undef64,  -- %20
      .undef64,  -- %21
      .undef64,  -- %22
      .undef64,  -- %23
      .pure .fmovDFrom64 [1],  -- %24
      .pure .fmovHiDFrom64 [0, 1],  -- %25
      .call 4 [13, 10, 9, 8, 7, 6, 5, 4, 0] 0  -- call (void)
    ],
    term := .jump 98 [25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15] }

theorem sendMTFValues_blk103_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_103 sendMTFValues_blk_103 = true := by
  decide +kernel

theorem sendMTFValues_blk103_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 103 sendMTFValues_blk_103 == some sendMTFValues_ir_103) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_104 : List (BitVec 8) :=
  [0x68#8, 0xca#8, 0x88#8, 0x52#8, 0xdf#8, 0x02#8, 0x08#8, 0x6b#8, 0x8b#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_104 : FnMachBlock :=
  { startOff := 4404,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x4653#16 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 22#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LT 0x10#64 } }

-- Block 104 (%0=x22, %1=x21, %2=x19, %3=x20, %4=x30, %5=slot3, %6=slot0)
@[expose] def sendMTFValues_ir_104 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x4653#32) [],  -- %7
      .pure .trunc64to32 [7],  -- %8
      .pure .sub32 [0, 1],  -- %9
      .pure .subFlags32 [1, 2]  -- %10
    ],
    term := .condBr (.flags .LT 0) 106 [9, 10, 8, 7, 6, 5, 4] 105 [8, 9, 10, 7, 5, 4] }

theorem sendMTFValues_blk104_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_104 sendMTFValues_blk_104 = true := by
  decide +kernel

theorem sendMTFValues_blk104_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 104 sendMTFValues_blk_104 == some sendMTFValues_ir_104) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_105 : List (BitVec 8) :=
  [0x60#8, 0x77#8, 0x81#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x7e#8, 0xa2#8, 0x1a#8, 0x91#8]

@[expose] def sendMTFValues_blk_105 : FnMachBlock :=
  { startOff := 4416,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0xbbb#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_bz__AssertH__fail" false) 1 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 30#5) (.gpr 19#5) 1704#12 false }
    ],
    term := none }

-- Block 105 (%0=x19, %1=x21, %2=x22, %3=x20, %4=slot3, %5=slot0)
@[expose] def sendMTFValues_ir_105 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xbbb#32) [],  -- %6
      .pure .zext32to64 [0],  -- %7
      .call 0 [0] 0,  -- call (void)
      .pure (.const64 0x6a8#64) [],  -- %8
      .pure .add64 [8, 0]  -- %9
    ],
    term := .jump 106 [8, 7, 9, 6, 0, 5, 4] }

theorem sendMTFValues_blk105_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_105 sendMTFValues_blk_105 = true := by
  decide +kernel

theorem sendMTFValues_blk105_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 105 sendMTFValues_blk_105 == some sendMTFValues_ir_105) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_106 : List (BitVec 8) :=
  [0x08#8, 0x20#8, 0x80#8, 0x52#8, 0xbf#8, 0x0a#8, 0x00#8, 0x71#8, 0xe8#8, 0x73#8, 0x00#8, 0x79#8, 0x60#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_106 : FnMachBlock :=
  { startOff := 4428,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x100#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 2#12 false },
      { inst := .str .H16 (.gpr 8#5) (.Offset (.sp) 0x38#64) }
    ],
    term := some { inst := .bCond .EQ 0x4c#64 } }

-- Block 106 (%0=x21, %1=x22, %2=x19, %3=x20, %4=x30, %5=slot3, %6=slot0)
@[expose] def sendMTFValues_ir_106 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x100#32) [],  -- %7
      .pure .trunc64to32 [7],  -- %8
      .pure (.const32 0x2#32) [],  -- %9
      .pure .sub32 [1, 0],  -- %10
      .pure .subFlags32 [2, 1],  -- %11
      .pure (.allocaAddr 0 36) [],  -- %12
      .store .H16 0 5  -- effect
    ],
    term := .condBr (.flags .EQ 1) 112 [11, 10, 9, 8, 12, 7, 6] 107 [12, 11, 10, 9, 8, 7, 6] }

theorem sendMTFValues_blk106_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_106 sendMTFValues_blk_106 = true := by
  decide +kernel

theorem sendMTFValues_blk106_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 106 sendMTFValues_blk_106 == some sendMTFValues_ir_106) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_107 : List (BitVec 8) :=
  [0x48#8, 0x00#8, 0x80#8, 0x52#8, 0xbf#8, 0x0e#8, 0x00#8, 0x71#8, 0xe8#8, 0xeb#8, 0x00#8, 0x39#8, 0xe0#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_107 : FnMachBlock :=
  { startOff := 4444,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x2#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 3#12 false },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.sp) 0x3a#64) }
    ],
    term := some { inst := .bCond .EQ 0x3c#64 } }

-- Block 107 (%0=x21, %1=x22, %2=x19, %3=x20, %4=x30, %5=slot3, %6=slot0)
@[expose] def sendMTFValues_ir_107 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x2#32) [],  -- %7
      .pure .trunc64to32 [7],  -- %8
      .pure (.const32 0x3#32) [],  -- %9
      .pure .sub32 [1, 0],  -- %10
      .pure .subFlags32 [2, 1],  -- %11
      .pure (.allocaAddr 0 38) [],  -- %12
      .store .B8 0 5  -- effect
    ],
    term := .condBr (.flags .EQ 1) 112 [11, 10, 9, 8, 12, 7, 6] 108 [12, 11, 10, 9, 8, 7, 6] }

theorem sendMTFValues_blk107_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_107 sendMTFValues_blk_107 = true := by
  decide +kernel

theorem sendMTFValues_blk107_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 107 sendMTFValues_blk_107 == some sendMTFValues_ir_107) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_108 : List (BitVec 8) :=
  [0x68#8, 0x00#8, 0x80#8, 0x52#8, 0xbf#8, 0x12#8, 0x00#8, 0x71#8, 0xe8#8, 0xef#8, 0x00#8, 0x39#8, 0x60#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_108 : FnMachBlock :=
  { startOff := 4460,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x3#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 4#12 false },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.sp) 0x3b#64) }
    ],
    term := some { inst := .bCond .EQ 0x2c#64 } }

-- Block 108 (%0=x21, %1=x22, %2=x19, %3=x20, %4=x30, %5=slot3, %6=slot0)
@[expose] def sendMTFValues_ir_108 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x3#32) [],  -- %7
      .pure .trunc64to32 [7],  -- %8
      .pure (.const32 0x4#32) [],  -- %9
      .pure .sub32 [1, 0],  -- %10
      .pure .subFlags32 [2, 1],  -- %11
      .pure (.allocaAddr 0 39) [],  -- %12
      .store .B8 0 5  -- effect
    ],
    term := .condBr (.flags .EQ 1) 112 [11, 10, 9, 8, 12, 7, 6] 109 [12, 11, 10, 9, 8, 7, 6] }

theorem sendMTFValues_blk108_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_108 sendMTFValues_blk_108 = true := by
  decide +kernel

theorem sendMTFValues_blk108_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 108 sendMTFValues_blk_108 == some sendMTFValues_ir_108) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_109 : List (BitVec 8) :=
  [0x88#8, 0x00#8, 0x80#8, 0x52#8, 0xbf#8, 0x16#8, 0x00#8, 0x71#8, 0xe8#8, 0xf3#8, 0x00#8, 0x39#8, 0xe0#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_109 : FnMachBlock :=
  { startOff := 4476,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x4#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 5#12 false },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.sp) 0x3c#64) }
    ],
    term := some { inst := .bCond .EQ 0x1c#64 } }

-- Block 109 (%0=x21, %1=x22, %2=x19, %3=x20, %4=x30, %5=slot3, %6=slot0)
@[expose] def sendMTFValues_ir_109 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x4#32) [],  -- %7
      .pure .trunc64to32 [7],  -- %8
      .pure (.const32 0x5#32) [],  -- %9
      .pure .sub32 [1, 0],  -- %10
      .pure .subFlags32 [2, 1],  -- %11
      .pure (.allocaAddr 0 40) [],  -- %12
      .store .B8 0 5  -- effect
    ],
    term := .condBr (.flags .EQ 1) 112 [11, 10, 9, 8, 12, 7, 6] 110 [12, 11, 10, 9, 8, 7, 6] }

theorem sendMTFValues_blk109_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_109 sendMTFValues_blk_109 = true := by
  decide +kernel

theorem sendMTFValues_blk109_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 109 sendMTFValues_blk_109 == some sendMTFValues_ir_109) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_110 : List (BitVec 8) :=
  [0xa8#8, 0x00#8, 0x80#8, 0x52#8, 0xbf#8, 0x1a#8, 0x00#8, 0x71#8, 0xe8#8, 0xf7#8, 0x00#8, 0x39#8, 0x60#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_110 : FnMachBlock :=
  { startOff := 4492,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x5#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 6#12 false },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.sp) 0x3d#64) }
    ],
    term := some { inst := .bCond .EQ 0xc#64 } }

-- Block 110 (%0=x21, %1=x22, %2=x19, %3=x20, %4=x30, %5=slot3, %6=slot0)
@[expose] def sendMTFValues_ir_110 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x5#32) [],  -- %7
      .pure .trunc64to32 [7],  -- %8
      .pure (.const32 0x6#32) [],  -- %9
      .pure .sub32 [1, 0],  -- %10
      .pure .subFlags32 [2, 1],  -- %11
      .pure (.allocaAddr 0 41) [],  -- %12
      .store .B8 0 5  -- effect
    ],
    term := .condBr (.flags .EQ 1) 112 [11, 10, 9, 8, 12, 7, 6] 111 [11, 10, 9, 8, 12, 7, 6] }

theorem sendMTFValues_blk110_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_110 sendMTFValues_blk_110 = true := by
  decide +kernel

theorem sendMTFValues_blk110_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 110 sendMTFValues_blk_110 == some sendMTFValues_ir_110) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_111 : List (BitVec 8) :=
  [0xc8#8, 0x00#8, 0x80#8, 0x52#8, 0xe8#8, 0xfb#8, 0x00#8, 0x39#8]

@[expose] def sendMTFValues_blk_111 : FnMachBlock :=
  { startOff := 4508,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x6#16 0 },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.sp) 0x3e#64) }
    ],
    term := none }

-- Block 111 (%0=x22, %1=x19, %2=x20, %3=x30, %4=x21, %5=slot3, %6=slot0)
@[expose] def sendMTFValues_ir_111 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x6#32) [],  -- %7
      .pure (.allocaAddr 0 42) [],  -- %8
      .store .B8 0 1  -- effect
    ],
    term := .jump 112 [8, 7, 6, 5, 4, 3, 2] }

theorem sendMTFValues_blk111_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_111 sendMTFValues_blk_111 = true := by
  decide +kernel

theorem sendMTFValues_blk111_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 111 sendMTFValues_blk_111 == some sendMTFValues_ir_111) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_112 : List (BitVec 8) :=
  [0xdf#8, 0x06#8, 0x00#8, 0x71#8, 0x4b#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_112 : FnMachBlock :=
  { startOff := 4516,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 22#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x68#64 } }

-- Block 112 (%0=x22, %1=x19, %2=x20, %3=x30, %4=x21, %5=slot3, %6=slot0)
@[expose] def sendMTFValues_ir_112 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [6],  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure .sub32 [1, 0],  -- %9
      .pure .subFlags32 [2, 1]  -- %10
    ],
    term := .condBr (.flags .LT 0) 120 [9, 8, 6, 5, 10, 4] 113 [9, 10, 7, 8, 6, 5, 4] }

theorem sendMTFValues_blk112_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_112 sendMTFValues_blk_112 = true := by
  decide +kernel

theorem sendMTFValues_blk112_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 112 sendMTFValues_blk_112 == some sendMTFValues_ir_112) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_113 : List (BitVec 8) :=
  [0xe9#8, 0xe3#8, 0x40#8, 0x39#8, 0x4a#8, 0x9f#8, 0x89#8, 0x52#8, 0xec#8, 0xe3#8, 0x00#8, 0x91#8, 0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0x6a#8, 0x02#8, 0x0a#8, 0x8b#8, 0xeb#8, 0x03#8, 0x16#8, 0x2a#8, 0x8c#8, 0x01#8, 0x40#8, 0xb2#8, 0x06#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def sendMTFValues_blk_113 : FnMachBlock :=
  { startOff := 4524,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.Offset (.sp) 0x38#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 10#5) 0x4cfa#16 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 12#5) (.sp) 56#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 10#5) (.gpr 19#5) (.gpr 10#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .logicalImm .W64 .ORR (.gpr 12#5) (.gpr 12#5) 0x1#64 }
    ],
    term := some { inst := .b 0x18#64 } }

-- Block 113 (%0=x19, %1=x22, %2=x30, %3=x20, %4=x21, %5=slot3, %6=slot0)
@[expose] def sendMTFValues_ir_113 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 36) [],  -- %7
      .load .B8 false false 0,  -- %8
      .pure (.const32 0x4cfa#32) [],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [1, 0],  -- %12
      .pure .zext32to64 [3],  -- %13
      .pure .add64 [13, 0],  -- %14
      .pure (.const32 0x0#32) [],  -- %15
      .pure .trunc64to32 [14],  -- %16
      .pure .or32 [1, 0],  -- %17
      .pure (.allocaAddr 0 36) [],  -- %18
      .pure (.const64 0x1#64) [],  -- %19
      .pure .or64 [1, 0],  -- %20
      .pure .zext32to64 [12],  -- %21
      .pure .zext32to64 [4]  -- %22
    ],
    term := .jump 116 [20, 10, 1, 8, 0, 2, 22, 19, 18, 17, 21, 16] }

theorem sendMTFValues_blk113_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_113 sendMTFValues_blk_113 = true := by
  decide +kernel

theorem sendMTFValues_blk113_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 113 sendMTFValues_blk_113 == some sendMTFValues_ir_113) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_114 : List (BitVec 8) :=
  [0xee#8, 0x03#8, 0x1f#8, 0x2a#8]

@[expose] def sendMTFValues_blk_114 : FnMachBlock :=
  { startOff := 4556,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := none }

-- Block 114 (%0=x10, %1=x8, %2=x11, %3=x19, %4=x20, %5=x30, %6=x9, %7=x21, %8=slot3, %9=x12, %10=x22, %11=slot0)
@[expose] def sendMTFValues_ir_114 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %12
      .pure (.const32 0x0#32) [],  -- %13
      .pure .or32 [1, 0],  -- %14
      .pure .zext32to64 [0]  -- %15
    ],
    term := .jump 115 [15, 14, 0, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem sendMTFValues_blk114_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_114 sendMTFValues_blk_114 = true := by
  decide +kernel

theorem sendMTFValues_blk114_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 114 sendMTFValues_blk_114 == some sendMTFValues_ir_114) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_115 : List (BitVec 8) :=
  [0x4e#8, 0x69#8, 0x28#8, 0x38#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8, 0x1f#8, 0x01#8, 0x0b#8, 0xeb#8, 0xa0#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_115 : FnMachBlock :=
  { startOff := 4560,
    insts := [
      { inst := .str .B8 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 8#5) .UXTX 0) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 8#5) (.gpr 11#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x34#64 } }

-- Block 115 (%0=x10, %1=x8, %2=x14, %3=x11, %4=x19, %5=x20, %6=x30, %7=x9, %8=x21, %9=slot3, %10=x12, %11=x22, %12=slot0)
@[expose] def sendMTFValues_ir_115 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [12, 11],  -- %13
      .pure .trunc64to32 [11],  -- %14
      .store .B8 1 0,  -- effect
      .pure (.const64 0x1#64) [],  -- %15
      .pure .add64 [14, 0],  -- %16
      .pure .sub64 [0, 13],  -- %17
      .pure .subFlags64 [1, 14]  -- %18
    ],
    term := .condBr (.flags .EQ 0) 120 [14, 13, 10, 9, 7, 6] 116 [12, 2, 11, 18, 15, 8, 14, 13, 10, 9, 7, 6] }

theorem sendMTFValues_blk115_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_115 sendMTFValues_blk_115 = true := by
  decide +kernel

theorem sendMTFValues_blk115_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 115 sendMTFValues_blk_115 == some sendMTFValues_ir_115) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_116 : List (BitVec 8) :=
  [0xcd#8, 0x6b#8, 0x68#8, 0x38#8, 0xbf#8, 0x01#8, 0x09#8, 0x6b#8, 0x20#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def sendMTFValues_blk_116 : FnMachBlock :=
  { startOff := 4576,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.RegOffset (.gpr 30#5) (.gpr 8#5) .UXTX 0) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 13#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0xffffffffffffffe4#64 } }

-- Block 116 (%0=x30, %1=x8, %2=x9, %3=x10, %4=x11, %5=x12, %6=x19, %7=x20, %8=x21, %9=slot3, %10=x22, %11=slot0)
@[expose] def sendMTFValues_ir_116 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [11, 10],  -- %12
      .load .B8 false false 0,  -- %13
      .pure .trunc64to32 [11],  -- %14
      .pure .sub32 [1, 0],  -- %15
      .pure .subFlags32 [2, 1],  -- %16
      .pure .zext32to64 [3]  -- %17
    ],
    term := .condBr (.flags .EQ 1) 114 [14, 16, 13, 11, 10, 17, 15, 9, 8, 12, 7, 6] 117 [15, 12, 0, 14, 16, 13, 11, 10, 17, 9, 8, 7, 6] }

theorem sendMTFValues_blk116_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_116 sendMTFValues_blk_116 = true := by
  decide +kernel

theorem sendMTFValues_blk116_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 116 sendMTFValues_blk_116 == some sendMTFValues_ir_116) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_117 : List (BitVec 8) :=
  [0xee#8, 0x03#8, 0x1f#8, 0xaa#8]

@[expose] def sendMTFValues_blk_117 : FnMachBlock :=
  { startOff := 4588,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 14#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := none }

-- Block 117 (%0=x9, %1=x12, %2=x13, %3=x10, %4=x8, %5=x11, %6=x19, %7=x20, %8=x30, %9=x21, %10=slot3, %11=x22, %12=slot0)
@[expose] def sendMTFValues_ir_117 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %13
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [1, 0]  -- %15
    ],
    term := .jump 118 [15, 14, 0, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3] }

theorem sendMTFValues_blk117_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_117 sendMTFValues_blk_117 = true := by
  decide +kernel

theorem sendMTFValues_blk117_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 117 sendMTFValues_blk_117 == some sendMTFValues_ir_117) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_118 : List (BitVec 8) :=
  [0xef#8, 0x03#8, 0x09#8, 0x2a#8, 0x89#8, 0x69#8, 0x6e#8, 0x38#8, 0x8f#8, 0x69#8, 0x2e#8, 0x38#8, 0xce#8, 0x05#8, 0x00#8, 0x91#8, 0xbf#8, 0x01#8, 0x09#8, 0x6b#8, 0x61#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def sendMTFValues_blk_118 : FnMachBlock :=
  { startOff := 4592,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 9#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.RegOffset (.gpr 12#5) (.gpr 14#5) .UXTX 0) },
      { inst := .str .B8 (.gpr 15#5) (.RegOffset (.gpr 12#5) (.gpr 14#5) .UXTX 0) },
      { inst := .addSubImm .W64 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 13#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffec#64 } }

-- Block 118 (%0=x9, %1=x12, %2=x14, %3=x13, %4=x10, %5=x8, %6=x11, %7=x19, %8=x20, %9=x30, %10=x21, %11=slot3, %12=x22, %13=slot0)
@[expose] def sendMTFValues_ir_118 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %14
      .pure .trunc64to32 [14],  -- %15
      .pure .or32 [1, 0],  -- %16
      .pure .add64 [15, 14],  -- %17
      .load .B8 false false 0,  -- %18
      .pure .add64 [17, 16],  -- %19
      .store .B8 0 3,  -- effect
      .pure (.const64 0x1#64) [],  -- %20
      .pure .add64 [18, 0],  -- %21
      .pure .trunc64to32 [18],  -- %22
      .pure .sub32 [0, 4],  -- %23
      .pure .subFlags32 [1, 5],  -- %24
      .pure .zext32to64 [6]  -- %25
    ],
    term := .condBr (.flags .NE 1) 118 [0, 24, 4, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12] 119 [22, 21, 20, 4, 19, 18, 17, 16, 15, 14, 24, 13, 12] }

theorem sendMTFValues_blk118_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_118 sendMTFValues_blk_118 = true := by
  decide +kernel

theorem sendMTFValues_blk118_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 118 sendMTFValues_blk_118 == some sendMTFValues_ir_118) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_119 : List (BitVec 8) :=
  [0xe9#8, 0x03#8, 0x0d#8, 0x2a#8, 0xf1#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def sendMTFValues_blk_119 : FnMachBlock :=
  { startOff := 4616,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.gpr 13#5) .LSL 0 }
    ],
    term := some { inst := .b 0xffffffffffffffc4#64 } }

-- Block 119 (%0=x13, %1=x10, %2=x8, %3=x14, %4=x11, %5=x19, %6=x20, %7=x30, %8=x21, %9=slot3, %10=x12, %11=x22, %12=slot0)
@[expose] def sendMTFValues_ir_119 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %13
      .pure .trunc64to32 [13],  -- %14
      .pure .or32 [1, 0],  -- %15
      .pure .zext32to64 [0]  -- %16
    ],
    term := .jump 115 [15, 14, 13, 12, 11, 10, 9, 0, 8, 7, 6, 5, 4] }

theorem sendMTFValues_blk119_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_119 sendMTFValues_blk_119 = true := by
  decide +kernel

theorem sendMTFValues_blk119_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 119 sendMTFValues_blk_119 == some sendMTFValues_ir_119) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_120 : List (BitVec 8) :=
  [0x08#8, 0x2b#8, 0x93#8, 0x52#8, 0xf8#8, 0x1b#8, 0x40#8, 0xf9#8, 0xf7#8, 0x03#8, 0x1f#8, 0xaa#8, 0x79#8, 0x02#8, 0x08#8, 0x8b#8, 0x1a#8, 0x81#8, 0x80#8, 0x52#8, 0x5b#8, 0x20#8, 0x80#8, 0x52#8, 0xfc#8, 0x03#8, 0x14#8, 0xaa#8, 0x0c#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def sendMTFValues_blk_120 : FnMachBlock :=
  { startOff := 4624,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x9958#16 0 },
      { inst := .ldr .W64 .X64 false (.gpr 24#5) (.Offset (.sp) 0x30#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 25#5) (.gpr 19#5) (.gpr 8#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 26#5) 0x408#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 27#5) 0x102#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 28#5) (.xzr) (.gpr 20#5) .LSL 0 }
    ],
    term := some { inst := .b 0x30#64 } }

-- Block 120 (%0=x19, %1=x20, %2=x21, %3=slot3, %4=x22, %5=slot0)
@[expose] def sendMTFValues_ir_120 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x9958#32) [],  -- %6
      .pure (.allocaAddr 0 28) [],  -- %7
      .load .X64 false true 0,  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [1, 0],  -- %11
      .pure .zext32to64 [5],  -- %12
      .pure .add64 [12, 0],  -- %13
      .pure (.const32 0x408#32) [],  -- %14
      .pure (.const32 0x102#32) [],  -- %15
      .pure (.const64 0x0#64) [],  -- %16
      .pure .or64 [0, 15],  -- %17
      .pure .zext32to64 [3],  -- %18
      .pure .zext32to64 [3]  -- %19
    ],
    term := .jump 123 [11, 8, 1, 6, 0, 18, 2, 17, 16, 19, 15, 14] }

theorem sendMTFValues_blk120_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_120 sendMTFValues_blk_120 = true := by
  decide +kernel

theorem sendMTFValues_blk120_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 120 sendMTFValues_blk_120 == some sendMTFValues_ir_120) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_121 : List (BitVec 8) :=
  [0x42#8, 0x04#8, 0x00#8, 0x34#8]

@[expose] def sendMTFValues_blk_121 : FnMachBlock :=
  { startOff := 4656,
    insts := [
    ],
    term := some { inst := .cbz .W32 false (.gpr 2#5) 0x88#64 } }

-- Block 121 (%0=x2, %1=x23, %2=x26, %3=x25, %4=x11, %5=x24, %6=x27, %7=x20, %8=x28, %9=x21, %10=x19, %11=slot3, %12=x22, %13=slot0)
@[expose] def sendMTFValues_ir_121 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [13]  -- %14
    ],
    term := .condBr (.eqZero32 0) 128 [13, 12, 11, 9, 8, 7, 6, 5, 4, 3, 2, 1] 122 [13, 12, 11, 10, 9, 8, 7, 14, 6, 5, 4, 3, 2, 1] }

theorem sendMTFValues_blk121_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_121 sendMTFValues_blk_121 = true := by
  decide +kernel

theorem sendMTFValues_blk121_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 121 sendMTFValues_blk_121 == some sendMTFValues_ir_121) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_122 : List (BitVec 8) :=
  [0xe0#8, 0x66#8, 0x1a#8, 0x9b#8, 0x64#8, 0x09#8, 0x00#8, 0x11#8, 0xe3#8, 0x03#8, 0x18#8, 0x2a#8, 0xf8#8, 0x03#8, 0x0b#8, 0xaa#8, 0xe1#8, 0x52#8, 0x1b#8, 0x9b#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf7#8, 0x06#8, 0x00#8, 0x91#8, 0x9c#8, 0x0b#8, 0x04#8, 0x91#8, 0xff#8, 0x02#8, 0x15#8, 0xeb#8, 0xa0#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_122 : FnMachBlock :=
  { startOff := 4660,
    insts := [
      { inst := .dataProc3 .W64 .MADD (.gpr 0#5) (.gpr 23#5) (.gpr 26#5) (.gpr 25#5) },
      { inst := .addSubImm .W32 .ADD (.gpr 4#5) (.gpr 11#5) 2#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 24#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .dataProc3 .W64 .MADD (.gpr 1#5) (.gpr 23#5) (.gpr 27#5) (.gpr 20#5) },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "BZ2_hbAssignCodes" false) 5 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 23#5) (.gpr 23#5) 1#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 28#5) (.gpr 28#5) 258#12 false },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 23#5) (.gpr 21#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x74#64 } }

-- Block 122 (%0=x23, %1=x26, %2=x25, %3=x11, %4=x24, %5=x27, %6=x20, %7=x2, %8=x28, %9=x21, %10=x19, %11=slot3, %12=x22, %13=slot0)
@[expose] def sendMTFValues_ir_122 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .madd64 [13, 12, 11],  -- %14
      .pure .trunc64to32 [11],  -- %15
      .pure (.const32 0x2#32) [],  -- %16
      .pure .add32 [1, 0],  -- %17
      .pure (.const32 0x0#32) [],  -- %18
      .pure .trunc64to32 [14],  -- %19
      .pure .or32 [1, 0],  -- %20
      .pure (.const64 0x0#64) [],  -- %21
      .pure .or64 [0, 18],  -- %22
      .pure .madd64 [22, 17, 16],  -- %23
      .pure .zext32to64 [3],  -- %24
      .pure .zext32to64 [7],  -- %25
      .call 1 [11, 2, 18, 1, 0] 0,  -- call (void)
      .pure (.const64 0x1#64) [],  -- %26
      .pure .add64 [26, 0],  -- %27
      .pure (.const64 0x102#64) [],  -- %28
      .pure .add64 [20, 0],  -- %29
      .pure .sub64 [2, 20],  -- %30
      .pure .subFlags64 [3, 21]  -- %31
    ],
    term := .condBr (.flags .EQ 0) 129 [21, 22, 19, 25, 18, 20, 29] 123 [9, 4, 30, 29, 26, 25, 2, 22, 20, 21, 19, 18] }

theorem sendMTFValues_blk122_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_122 sendMTFValues_blk_122 = true := by
  decide +kernel

theorem sendMTFValues_blk122_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 122 sendMTFValues_blk_122 == some sendMTFValues_ir_122) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_123 : List (BitVec 8) :=
  [0x1f#8, 0x07#8, 0x00#8, 0x31#8, 0xeb#8, 0x03#8, 0x18#8, 0xaa#8, 0xf8#8, 0x03#8, 0x1f#8, 0x2a#8, 0x02#8, 0x04#8, 0x80#8, 0x52#8, 0x4b#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def sendMTFValues_blk_123 : FnMachBlock :=
  { startOff := 4700,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 24#5) 1#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 11#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x20#16 0 }
    ],
    term := some { inst := .bCond .LT 0xffffffffffffffc8#64 } }

-- Block 123 (%0=x24, %1=x23, %2=x26, %3=x25, %4=x27, %5=x20, %6=x28, %7=x21, %8=slot3, %9=x19, %10=x22, %11=slot0)
@[expose] def sendMTFValues_ir_123 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [11],  -- %12
      .pure (.const32 0x1#32) [],  -- %13
      .pure .add32 [1, 0],  -- %14
      .pure .addFlags32 [2, 1],  -- %15
      .pure (.const64 0x0#64) [],  -- %16
      .pure .or64 [0, 16],  -- %17
      .pure (.const32 0x0#32) [],  -- %18
      .pure (.const32 0x0#32) [],  -- %19
      .pure .or32 [1, 0],  -- %20
      .pure (.const32 0x20#32) [],  -- %21
      .pure .zext32to64 [1],  -- %22
      .pure .zext32to64 [1],  -- %23
      .pure .zext32to64 [3],  -- %24
      .pure .zext32to64 [3]  -- %25
    ],
    term := .condBr (.flags .LT 10) 122 [24, 23, 22, 8, 3, 21, 20, 2, 19, 18, 16, 17, 15, 14] 124 [17, 19, 1, 0, 24, 23, 22, 8, 21, 20, 18, 16, 15, 14] }

theorem sendMTFValues_blk123_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_123 sendMTFValues_blk_123 = true := by
  decide +kernel

theorem sendMTFValues_blk123_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 123 sendMTFValues_blk_123 == some sendMTFValues_ir_123) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_124 : List (BitVec 8) :=
  [0xa8#8, 0x83#8, 0x5f#8, 0xf8#8, 0xe9#8, 0x03#8, 0x1c#8, 0xaa#8]

@[expose] def sendMTFValues_blk_124 : FnMachBlock :=
  { startOff := 4720,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff8#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.xzr) (.gpr 28#5) .LSL 0 }
    ],
    term := none }

-- Block 124 (%0=slot3, %1=x28, %2=x24, %3=x2, %4=x23, %5=x26, %6=x25, %7=x11, %8=x27, %9=x20, %10=x21, %11=x19, %12=x22, %13=slot0)
@[expose] def sendMTFValues_ir_124 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 13]  -- %15
    ],
    term := .jump 125 [0, 13, 12, 15, 11, 10, 9, 8, 7, 6, 14, 5, 4, 15, 3, 2] }

theorem sendMTFValues_blk124_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_124 sendMTFValues_blk_124 = true := by
  decide +kernel

theorem sendMTFValues_blk124_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 124 sendMTFValues_blk_124 == some sendMTFValues_ir_124) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_125 : List (BitVec 8) :=
  [0x2a#8, 0x15#8, 0x40#8, 0x38#8, 0x1f#8, 0x03#8, 0x0a#8, 0x6b#8, 0x18#8, 0x83#8, 0x8a#8, 0x1a#8, 0x5f#8, 0x00#8, 0x0a#8, 0x6b#8, 0x42#8, 0x30#8, 0x8a#8, 0x1a#8, 0x08#8, 0x05#8, 0x00#8, 0xf1#8, 0x41#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def sendMTFValues_blk_125 : FnMachBlock :=
  { startOff := 4728,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 10#5) (.PostIndex (.gpr 9#5) 0x1#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 24#5) (.gpr 10#5) .LSL 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 24#5) (.gpr 24#5) (.gpr 10#5) .HI },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 2#5) (.gpr 10#5) .LSL 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 2#5) (.gpr 2#5) (.gpr 10#5) .CC },
      { inst := .addSubImm .W64 .SUBS (.gpr 8#5) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffe8#64 } }

-- Block 125 (%0=x9, %1=x24, %2=x2, %3=x8, %4=x23, %5=x26, %6=x25, %7=x11, %8=x27, %9=x20, %10=x28, %11=x21, %12=x19, %13=slot3, %14=x22, %15=slot0)
@[expose] def sendMTFValues_ir_125 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %16
      .pure .add64 [16, 0],  -- %17
      .load .B8 false false 17,  -- %18
      .pure .trunc64to32 [17],  -- %19
      .pure .sub32 [0, 1],  -- %20
      .pure .subFlags32 [1, 2],  -- %21
      .pure .trunc64to32 [20],  -- %22
      .pure (.csel32 .HI) [0, 4, 1],  -- %23
      .pure .trunc64to32 [21],  -- %24
      .pure .sub32 [0, 6],  -- %25
      .pure .subFlags32 [1, 7],  -- %26
      .pure .trunc64to32 [24],  -- %27
      .pure (.csel32 .CC) [0, 9, 1],  -- %28
      .pure (.const64 0x1#64) [],  -- %29
      .pure .sub64 [26, 0],  -- %30
      .pure .subFlags64 [27, 1],  -- %31
      .pure .zext32to64 [8],  -- %32
      .pure .zext32to64 [4],  -- %33
      .pure .zext32to64 [10],  -- %34
      .pure .zext32to64 [6]  -- %35
    ],
    term := .condBr (.flags .NE 4) 125 [18, 3, 2, 5, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20] 126 [1, 0, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20] }

theorem sendMTFValues_blk125_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_125 sendMTFValues_blk_125 = true := by
  decide +kernel

theorem sendMTFValues_blk125_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 125 sendMTFValues_blk_125 == some sendMTFValues_ir_125) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_126 : List (BitVec 8) :=
  [0x1f#8, 0x4b#8, 0x00#8, 0x71#8, 0xc3#8, 0xfc#8, 0xff#8, 0x54#8]

@[expose] def sendMTFValues_blk_126 : FnMachBlock :=
  { startOff := 4756,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 24#5) 18#12 false }
    ],
    term := some { inst := .bCond .CC 0xffffffffffffff98#64 } }

-- Block 126 (%0=x24, %1=x2, %2=x23, %3=x26, %4=x25, %5=x11, %6=x27, %7=x20, %8=x28, %9=x21, %10=x19, %11=slot3, %12=x22, %13=slot0)
@[expose] def sendMTFValues_ir_126 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [13],  -- %14
      .pure (.const32 0x12#32) [],  -- %15
      .pure .sub32 [1, 0],  -- %16
      .pure .subFlags32 [2, 1]  -- %17
    ],
    term := .condBr (.flags .CC 0) 121 [16, 15, 14, 13, 12, 17, 11, 10, 9, 8, 7, 6, 5, 4] 127 [16, 15, 13, 17, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem sendMTFValues_blk126_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_126 sendMTFValues_blk_126 = true := by
  decide +kernel

theorem sendMTFValues_blk126_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 126 sendMTFValues_blk_126 == some sendMTFValues_ir_126) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_127 : List (BitVec 8) :=
  [0x80#8, 0x77#8, 0x81#8, 0x52#8, 0xfa#8, 0x03#8, 0x02#8, 0x2a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xeb#8, 0x1b#8, 0x40#8, 0xf9#8, 0xe2#8, 0x03#8, 0x1a#8, 0x2a#8, 0x1a#8, 0x81#8, 0x80#8, 0x52#8, 0xdf#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def sendMTFValues_blk_127 : FnMachBlock :=
  { startOff := 4764,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0xbbc#16 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_bz__AssertH__fail" false) 1 0 },
      { inst := .ldr .W64 .X64 false (.gpr 11#5) (.Offset (.sp) 0x30#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 2#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 26#5) 0x408#16 0 }
    ],
    term := some { inst := .b 0xffffffffffffff7c#64 } }

-- Block 127 (%0=x2, %1=x23, %2=x25, %3=x24, %4=x27, %5=x20, %6=x28, %7=x21, %8=x19, %9=slot3, %10=x22, %11=slot0)
@[expose] def sendMTFValues_ir_127 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xbbc#32) [],  -- %12
      .pure (.const32 0x0#32) [],  -- %13
      .pure .trunc64to32 [13],  -- %14
      .pure .or32 [1, 0],  -- %15
      .pure .zext32to64 [3],  -- %16
      .call 0 [0] 0,  -- call (void)
      .pure (.allocaAddr 0 28) [],  -- %17
      .load .X64 false true 0,  -- %18
      .pure (.const32 0x0#32) [],  -- %19
      .pure .or32 [0, 4],  -- %20
      .pure (.const32 0x408#32) [],  -- %21
      .pure .zext32to64 [1],  -- %22
      .pure .zext32to64 [1]  -- %23
    ],
    term := .jump 121 [1, 22, 0, 21, 5, 20, 19, 18, 17, 16, 15, 14, 13, 12] }

theorem sendMTFValues_blk127_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_127 sendMTFValues_blk_127 = true := by
  decide +kernel

theorem sendMTFValues_blk127_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 127 sendMTFValues_blk_127 == some sendMTFValues_ir_127) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_128 : List (BitVec 8) :=
  [0xa0#8, 0x77#8, 0x81#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xeb#8, 0x1b#8, 0x40#8, 0xf9#8, 0xe2#8, 0x03#8, 0x1f#8, 0x2a#8, 0xdb#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def sendMTFValues_blk_128 : FnMachBlock :=
  { startOff := 4792,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0xbbd#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_bz__AssertH__fail" false) 1 0 },
      { inst := .ldr .W64 .X64 false (.gpr 11#5) (.Offset (.sp) 0x30#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 2#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .b 0xffffffffffffff6c#64 } }

-- Block 128 (%0=x23, %1=x26, %2=x25, %3=x24, %4=x27, %5=x20, %6=x28, %7=x21, %8=x19, %9=slot3, %10=x22, %11=slot0)
@[expose] def sendMTFValues_ir_128 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xbbd#32) [],  -- %12
      .pure .zext32to64 [0],  -- %13
      .call 0 [0] 0,  -- call (void)
      .pure (.allocaAddr 0 28) [],  -- %14
      .load .X64 false true 0,  -- %15
      .pure (.const32 0x0#32) [],  -- %16
      .pure (.const32 0x0#32) [],  -- %17
      .pure .or32 [1, 0],  -- %18
      .pure .zext32to64 [0]  -- %19
    ],
    term := .jump 122 [19, 18, 17, 4, 16, 15, 14, 0, 13, 12, 11, 10, 9, 8] }

theorem sendMTFValues_blk128_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_128 sendMTFValues_blk_128 = true := by
  decide +kernel

theorem sendMTFValues_blk128_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 128 sendMTFValues_blk_128 == some sendMTFValues_ir_128) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_129 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0x69#8, 0x3e#8, 0x02#8, 0x91#8, 0xea#8, 0xe3#8, 0x00#8, 0x91#8]

@[expose] def sendMTFValues_blk_129 : FnMachBlock :=
  { startOff := 4812,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 19#5) 143#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.sp) 56#12 false }
    ],
    term := none }

-- Block 129 (%0=x19, %1=x21, %2=x22, %3=x20, %4=slot0, %5=slot3, %6=x25)
@[expose] def sendMTFValues_ir_129 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [1, 0],  -- %9
      .pure (.const64 0x8f#64) [],  -- %10
      .pure .add64 [10, 0]  -- %11
    ],
    term := .jump 130 [0, 2, 11, 10, 9, 8, 7, 6, 5] }

theorem sendMTFValues_blk129_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_129 sendMTFValues_blk_129 = true := by
  decide +kernel

theorem sendMTFValues_blk129_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 129 sendMTFValues_blk_129 == some sendMTFValues_ir_129) = true := by
  decide +kernel

@[expose] def sendMTFValues_shard4_chunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append (List.append [([], sendMTFValues_blkBytes_85), ([], sendMTFValues_blkBytes_86), ([], sendMTFValues_blkBytes_87), ([], sendMTFValues_blkBytes_88), ([], sendMTFValues_blkBytes_89), ([], sendMTFValues_blkBytes_90), ([], sendMTFValues_blkBytes_91), ([], sendMTFValues_blkBytes_92), ([], sendMTFValues_blkBytes_93), ([], sendMTFValues_blkBytes_94), ([], sendMTFValues_blkBytes_95)] [([], sendMTFValues_blkBytes_96), ([], sendMTFValues_blkBytes_97), ([], sendMTFValues_blkBytes_98), ([], sendMTFValues_blkBytes_99), ([], sendMTFValues_blkBytes_100), ([], sendMTFValues_blkBytes_101), ([], sendMTFValues_blkBytes_102), ([], sendMTFValues_blkBytes_103), ([], sendMTFValues_blkBytes_104), ([], sendMTFValues_blkBytes_105), ([], sendMTFValues_blkBytes_106)]) (List.append [([], sendMTFValues_blkBytes_107), ([], sendMTFValues_blkBytes_108), ([], sendMTFValues_blkBytes_109), ([], sendMTFValues_blkBytes_110), ([], sendMTFValues_blkBytes_111), ([], sendMTFValues_blkBytes_112), ([], sendMTFValues_blkBytes_113), ([], sendMTFValues_blkBytes_114), ([], sendMTFValues_blkBytes_115), ([], sendMTFValues_blkBytes_116), ([], sendMTFValues_blkBytes_117)] [([], sendMTFValues_blkBytes_118), ([], sendMTFValues_blkBytes_119), ([], sendMTFValues_blkBytes_120), ([], sendMTFValues_blkBytes_121), ([], sendMTFValues_blkBytes_122), ([], sendMTFValues_blkBytes_123), ([], sendMTFValues_blkBytes_124), ([], sendMTFValues_blkBytes_125), ([], sendMTFValues_blkBytes_126), ([], sendMTFValues_blkBytes_127), ([], sendMTFValues_blkBytes_128), ([], sendMTFValues_blkBytes_129)]))

@[expose] def sendMTFValues_shard4_blks : List FnMachBlock :=
  (List.append (List.append [sendMTFValues_blk_85, sendMTFValues_blk_86, sendMTFValues_blk_87, sendMTFValues_blk_88, sendMTFValues_blk_89, sendMTFValues_blk_90, sendMTFValues_blk_91, sendMTFValues_blk_92, sendMTFValues_blk_93, sendMTFValues_blk_94, sendMTFValues_blk_95] [sendMTFValues_blk_96, sendMTFValues_blk_97, sendMTFValues_blk_98, sendMTFValues_blk_99, sendMTFValues_blk_100, sendMTFValues_blk_101, sendMTFValues_blk_102, sendMTFValues_blk_103, sendMTFValues_blk_104, sendMTFValues_blk_105, sendMTFValues_blk_106]) (List.append [sendMTFValues_blk_107, sendMTFValues_blk_108, sendMTFValues_blk_109, sendMTFValues_blk_110, sendMTFValues_blk_111, sendMTFValues_blk_112, sendMTFValues_blk_113, sendMTFValues_blk_114, sendMTFValues_blk_115, sendMTFValues_blk_116, sendMTFValues_blk_117] [sendMTFValues_blk_118, sendMTFValues_blk_119, sendMTFValues_blk_120, sendMTFValues_blk_121, sendMTFValues_blk_122, sendMTFValues_blk_123, sendMTFValues_blk_124, sendMTFValues_blk_125, sendMTFValues_blk_126, sendMTFValues_blk_127, sendMTFValues_blk_128, sendMTFValues_blk_129]))

@[expose] def sendMTFValues_shard4_irs : List BasicBlock :=
  (List.append (List.append [sendMTFValues_ir_85, sendMTFValues_ir_86, sendMTFValues_ir_87, sendMTFValues_ir_88, sendMTFValues_ir_89, sendMTFValues_ir_90, sendMTFValues_ir_91, sendMTFValues_ir_92, sendMTFValues_ir_93, sendMTFValues_ir_94, sendMTFValues_ir_95] [sendMTFValues_ir_96, sendMTFValues_ir_97, sendMTFValues_ir_98, sendMTFValues_ir_99, sendMTFValues_ir_100, sendMTFValues_ir_101, sendMTFValues_ir_102, sendMTFValues_ir_103, sendMTFValues_ir_104, sendMTFValues_ir_105, sendMTFValues_ir_106]) (List.append [sendMTFValues_ir_107, sendMTFValues_ir_108, sendMTFValues_ir_109, sendMTFValues_ir_110, sendMTFValues_ir_111, sendMTFValues_ir_112, sendMTFValues_ir_113, sendMTFValues_ir_114, sendMTFValues_ir_115, sendMTFValues_ir_116, sendMTFValues_ir_117] [sendMTFValues_ir_118, sendMTFValues_ir_119, sendMTFValues_ir_120, sendMTFValues_ir_121, sendMTFValues_ir_122, sendMTFValues_ir_123, sendMTFValues_ir_124, sendMTFValues_ir_125, sendMTFValues_ir_126, sendMTFValues_ir_127, sendMTFValues_ir_128, sendMTFValues_ir_129]))

theorem sendMTFValues_shard4_mach :
    ListForall2 (fun (p : List (BitVec 8) × List (BitVec 8)) (b : FnMachBlock) => checkFnMachBlockBytes sendMTFValuesAtom.relocs p.2 b = true)
      sendMTFValues_shard4_chunks sendMTFValues_shard4_blks :=
  (ListForall2.append (ListForall2.append (.cons sendMTFValues_blk85_mach (.cons sendMTFValues_blk86_mach (.cons sendMTFValues_blk87_mach (.cons sendMTFValues_blk88_mach (.cons sendMTFValues_blk89_mach (.cons sendMTFValues_blk90_mach (.cons sendMTFValues_blk91_mach (.cons sendMTFValues_blk92_mach (.cons sendMTFValues_blk93_mach (.cons sendMTFValues_blk94_mach (.cons sendMTFValues_blk95_mach .nil))))))))))) (.cons sendMTFValues_blk96_mach (.cons sendMTFValues_blk97_mach (.cons sendMTFValues_blk98_mach (.cons sendMTFValues_blk99_mach (.cons sendMTFValues_blk100_mach (.cons sendMTFValues_blk101_mach (.cons sendMTFValues_blk102_mach (.cons sendMTFValues_blk103_mach (.cons sendMTFValues_blk104_mach (.cons sendMTFValues_blk105_mach (.cons sendMTFValues_blk106_mach .nil)))))))))))) (ListForall2.append (.cons sendMTFValues_blk107_mach (.cons sendMTFValues_blk108_mach (.cons sendMTFValues_blk109_mach (.cons sendMTFValues_blk110_mach (.cons sendMTFValues_blk111_mach (.cons sendMTFValues_blk112_mach (.cons sendMTFValues_blk113_mach (.cons sendMTFValues_blk114_mach (.cons sendMTFValues_blk115_mach (.cons sendMTFValues_blk116_mach (.cons sendMTFValues_blk117_mach .nil))))))))))) (.cons sendMTFValues_blk118_mach (.cons sendMTFValues_blk119_mach (.cons sendMTFValues_blk120_mach (.cons sendMTFValues_blk121_mach (.cons sendMTFValues_blk122_mach (.cons sendMTFValues_blk123_mach (.cons sendMTFValues_blk124_mach (.cons sendMTFValues_blk125_mach (.cons sendMTFValues_blk126_mach (.cons sendMTFValues_blk127_mach (.cons sendMTFValues_blk128_mach (.cons sendMTFValues_blk129_mach .nil))))))))))))))

theorem sendMTFValues_shard4_lift :
    ListForall2 (fun (p : FnMachBlock × Nat) (ir : BasicBlock) => (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints p.2 p.1 .sysv == some ir) = true)
      (sendMTFValues_shard4_blks.zipIdx 85) sendMTFValues_shard4_irs :=
  (ListForall2.append_zipIdx 107 (ListForall2.append_zipIdx 96 (.cons sendMTFValues_blk85_lift (.cons sendMTFValues_blk86_lift (.cons sendMTFValues_blk87_lift (.cons sendMTFValues_blk88_lift (.cons sendMTFValues_blk89_lift (.cons sendMTFValues_blk90_lift (.cons sendMTFValues_blk91_lift (.cons sendMTFValues_blk92_lift (.cons sendMTFValues_blk93_lift (.cons sendMTFValues_blk94_lift (.cons sendMTFValues_blk95_lift .nil))))))))))) (.cons sendMTFValues_blk96_lift (.cons sendMTFValues_blk97_lift (.cons sendMTFValues_blk98_lift (.cons sendMTFValues_blk99_lift (.cons sendMTFValues_blk100_lift (.cons sendMTFValues_blk101_lift (.cons sendMTFValues_blk102_lift (.cons sendMTFValues_blk103_lift (.cons sendMTFValues_blk104_lift (.cons sendMTFValues_blk105_lift (.cons sendMTFValues_blk106_lift .nil)))))))))))) (ListForall2.append_zipIdx 118 (.cons sendMTFValues_blk107_lift (.cons sendMTFValues_blk108_lift (.cons sendMTFValues_blk109_lift (.cons sendMTFValues_blk110_lift (.cons sendMTFValues_blk111_lift (.cons sendMTFValues_blk112_lift (.cons sendMTFValues_blk113_lift (.cons sendMTFValues_blk114_lift (.cons sendMTFValues_blk115_lift (.cons sendMTFValues_blk116_lift (.cons sendMTFValues_blk117_lift .nil))))))))))) (.cons sendMTFValues_blk118_lift (.cons sendMTFValues_blk119_lift (.cons sendMTFValues_blk120_lift (.cons sendMTFValues_blk121_lift (.cons sendMTFValues_blk122_lift (.cons sendMTFValues_blk123_lift (.cons sendMTFValues_blk124_lift (.cons sendMTFValues_blk125_lift (.cons sendMTFValues_blk126_lift (.cons sendMTFValues_blk127_lift (.cons sendMTFValues_blk128_lift (.cons sendMTFValues_blk129_lift .nil))))))))))))))

end Bzip2ProofLib.Decomp.sendMTFValues
