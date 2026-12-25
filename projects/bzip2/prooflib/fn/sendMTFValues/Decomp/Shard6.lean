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

@[expose] def sendMTFValues_blkBytes_137 : List (BitVec 8) :=
  [0x68#8, 0x92#8, 0x42#8, 0xb9#8, 0x1f#8, 0x0d#8, 0x00#8, 0x71#8, 0x0a#8, 0x36#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_137 : FnMachBlock :=
  { startOff := 5844,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x290#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 3#12 false }
    ],
    term := some { inst := .bCond .GE 0x6c0#64 } }

-- Block 137 (%0=x19, %1=x24, %2=x21, %3=x22, %4=x20, %5=slot0, %6=slot3, %7=x25)
@[expose] def sendMTFValues_ir_137 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x290#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .load .W32 false false 0,  -- %10
      .pure (.const32 0x3#32) [],  -- %11
      .pure .sub32 [1, 0],  -- %12
      .pure .subFlags32 [2, 1]  -- %13
    ],
    term := .condBr (.flags .GE 0) 180 [13, 12, 11, 10, 9, 8, 7, 6] 138 [13, 11, 10, 9, 8, 7, 6] }

theorem sendMTFValues_blk137_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_137 sendMTFValues_blk_137 = true := by
  decide +kernel

theorem sendMTFValues_blk137_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 137 sendMTFValues_blk_137 == some sendMTFValues_ir_137) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_138 : List (BitVec 8) :=
  [0x77#8, 0x76#8, 0x40#8, 0xb9#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x61#8, 0x00#8, 0x80#8, 0x52#8, 0xe2#8, 0x03#8, 0x15#8, 0x2a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x01#8, 0x80#8, 0x52#8, 0xe2#8, 0x03#8, 0x16#8, 0x2a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xdf#8, 0x06#8, 0x00#8, 0x71#8, 0x2b#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_138 : FnMachBlock :=
  { startOff := 5856,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 23#5) (.Offset (.gpr 19#5) 0x74#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x3#16 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 2#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0xf#16 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 2#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 22#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x64#64 } }

-- Block 138 (%0=x19, %1=x21, %2=x22, %3=x20, %4=slot0, %5=slot3, %6=x25)
@[expose] def sendMTFValues_ir_138 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x74#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .load .W32 false false 0,  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 10],  -- %11
      .pure (.const32 0x3#32) [],  -- %12
      .pure (.const32 0x0#32) [],  -- %13
      .pure .trunc64to32 [12],  -- %14
      .pure .or32 [1, 0],  -- %15
      .pure .zext32to64 [3],  -- %16
      .pure .zext32to64 [1],  -- %17
      .call 3 [6, 1, 0] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %18
      .pure .or64 [0, 18],  -- %19
      .pure (.const32 0xf#32) [],  -- %20
      .pure (.const32 0x0#32) [],  -- %21
      .pure .trunc64to32 [19],  -- %22
      .pure .or32 [1, 0],  -- %23
      .pure .zext32to64 [3],  -- %24
      .pure .zext32to64 [1],  -- %25
      .call 3 [6, 1, 0] 0,  -- call (void)
      .pure .trunc64to32 [23],  -- %26
      .pure (.const32 0x1#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1],  -- %29
      .pure .zext32to64 [20],  -- %30
      .pure .zext32to64 [21]  -- %31
    ],
    term := .condBr (.flags .LT 2) 145 [31, 1, 28, 30, 27, 29, 26, 25] 139 [29, 31, 0, 28, 30, 27, 26, 25] }

theorem sendMTFValues_blk138_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_138 sendMTFValues_blk_138 = true := by
  decide +kernel

theorem sendMTFValues_blk138_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 138 sendMTFValues_blk_138 == some sendMTFValues_ir_138) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_139 : List (BitVec 8) :=
  [0x48#8, 0x9f#8, 0x89#8, 0x52#8, 0xf8#8, 0x03#8, 0x1f#8, 0xaa#8, 0xfb#8, 0x03#8, 0x16#8, 0x2a#8, 0x7a#8, 0x02#8, 0x08#8, 0x8b#8, 0x08#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def sendMTFValues_blk_139 : FnMachBlock :=
  { startOff := 5900,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x4cfa#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 24#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 26#5) (.gpr 19#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .b 0x20#64 } }

-- Block 139 (%0=x22, %1=x19, %2=x23, %3=x20, %4=x21, %5=slot0, %6=slot3, %7=x25)
@[expose] def sendMTFValues_ir_139 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x4cfa#32) [],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [1, 0],  -- %11
      .pure (.const32 0x0#32) [],  -- %12
      .pure .trunc64to32 [12],  -- %13
      .pure .or32 [1, 0],  -- %14
      .pure .zext32to64 [6],  -- %15
      .pure .add64 [14, 0],  -- %16
      .pure .zext32to64 [2]  -- %17
    ],
    term := .jump 141 [1, 6, 16, 0, 15, 14, 13, 12, 17, 11, 10] }

theorem sendMTFValues_blk139_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_139 sendMTFValues_blk_139 = true := by
  decide +kernel

theorem sendMTFValues_blk139_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 139 sendMTFValues_blk_139 == some sendMTFValues_ir_139) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_140 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0xe2#8, 0x03#8, 0x1f#8, 0x2a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x18#8, 0x07#8, 0x00#8, 0x91#8, 0x1f#8, 0x03#8, 0x1b#8, 0xeb#8, 0xa0#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_140 : FnMachBlock :=
  { startOff := 5920,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 2#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 24#5) (.gpr 24#5) 1#12 false },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 24#5) (.gpr 27#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x34#64 } }

-- Block 140 (%0=x19, %1=x24, %2=x27, %3=x26, %4=x23, %5=x20, %6=x21, %7=slot0, %8=x22, %9=slot3, %10=x25)
@[expose] def sendMTFValues_ir_140 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 11],  -- %12
      .pure (.const32 0x1#32) [],  -- %13
      .pure (.const32 0x0#32) [],  -- %14
      .pure (.const32 0x0#32) [],  -- %15
      .pure .or32 [1, 0],  -- %16
      .pure .zext32to64 [3],  -- %17
      .pure .zext32to64 [1],  -- %18
      .call 3 [6, 1, 0] 0,  -- call (void)
      .pure (.const64 0x1#64) [],  -- %19
      .pure .add64 [18, 0],  -- %20
      .pure .sub64 [0, 18],  -- %21
      .pure .subFlags64 [1, 19]  -- %22
    ],
    term := .condBr (.flags .EQ 0) 145 [22, 18, 17, 16, 15, 14, 13, 12] 141 [19, 2, 22, 20, 18, 17, 16, 15, 14, 13, 12] }

theorem sendMTFValues_blk140_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_140 sendMTFValues_blk_140 = true := by
  decide +kernel

theorem sendMTFValues_blk140_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 140 sendMTFValues_blk_140 == some sendMTFValues_ir_140) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_141 : List (BitVec 8) :=
  [0x48#8, 0x6b#8, 0x78#8, 0x38#8, 0x08#8, 0xff#8, 0xff#8, 0x34#8]

@[expose] def sendMTFValues_blk_141 : FnMachBlock :=
  { startOff := 5948,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 26#5) (.gpr 24#5) .UXTX 0) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 8#5) 0xffffffffffffffe0#64 } }

-- Block 141 (%0=x26, %1=x24, %2=x19, %3=x27, %4=x23, %5=x20, %6=x21, %7=slot0, %8=x22, %9=slot3, %10=x25)
@[expose] def sendMTFValues_ir_141 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [10, 9],  -- %11
      .load .B8 false false 0  -- %12
    ],
    term := .condBr (.eqZero32 0) 140 [10, 11, 9, 12, 8, 7, 6, 5, 4, 3, 2] 142 [10, 12, 11, 9, 8, 7, 6, 5, 4, 3, 2] }

theorem sendMTFValues_blk141_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_141 sendMTFValues_blk_141 = true := by
  decide +kernel

theorem sendMTFValues_blk141_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 141 sendMTFValues_blk_141 == some sendMTFValues_ir_141) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_142 : List (BitVec 8) :=
  [0xfc#8, 0x03#8, 0x1f#8, 0x2a#8]

@[expose] def sendMTFValues_blk_142 : FnMachBlock :=
  { startOff := 5956,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := none }

-- Block 142 (%0=x19, %1=x26, %2=x24, %3=x27, %4=x23, %5=x20, %6=x21, %7=slot0, %8=x22, %9=slot3, %10=x25)
@[expose] def sendMTFValues_ir_142 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %11
      .pure (.const32 0x0#32) [],  -- %12
      .pure .or32 [1, 0],  -- %13
      .pure .zext32to64 [0]  -- %14
    ],
    term := .jump 143 [14, 13, 12, 0, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem sendMTFValues_blk142_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_142 sendMTFValues_blk_142 = true := by
  decide +kernel

theorem sendMTFValues_blk142_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 142 sendMTFValues_blk_142 == some sendMTFValues_ir_142) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_143 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x6b#8, 0x78#8, 0x38#8, 0x9c#8, 0x07#8, 0x00#8, 0x11#8, 0x9f#8, 0x03#8, 0x08#8, 0x6b#8, 0x23#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def sendMTFValues_blk_143 : FnMachBlock :=
  { startOff := 5960,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 26#5) (.gpr 24#5) .UXTX 0) },
      { inst := .addSubImm .W32 .ADD (.gpr 28#5) (.gpr 28#5) 1#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 28#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .CC 0xffffffffffffffe4#64 } }

-- Block 143 (%0=x19, %1=x26, %2=x24, %3=x28, %4=x27, %5=x23, %6=x20, %7=x21, %8=slot0, %9=x22, %10=slot3, %11=x25)
@[expose] def sendMTFValues_ir_143 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 12],  -- %13
      .pure (.const32 0x1#32) [],  -- %14
      .pure (.const32 0x1#32) [],  -- %15
      .pure .zext32to64 [1],  -- %16
      .pure .zext32to64 [1],  -- %17
      .call 3 [4, 1, 0] 0,  -- call (void)
      .pure .add64 [16, 15],  -- %18
      .load .B8 false false 0,  -- %19
      .pure .trunc64to32 [16],  -- %20
      .pure (.const32 0x1#32) [],  -- %21
      .pure .add32 [1, 0],  -- %22
      .pure .sub32 [0, 3],  -- %23
      .pure .subFlags32 [1, 4],  -- %24
      .pure .zext32to64 [2]  -- %25
    ],
    term := .condBr (.flags .CC 1) 143 [25, 24, 23, 0, 21, 20, 19, 18, 17, 16, 15, 14] 144 [25, 23, 21, 24, 20, 19, 18, 17, 16, 15, 14] }

theorem sendMTFValues_blk143_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_143 sendMTFValues_blk_143 = true := by
  decide +kernel

theorem sendMTFValues_blk143_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 143 sendMTFValues_blk_143 == some sendMTFValues_ir_143) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_144 : List (BitVec 8) :=
  [0xee#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def sendMTFValues_blk_144 : FnMachBlock :=
  { startOff := 5992,
    insts := [
    ],
    term := some { inst := .b 0xffffffffffffffb8#64 } }

-- Block 144 (%0=x19, %1=x24, %2=x27, %3=x26, %4=x23, %5=x20, %6=x21, %7=slot0, %8=x22, %9=slot3, %10=x25)
@[expose] def sendMTFValues_ir_144 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 140 [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }

theorem sendMTFValues_blk144_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_144 sendMTFValues_blk_144 = true := by
  decide +kernel

theorem sendMTFValues_blk144_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 144 sendMTFValues_blk_144 == some sendMTFValues_ir_144) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_145 : List (BitVec 8) :=
  [0x68#8, 0x92#8, 0x42#8, 0xb9#8, 0x1f#8, 0x0d#8, 0x00#8, 0x71#8, 0x4a#8, 0x32#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_145 : FnMachBlock :=
  { startOff := 5996,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x290#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 3#12 false }
    ],
    term := some { inst := .bCond .GE 0x648#64 } }

-- Block 145 (%0=x19, %1=x23, %2=x20, %3=x21, %4=slot0, %5=x22, %6=slot3, %7=x25)
@[expose] def sendMTFValues_ir_145 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x290#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .load .W32 false false 0,  -- %10
      .pure (.const32 0x3#32) [],  -- %11
      .pure .sub32 [1, 0],  -- %12
      .pure .subFlags32 [2, 1]  -- %13
    ],
    term := .condBr (.flags .GE 0) 181 [13, 12, 11, 10, 9, 8, 7, 6] 146 [13, 11, 10, 9, 8, 7, 6] }

theorem sendMTFValues_blk145_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_145 sendMTFValues_blk_145 = true := by
  decide +kernel

theorem sendMTFValues_blk145_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 145 sendMTFValues_blk_145 == some sendMTFValues_ir_145) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_146 : List (BitVec 8) :=
  [0x68#8, 0x76#8, 0x40#8, 0xb9#8, 0xfa#8, 0x03#8, 0x1f#8, 0xaa#8, 0x5b#8, 0x20#8, 0x80#8, 0x52#8, 0xe8#8, 0x23#8, 0x00#8, 0xb9#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def sendMTFValues_blk_146 : FnMachBlock :=
  { startOff := 6008,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x74#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 26#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 27#5) 0x102#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.sp) 0x20#64) }
    ],
    term := some { inst := .b 0x10#64 } }

-- Block 146 (%0=x19, %1=x20, %2=x21, %3=slot0, %4=x22, %5=slot3, %6=x25)
@[expose] def sendMTFValues_ir_146 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x74#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .load .W32 false false 0,  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [1, 0],  -- %12
      .pure (.const32 0x102#32) [],  -- %13
      .pure (.allocaAddr 0 12) [],  -- %14
      .store .W32 0 5,  -- effect
      .pure .zext32to64 [1]  -- %15
    ],
    term := .jump 148 [3, 0, 14, 15, 13, 12, 11, 10, 9] }

theorem sendMTFValues_blk146_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_146 sendMTFValues_blk_146 = true := by
  decide +kernel

theorem sendMTFValues_blk146_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 146 sendMTFValues_blk_146 == some sendMTFValues_ir_146) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_147 : List (BitVec 8) :=
  [0x5a#8, 0x07#8, 0x00#8, 0x91#8, 0x5f#8, 0x03#8, 0x15#8, 0xeb#8, 0xe0#8, 0x04#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_147 : FnMachBlock :=
  { startOff := 6028,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 26#5) (.gpr 26#5) 1#12 false },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 26#5) (.gpr 21#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x9c#64 } }

-- Block 147 (%0=x26, %1=x21, %2=x19, %3=x27, %4=x20, %5=slot0, %6=x22, %7=slot3, %8=x25)
@[expose] def sendMTFValues_ir_147 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .pure .sub64 [0, 9],  -- %11
      .pure .subFlags64 [1, 10]  -- %12
    ],
    term := .condBr (.flags .EQ 0) 157 [10, 7, 6, 11, 8, 4] 148 [2, 9, 8, 10, 11, 7, 6, 5, 4] }

theorem sendMTFValues_blk147_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_147 sendMTFValues_blk_147 = true := by
  decide +kernel

theorem sendMTFValues_blk147_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 147 sendMTFValues_blk_147 == some sendMTFValues_ir_147) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_148 : List (BitVec 8) :=
  [0x5c#8, 0x53#8, 0x1b#8, 0x9b#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xa1#8, 0x00#8, 0x80#8, 0x52#8, 0x98#8, 0x03#8, 0x40#8, 0x39#8, 0xe2#8, 0x03#8, 0x18#8, 0x2a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x1b#8, 0x40#8, 0xf9#8, 0x1f#8, 0x05#8, 0x00#8, 0x31#8, 0xab#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def sendMTFValues_blk_148 : FnMachBlock :=
  { startOff := 6040,
    insts := [
      { inst := .dataProc3 .W64 .MADD (.gpr 28#5) (.gpr 26#5) (.gpr 27#5) (.gpr 20#5) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x5#16 0 },
      { inst := .ldr .W32 .B8 false (.gpr 24#5) (.Offset (.gpr 28#5) 0x0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 2#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x30#64) },
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0xffffffffffffffd4#64 } }

-- Block 148 (%0=x26, %1=x27, %2=x20, %3=x19, %4=x21, %5=slot0, %6=x22, %7=slot3, %8=x25)
@[expose] def sendMTFValues_ir_148 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .madd64 [8, 7, 6],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 7],  -- %11
      .pure (.const32 0x5#32) [],  -- %12
      .load .B8 false false 3,  -- %13
      .pure (.const32 0x0#32) [],  -- %14
      .pure .or32 [0, 1],  -- %15
      .pure .zext32to64 [3],  -- %16
      .pure .zext32to64 [1],  -- %17
      .call 3 [6, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 28) [],  -- %18
      .load .X64 false true 0,  -- %19
      .pure .trunc64to32 [0],  -- %20
      .pure (.const32 0x1#32) [],  -- %21
      .pure .add32 [1, 0],  -- %22
      .pure .addFlags32 [2, 1],  -- %23
      .pure .zext32to64 [10]  -- %24
    ],
    term := .condBr (.flags .LT 1) 147 [24, 20, 21, 23, 22, 19, 18, 17, 16] 149 [15, 0, 21, 17, 24, 20, 23, 22, 19, 18, 16] }

theorem sendMTFValues_blk148_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_148 sendMTFValues_blk_148 = true := by
  decide +kernel

theorem sendMTFValues_blk148_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 148 sendMTFValues_blk_148 == some sendMTFValues_ir_148) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_149 : List (BitVec 8) :=
  [0xf7#8, 0x03#8, 0x1f#8, 0xaa#8]

@[expose] def sendMTFValues_blk_149 : FnMachBlock :=
  { startOff := 6076,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := none }

-- Block 149 (%0=x28, %1=x24, %2=x19, %3=slot3, %4=x26, %5=x21, %6=x27, %7=x20, %8=slot0, %9=x22, %10=x25)
@[expose] def sendMTFValues_ir_149 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [1, 0]  -- %13
    ],
    term := .jump 150 [13, 0, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3] }

theorem sendMTFValues_blk149_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_149 sendMTFValues_blk_149 = true := by
  decide +kernel

theorem sendMTFValues_blk149_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 149 sendMTFValues_blk_149 == some sendMTFValues_ir_149) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_150 : List (BitVec 8) :=
  [0x88#8, 0x6b#8, 0x77#8, 0x38#8, 0x1f#8, 0x03#8, 0x08#8, 0x6b#8, 0xea#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_150 : FnMachBlock :=
  { startOff := 6080,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 28#5) (.gpr 23#5) .UXTX 0) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 24#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GE 0x3c#64 } }

-- Block 150 (%0=x28, %1=x23, %2=x24, %3=x19, %4=slot3, %5=x26, %6=x21, %7=x27, %8=x20, %9=slot0, %10=x22, %11=x25)
@[expose] def sendMTFValues_ir_150 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [11, 10],  -- %12
      .load .B8 false false 0,  -- %13
      .pure .trunc64to32 [11],  -- %14
      .pure .sub32 [0, 1],  -- %15
      .pure .subFlags32 [1, 2],  -- %16
      .pure .zext32to64 [3]  -- %17
    ],
    term := .condBr (.flags .GE 1) 154 [14, 15, 0, 17, 16, 13, 12, 11, 10, 9, 8, 7, 6] 151 [14, 17, 16, 15, 13, 12, 11, 10, 9, 8, 7, 6] }

theorem sendMTFValues_blk150_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_150 sendMTFValues_blk_150 = true := by
  decide +kernel

theorem sendMTFValues_blk150_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 150 sendMTFValues_blk_150 == some sendMTFValues_ir_150) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_151 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x41#8, 0x00#8, 0x80#8, 0x52#8, 0x42#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x88#8, 0x6b#8, 0x77#8, 0x38#8, 0x18#8, 0x07#8, 0x00#8, 0x11#8, 0x1f#8, 0x03#8, 0x08#8, 0x6b#8, 0x2b#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def sendMTFValues_blk_151 : FnMachBlock :=
  { startOff := 6092,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x2#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x2#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 28#5) (.gpr 23#5) .UXTX 0) },
      { inst := .addSubImm .W32 .ADD (.gpr 24#5) (.gpr 24#5) 1#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 24#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LT 0xffffffffffffffe4#64 } }

-- Block 151 (%0=x19, %1=x28, %2=x23, %3=x24, %4=slot3, %5=x26, %6=x21, %7=x27, %8=x20, %9=slot0, %10=x22, %11=x25)
@[expose] def sendMTFValues_ir_151 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 12],  -- %13
      .pure (.const32 0x2#32) [],  -- %14
      .pure (.const32 0x2#32) [],  -- %15
      .pure .zext32to64 [1],  -- %16
      .pure .zext32to64 [1],  -- %17
      .call 3 [4, 1, 0] 0,  -- call (void)
      .pure .add64 [16, 15],  -- %18
      .load .B8 false false 0,  -- %19
      .pure .trunc64to32 [16],  -- %20
      .pure (.const32 0x1#32) [],  -- %21
      .pure .add32 [1, 0],  -- %22
      .pure .sub32 [0, 3],  -- %23
      .pure .subFlags32 [1, 4],  -- %24
      .pure .zext32to64 [2],  -- %25
      .pure .zext32to64 [3],  -- %26
      .pure .zext32to64 [7]  -- %27
    ],
    term := .condBr (.flags .LT 3) 151 [27, 26, 25, 2, 23, 22, 21, 20, 19, 18, 17, 16] 152 [27, 1, 0, 26, 25, 23, 22, 21, 20, 19, 18, 17, 16] }

theorem sendMTFValues_blk151_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_151 sendMTFValues_blk_151 = true := by
  decide +kernel

theorem sendMTFValues_blk151_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 151 sendMTFValues_blk_151 == some sendMTFValues_ir_151) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_152 : List (BitVec 8) :=
  [0x06#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def sendMTFValues_blk_152 : FnMachBlock :=
  { startOff := 6124,
    insts := [
    ],
    term := some { inst := .b 0x18#64 } }

-- Block 152 (%0=x19, %1=x24, %2=x8, %3=x28, %4=x23, %5=slot3, %6=x26, %7=x21, %8=x27, %9=x20, %10=slot0, %11=x22, %12=x25)
@[expose] def sendMTFValues_ir_152 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 154 [12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }

theorem sendMTFValues_blk152_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_152 sendMTFValues_blk_152 = true := by
  decide +kernel

theorem sendMTFValues_blk152_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 152 sendMTFValues_blk_152 == some sendMTFValues_ir_152) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_153 : List (BitVec 8) :=
  [0x41#8, 0x00#8, 0x80#8, 0x52#8, 0x62#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x88#8, 0x6b#8, 0x77#8, 0x38#8, 0x18#8, 0x07#8, 0x00#8, 0x51#8]

@[expose] def sendMTFValues_blk_153 : FnMachBlock :=
  { startOff := 6128,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x2#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x3#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 28#5) (.gpr 23#5) .UXTX 0) },
      { inst := .addSubImm .W32 .SUB (.gpr 24#5) (.gpr 24#5) 1#12 false }
    ],
    term := none }

-- Block 153 (%0=x0, %1=x28, %2=x23, %3=x24, %4=x19, %5=slot3, %6=x26, %7=x21, %8=x27, %9=x20, %10=slot0, %11=x22, %12=x25)
@[expose] def sendMTFValues_ir_153 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x2#32) [],  -- %13
      .pure (.const32 0x3#32) [],  -- %14
      .pure .zext32to64 [1],  -- %15
      .pure .zext32to64 [1],  -- %16
      .call 3 [16, 1, 0] 0,  -- call (void)
      .pure .add64 [15, 14],  -- %17
      .load .B8 false false 0,  -- %18
      .pure .trunc64to32 [15],  -- %19
      .pure (.const32 0x1#32) [],  -- %20
      .pure .sub32 [1, 0],  -- %21
      .pure .zext32to64 [0],  -- %22
      .pure .zext32to64 [4]  -- %23
    ],
    term := .jump 154 [19, 1, 0, 22, 21, 18, 17, 16, 15, 14, 13, 12, 11] }

theorem sendMTFValues_blk153_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_153 sendMTFValues_blk_153 = true := by
  decide +kernel

theorem sendMTFValues_blk153_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 153 sendMTFValues_blk_153 == some sendMTFValues_ir_153) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_154 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x1f#8, 0x03#8, 0x08#8, 0x6b#8, 0x28#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def sendMTFValues_blk_154 : FnMachBlock :=
  { startOff := 6148,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 24#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .HI 0xffffffffffffffe4#64 } }

-- Block 154 (%0=x19, %1=x24, %2=x8, %3=x28, %4=x23, %5=slot3, %6=x26, %7=x21, %8=x27, %9=x20, %10=slot0, %11=x22, %12=x25)
@[expose] def sendMTFValues_ir_154 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 13],  -- %14
      .pure .trunc64to32 [13],  -- %15
      .pure .trunc64to32 [13],  -- %16
      .pure .sub32 [1, 0],  -- %17
      .pure .subFlags32 [2, 1]  -- %18
    ],
    term := .condBr (.flags .HI 0) 153 [4, 15, 14, 17, 18, 13, 12, 11, 10, 9, 8, 7, 6] 155 [4, 13, 14, 15, 17, 18, 12, 11, 10, 9, 8, 7, 6] }

theorem sendMTFValues_blk154_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_154 sendMTFValues_blk_154 = true := by
  decide +kernel

theorem sendMTFValues_blk154_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 154 sendMTFValues_blk_154 == some sendMTFValues_ir_154) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_155 : List (BitVec 8) :=
  [0x21#8, 0x00#8, 0x80#8, 0x52#8, 0xe2#8, 0x03#8, 0x1f#8, 0x2a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xa8#8, 0x83#8, 0x5f#8, 0xf8#8, 0xf7#8, 0x06#8, 0x00#8, 0x91#8, 0xff#8, 0x02#8, 0x08#8, 0xeb#8, 0xc1#8, 0xfc#8, 0xff#8, 0x54#8]

@[expose] def sendMTFValues_blk_155 : FnMachBlock :=
  { startOff := 6160,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 2#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff8#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 23#5) (.gpr 23#5) 1#12 false },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 23#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffff98#64 } }

-- Block 155 (%0=x0, %1=slot3, %2=x23, %3=x28, %4=x24, %5=x19, %6=x26, %7=x21, %8=x27, %9=x20, %10=slot0, %11=x22, %12=x25)
@[expose] def sendMTFValues_ir_155 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %13
      .pure (.const32 0x0#32) [],  -- %14
      .pure (.const32 0x0#32) [],  -- %15
      .pure .or32 [1, 0],  -- %16
      .pure .zext32to64 [3],  -- %17
      .pure .zext32to64 [1],  -- %18
      .call 3 [18, 1, 0] 0,  -- call (void)
      .pure (.const64 0x1#64) [],  -- %19
      .pure .add64 [17, 0],  -- %20
      .pure .sub64 [0, 19],  -- %21
      .pure .subFlags64 [1, 20]  -- %22
    ],
    term := .condBr (.flags .NE 0) 150 [19, 2, 18, 17, 21, 16, 15, 14, 13, 12, 11, 10] 156 [16, 15, 17, 14, 13, 12, 11, 21, 10] }

theorem sendMTFValues_blk155_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_155 sendMTFValues_blk_155 = true := by
  decide +kernel

theorem sendMTFValues_blk155_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 155 sendMTFValues_blk_155 == some sendMTFValues_ir_155) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_156 : List (BitVec 8) :=
  [0xd8#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def sendMTFValues_blk_156 : FnMachBlock :=
  { startOff := 6188,
    insts := [
    ],
    term := some { inst := .b 0xffffffffffffff60#64 } }

-- Block 156 (%0=x26, %1=x21, %2=x19, %3=x27, %4=x20, %5=slot0, %6=x22, %7=slot3, %8=x25)
@[expose] def sendMTFValues_ir_156 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 147 [8, 7, 6, 5, 4, 3, 2, 1, 0] }

theorem sendMTFValues_blk156_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_156 sendMTFValues_blk_156 = true := by
  decide +kernel

theorem sendMTFValues_blk156_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 156 sendMTFValues_blk_156 == some sendMTFValues_ir_156) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_157 : List (BitVec 8) :=
  [0x68#8, 0x92#8, 0x42#8, 0xb9#8, 0x17#8, 0x00#8, 0x00#8, 0x90#8, 0x1f#8, 0x0d#8, 0x00#8, 0x71#8, 0x0a#8, 0x2d#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_157 : FnMachBlock :=
  { startOff := 6192,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x290#64) },
      { inst := .adr true (.gpr 23#5) 0x0#64, reloc := .adrpPage 7 (.sym "stderr" false) (0) (.gpr 23#5) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 3#12 false }
    ],
    term := some { inst := .bCond .GE 0x5a0#64 } }

-- Block 157 (%0=x19, %1=slot0, %2=x22, %3=x21, %4=x20, %5=x25)
@[expose] def sendMTFValues_ir_157 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x290#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .load .W32 false false 0,  -- %8
      .pure (.const32 0x3#32) [],  -- %9
      .pure .sub32 [1, 0],  -- %10
      .pure .subFlags32 [2, 1]  -- %11
    ],
    term := .condBr (.flags .GE 0) 182 [11, 10, 9, 8, 7, 6] 158 [11, 10, 9, 8, 7, 6] }

theorem sendMTFValues_blk157_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_157 sendMTFValues_blk_157 = true := by
  decide +kernel

theorem sendMTFValues_blk157_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 157 sendMTFValues_blk_157 == some sendMTFValues_ir_157) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_158 : List (BitVec 8) :=
  [0x7a#8, 0x9e#8, 0x42#8, 0xb9#8, 0x68#8, 0x76#8, 0x40#8, 0xb9#8, 0xfc#8, 0x03#8, 0x40#8, 0xf9#8, 0x5f#8, 0x07#8, 0x00#8, 0x71#8, 0xe8#8, 0x33#8, 0x00#8, 0xb9#8, 0xcb#8, 0x28#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_158 : FnMachBlock :=
  { startOff := 6208,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 26#5) (.Offset (.gpr 19#5) 0x29c#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x74#64) },
      { inst := .ldr .W64 .X64 false (.gpr 28#5) (.Offset (.sp) 0x0#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 26#5) 1#12 false },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.sp) 0x30#64) }
    ],
    term := some { inst := .bCond .LT 0x518#64 } }

-- Block 158 (%0=x19, %1=slot0, %2=x22, %3=x21, %4=x20, %5=x25)
@[expose] def sendMTFValues_ir_158 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x29c#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .load .W32 false false 0,  -- %8
      .pure (.const64 0x74#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .load .W32 false false 0,  -- %11
      .pure (.const32 0x1#32) [],  -- %12
      .pure .sub32 [4, 0],  -- %13
      .pure .subFlags32 [5, 1],  -- %14
      .pure (.allocaAddr 0 28) [],  -- %15
      .store .W32 0 4,  -- effect
      .pure .zext32to64 [7]  -- %16
    ],
    term := .condBr (.flags .LT 2) 177 [14, 16] 159 [16, 0, 13, 15, 12, 11, 14, 15] }

theorem sendMTFValues_blk158_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_158 sendMTFValues_blk_158 = true := by
  decide +kernel

theorem sendMTFValues_blk158_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 158 sendMTFValues_blk_158 == some sendMTFValues_ir_158) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_159 : List (BitVec 8) :=
  [0xf8#8, 0x03#8, 0x1f#8, 0xaa#8, 0xf7#8, 0x03#8, 0x1f#8, 0x2a#8, 0x4c#8, 0x20#8, 0x80#8, 0x52#8, 0x1b#8, 0x81#8, 0x80#8, 0x52#8, 0x6b#8, 0xa2#8, 0x1a#8, 0x91#8, 0x08#8, 0x01#8, 0x00#8, 0x14#8]

@[expose] def sendMTFValues_blk_159 : FnMachBlock :=
  { startOff := 6232,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 24#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 12#5) 0x102#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 27#5) 0x408#16 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 11#5) (.gpr 19#5) 1704#12 false }
    ],
    term := some { inst := .b 0x420#64 } }

-- Block 159 (%0=x19, %1=x26, %2=x21, %3=x28, %4=x20, %5=x25, %6=x22, %7=slot0)
@[expose] def sendMTFValues_ir_159 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [1, 0],  -- %10
      .pure (.const32 0x0#32) [],  -- %11
      .pure (.const32 0x0#32) [],  -- %12
      .pure .or32 [1, 0],  -- %13
      .pure (.const32 0x102#32) [],  -- %14
      .pure (.const32 0x408#32) [],  -- %15
      .pure (.const64 0x6a8#64) [],  -- %16
      .pure .add64 [16, 0],  -- %17
      .pure .zext32to64 [4],  -- %18
      .pure .zext32to64 [4],  -- %19
      .pure .zext32to64 [4]  -- %20
    ],
    term := .jump 166 [2, 19, 3, 10, 18, 20, 17, 1, 16, 0, 15, 14, 13] }

theorem sendMTFValues_blk159_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_159 sendMTFValues_blk_159 = true := by
  decide +kernel

theorem sendMTFValues_blk159_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 159 sendMTFValues_blk_159 == some sendMTFValues_ir_159) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_160 : List (BitVec 8) :=
  [0x68#8, 0x69#8, 0x78#8, 0x38#8, 0x9a#8, 0xc7#8, 0x37#8, 0x8b#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x17#8, 0x51#8, 0xac#8, 0x9b#8, 0x1c#8, 0x65#8, 0xbb#8, 0x9b#8, 0x48#8, 0x03#8, 0x40#8, 0x79#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x07#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x0b#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x0f#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x13#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x17#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x1b#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x1f#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x23#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x27#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x2b#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x2f#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

@[expose] def sendMTFValues_blk_160 : FnMachBlock :=
  { startOff := 6256,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 11#5) (.gpr 24#5) .UXTX 0) },
      { inst := .addSubExt .W64 .ADD (.gpr 26#5) (.gpr 28#5) (.gpr 23#5) .SXTW 1 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .dataProc3 .W64 .UMADDL (.gpr 23#5) (.gpr 8#5) (.gpr 12#5) (.gpr 20#5) },
      { inst := .dataProc3 .W64 .UMADDL (.gpr 28#5) (.gpr 8#5) (.gpr 27#5) (.gpr 25#5) },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x0#64) },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x2#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x4#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x6#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x8#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0xa#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0xc#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0xe#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x10#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x12#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x14#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x16#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 }
    ],
    term := none }

-- Block 160 (%0=x11, %1=x24, %2=x28, %3=x23, %4=x19, %5=x12, %6=x20, %7=x27, %8=x25, %9=slot0, %10=slot3, %11=x22, %12=x21)
@[expose] def sendMTFValues_ir_160 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i32, .i64, .i64],
    ops := [
      .pure .add64 [12, 11],  -- %13
      .load .B8 false false 0,  -- %14
      .pure .trunc64to32 [11],  -- %15
      .pure .sext32to64 [0],  -- %16
      .pure (.shl64Imm 1) [0],  -- %17
      .pure .add64 [15, 0],  -- %18
      .pure (.const64 0x0#64) [],  -- %19
      .pure .or64 [0, 15],  -- %20
      .pure .trunc64to32 [15],  -- %21
      .pure .umaddl [7, 0, 15],  -- %22
      .pure .trunc64to32 [15],  -- %23
      .pure .umaddl [9, 0, 15],  -- %24
      .load .H16 false false 6,  -- %25
      .pure .zext32to64 [0],  -- %26
      .pure .add64 [4, 0],  -- %27
      .load .B8 false false 0,  -- %28
      .pure .zext32to64 [3],  -- %29
      .pure (.shl64Imm 2) [0],  -- %30
      .pure .add64 [6, 0],  -- %31
      .load .W32 false false 0,  -- %32
      .pure .zext32to64 [4],  -- %33
      .pure .zext32to64 [1],  -- %34
      .call 3 [14, 1, 0] 0,  -- call (void)
      .pure (.const64 0x2#64) [],  -- %35
      .pure .add64 [17, 0],  -- %36
      .load .H16 false false 0,  -- %37
      .pure (.const64 0x0#64) [],  -- %38
      .pure .or64 [0, 34],  -- %39
      .pure .zext32to64 [2],  -- %40
      .pure .add64 [18, 0],  -- %41
      .load .B8 false false 0,  -- %42
      .pure .zext32to64 [5],  -- %43
      .pure (.shl64Imm 2) [0],  -- %44
      .pure .add64 [20, 0],  -- %45
      .load .W32 false false 0,  -- %46
      .pure .zext32to64 [4],  -- %47
      .pure .zext32to64 [1],  -- %48
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x4#64) [],  -- %49
      .pure .add64 [31, 0],  -- %50
      .load .H16 false false 0,  -- %51
      .pure (.const64 0x0#64) [],  -- %52
      .pure .or64 [0, 48],  -- %53
      .pure .zext32to64 [2],  -- %54
      .pure .add64 [32, 0],  -- %55
      .load .B8 false false 0,  -- %56
      .pure .zext32to64 [5],  -- %57
      .pure (.shl64Imm 2) [0],  -- %58
      .pure .add64 [34, 0],  -- %59
      .load .W32 false false 0,  -- %60
      .pure .zext32to64 [4],  -- %61
      .pure .zext32to64 [1],  -- %62
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x6#64) [],  -- %63
      .pure .add64 [45, 0],  -- %64
      .load .H16 false false 0,  -- %65
      .pure (.const64 0x0#64) [],  -- %66
      .pure .or64 [0, 62],  -- %67
      .pure .zext32to64 [2],  -- %68
      .pure .add64 [46, 0],  -- %69
      .load .B8 false false 0,  -- %70
      .pure .zext32to64 [5],  -- %71
      .pure (.shl64Imm 2) [0],  -- %72
      .pure .add64 [48, 0],  -- %73
      .load .W32 false false 0,  -- %74
      .pure .zext32to64 [4],  -- %75
      .pure .zext32to64 [1],  -- %76
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x8#64) [],  -- %77
      .pure .add64 [59, 0],  -- %78
      .load .H16 false false 0,  -- %79
      .pure (.const64 0x0#64) [],  -- %80
      .pure .or64 [0, 76],  -- %81
      .pure .zext32to64 [2],  -- %82
      .pure .add64 [60, 0],  -- %83
      .load .B8 false false 0,  -- %84
      .pure .zext32to64 [5],  -- %85
      .pure (.shl64Imm 2) [0],  -- %86
      .pure .add64 [62, 0],  -- %87
      .load .W32 false false 0,  -- %88
      .pure .zext32to64 [4],  -- %89
      .pure .zext32to64 [1],  -- %90
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0xa#64) [],  -- %91
      .pure .add64 [73, 0],  -- %92
      .load .H16 false false 0,  -- %93
      .pure (.const64 0x0#64) [],  -- %94
      .pure .or64 [0, 90],  -- %95
      .pure .zext32to64 [2],  -- %96
      .pure .add64 [74, 0],  -- %97
      .load .B8 false false 0,  -- %98
      .pure .zext32to64 [5],  -- %99
      .pure (.shl64Imm 2) [0],  -- %100
      .pure .add64 [76, 0],  -- %101
      .load .W32 false false 0,  -- %102
      .pure .zext32to64 [4],  -- %103
      .pure .zext32to64 [1],  -- %104
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0xc#64) [],  -- %105
      .pure .add64 [87, 0],  -- %106
      .load .H16 false false 0,  -- %107
      .pure (.const64 0x0#64) [],  -- %108
      .pure .or64 [0, 104],  -- %109
      .pure .zext32to64 [2],  -- %110
      .pure .add64 [88, 0],  -- %111
      .load .B8 false false 0,  -- %112
      .pure .zext32to64 [5],  -- %113
      .pure (.shl64Imm 2) [0],  -- %114
      .pure .add64 [90, 0],  -- %115
      .load .W32 false false 0,  -- %116
      .pure .zext32to64 [4],  -- %117
      .pure .zext32to64 [1],  -- %118
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0xe#64) [],  -- %119
      .pure .add64 [101, 0],  -- %120
      .load .H16 false false 0,  -- %121
      .pure (.const64 0x0#64) [],  -- %122
      .pure .or64 [0, 118],  -- %123
      .pure .zext32to64 [2],  -- %124
      .pure .add64 [102, 0],  -- %125
      .load .B8 false false 0,  -- %126
      .pure .zext32to64 [5],  -- %127
      .pure (.shl64Imm 2) [0],  -- %128
      .pure .add64 [104, 0],  -- %129
      .load .W32 false false 0,  -- %130
      .pure .zext32to64 [4],  -- %131
      .pure .zext32to64 [1],  -- %132
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x10#64) [],  -- %133
      .pure .add64 [115, 0],  -- %134
      .load .H16 false false 0,  -- %135
      .pure (.const64 0x0#64) [],  -- %136
      .pure .or64 [0, 132],  -- %137
      .pure .zext32to64 [2],  -- %138
      .pure .add64 [116, 0],  -- %139
      .load .B8 false false 0,  -- %140
      .pure .zext32to64 [5],  -- %141
      .pure (.shl64Imm 2) [0],  -- %142
      .pure .add64 [118, 0],  -- %143
      .load .W32 false false 0,  -- %144
      .pure .zext32to64 [4],  -- %145
      .pure .zext32to64 [1],  -- %146
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x12#64) [],  -- %147
      .pure .add64 [129, 0],  -- %148
      .load .H16 false false 0,  -- %149
      .pure (.const64 0x0#64) [],  -- %150
      .pure .or64 [0, 146],  -- %151
      .pure .zext32to64 [2],  -- %152
      .pure .add64 [130, 0],  -- %153
      .load .B8 false false 0,  -- %154
      .pure .zext32to64 [5],  -- %155
      .pure (.shl64Imm 2) [0],  -- %156
      .pure .add64 [132, 0],  -- %157
      .load .W32 false false 0,  -- %158
      .pure .zext32to64 [4],  -- %159
      .pure .zext32to64 [1],  -- %160
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x14#64) [],  -- %161
      .pure .add64 [143, 0],  -- %162
      .load .H16 false false 0,  -- %163
      .pure (.const64 0x0#64) [],  -- %164
      .pure .or64 [0, 160],  -- %165
      .pure .zext32to64 [2],  -- %166
      .pure .add64 [144, 0],  -- %167
      .load .B8 false false 0,  -- %168
      .pure .zext32to64 [5],  -- %169
      .pure (.shl64Imm 2) [0],  -- %170
      .pure .add64 [146, 0],  -- %171
      .load .W32 false false 0,  -- %172
      .pure .zext32to64 [4],  -- %173
      .pure .zext32to64 [1],  -- %174
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x16#64) [],  -- %175
      .pure .add64 [157, 0],  -- %176
      .load .H16 false false 0,  -- %177
      .pure (.const64 0x0#64) [],  -- %178
      .pure .or64 [0, 174],  -- %179
      .pure .zext32to64 [2],  -- %180
      .pure .add64 [158, 0],  -- %181
      .load .B8 false false 0,  -- %182
      .pure .zext32to64 [5],  -- %183
      .pure (.shl64Imm 2) [0],  -- %184
      .pure .add64 [160, 0],  -- %185
      .load .W32 false false 0,  -- %186
      .pure .zext32to64 [4],  -- %187
      .pure .zext32to64 [1],  -- %188
      .call 3 [9, 1, 0] 0  -- call (void)
    ],
    term := .jump 161 [170, 184, 166, 164, 179, 178, 187, 177, 176, 182, 181, 180] }

theorem sendMTFValues_blk160_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_160 sendMTFValues_blk_160 = true := by
  decide +kernel

theorem sendMTFValues_blk160_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 160 sendMTFValues_blk_160 == some sendMTFValues_ir_160) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_161 : List (BitVec 8) :=
  [0x48#8, 0x33#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x37#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x3b#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x3f#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x43#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x47#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x4b#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x4f#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x53#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x57#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x5b#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x5f#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x63#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8]

@[expose] def sendMTFValues_blk_161 : FnMachBlock :=
  { startOff := 6512,
    insts := [
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x18#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x1a#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x1c#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x1e#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x20#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x22#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x24#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x26#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x28#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x2a#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x2c#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x2e#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x30#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) }
    ],
    term := none }

-- Block 161 (%0=x26, %1=x19, %2=x23, %3=x28, %4=slot0, %5=slot3, %6=x24, %7=x22, %8=x21, %9=x20, %10=x27, %11=x25)
@[expose] def sendMTFValues_ir_161 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i32, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x18#64) [],  -- %12
      .pure .add64 [12, 0],  -- %13
      .load .H16 false false 0,  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 14],  -- %16
      .pure .zext32to64 [2],  -- %17
      .pure .add64 [15, 0],  -- %18
      .load .B8 false false 0,  -- %19
      .pure .zext32to64 [5],  -- %20
      .pure (.shl64Imm 2) [0],  -- %21
      .pure .add64 [18, 0],  -- %22
      .load .W32 false false 0,  -- %23
      .pure .zext32to64 [4],  -- %24
      .pure .zext32to64 [1],  -- %25
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x1a#64) [],  -- %26
      .pure .add64 [26, 0],  -- %27
      .load .H16 false false 0,  -- %28
      .pure (.const64 0x0#64) [],  -- %29
      .pure .or64 [0, 28],  -- %30
      .pure .zext32to64 [2],  -- %31
      .pure .add64 [29, 0],  -- %32
      .load .B8 false false 0,  -- %33
      .pure .zext32to64 [5],  -- %34
      .pure (.shl64Imm 2) [0],  -- %35
      .pure .add64 [32, 0],  -- %36
      .load .W32 false false 0,  -- %37
      .pure .zext32to64 [4],  -- %38
      .pure .zext32to64 [1],  -- %39
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x1c#64) [],  -- %40
      .pure .add64 [40, 0],  -- %41
      .load .H16 false false 0,  -- %42
      .pure (.const64 0x0#64) [],  -- %43
      .pure .or64 [0, 42],  -- %44
      .pure .zext32to64 [2],  -- %45
      .pure .add64 [43, 0],  -- %46
      .load .B8 false false 0,  -- %47
      .pure .zext32to64 [5],  -- %48
      .pure (.shl64Imm 2) [0],  -- %49
      .pure .add64 [46, 0],  -- %50
      .load .W32 false false 0,  -- %51
      .pure .zext32to64 [4],  -- %52
      .pure .zext32to64 [1],  -- %53
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x1e#64) [],  -- %54
      .pure .add64 [54, 0],  -- %55
      .load .H16 false false 0,  -- %56
      .pure (.const64 0x0#64) [],  -- %57
      .pure .or64 [0, 56],  -- %58
      .pure .zext32to64 [2],  -- %59
      .pure .add64 [57, 0],  -- %60
      .load .B8 false false 0,  -- %61
      .pure .zext32to64 [5],  -- %62
      .pure (.shl64Imm 2) [0],  -- %63
      .pure .add64 [60, 0],  -- %64
      .load .W32 false false 0,  -- %65
      .pure .zext32to64 [4],  -- %66
      .pure .zext32to64 [1],  -- %67
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x20#64) [],  -- %68
      .pure .add64 [68, 0],  -- %69
      .load .H16 false false 0,  -- %70
      .pure (.const64 0x0#64) [],  -- %71
      .pure .or64 [0, 70],  -- %72
      .pure .zext32to64 [2],  -- %73
      .pure .add64 [71, 0],  -- %74
      .load .B8 false false 0,  -- %75
      .pure .zext32to64 [5],  -- %76
      .pure (.shl64Imm 2) [0],  -- %77
      .pure .add64 [74, 0],  -- %78
      .load .W32 false false 0,  -- %79
      .pure .zext32to64 [4],  -- %80
      .pure .zext32to64 [1],  -- %81
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x22#64) [],  -- %82
      .pure .add64 [82, 0],  -- %83
      .load .H16 false false 0,  -- %84
      .pure (.const64 0x0#64) [],  -- %85
      .pure .or64 [0, 84],  -- %86
      .pure .zext32to64 [2],  -- %87
      .pure .add64 [85, 0],  -- %88
      .load .B8 false false 0,  -- %89
      .pure .zext32to64 [5],  -- %90
      .pure (.shl64Imm 2) [0],  -- %91
      .pure .add64 [88, 0],  -- %92
      .load .W32 false false 0,  -- %93
      .pure .zext32to64 [4],  -- %94
      .pure .zext32to64 [1],  -- %95
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x24#64) [],  -- %96
      .pure .add64 [96, 0],  -- %97
      .load .H16 false false 0,  -- %98
      .pure (.const64 0x0#64) [],  -- %99
      .pure .or64 [0, 98],  -- %100
      .pure .zext32to64 [2],  -- %101
      .pure .add64 [99, 0],  -- %102
      .load .B8 false false 0,  -- %103
      .pure .zext32to64 [5],  -- %104
      .pure (.shl64Imm 2) [0],  -- %105
      .pure .add64 [102, 0],  -- %106
      .load .W32 false false 0,  -- %107
      .pure .zext32to64 [4],  -- %108
      .pure .zext32to64 [1],  -- %109
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x26#64) [],  -- %110
      .pure .add64 [110, 0],  -- %111
      .load .H16 false false 0,  -- %112
      .pure (.const64 0x0#64) [],  -- %113
      .pure .or64 [0, 112],  -- %114
      .pure .zext32to64 [2],  -- %115
      .pure .add64 [113, 0],  -- %116
      .load .B8 false false 0,  -- %117
      .pure .zext32to64 [5],  -- %118
      .pure (.shl64Imm 2) [0],  -- %119
      .pure .add64 [116, 0],  -- %120
      .load .W32 false false 0,  -- %121
      .pure .zext32to64 [4],  -- %122
      .pure .zext32to64 [1],  -- %123
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x28#64) [],  -- %124
      .pure .add64 [124, 0],  -- %125
      .load .H16 false false 0,  -- %126
      .pure (.const64 0x0#64) [],  -- %127
      .pure .or64 [0, 126],  -- %128
      .pure .zext32to64 [2],  -- %129
      .pure .add64 [127, 0],  -- %130
      .load .B8 false false 0,  -- %131
      .pure .zext32to64 [5],  -- %132
      .pure (.shl64Imm 2) [0],  -- %133
      .pure .add64 [130, 0],  -- %134
      .load .W32 false false 0,  -- %135
      .pure .zext32to64 [4],  -- %136
      .pure .zext32to64 [1],  -- %137
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x2a#64) [],  -- %138
      .pure .add64 [138, 0],  -- %139
      .load .H16 false false 0,  -- %140
      .pure (.const64 0x0#64) [],  -- %141
      .pure .or64 [0, 140],  -- %142
      .pure .zext32to64 [2],  -- %143
      .pure .add64 [141, 0],  -- %144
      .load .B8 false false 0,  -- %145
      .pure .zext32to64 [5],  -- %146
      .pure (.shl64Imm 2) [0],  -- %147
      .pure .add64 [144, 0],  -- %148
      .load .W32 false false 0,  -- %149
      .pure .zext32to64 [4],  -- %150
      .pure .zext32to64 [1],  -- %151
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x2c#64) [],  -- %152
      .pure .add64 [152, 0],  -- %153
      .load .H16 false false 0,  -- %154
      .pure (.const64 0x0#64) [],  -- %155
      .pure .or64 [0, 154],  -- %156
      .pure .zext32to64 [2],  -- %157
      .pure .add64 [155, 0],  -- %158
      .load .B8 false false 0,  -- %159
      .pure .zext32to64 [5],  -- %160
      .pure (.shl64Imm 2) [0],  -- %161
      .pure .add64 [158, 0],  -- %162
      .load .W32 false false 0,  -- %163
      .pure .zext32to64 [4],  -- %164
      .pure .zext32to64 [1],  -- %165
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x2e#64) [],  -- %166
      .pure .add64 [166, 0],  -- %167
      .load .H16 false false 0,  -- %168
      .pure (.const64 0x0#64) [],  -- %169
      .pure .or64 [0, 168],  -- %170
      .pure .zext32to64 [2],  -- %171
      .pure .add64 [169, 0],  -- %172
      .load .B8 false false 0,  -- %173
      .pure .zext32to64 [5],  -- %174
      .pure (.shl64Imm 2) [0],  -- %175
      .pure .add64 [172, 0],  -- %176
      .load .W32 false false 0,  -- %177
      .pure .zext32to64 [4],  -- %178
      .pure .zext32to64 [1],  -- %179
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x30#64) [],  -- %180
      .pure .add64 [180, 0],  -- %181
      .load .H16 false false 0,  -- %182
      .pure (.const64 0x0#64) [],  -- %183
      .pure .or64 [0, 182],  -- %184
      .pure .zext32to64 [2],  -- %185
      .pure .add64 [183, 0],  -- %186
      .load .B8 false false 0,  -- %187
      .pure .zext32to64 [5],  -- %188
      .pure (.shl64Imm 2) [0],  -- %189
      .pure .add64 [186, 0],  -- %190
      .load .W32 false false 0,  -- %191
      .pure .zext32to64 [4],  -- %192
      .pure .zext32to64 [1]  -- %193
    ],
    term := .jump 162 [9, 1, 0, 193, 192, 191, 190, 189, 188, 187, 186, 185, 184, 183, 182] }

theorem sendMTFValues_blk161_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_161 sendMTFValues_blk_161 = true := by
  decide +kernel

theorem sendMTFValues_blk161_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 161 sendMTFValues_blk_161 == some sendMTFValues_ir_161) = true := by
  decide +kernel

@[expose] def sendMTFValues_shard6_chunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append [([], sendMTFValues_blkBytes_137), ([], sendMTFValues_blkBytes_138), ([], sendMTFValues_blkBytes_139), ([], sendMTFValues_blkBytes_140), ([], sendMTFValues_blkBytes_141), ([], sendMTFValues_blkBytes_142), ([], sendMTFValues_blkBytes_143), ([], sendMTFValues_blkBytes_144), ([], sendMTFValues_blkBytes_145), ([], sendMTFValues_blkBytes_146), ([], sendMTFValues_blkBytes_147), ([], sendMTFValues_blkBytes_148)] [([], sendMTFValues_blkBytes_149), ([], sendMTFValues_blkBytes_150), ([], sendMTFValues_blkBytes_151), ([], sendMTFValues_blkBytes_152), ([], sendMTFValues_blkBytes_153), ([], sendMTFValues_blkBytes_154), ([], sendMTFValues_blkBytes_155), ([], sendMTFValues_blkBytes_156), ([], sendMTFValues_blkBytes_157), ([], sendMTFValues_blkBytes_158), ([], sendMTFValues_blkBytes_159), ([], sendMTFValues_blkBytes_160), ([], sendMTFValues_blkBytes_161)])

@[expose] def sendMTFValues_shard6_blks : List FnMachBlock :=
  (List.append [sendMTFValues_blk_137, sendMTFValues_blk_138, sendMTFValues_blk_139, sendMTFValues_blk_140, sendMTFValues_blk_141, sendMTFValues_blk_142, sendMTFValues_blk_143, sendMTFValues_blk_144, sendMTFValues_blk_145, sendMTFValues_blk_146, sendMTFValues_blk_147, sendMTFValues_blk_148] [sendMTFValues_blk_149, sendMTFValues_blk_150, sendMTFValues_blk_151, sendMTFValues_blk_152, sendMTFValues_blk_153, sendMTFValues_blk_154, sendMTFValues_blk_155, sendMTFValues_blk_156, sendMTFValues_blk_157, sendMTFValues_blk_158, sendMTFValues_blk_159, sendMTFValues_blk_160, sendMTFValues_blk_161])

@[expose] def sendMTFValues_shard6_irs : List BasicBlock :=
  (List.append [sendMTFValues_ir_137, sendMTFValues_ir_138, sendMTFValues_ir_139, sendMTFValues_ir_140, sendMTFValues_ir_141, sendMTFValues_ir_142, sendMTFValues_ir_143, sendMTFValues_ir_144, sendMTFValues_ir_145, sendMTFValues_ir_146, sendMTFValues_ir_147, sendMTFValues_ir_148] [sendMTFValues_ir_149, sendMTFValues_ir_150, sendMTFValues_ir_151, sendMTFValues_ir_152, sendMTFValues_ir_153, sendMTFValues_ir_154, sendMTFValues_ir_155, sendMTFValues_ir_156, sendMTFValues_ir_157, sendMTFValues_ir_158, sendMTFValues_ir_159, sendMTFValues_ir_160, sendMTFValues_ir_161])

theorem sendMTFValues_shard6_mach :
    ListForall2 (fun (p : List (BitVec 8) × List (BitVec 8)) (b : FnMachBlock) => checkFnMachBlockBytes sendMTFValuesAtom.relocs p.2 b = true)
      sendMTFValues_shard6_chunks sendMTFValues_shard6_blks :=
  (ListForall2.append (.cons sendMTFValues_blk137_mach (.cons sendMTFValues_blk138_mach (.cons sendMTFValues_blk139_mach (.cons sendMTFValues_blk140_mach (.cons sendMTFValues_blk141_mach (.cons sendMTFValues_blk142_mach (.cons sendMTFValues_blk143_mach (.cons sendMTFValues_blk144_mach (.cons sendMTFValues_blk145_mach (.cons sendMTFValues_blk146_mach (.cons sendMTFValues_blk147_mach (.cons sendMTFValues_blk148_mach .nil)))))))))))) (.cons sendMTFValues_blk149_mach (.cons sendMTFValues_blk150_mach (.cons sendMTFValues_blk151_mach (.cons sendMTFValues_blk152_mach (.cons sendMTFValues_blk153_mach (.cons sendMTFValues_blk154_mach (.cons sendMTFValues_blk155_mach (.cons sendMTFValues_blk156_mach (.cons sendMTFValues_blk157_mach (.cons sendMTFValues_blk158_mach (.cons sendMTFValues_blk159_mach (.cons sendMTFValues_blk160_mach (.cons sendMTFValues_blk161_mach .nil))))))))))))))

theorem sendMTFValues_shard6_lift :
    ListForall2 (fun (p : FnMachBlock × Nat) (ir : BasicBlock) => (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints p.2 p.1 .sysv == some ir) = true)
      (sendMTFValues_shard6_blks.zipIdx 137) sendMTFValues_shard6_irs :=
  (ListForall2.append_zipIdx 149 (.cons sendMTFValues_blk137_lift (.cons sendMTFValues_blk138_lift (.cons sendMTFValues_blk139_lift (.cons sendMTFValues_blk140_lift (.cons sendMTFValues_blk141_lift (.cons sendMTFValues_blk142_lift (.cons sendMTFValues_blk143_lift (.cons sendMTFValues_blk144_lift (.cons sendMTFValues_blk145_lift (.cons sendMTFValues_blk146_lift (.cons sendMTFValues_blk147_lift (.cons sendMTFValues_blk148_lift .nil)))))))))))) (.cons sendMTFValues_blk149_lift (.cons sendMTFValues_blk150_lift (.cons sendMTFValues_blk151_lift (.cons sendMTFValues_blk152_lift (.cons sendMTFValues_blk153_lift (.cons sendMTFValues_blk154_lift (.cons sendMTFValues_blk155_lift (.cons sendMTFValues_blk156_lift (.cons sendMTFValues_blk157_lift (.cons sendMTFValues_blk158_lift (.cons sendMTFValues_blk159_lift (.cons sendMTFValues_blk160_lift (.cons sendMTFValues_blk161_lift .nil))))))))))))))

end Bzip2ProofLib.Decomp.sendMTFValues
