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

@[expose] def sendMTFValues_blkBytes_42 : List (BitVec 8) :=
  [0x08#8, 0x35#8, 0x98#8, 0x52#8, 0xe2#8, 0x0f#8, 0x40#8, 0xf9#8, 0xe1#8, 0x03#8, 0x1f#8, 0x2a#8, 0x60#8, 0x02#8, 0x08#8, 0x8b#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe7#8, 0x2f#8, 0x40#8, 0xb9#8, 0x7e#8, 0xa2#8, 0x1a#8, 0x91#8]

@[expose] def sendMTFValues_blk_42 : FnMachBlock :=
  { startOff := 996,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0xc1a8#16 0 },
      { inst := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.sp) 0x18#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 19#5) (.gpr 8#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 6 (.sym "memset" false) 3 1 },
      { inst := .ldr .W32 .W32 false (.gpr 7#5) (.Offset (.sp) 0x2c#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 30#5) (.gpr 19#5) 1704#12 false }
    ],
    term := none }

-- Block 42 (%0=x19, %1=x21, %2=slot1, %3=slot3, %4=x20, %5=x24, %6=x25, %7=x28, %8=x23, %9=x27, %10=slot0)
@[expose] def sendMTFValues_ir_42 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xc1a8#32) [],  -- %11
      .pure (.allocaAddr 0 4) [],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.const32 0x0#32) [],  -- %14
      .pure (.const32 0x0#32) [],  -- %15
      .pure .or32 [1, 0],  -- %16
      .pure .zext32to64 [5],  -- %17
      .pure .add64 [17, 0],  -- %18
      .pure .zext32to64 [2],  -- %19
      .call 6 [1, 0, 6] 1,  -- %20
      .pure (.allocaAddr 0 24) [],  -- %21
      .load .W32 false false 0,  -- %22
      .pure (.const64 0x6a8#64) [],  -- %23
      .pure .add64 [23, 0],  -- %24
      .pure .zext32to64 [2]  -- %25
    ],
    term := .jump 43 [24, 25, 23, 22, 21, 0, 20, 19, 18, 1, 17, 16, 15] }

theorem sendMTFValues_blk42_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_42 sendMTFValues_blk_42 = true := by
  decide +kernel

theorem sendMTFValues_blk42_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 42 sendMTFValues_blk_42 == some sendMTFValues_ir_42) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_43 : List (BitVec 8) :=
  [0xbf#8, 0x16#8, 0x00#8, 0x71#8, 0xc0#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_43 : FnMachBlock :=
  { startOff := 1024,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 5#12 false }
    ],
    term := some { inst := .bCond .EQ 0x58#64 } }

-- Block 43 (%0=x21, %1=x19, %2=slot1, %3=slot3, %4=x20, %5=x7, %6=x24, %7=x25, %8=x28, %9=x30, %10=x23, %11=x27, %12=slot0)
@[expose] def sendMTFValues_ir_43 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [12],  -- %13
      .pure (.const32 0x5#32) [],  -- %14
      .pure .sub32 [1, 0],  -- %15
      .pure .subFlags32 [2, 1]  -- %16
    ],
    term := .condBr (.flags .EQ 0) 49 [15, 14, 13, 12, 11, 16, 9, 8, 10, 7, 6, 5, 4] 44 [16, 15, 14, 13, 12, 10, 11, 9, 8, 7, 6, 5, 4] }

theorem sendMTFValues_blk43_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_43 sendMTFValues_blk_43 = true := by
  decide +kernel

theorem sendMTFValues_blk43_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 43 sendMTFValues_blk_43 == some sendMTFValues_ir_43) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_44 : List (BitVec 8) :=
  [0xe8#8, 0x1b#8, 0x40#8, 0xf9#8, 0x1f#8, 0x05#8, 0x00#8, 0x31#8, 0x0b#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_44 : FnMachBlock :=
  { startOff := 1032,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x30#64) },
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x20#64 } }

-- Block 44 (%0=x21, %1=x19, %2=slot1, %3=slot3, %4=x20, %5=x24, %6=x7, %7=x25, %8=x28, %9=x30, %10=x23, %11=x27, %12=slot0)
@[expose] def sendMTFValues_ir_44 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 28) [],  -- %13
      .load .X64 false true 0,  -- %14
      .pure .trunc64to32 [0],  -- %15
      .pure (.const32 0x1#32) [],  -- %16
      .pure .add32 [1, 0],  -- %17
      .pure .addFlags32 [2, 1]  -- %18
    ],
    term := .condBr (.flags .LT 0) 46 [18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6] 45 [17, 18, 16, 15, 14, 13, 11, 10, 8, 7, 6] }

theorem sendMTFValues_blk44_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_44 sendMTFValues_blk_44 = true := by
  decide +kernel

theorem sendMTFValues_blk44_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 44 sendMTFValues_blk_44 == some sendMTFValues_ir_44) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_45 : List (BitVec 8) :=
  [0x08#8, 0xb6#8, 0x98#8, 0x52#8, 0xe2#8, 0x0f#8, 0x40#8, 0xf9#8, 0xe1#8, 0x03#8, 0x1f#8, 0x2a#8, 0x60#8, 0x02#8, 0x08#8, 0x8b#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe7#8, 0x2f#8, 0x40#8, 0xb9#8, 0x7e#8, 0xa2#8, 0x1a#8, 0x91#8]

@[expose] def sendMTFValues_blk_45 : FnMachBlock :=
  { startOff := 1044,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0xc5b0#16 0 },
      { inst := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.sp) 0x18#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 19#5) (.gpr 8#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 6 (.sym "memset" false) 3 1 },
      { inst := .ldr .W32 .W32 false (.gpr 7#5) (.Offset (.sp) 0x2c#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 30#5) (.gpr 19#5) 1704#12 false }
    ],
    term := none }

-- Block 45 (%0=x19, %1=x21, %2=slot1, %3=slot3, %4=x20, %5=x24, %6=x25, %7=x28, %8=x23, %9=x27, %10=slot0)
@[expose] def sendMTFValues_ir_45 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xc5b0#32) [],  -- %11
      .pure (.allocaAddr 0 4) [],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.const32 0x0#32) [],  -- %14
      .pure (.const32 0x0#32) [],  -- %15
      .pure .or32 [1, 0],  -- %16
      .pure .zext32to64 [5],  -- %17
      .pure .add64 [17, 0],  -- %18
      .pure .zext32to64 [2],  -- %19
      .call 6 [1, 0, 6] 1,  -- %20
      .pure (.allocaAddr 0 24) [],  -- %21
      .load .W32 false false 0,  -- %22
      .pure (.const64 0x6a8#64) [],  -- %23
      .pure .add64 [23, 0],  -- %24
      .pure .zext32to64 [2]  -- %25
    ],
    term := .jump 46 [24, 25, 23, 22, 21, 20, 0, 19, 18, 1, 17, 16, 15] }

theorem sendMTFValues_blk45_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_45 sendMTFValues_blk_45 = true := by
  decide +kernel

theorem sendMTFValues_blk45_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 45 sendMTFValues_blk_45 == some sendMTFValues_ir_45) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_46 : List (BitVec 8) :=
  [0xbf#8, 0x1a#8, 0x00#8, 0x71#8, 0x40#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_46 : FnMachBlock :=
  { startOff := 1072,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 6#12 false }
    ],
    term := some { inst := .bCond .EQ 0x28#64 } }

-- Block 46 (%0=x21, %1=x19, %2=slot1, %3=slot3, %4=x20, %5=x24, %6=x7, %7=x25, %8=x28, %9=x30, %10=x23, %11=x27, %12=slot0)
@[expose] def sendMTFValues_ir_46 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [12],  -- %13
      .pure (.const32 0x6#32) [],  -- %14
      .pure .sub32 [1, 0],  -- %15
      .pure .subFlags32 [2, 1]  -- %16
    ],
    term := .condBr (.flags .EQ 0) 49 [15, 14, 13, 12, 10, 16, 9, 8, 11, 7, 6, 5, 4] 47 [11, 15, 14, 13, 12, 10, 16, 9, 8, 7, 6, 5, 4] }

theorem sendMTFValues_blk46_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_46 sendMTFValues_blk_46 = true := by
  decide +kernel

theorem sendMTFValues_blk46_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 46 sendMTFValues_blk_46 == some sendMTFValues_ir_46) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_47 : List (BitVec 8) :=
  [0xe8#8, 0x1b#8, 0x40#8, 0xf9#8, 0x1f#8, 0x05#8, 0x00#8, 0x31#8, 0xeb#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_47 : FnMachBlock :=
  { startOff := 1080,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x30#64) },
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x1c#64 } }

-- Block 47 (%0=x24, %1=x19, %2=slot1, %3=slot3, %4=x20, %5=x7, %6=x21, %7=x25, %8=x28, %9=x30, %10=x23, %11=x27, %12=slot0)
@[expose] def sendMTFValues_ir_47 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 28) [],  -- %13
      .load .X64 false true 0,  -- %14
      .pure .trunc64to32 [0],  -- %15
      .pure (.const32 0x1#32) [],  -- %16
      .pure .add32 [1, 0],  -- %17
      .pure .addFlags32 [2, 1]  -- %18
    ],
    term := .condBr (.flags .LT 0) 49 [17, 16, 15, 14, 13, 12, 11, 10, 18, 9, 8, 7, 6] 48 [18, 17, 16, 15, 14, 12, 11, 10, 8, 7, 6] }

theorem sendMTFValues_blk47_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_47 sendMTFValues_blk_47 = true := by
  decide +kernel

theorem sendMTFValues_blk47_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 47 sendMTFValues_blk_47 == some sendMTFValues_ir_47) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_48 : List (BitVec 8) :=
  [0xe2#8, 0x0f#8, 0x40#8, 0xf9#8, 0xe0#8, 0x03#8, 0x18#8, 0xaa#8, 0xe1#8, 0x03#8, 0x1f#8, 0x2a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe7#8, 0x2f#8, 0x40#8, 0xb9#8, 0x7e#8, 0xa2#8, 0x1a#8, 0x91#8]

@[expose] def sendMTFValues_blk_48 : FnMachBlock :=
  { startOff := 1092,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.sp) 0x18#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 6 (.sym "memset" false) 3 1 },
      { inst := .ldr .W32 .W32 false (.gpr 7#5) (.Offset (.sp) 0x2c#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 30#5) (.gpr 19#5) 1704#12 false }
    ],
    term := none }

-- Block 48 (%0=x24, %1=x19, %2=slot1, %3=slot3, %4=x20, %5=x21, %6=x25, %7=x28, %8=x23, %9=x27, %10=slot0)
@[expose] def sendMTFValues_ir_48 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 4) [],  -- %11
      .load .X64 false true 0,  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 13],  -- %14
      .pure (.const32 0x0#32) [],  -- %15
      .pure (.const32 0x0#32) [],  -- %16
      .pure .or32 [1, 0],  -- %17
      .pure .zext32to64 [0],  -- %18
      .call 6 [4, 0, 6] 1,  -- %19
      .pure (.allocaAddr 0 24) [],  -- %20
      .load .W32 false false 0,  -- %21
      .pure (.const64 0x6a8#64) [],  -- %22
      .pure .add64 [21, 0],  -- %23
      .pure .zext32to64 [2]  -- %24
    ],
    term := .jump 49 [23, 22, 21, 20, 0, 19, 18, 17, 24, 1, 16, 15, 14] }

theorem sendMTFValues_blk48_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_48 sendMTFValues_blk_48 = true := by
  decide +kernel

theorem sendMTFValues_blk48_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 48 sendMTFValues_blk_48 == some sendMTFValues_ir_48) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_49 : List (BitVec 8) :=
  [0xe8#8, 0x17#8, 0x40#8, 0xb9#8, 0x68#8, 0x02#8, 0x00#8, 0x34#8]

@[expose] def sendMTFValues_blk_49 : FnMachBlock :=
  { startOff := 1116,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.sp) 0x14#64) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 8#5) 0x4c#64 } }

-- Block 49 (%0=x19, %1=slot1, %2=slot3, %3=x20, %4=x7, %5=x21, %6=x25, %7=x28, %8=x24, %9=x30, %10=x23, %11=x27, %12=slot0)
@[expose] def sendMTFValues_ir_49 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %13
      .load .W32 false false 0  -- %14
    ],
    term := .condBr (.eqZero32 0) 52 [14, 10, 9, 11, 8, 7, 6, 5, 4, 3, 13, 12, 2] 50 [13, 12, 11, 14, 10, 9, 8, 7, 6, 5, 4, 3, 2] }

theorem sendMTFValues_blk49_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_49 sendMTFValues_blk_49 = true := by
  decide +kernel

theorem sendMTFValues_blk49_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 49 sendMTFValues_blk_49 == some sendMTFValues_ir_49) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_50 : List (BitVec 8) :=
  [0xe8#8, 0x07#8, 0x40#8, 0xf9#8, 0xaa#8, 0x83#8, 0x5f#8, 0xf8#8, 0xe9#8, 0x03#8, 0x14#8, 0xaa#8]

@[expose] def sendMTFValues_blk_50 : FnMachBlock :=
  { startOff := 1124,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x8#64) },
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff8#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.xzr) (.gpr 20#5) .LSL 0 }
    ],
    term := none }

-- Block 50 (%0=slot1, %1=slot3, %2=x20, %3=x19, %4=x7, %5=x21, %6=x25, %7=x28, %8=x24, %9=x30, %10=x23, %11=x27, %12=slot0)
@[expose] def sendMTFValues_ir_50 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 11]  -- %14
    ],
    term := .jump 51 [0, 13, 14, 11, 10, 9, 12, 8, 7, 6, 5, 4, 3, 14, 13, 2] }

theorem sendMTFValues_blk50_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_50 sendMTFValues_blk_50 = true := by
  decide +kernel

theorem sendMTFValues_blk50_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 50 sendMTFValues_blk_50 == some sendMTFValues_ir_50) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_51 : List (BitVec 8) :=
  [0x2b#8, 0x09#8, 0x44#8, 0x39#8, 0x2c#8, 0x01#8, 0x40#8, 0x39#8, 0x4a#8, 0x05#8, 0x00#8, 0xf1#8, 0x8b#8, 0x41#8, 0x0b#8, 0x2a#8, 0x0b#8, 0x81#8, 0x1f#8, 0xb8#8, 0x2b#8, 0x19#8, 0x4c#8, 0x39#8, 0x2c#8, 0x11#8, 0x48#8, 0x39#8, 0x8b#8, 0x41#8, 0x0b#8, 0x2a#8, 0x0b#8, 0xc1#8, 0x1f#8, 0xb8#8, 0x2b#8, 0x29#8, 0x54#8, 0x39#8, 0x2c#8, 0x21#8, 0x50#8, 0x39#8, 0x29#8, 0x05#8, 0x00#8, 0x91#8, 0x8b#8, 0x41#8, 0x0b#8, 0x2a#8, 0x0b#8, 0x05#8, 0x01#8, 0xb8#8, 0x41#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def sendMTFValues_blk_51 : FnMachBlock :=
  { startOff := 1136,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 11#5) (.Offset (.gpr 9#5) 0x102#64) },
      { inst := .ldr .W32 .B8 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .addSubImm .W64 .SUBS (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.gpr 12#5) (.gpr 11#5) .LSL 16 },
      { inst := .str .W32 (.gpr 11#5) (.UnscaledOffset (.gpr 8#5) 0xfffffffffffffff8#64) },
      { inst := .ldr .W32 .B8 false (.gpr 11#5) (.Offset (.gpr 9#5) 0x306#64) },
      { inst := .ldr .W32 .B8 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x204#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.gpr 12#5) (.gpr 11#5) .LSL 16 },
      { inst := .str .W32 (.gpr 11#5) (.UnscaledOffset (.gpr 8#5) 0xfffffffffffffffc#64) },
      { inst := .ldr .W32 .B8 false (.gpr 11#5) (.Offset (.gpr 9#5) 0x50a#64) },
      { inst := .ldr .W32 .B8 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x408#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.gpr 12#5) (.gpr 11#5) .LSL 16 },
      { inst := .str .W32 (.gpr 11#5) (.PostIndex (.gpr 8#5) 0x10#64) }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffc8#64 } }

-- Block 51 (%0=x9, %1=x10, %2=x8, %3=x19, %4=x7, %5=x21, %6=x20, %7=x25, %8=x28, %9=x24, %10=x30, %11=x23, %12=x27, %13=slot1, %14=slot3, %15=slot0)
@[expose] def sendMTFValues_ir_51 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x102#64) [],  -- %16
      .pure .add64 [16, 0],  -- %17
      .load .B8 false false 0,  -- %18
      .load .B8 false false 18,  -- %19
      .pure (.const64 0x1#64) [],  -- %20
      .pure .sub64 [19, 0],  -- %21
      .pure .subFlags64 [20, 1],  -- %22
      .pure (.shl32Imm 16) [4],  -- %23
      .pure .or32 [4, 0],  -- %24
      .pure (.const64 0xfffffffffffffff8#64) [],  -- %25
      .pure .add64 [23, 0],  -- %26
      .store .W32 0 2,  -- effect
      .pure (.const64 0x306#64) [],  -- %27
      .pure .add64 [27, 0],  -- %28
      .load .B8 false false 0,  -- %29
      .pure (.const64 0x204#64) [],  -- %30
      .pure .add64 [30, 0],  -- %31
      .load .B8 false false 0,  -- %32
      .pure (.shl32Imm 16) [3],  -- %33
      .pure .or32 [1, 0],  -- %34
      .pure (.const64 0xfffffffffffffffc#64) [],  -- %35
      .pure .add64 [33, 0],  -- %36
      .store .W32 0 2,  -- effect
      .pure (.const64 0x50a#64) [],  -- %37
      .pure .add64 [37, 0],  -- %38
      .load .B8 false false 0,  -- %39
      .pure (.const64 0x408#64) [],  -- %40
      .pure .add64 [40, 0],  -- %41
      .load .B8 false false 0,  -- %42
      .pure (.const64 0x1#64) [],  -- %43
      .pure .add64 [43, 0],  -- %44
      .pure (.shl32Imm 16) [5],  -- %45
      .pure .or32 [3, 0],  -- %46
      .pure (.const64 0x10#64) [],  -- %47
      .pure .add64 [45, 0],  -- %48
      .store .W32 46 2  -- effect
    ],
    term := .condBr (.flags .NE 26) 51 [4, 27, 0, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] 52 [45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] }

theorem sendMTFValues_blk51_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_51 sendMTFValues_blk_51 = true := by
  decide +kernel

theorem sendMTFValues_blk51_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 51 sendMTFValues_blk_51 == some sendMTFValues_ir_51) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_52 : List (BitVec 8) :=
  [0x6b#8, 0x9e#8, 0x42#8, 0xb9#8, 0x7f#8, 0x05#8, 0x00#8, 0x71#8, 0xab#8, 0x54#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_52 : FnMachBlock :=
  { startOff := 1196,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 19#5) 0x29c#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 11#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0xa94#64 } }

-- Block 52 (%0=x19, %1=x7, %2=x21, %3=x20, %4=x25, %5=x28, %6=x24, %7=x30, %8=x23, %9=x27, %10=slot1, %11=slot3, %12=slot0)
@[expose] def sendMTFValues_ir_52 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x29c#64) [],  -- %13
      .pure .add64 [13, 0],  -- %14
      .load .W32 false false 0,  -- %15
      .pure (.const32 0x1#32) [],  -- %16
      .pure .sub32 [1, 0],  -- %17
      .pure .subFlags32 [2, 1],  -- %18
      .pure .zext32to64 [3]  -- %19
    ],
    term := .condBr (.flags .LT 1) 89 [19, 18, 17, 16, 15, 9, 8, 13, 14, 10, 7] 53 [0, 18, 14, 13, 17, 16, 12, 11, 10, 15, 19, 9, 8, 7] }

theorem sendMTFValues_blk52_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_52 sendMTFValues_blk_52 = true := by
  decide +kernel

theorem sendMTFValues_blk52_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 52 sendMTFValues_blk_52 == some sendMTFValues_ir_52) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_53 : List (BitVec 8) :=
  [0xf6#8, 0x03#8, 0x1f#8, 0xaa#8, 0xea#8, 0x03#8, 0x1f#8, 0x2a#8, 0xe8#8, 0x03#8, 0x1f#8, 0x2a#8, 0xd1#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def sendMTFValues_blk_53 : FnMachBlock :=
  { startOff := 1208,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 22#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .b 0x344#64 } }

-- Block 53 (%0=x11, %1=x7, %2=x28, %3=x24, %4=x21, %5=x20, %6=x30, %7=x23, %8=x27, %9=x25, %10=x19, %11=slot1, %12=slot3, %13=slot0)
@[expose] def sendMTFValues_ir_53 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [1, 0],  -- %16
      .pure (.const32 0x0#32) [],  -- %17
      .pure (.const32 0x0#32) [],  -- %18
      .pure .or32 [1, 0],  -- %19
      .pure (.const32 0x0#32) [],  -- %20
      .pure (.const32 0x0#32) [],  -- %21
      .pure .or32 [1, 0],  -- %22
      .pure .zext32to64 [3],  -- %23
      .pure .zext32to64 [1],  -- %24
      .undef64,  -- %25
      .undef64,  -- %26
      .undef64  -- %27
    ],
    term := .jump 60 [4, 27, 26, 25, 24, 23, 22, 21, 11, 20, 19, 18, 17, 3, 2, 1, 0, 16, 15, 14] }

theorem sendMTFValues_blk53_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_53 sendMTFValues_blk_53 = true := by
  decide +kernel

theorem sendMTFValues_blk53_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 53 sendMTFValues_blk_53 == some sendMTFValues_ir_53) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_54 : List (BitVec 8) :=
  [0x8b#8, 0xc7#8, 0x2a#8, 0x8b#8, 0xca#8, 0x65#8, 0x3b#8, 0x9b#8, 0x6c#8, 0x01#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x05#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x09#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x0d#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x11#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x15#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x19#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x1d#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x21#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x25#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x29#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x2d#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8]

@[expose] def sendMTFValues_blk_54 : FnMachBlock :=
  { startOff := 1224,
    insts := [
      { inst := .addSubExt .W64 .ADD (.gpr 11#5) (.gpr 28#5) (.gpr 10#5) .SXTW 1 },
      { inst := .dataProc3 .W64 .SMADDL (.gpr 10#5) (.gpr 14#5) (.gpr 27#5) (.gpr 25#5) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x2#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x4#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x6#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x8#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0xa#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0xc#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0xe#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x10#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x12#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x14#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x16#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) }
    ],
    term := none }

-- Block 54 (%0=x28, %1=x10, %2=x14, %3=x27, %4=x25, %5=x19, %6=x9, %7=x13, %8=x8, %9=x22, %10=x7, %11=x24, %12=x4, %13=x5, %14=x6, %15=x21, %16=x20, %17=x30, %18=x23, %19=slot1, %20=slot3, %21=slot0)
@[expose] def sendMTFValues_ir_54 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [20],  -- %22
      .pure .sext32to64 [0],  -- %23
      .pure (.shl64Imm 1) [0],  -- %24
      .pure .add64 [24, 0],  -- %25
      .pure .trunc64to32 [23],  -- %26
      .pure .trunc64to32 [23],  -- %27
      .pure .smaddl [1, 0, 23],  -- %28
      .load .H16 false false 3,  -- %29
      .pure .zext32to64 [0],  -- %30
      .pure (.shl64Imm 2) [0],  -- %31
      .pure .add64 [3, 0],  -- %32
      .load .W32 false false 0,  -- %33
      .pure (.const32 0x1#32) [],  -- %34
      .pure .add32 [1, 0],  -- %35
      .pure .zext32to64 [6],  -- %36
      .pure (.shl64Imm 2) [0],  -- %37
      .pure .add64 [9, 0],  -- %38
      .store .W32 0 3,  -- effect
      .pure (.const64 0x2#64) [],  -- %39
      .pure .add64 [14, 0],  -- %40
      .load .H16 false false 0,  -- %41
      .pure .zext32to64 [0],  -- %42
      .pure (.shl64Imm 2) [0],  -- %43
      .pure .add64 [15, 0],  -- %44
      .load .W32 false false 0,  -- %45
      .pure (.const32 0x1#32) [],  -- %46
      .pure .add32 [1, 0],  -- %47
      .pure .zext32to64 [6],  -- %48
      .pure (.shl64Imm 2) [0],  -- %49
      .pure .add64 [21, 0],  -- %50
      .store .W32 0 3,  -- effect
      .pure (.const64 0x4#64) [],  -- %51
      .pure .add64 [26, 0],  -- %52
      .load .H16 false false 0,  -- %53
      .pure .zext32to64 [0],  -- %54
      .pure (.shl64Imm 2) [0],  -- %55
      .pure .add64 [27, 0],  -- %56
      .load .W32 false false 0,  -- %57
      .pure (.const32 0x1#32) [],  -- %58
      .pure .add32 [1, 0],  -- %59
      .pure .zext32to64 [6],  -- %60
      .pure (.shl64Imm 2) [0],  -- %61
      .pure .add64 [33, 0],  -- %62
      .store .W32 0 3,  -- effect
      .pure (.const64 0x6#64) [],  -- %63
      .pure .add64 [38, 0],  -- %64
      .load .H16 false false 0,  -- %65
      .pure .zext32to64 [0],  -- %66
      .pure (.shl64Imm 2) [0],  -- %67
      .pure .add64 [39, 0],  -- %68
      .load .W32 false false 0,  -- %69
      .pure (.const32 0x1#32) [],  -- %70
      .pure .add32 [1, 0],  -- %71
      .pure .zext32to64 [6],  -- %72
      .pure (.shl64Imm 2) [0],  -- %73
      .pure .add64 [45, 0],  -- %74
      .store .W32 0 3,  -- effect
      .pure (.const64 0x8#64) [],  -- %75
      .pure .add64 [50, 0],  -- %76
      .load .H16 false false 0,  -- %77
      .pure .zext32to64 [0],  -- %78
      .pure (.shl64Imm 2) [0],  -- %79
      .pure .add64 [51, 0],  -- %80
      .load .W32 false false 0,  -- %81
      .pure (.const32 0x1#32) [],  -- %82
      .pure .add32 [1, 0],  -- %83
      .pure .zext32to64 [6],  -- %84
      .pure (.shl64Imm 2) [0],  -- %85
      .pure .add64 [57, 0],  -- %86
      .store .W32 0 3,  -- effect
      .pure (.const64 0xa#64) [],  -- %87
      .pure .add64 [62, 0],  -- %88
      .load .H16 false false 0,  -- %89
      .pure .zext32to64 [0],  -- %90
      .pure (.shl64Imm 2) [0],  -- %91
      .pure .add64 [63, 0],  -- %92
      .load .W32 false false 0,  -- %93
      .pure (.const32 0x1#32) [],  -- %94
      .pure .add32 [1, 0],  -- %95
      .pure .zext32to64 [6],  -- %96
      .pure (.shl64Imm 2) [0],  -- %97
      .pure .add64 [69, 0],  -- %98
      .store .W32 0 3,  -- effect
      .pure (.const64 0xc#64) [],  -- %99
      .pure .add64 [74, 0],  -- %100
      .load .H16 false false 0,  -- %101
      .pure .zext32to64 [0],  -- %102
      .pure (.shl64Imm 2) [0],  -- %103
      .pure .add64 [75, 0],  -- %104
      .load .W32 false false 0,  -- %105
      .pure (.const32 0x1#32) [],  -- %106
      .pure .add32 [1, 0],  -- %107
      .pure .zext32to64 [6],  -- %108
      .pure (.shl64Imm 2) [0],  -- %109
      .pure .add64 [81, 0],  -- %110
      .store .W32 0 3,  -- effect
      .pure (.const64 0xe#64) [],  -- %111
      .pure .add64 [86, 0],  -- %112
      .load .H16 false false 0,  -- %113
      .pure .zext32to64 [0],  -- %114
      .pure (.shl64Imm 2) [0],  -- %115
      .pure .add64 [87, 0],  -- %116
      .load .W32 false false 0,  -- %117
      .pure (.const32 0x1#32) [],  -- %118
      .pure .add32 [1, 0],  -- %119
      .pure .zext32to64 [6],  -- %120
      .pure (.shl64Imm 2) [0],  -- %121
      .pure .add64 [93, 0],  -- %122
      .store .W32 0 3,  -- effect
      .pure (.const64 0x10#64) [],  -- %123
      .pure .add64 [98, 0],  -- %124
      .load .H16 false false 0,  -- %125
      .pure .zext32to64 [0],  -- %126
      .pure (.shl64Imm 2) [0],  -- %127
      .pure .add64 [99, 0],  -- %128
      .load .W32 false false 0,  -- %129
      .pure (.const32 0x1#32) [],  -- %130
      .pure .add32 [1, 0],  -- %131
      .pure .zext32to64 [6],  -- %132
      .pure (.shl64Imm 2) [0],  -- %133
      .pure .add64 [105, 0],  -- %134
      .store .W32 0 3,  -- effect
      .pure (.const64 0x12#64) [],  -- %135
      .pure .add64 [110, 0],  -- %136
      .load .H16 false false 0,  -- %137
      .pure .zext32to64 [0],  -- %138
      .pure (.shl64Imm 2) [0],  -- %139
      .pure .add64 [111, 0],  -- %140
      .load .W32 false false 0,  -- %141
      .pure (.const32 0x1#32) [],  -- %142
      .pure .add32 [1, 0],  -- %143
      .pure .zext32to64 [6],  -- %144
      .pure (.shl64Imm 2) [0],  -- %145
      .pure .add64 [117, 0],  -- %146
      .store .W32 0 3,  -- effect
      .pure (.const64 0x14#64) [],  -- %147
      .pure .add64 [122, 0],  -- %148
      .load .H16 false false 0,  -- %149
      .pure .zext32to64 [0],  -- %150
      .pure (.shl64Imm 2) [0],  -- %151
      .pure .add64 [123, 0],  -- %152
      .load .W32 false false 0,  -- %153
      .pure (.const32 0x1#32) [],  -- %154
      .pure .add32 [1, 0],  -- %155
      .pure .zext32to64 [6],  -- %156
      .pure (.shl64Imm 2) [0],  -- %157
      .pure .add64 [129, 0],  -- %158
      .store .W32 0 3,  -- effect
      .pure (.const64 0x16#64) [],  -- %159
      .pure .add64 [134, 0],  -- %160
      .load .H16 false false 0,  -- %161
      .pure .zext32to64 [0],  -- %162
      .pure (.shl64Imm 2) [0],  -- %163
      .pure .add64 [135, 0],  -- %164
      .load .W32 false false 0,  -- %165
      .pure (.const32 0x1#32) [],  -- %166
      .pure .add32 [1, 0],  -- %167
      .pure .zext32to64 [6],  -- %168
      .pure (.shl64Imm 2) [0],  -- %169
      .pure .add64 [141, 0],  -- %170
      .store .W32 0 3  -- effect
    ],
    term := .jump 55 [145, 142, 165, 164, 163, 162, 161, 160, 170, 159, 158, 157, 156, 155, 154, 166, 153, 152, 167, 151, 150, 149] }

theorem sendMTFValues_blk54_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_54 sendMTFValues_blk_54 = true := by
  decide +kernel

theorem sendMTFValues_blk54_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 54 sendMTFValues_blk_54 == some sendMTFValues_ir_54) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_55 : List (BitVec 8) :=
  [0x6c#8, 0x31#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x35#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x39#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x3d#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x41#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x45#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x49#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x4d#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x51#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x55#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x59#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x5d#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8]

@[expose] def sendMTFValues_blk_55 : FnMachBlock :=
  { startOff := 1424,
    insts := [
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x18#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x1a#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x1c#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x1e#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x20#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x22#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x24#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x26#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x28#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x2a#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x2c#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x2e#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) }
    ],
    term := none }

-- Block 55 (%0=x11, %1=x10, %2=x19, %3=x9, %4=x13, %5=x8, %6=x22, %7=x7, %8=x28, %9=x24, %10=x4, %11=x5, %12=x6, %13=x21, %14=x20, %15=x25, %16=x30, %17=x23, %18=x27, %19=slot1, %20=slot3, %21=slot0)
@[expose] def sendMTFValues_ir_55 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x18#64) [],  -- %22
      .pure .add64 [22, 0],  -- %23
      .load .H16 false false 0,  -- %24
      .pure .zext32to64 [0],  -- %25
      .pure (.shl64Imm 2) [0],  -- %26
      .pure .add64 [25, 0],  -- %27
      .load .W32 false false 0,  -- %28
      .pure (.const32 0x1#32) [],  -- %29
      .pure .add32 [1, 0],  -- %30
      .pure .zext32to64 [6],  -- %31
      .pure (.shl64Imm 2) [0],  -- %32
      .pure .add64 [31, 0],  -- %33
      .store .W32 0 3,  -- effect
      .pure (.const64 0x1a#64) [],  -- %34
      .pure .add64 [34, 0],  -- %35
      .load .H16 false false 0,  -- %36
      .pure .zext32to64 [0],  -- %37
      .pure (.shl64Imm 2) [0],  -- %38
      .pure .add64 [37, 0],  -- %39
      .load .W32 false false 0,  -- %40
      .pure (.const32 0x1#32) [],  -- %41
      .pure .add32 [1, 0],  -- %42
      .pure .zext32to64 [6],  -- %43
      .pure (.shl64Imm 2) [0],  -- %44
      .pure .add64 [43, 0],  -- %45
      .store .W32 0 3,  -- effect
      .pure (.const64 0x1c#64) [],  -- %46
      .pure .add64 [46, 0],  -- %47
      .load .H16 false false 0,  -- %48
      .pure .zext32to64 [0],  -- %49
      .pure (.shl64Imm 2) [0],  -- %50
      .pure .add64 [49, 0],  -- %51
      .load .W32 false false 0,  -- %52
      .pure (.const32 0x1#32) [],  -- %53
      .pure .add32 [1, 0],  -- %54
      .pure .zext32to64 [6],  -- %55
      .pure (.shl64Imm 2) [0],  -- %56
      .pure .add64 [55, 0],  -- %57
      .store .W32 0 3,  -- effect
      .pure (.const64 0x1e#64) [],  -- %58
      .pure .add64 [58, 0],  -- %59
      .load .H16 false false 0,  -- %60
      .pure .zext32to64 [0],  -- %61
      .pure (.shl64Imm 2) [0],  -- %62
      .pure .add64 [61, 0],  -- %63
      .load .W32 false false 0,  -- %64
      .pure (.const32 0x1#32) [],  -- %65
      .pure .add32 [1, 0],  -- %66
      .pure .zext32to64 [6],  -- %67
      .pure (.shl64Imm 2) [0],  -- %68
      .pure .add64 [67, 0],  -- %69
      .store .W32 0 3,  -- effect
      .pure (.const64 0x20#64) [],  -- %70
      .pure .add64 [70, 0],  -- %71
      .load .H16 false false 0,  -- %72
      .pure .zext32to64 [0],  -- %73
      .pure (.shl64Imm 2) [0],  -- %74
      .pure .add64 [73, 0],  -- %75
      .load .W32 false false 0,  -- %76
      .pure (.const32 0x1#32) [],  -- %77
      .pure .add32 [1, 0],  -- %78
      .pure .zext32to64 [6],  -- %79
      .pure (.shl64Imm 2) [0],  -- %80
      .pure .add64 [79, 0],  -- %81
      .store .W32 0 3,  -- effect
      .pure (.const64 0x22#64) [],  -- %82
      .pure .add64 [82, 0],  -- %83
      .load .H16 false false 0,  -- %84
      .pure .zext32to64 [0],  -- %85
      .pure (.shl64Imm 2) [0],  -- %86
      .pure .add64 [85, 0],  -- %87
      .load .W32 false false 0,  -- %88
      .pure (.const32 0x1#32) [],  -- %89
      .pure .add32 [1, 0],  -- %90
      .pure .zext32to64 [6],  -- %91
      .pure (.shl64Imm 2) [0],  -- %92
      .pure .add64 [91, 0],  -- %93
      .store .W32 0 3,  -- effect
      .pure (.const64 0x24#64) [],  -- %94
      .pure .add64 [94, 0],  -- %95
      .load .H16 false false 0,  -- %96
      .pure .zext32to64 [0],  -- %97
      .pure (.shl64Imm 2) [0],  -- %98
      .pure .add64 [97, 0],  -- %99
      .load .W32 false false 0,  -- %100
      .pure (.const32 0x1#32) [],  -- %101
      .pure .add32 [1, 0],  -- %102
      .pure .zext32to64 [6],  -- %103
      .pure (.shl64Imm 2) [0],  -- %104
      .pure .add64 [103, 0],  -- %105
      .store .W32 0 3,  -- effect
      .pure (.const64 0x26#64) [],  -- %106
      .pure .add64 [106, 0],  -- %107
      .load .H16 false false 0,  -- %108
      .pure .zext32to64 [0],  -- %109
      .pure (.shl64Imm 2) [0],  -- %110
      .pure .add64 [109, 0],  -- %111
      .load .W32 false false 0,  -- %112
      .pure (.const32 0x1#32) [],  -- %113
      .pure .add32 [1, 0],  -- %114
      .pure .zext32to64 [6],  -- %115
      .pure (.shl64Imm 2) [0],  -- %116
      .pure .add64 [115, 0],  -- %117
      .store .W32 0 3,  -- effect
      .pure (.const64 0x28#64) [],  -- %118
      .pure .add64 [118, 0],  -- %119
      .load .H16 false false 0,  -- %120
      .pure .zext32to64 [0],  -- %121
      .pure (.shl64Imm 2) [0],  -- %122
      .pure .add64 [121, 0],  -- %123
      .load .W32 false false 0,  -- %124
      .pure (.const32 0x1#32) [],  -- %125
      .pure .add32 [1, 0],  -- %126
      .pure .zext32to64 [6],  -- %127
      .pure (.shl64Imm 2) [0],  -- %128
      .pure .add64 [127, 0],  -- %129
      .store .W32 0 3,  -- effect
      .pure (.const64 0x2a#64) [],  -- %130
      .pure .add64 [130, 0],  -- %131
      .load .H16 false false 0,  -- %132
      .pure .zext32to64 [0],  -- %133
      .pure (.shl64Imm 2) [0],  -- %134
      .pure .add64 [133, 0],  -- %135
      .load .W32 false false 0,  -- %136
      .pure (.const32 0x1#32) [],  -- %137
      .pure .add32 [1, 0],  -- %138
      .pure .zext32to64 [6],  -- %139
      .pure (.shl64Imm 2) [0],  -- %140
      .pure .add64 [139, 0],  -- %141
      .store .W32 0 3,  -- effect
      .pure (.const64 0x2c#64) [],  -- %142
      .pure .add64 [142, 0],  -- %143
      .load .H16 false false 0,  -- %144
      .pure .zext32to64 [0],  -- %145
      .pure (.shl64Imm 2) [0],  -- %146
      .pure .add64 [145, 0],  -- %147
      .load .W32 false false 0,  -- %148
      .pure (.const32 0x1#32) [],  -- %149
      .pure .add32 [1, 0],  -- %150
      .pure .zext32to64 [6],  -- %151
      .pure (.shl64Imm 2) [0],  -- %152
      .pure .add64 [151, 0],  -- %153
      .store .W32 0 3,  -- effect
      .pure (.const64 0x2e#64) [],  -- %154
      .pure .add64 [154, 0],  -- %155
      .load .H16 false false 0,  -- %156
      .pure .zext32to64 [0],  -- %157
      .pure (.shl64Imm 2) [0],  -- %158
      .pure .add64 [157, 0],  -- %159
      .load .W32 false false 0,  -- %160
      .pure (.const32 0x1#32) [],  -- %161
      .pure .add32 [1, 0],  -- %162
      .pure .zext32to64 [6],  -- %163
      .pure (.shl64Imm 2) [0],  -- %164
      .pure .add64 [163, 0],  -- %165
      .store .W32 0 3  -- effect
    ],
    term := .jump 56 [165, 164, 163, 162, 161, 160, 159, 158, 157, 156, 155, 154, 153, 152, 151, 150, 149, 148, 147, 146, 145, 144] }

theorem sendMTFValues_blk55_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_55 sendMTFValues_blk_55 = true := by
  decide +kernel

theorem sendMTFValues_blk55_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 55 sendMTFValues_blk_55 == some sendMTFValues_ir_55) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_56 : List (BitVec 8) :=
  [0x6c#8, 0x61#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x65#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x69#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x6d#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x71#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x75#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x79#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x7d#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x81#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x85#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x89#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x8d#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8]

@[expose] def sendMTFValues_blk_56 : FnMachBlock :=
  { startOff := 1616,
    insts := [
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x30#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x32#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x34#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x36#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x38#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x3a#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x3c#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x3e#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x40#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x42#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x44#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x46#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) }
    ],
    term := none }

-- Block 56 (%0=x11, %1=x10, %2=x19, %3=x9, %4=x13, %5=x8, %6=x22, %7=x7, %8=x28, %9=x24, %10=x4, %11=x5, %12=x6, %13=x21, %14=x20, %15=x25, %16=x30, %17=x23, %18=x27, %19=slot1, %20=slot3, %21=slot0)
@[expose] def sendMTFValues_ir_56 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x30#64) [],  -- %22
      .pure .add64 [22, 0],  -- %23
      .load .H16 false false 0,  -- %24
      .pure .zext32to64 [0],  -- %25
      .pure (.shl64Imm 2) [0],  -- %26
      .pure .add64 [25, 0],  -- %27
      .load .W32 false false 0,  -- %28
      .pure (.const32 0x1#32) [],  -- %29
      .pure .add32 [1, 0],  -- %30
      .pure .zext32to64 [6],  -- %31
      .pure (.shl64Imm 2) [0],  -- %32
      .pure .add64 [31, 0],  -- %33
      .store .W32 0 3,  -- effect
      .pure (.const64 0x32#64) [],  -- %34
      .pure .add64 [34, 0],  -- %35
      .load .H16 false false 0,  -- %36
      .pure .zext32to64 [0],  -- %37
      .pure (.shl64Imm 2) [0],  -- %38
      .pure .add64 [37, 0],  -- %39
      .load .W32 false false 0,  -- %40
      .pure (.const32 0x1#32) [],  -- %41
      .pure .add32 [1, 0],  -- %42
      .pure .zext32to64 [6],  -- %43
      .pure (.shl64Imm 2) [0],  -- %44
      .pure .add64 [43, 0],  -- %45
      .store .W32 0 3,  -- effect
      .pure (.const64 0x34#64) [],  -- %46
      .pure .add64 [46, 0],  -- %47
      .load .H16 false false 0,  -- %48
      .pure .zext32to64 [0],  -- %49
      .pure (.shl64Imm 2) [0],  -- %50
      .pure .add64 [49, 0],  -- %51
      .load .W32 false false 0,  -- %52
      .pure (.const32 0x1#32) [],  -- %53
      .pure .add32 [1, 0],  -- %54
      .pure .zext32to64 [6],  -- %55
      .pure (.shl64Imm 2) [0],  -- %56
      .pure .add64 [55, 0],  -- %57
      .store .W32 0 3,  -- effect
      .pure (.const64 0x36#64) [],  -- %58
      .pure .add64 [58, 0],  -- %59
      .load .H16 false false 0,  -- %60
      .pure .zext32to64 [0],  -- %61
      .pure (.shl64Imm 2) [0],  -- %62
      .pure .add64 [61, 0],  -- %63
      .load .W32 false false 0,  -- %64
      .pure (.const32 0x1#32) [],  -- %65
      .pure .add32 [1, 0],  -- %66
      .pure .zext32to64 [6],  -- %67
      .pure (.shl64Imm 2) [0],  -- %68
      .pure .add64 [67, 0],  -- %69
      .store .W32 0 3,  -- effect
      .pure (.const64 0x38#64) [],  -- %70
      .pure .add64 [70, 0],  -- %71
      .load .H16 false false 0,  -- %72
      .pure .zext32to64 [0],  -- %73
      .pure (.shl64Imm 2) [0],  -- %74
      .pure .add64 [73, 0],  -- %75
      .load .W32 false false 0,  -- %76
      .pure (.const32 0x1#32) [],  -- %77
      .pure .add32 [1, 0],  -- %78
      .pure .zext32to64 [6],  -- %79
      .pure (.shl64Imm 2) [0],  -- %80
      .pure .add64 [79, 0],  -- %81
      .store .W32 0 3,  -- effect
      .pure (.const64 0x3a#64) [],  -- %82
      .pure .add64 [82, 0],  -- %83
      .load .H16 false false 0,  -- %84
      .pure .zext32to64 [0],  -- %85
      .pure (.shl64Imm 2) [0],  -- %86
      .pure .add64 [85, 0],  -- %87
      .load .W32 false false 0,  -- %88
      .pure (.const32 0x1#32) [],  -- %89
      .pure .add32 [1, 0],  -- %90
      .pure .zext32to64 [6],  -- %91
      .pure (.shl64Imm 2) [0],  -- %92
      .pure .add64 [91, 0],  -- %93
      .store .W32 0 3,  -- effect
      .pure (.const64 0x3c#64) [],  -- %94
      .pure .add64 [94, 0],  -- %95
      .load .H16 false false 0,  -- %96
      .pure .zext32to64 [0],  -- %97
      .pure (.shl64Imm 2) [0],  -- %98
      .pure .add64 [97, 0],  -- %99
      .load .W32 false false 0,  -- %100
      .pure (.const32 0x1#32) [],  -- %101
      .pure .add32 [1, 0],  -- %102
      .pure .zext32to64 [6],  -- %103
      .pure (.shl64Imm 2) [0],  -- %104
      .pure .add64 [103, 0],  -- %105
      .store .W32 0 3,  -- effect
      .pure (.const64 0x3e#64) [],  -- %106
      .pure .add64 [106, 0],  -- %107
      .load .H16 false false 0,  -- %108
      .pure .zext32to64 [0],  -- %109
      .pure (.shl64Imm 2) [0],  -- %110
      .pure .add64 [109, 0],  -- %111
      .load .W32 false false 0,  -- %112
      .pure (.const32 0x1#32) [],  -- %113
      .pure .add32 [1, 0],  -- %114
      .pure .zext32to64 [6],  -- %115
      .pure (.shl64Imm 2) [0],  -- %116
      .pure .add64 [115, 0],  -- %117
      .store .W32 0 3,  -- effect
      .pure (.const64 0x40#64) [],  -- %118
      .pure .add64 [118, 0],  -- %119
      .load .H16 false false 0,  -- %120
      .pure .zext32to64 [0],  -- %121
      .pure (.shl64Imm 2) [0],  -- %122
      .pure .add64 [121, 0],  -- %123
      .load .W32 false false 0,  -- %124
      .pure (.const32 0x1#32) [],  -- %125
      .pure .add32 [1, 0],  -- %126
      .pure .zext32to64 [6],  -- %127
      .pure (.shl64Imm 2) [0],  -- %128
      .pure .add64 [127, 0],  -- %129
      .store .W32 0 3,  -- effect
      .pure (.const64 0x42#64) [],  -- %130
      .pure .add64 [130, 0],  -- %131
      .load .H16 false false 0,  -- %132
      .pure .zext32to64 [0],  -- %133
      .pure (.shl64Imm 2) [0],  -- %134
      .pure .add64 [133, 0],  -- %135
      .load .W32 false false 0,  -- %136
      .pure (.const32 0x1#32) [],  -- %137
      .pure .add32 [1, 0],  -- %138
      .pure .zext32to64 [6],  -- %139
      .pure (.shl64Imm 2) [0],  -- %140
      .pure .add64 [139, 0],  -- %141
      .store .W32 0 3,  -- effect
      .pure (.const64 0x44#64) [],  -- %142
      .pure .add64 [142, 0],  -- %143
      .load .H16 false false 0,  -- %144
      .pure .zext32to64 [0],  -- %145
      .pure (.shl64Imm 2) [0],  -- %146
      .pure .add64 [145, 0],  -- %147
      .load .W32 false false 0,  -- %148
      .pure (.const32 0x1#32) [],  -- %149
      .pure .add32 [1, 0],  -- %150
      .pure .zext32to64 [6],  -- %151
      .pure (.shl64Imm 2) [0],  -- %152
      .pure .add64 [151, 0],  -- %153
      .store .W32 0 3,  -- effect
      .pure (.const64 0x46#64) [],  -- %154
      .pure .add64 [154, 0],  -- %155
      .load .H16 false false 0,  -- %156
      .pure .zext32to64 [0],  -- %157
      .pure (.shl64Imm 2) [0],  -- %158
      .pure .add64 [157, 0],  -- %159
      .load .W32 false false 0,  -- %160
      .pure (.const32 0x1#32) [],  -- %161
      .pure .add32 [1, 0],  -- %162
      .pure .zext32to64 [6],  -- %163
      .pure (.shl64Imm 2) [0],  -- %164
      .pure .add64 [163, 0],  -- %165
      .store .W32 0 3  -- effect
    ],
    term := .jump 57 [165, 164, 163, 162, 161, 160, 159, 158, 157, 156, 155, 154, 153, 152, 151, 150, 149, 148, 147, 146, 145, 144] }

theorem sendMTFValues_blk56_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_56 sendMTFValues_blk_56 = true := by
  decide +kernel

theorem sendMTFValues_blk56_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 56 sendMTFValues_blk_56 == some sendMTFValues_ir_56) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_57 : List (BitVec 8) :=
  [0x6c#8, 0x91#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x95#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x99#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0x9d#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0xa1#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0xa5#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0xa9#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0xad#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0xb1#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0xb5#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0xb9#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6c#8, 0xbd#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8]

@[expose] def sendMTFValues_blk_57 : FnMachBlock :=
  { startOff := 1808,
    insts := [
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x48#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x4a#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x4c#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x4e#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x50#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x52#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x54#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x56#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x58#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x5a#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x5c#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x5e#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) }
    ],
    term := none }

-- Block 57 (%0=x11, %1=x10, %2=x19, %3=x9, %4=x13, %5=x8, %6=x22, %7=x7, %8=x28, %9=x24, %10=x4, %11=x5, %12=x6, %13=x21, %14=x20, %15=x25, %16=x30, %17=x23, %18=x27, %19=slot1, %20=slot3, %21=slot0)
@[expose] def sendMTFValues_ir_57 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x48#64) [],  -- %22
      .pure .add64 [22, 0],  -- %23
      .load .H16 false false 0,  -- %24
      .pure .zext32to64 [0],  -- %25
      .pure (.shl64Imm 2) [0],  -- %26
      .pure .add64 [25, 0],  -- %27
      .load .W32 false false 0,  -- %28
      .pure (.const32 0x1#32) [],  -- %29
      .pure .add32 [1, 0],  -- %30
      .pure .zext32to64 [6],  -- %31
      .pure (.shl64Imm 2) [0],  -- %32
      .pure .add64 [31, 0],  -- %33
      .store .W32 0 3,  -- effect
      .pure (.const64 0x4a#64) [],  -- %34
      .pure .add64 [34, 0],  -- %35
      .load .H16 false false 0,  -- %36
      .pure .zext32to64 [0],  -- %37
      .pure (.shl64Imm 2) [0],  -- %38
      .pure .add64 [37, 0],  -- %39
      .load .W32 false false 0,  -- %40
      .pure (.const32 0x1#32) [],  -- %41
      .pure .add32 [1, 0],  -- %42
      .pure .zext32to64 [6],  -- %43
      .pure (.shl64Imm 2) [0],  -- %44
      .pure .add64 [43, 0],  -- %45
      .store .W32 0 3,  -- effect
      .pure (.const64 0x4c#64) [],  -- %46
      .pure .add64 [46, 0],  -- %47
      .load .H16 false false 0,  -- %48
      .pure .zext32to64 [0],  -- %49
      .pure (.shl64Imm 2) [0],  -- %50
      .pure .add64 [49, 0],  -- %51
      .load .W32 false false 0,  -- %52
      .pure (.const32 0x1#32) [],  -- %53
      .pure .add32 [1, 0],  -- %54
      .pure .zext32to64 [6],  -- %55
      .pure (.shl64Imm 2) [0],  -- %56
      .pure .add64 [55, 0],  -- %57
      .store .W32 0 3,  -- effect
      .pure (.const64 0x4e#64) [],  -- %58
      .pure .add64 [58, 0],  -- %59
      .load .H16 false false 0,  -- %60
      .pure .zext32to64 [0],  -- %61
      .pure (.shl64Imm 2) [0],  -- %62
      .pure .add64 [61, 0],  -- %63
      .load .W32 false false 0,  -- %64
      .pure (.const32 0x1#32) [],  -- %65
      .pure .add32 [1, 0],  -- %66
      .pure .zext32to64 [6],  -- %67
      .pure (.shl64Imm 2) [0],  -- %68
      .pure .add64 [67, 0],  -- %69
      .store .W32 0 3,  -- effect
      .pure (.const64 0x50#64) [],  -- %70
      .pure .add64 [70, 0],  -- %71
      .load .H16 false false 0,  -- %72
      .pure .zext32to64 [0],  -- %73
      .pure (.shl64Imm 2) [0],  -- %74
      .pure .add64 [73, 0],  -- %75
      .load .W32 false false 0,  -- %76
      .pure (.const32 0x1#32) [],  -- %77
      .pure .add32 [1, 0],  -- %78
      .pure .zext32to64 [6],  -- %79
      .pure (.shl64Imm 2) [0],  -- %80
      .pure .add64 [79, 0],  -- %81
      .store .W32 0 3,  -- effect
      .pure (.const64 0x52#64) [],  -- %82
      .pure .add64 [82, 0],  -- %83
      .load .H16 false false 0,  -- %84
      .pure .zext32to64 [0],  -- %85
      .pure (.shl64Imm 2) [0],  -- %86
      .pure .add64 [85, 0],  -- %87
      .load .W32 false false 0,  -- %88
      .pure (.const32 0x1#32) [],  -- %89
      .pure .add32 [1, 0],  -- %90
      .pure .zext32to64 [6],  -- %91
      .pure (.shl64Imm 2) [0],  -- %92
      .pure .add64 [91, 0],  -- %93
      .store .W32 0 3,  -- effect
      .pure (.const64 0x54#64) [],  -- %94
      .pure .add64 [94, 0],  -- %95
      .load .H16 false false 0,  -- %96
      .pure .zext32to64 [0],  -- %97
      .pure (.shl64Imm 2) [0],  -- %98
      .pure .add64 [97, 0],  -- %99
      .load .W32 false false 0,  -- %100
      .pure (.const32 0x1#32) [],  -- %101
      .pure .add32 [1, 0],  -- %102
      .pure .zext32to64 [6],  -- %103
      .pure (.shl64Imm 2) [0],  -- %104
      .pure .add64 [103, 0],  -- %105
      .store .W32 0 3,  -- effect
      .pure (.const64 0x56#64) [],  -- %106
      .pure .add64 [106, 0],  -- %107
      .load .H16 false false 0,  -- %108
      .pure .zext32to64 [0],  -- %109
      .pure (.shl64Imm 2) [0],  -- %110
      .pure .add64 [109, 0],  -- %111
      .load .W32 false false 0,  -- %112
      .pure (.const32 0x1#32) [],  -- %113
      .pure .add32 [1, 0],  -- %114
      .pure .zext32to64 [6],  -- %115
      .pure (.shl64Imm 2) [0],  -- %116
      .pure .add64 [115, 0],  -- %117
      .store .W32 0 3,  -- effect
      .pure (.const64 0x58#64) [],  -- %118
      .pure .add64 [118, 0],  -- %119
      .load .H16 false false 0,  -- %120
      .pure .zext32to64 [0],  -- %121
      .pure (.shl64Imm 2) [0],  -- %122
      .pure .add64 [121, 0],  -- %123
      .load .W32 false false 0,  -- %124
      .pure (.const32 0x1#32) [],  -- %125
      .pure .add32 [1, 0],  -- %126
      .pure .zext32to64 [6],  -- %127
      .pure (.shl64Imm 2) [0],  -- %128
      .pure .add64 [127, 0],  -- %129
      .store .W32 0 3,  -- effect
      .pure (.const64 0x5a#64) [],  -- %130
      .pure .add64 [130, 0],  -- %131
      .load .H16 false false 0,  -- %132
      .pure .zext32to64 [0],  -- %133
      .pure (.shl64Imm 2) [0],  -- %134
      .pure .add64 [133, 0],  -- %135
      .load .W32 false false 0,  -- %136
      .pure (.const32 0x1#32) [],  -- %137
      .pure .add32 [1, 0],  -- %138
      .pure .zext32to64 [6],  -- %139
      .pure (.shl64Imm 2) [0],  -- %140
      .pure .add64 [139, 0],  -- %141
      .store .W32 0 3,  -- effect
      .pure (.const64 0x5c#64) [],  -- %142
      .pure .add64 [142, 0],  -- %143
      .load .H16 false false 0,  -- %144
      .pure .zext32to64 [0],  -- %145
      .pure (.shl64Imm 2) [0],  -- %146
      .pure .add64 [145, 0],  -- %147
      .load .W32 false false 0,  -- %148
      .pure (.const32 0x1#32) [],  -- %149
      .pure .add32 [1, 0],  -- %150
      .pure .zext32to64 [6],  -- %151
      .pure (.shl64Imm 2) [0],  -- %152
      .pure .add64 [151, 0],  -- %153
      .store .W32 0 3,  -- effect
      .pure (.const64 0x5e#64) [],  -- %154
      .pure .add64 [154, 0],  -- %155
      .load .H16 false false 0,  -- %156
      .pure .zext32to64 [0],  -- %157
      .pure (.shl64Imm 2) [0],  -- %158
      .pure .add64 [157, 0],  -- %159
      .load .W32 false false 0,  -- %160
      .pure (.const32 0x1#32) [],  -- %161
      .pure .add32 [1, 0],  -- %162
      .pure .zext32to64 [6],  -- %163
      .pure (.shl64Imm 2) [0],  -- %164
      .pure .add64 [163, 0],  -- %165
      .store .W32 0 3  -- effect
    ],
    term := .jump 58 [165, 164, 163, 162, 161, 160, 159, 158, 157, 156, 155, 154, 153, 152, 151, 150, 149, 148, 147, 146, 145, 144] }

theorem sendMTFValues_blk57_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_57 sendMTFValues_blk_57 = true := by
  decide +kernel

theorem sendMTFValues_blk57_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 57 sendMTFValues_blk_57 == some sendMTFValues_ir_57) = true := by
  decide +kernel

@[expose] def sendMTFValues_shard1_chunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], sendMTFValues_blkBytes_42), ([], sendMTFValues_blkBytes_43), ([], sendMTFValues_blkBytes_44), ([], sendMTFValues_blkBytes_45), ([], sendMTFValues_blkBytes_46), ([], sendMTFValues_blkBytes_47), ([], sendMTFValues_blkBytes_48), ([], sendMTFValues_blkBytes_49), ([], sendMTFValues_blkBytes_50), ([], sendMTFValues_blkBytes_51), ([], sendMTFValues_blkBytes_52), ([], sendMTFValues_blkBytes_53), ([], sendMTFValues_blkBytes_54), ([], sendMTFValues_blkBytes_55), ([], sendMTFValues_blkBytes_56), ([], sendMTFValues_blkBytes_57)]

@[expose] def sendMTFValues_shard1_blks : List FnMachBlock :=
  [sendMTFValues_blk_42, sendMTFValues_blk_43, sendMTFValues_blk_44, sendMTFValues_blk_45, sendMTFValues_blk_46, sendMTFValues_blk_47, sendMTFValues_blk_48, sendMTFValues_blk_49, sendMTFValues_blk_50, sendMTFValues_blk_51, sendMTFValues_blk_52, sendMTFValues_blk_53, sendMTFValues_blk_54, sendMTFValues_blk_55, sendMTFValues_blk_56, sendMTFValues_blk_57]

@[expose] def sendMTFValues_shard1_irs : List BasicBlock :=
  [sendMTFValues_ir_42, sendMTFValues_ir_43, sendMTFValues_ir_44, sendMTFValues_ir_45, sendMTFValues_ir_46, sendMTFValues_ir_47, sendMTFValues_ir_48, sendMTFValues_ir_49, sendMTFValues_ir_50, sendMTFValues_ir_51, sendMTFValues_ir_52, sendMTFValues_ir_53, sendMTFValues_ir_54, sendMTFValues_ir_55, sendMTFValues_ir_56, sendMTFValues_ir_57]

theorem sendMTFValues_shard1_mach :
    ListForall2 (fun (p : List (BitVec 8) × List (BitVec 8)) (b : FnMachBlock) => checkFnMachBlockBytes sendMTFValuesAtom.relocs p.2 b = true)
      sendMTFValues_shard1_chunks sendMTFValues_shard1_blks :=
  (.cons sendMTFValues_blk42_mach (.cons sendMTFValues_blk43_mach (.cons sendMTFValues_blk44_mach (.cons sendMTFValues_blk45_mach (.cons sendMTFValues_blk46_mach (.cons sendMTFValues_blk47_mach (.cons sendMTFValues_blk48_mach (.cons sendMTFValues_blk49_mach (.cons sendMTFValues_blk50_mach (.cons sendMTFValues_blk51_mach (.cons sendMTFValues_blk52_mach (.cons sendMTFValues_blk53_mach (.cons sendMTFValues_blk54_mach (.cons sendMTFValues_blk55_mach (.cons sendMTFValues_blk56_mach (.cons sendMTFValues_blk57_mach .nil))))))))))))))))

theorem sendMTFValues_shard1_lift :
    ListForall2 (fun (p : FnMachBlock × Nat) (ir : BasicBlock) => (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints p.2 p.1 .sysv == some ir) = true)
      (sendMTFValues_shard1_blks.zipIdx 42) sendMTFValues_shard1_irs :=
  (.cons sendMTFValues_blk42_lift (.cons sendMTFValues_blk43_lift (.cons sendMTFValues_blk44_lift (.cons sendMTFValues_blk45_lift (.cons sendMTFValues_blk46_lift (.cons sendMTFValues_blk47_lift (.cons sendMTFValues_blk48_lift (.cons sendMTFValues_blk49_lift (.cons sendMTFValues_blk50_lift (.cons sendMTFValues_blk51_lift (.cons sendMTFValues_blk52_lift (.cons sendMTFValues_blk53_lift (.cons sendMTFValues_blk54_lift (.cons sendMTFValues_blk55_lift (.cons sendMTFValues_blk56_lift (.cons sendMTFValues_blk57_lift .nil))))))))))))))))

end Bzip2ProofLib.Decomp.sendMTFValues
