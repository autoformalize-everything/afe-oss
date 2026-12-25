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

@[expose] def sendMTFValues_blkBytes_0 : List (BitVec 8) :=
  [0xff#8, 0x43#8, 0x03#8, 0xd1#8, 0x09#8, 0x90#8, 0x42#8, 0xb9#8, 0xf6#8, 0x57#8, 0x0b#8, 0xa9#8, 0x88#8, 0x69#8, 0x92#8, 0x52#8, 0x16#8, 0x24#8, 0x40#8, 0xf9#8, 0xf4#8, 0x4f#8, 0x0c#8, 0xa9#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0x3f#8, 0x0d#8, 0x00#8, 0x71#8, 0x14#8, 0x00#8, 0x08#8, 0x8b#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0xe8#8, 0x33#8, 0x00#8, 0xfd#8, 0xfd#8, 0x7b#8, 0x07#8, 0xa9#8, 0xfd#8, 0xc3#8, 0x01#8, 0x91#8, 0xfc#8, 0x6f#8, 0x08#8, 0xa9#8, 0xfa#8, 0x67#8, 0x09#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x0a#8, 0xa9#8, 0xea#8, 0xe9#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .addSubImm .W64 .SUB (.sp) (.sp) 208#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x290#64) },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0xb0#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x934c#16 0 },
      { inst := .ldr .W64 .X64 false (.gpr 22#5) (.Offset (.gpr 0#5) 0x48#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0xc0#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 3#12 false },
      { inst := .addSubShift .W64 .ADD (.gpr 20#5) (.gpr 0#5) (.gpr 8#5) .LSL 0 },
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 7 (.sym "stderr" false) (0) (.gpr 8#5) },
      { inst := .strSimd .D64 8#5 (.Offset (.sp) 0x60#64) },
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x70#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 112#12 false },
      { inst := .stp .W64 (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x80#64) },
      { inst := .stp .W64 (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x90#64) },
      { inst := .stp .W64 (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0xa0#64) }
    ],
    term := some { inst := .bCond .GE 0x1d3c#64 } }

-- Block 0 (%0=x0)
@[expose] def sendMTFValues_ir_0 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x290#64) [],  -- %1
      .pure .add64 [1, 0],  -- %2
      .load .W32 false false 0,  -- %3
      .pure (.const32 0x934c#32) [],  -- %4
      .pure (.const64 0x48#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .X64 false true 0,  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8],  -- %9
      .pure (.const32 0x3#32) [],  -- %10
      .pure .sub32 [7, 0],  -- %11
      .pure .subFlags32 [8, 1],  -- %12
      .pure .zext32to64 [8],  -- %13
      .pure .add64 [13, 0]  -- %14
    ],
    term := .condBr (.flags .GE 2) 179 [5, 0, 7] 1 [5, 0, 7] }

theorem sendMTFValues_blk0_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_0 sendMTFValues_blk_0 = true := by
  decide +kernel

theorem sendMTFValues_blk0_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 0 sendMTFValues_blk_0 == some sendMTFValues_ir_0) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_1 : List (BitVec 8) :=
  [0x6c#8, 0x7e#8, 0x80#8, 0xb9#8, 0x15#8, 0x38#8, 0x99#8, 0x52#8, 0x88#8, 0x09#8, 0x00#8, 0x11#8, 0xec#8, 0x1b#8, 0x00#8, 0xf9#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0x02#8, 0xc5#8, 0x9f#8, 0x1a#8, 0x9f#8, 0x05#8, 0x00#8, 0x31#8, 0xa2#8, 0x83#8, 0x1f#8, 0xf8#8, 0xeb#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_1 : FnMachBlock :=
  { startOff := 68,
    insts := [
      { inst := .ldr .W64 .W32 true (.gpr 12#5) (.Offset (.gpr 19#5) 0x7c#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 21#5) 0xc9c0#16 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 12#5) 2#12 false },
      { inst := .str .X64 (.gpr 12#5) (.Offset (.sp) 0x30#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 2#5) (.gpr 8#5) (.xzr) .GT },
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 12#5) 1#12 false },
      { inst := .str .X64 (.gpr 2#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff8#64) }
    ],
    term := some { inst := .bCond .LT 0x7c#64 } }

-- Block 1 (%0=x19, %1=x20, %2=x22)
@[expose] def sendMTFValues_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x7c#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .load .W32 true true 0,  -- %5
      .pure (.const32 0xc9c0#32) [],  -- %6
      .pure .trunc64to32 [1],  -- %7
      .pure (.const32 0x2#32) [],  -- %8
      .pure .add32 [1, 0],  -- %9
      .pure (.allocaAddr 0 28) [],  -- %10
      .store .X64 0 5,  -- effect
      .pure (.const32 0x1#32) [],  -- %11
      .pure .sub32 [2, 0],  -- %12
      .pure .subFlags32 [3, 1],  -- %13
      .pure (.const32 0x0#32) [],  -- %14
      .pure (.csinc32 .GT) [5, 0, 1],  -- %15
      .pure .trunc64to32 [10],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure .add32 [1, 0],  -- %18
      .pure .addFlags32 [2, 1],  -- %19
      .pure .zext32to64 [4],  -- %20
      .pure .zext32to64 [14],  -- %21
      .pure .zext32to64 [6],  -- %22
      .pure .zext32to64 [7],  -- %23
      .pure .zext32to64 [17]  -- %24
    ],
    term := .condBr (.flags .LT 5) 3 [24, 3, 22, 4, 19, 2, 23] 2 [23, 1, 4, 24, 0, 22] }

theorem sendMTFValues_blk1_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_1 sendMTFValues_blk_1 = true := by
  decide +kernel

theorem sendMTFValues_blk1_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 1 sendMTFValues_blk_1 == some sendMTFValues_ir_1) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_2 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0xe1#8, 0x01#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xc8#8, 0x89#8, 0x92#8, 0x52#8, 0xa2#8, 0x83#8, 0x5f#8, 0xf8#8, 0xe1#8, 0x01#8, 0x80#8, 0x52#8, 0x60#8, 0x02#8, 0x08#8, 0x8b#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x08#8, 0xaa#8, 0x92#8, 0x52#8, 0xa2#8, 0x83#8, 0x5f#8, 0xf8#8, 0xe1#8, 0x01#8, 0x80#8, 0x52#8, 0x60#8, 0x02#8, 0x08#8, 0x8b#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0xca#8, 0x92#8, 0x52#8, 0xa2#8, 0x83#8, 0x5f#8, 0xf8#8, 0xe1#8, 0x01#8, 0x80#8, 0x52#8, 0x60#8, 0x02#8, 0x08#8, 0x8b#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x88#8, 0xea#8, 0x92#8, 0x52#8, 0xa2#8, 0x83#8, 0x5f#8, 0xf8#8, 0xe1#8, 0x01#8, 0x80#8, 0x52#8, 0x60#8, 0x02#8, 0x08#8, 0x8b#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xc8#8, 0x0a#8, 0x93#8, 0x52#8, 0xa2#8, 0x83#8, 0x5f#8, 0xf8#8, 0xe1#8, 0x01#8, 0x80#8, 0x52#8, 0x60#8, 0x02#8, 0x08#8, 0x8b#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xa2#8, 0x83#8, 0x5f#8, 0xf8#8, 0xec#8, 0x1b#8, 0x40#8, 0xf9#8]

@[expose] def sendMTFValues_blk_2 : FnMachBlock :=
  { startOff := 104,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0xf#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 6 (.sym "memset" false) 3 1 },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x944e#16 0 },
      { inst := .ldr .W64 .X64 false (.gpr 2#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0xf#16 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 19#5) (.gpr 8#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 6 (.sym "memset" false) 3 1 },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x9550#16 0 },
      { inst := .ldr .W64 .X64 false (.gpr 2#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0xf#16 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 19#5) (.gpr 8#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 6 (.sym "memset" false) 3 1 },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x9652#16 0 },
      { inst := .ldr .W64 .X64 false (.gpr 2#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0xf#16 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 19#5) (.gpr 8#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 6 (.sym "memset" false) 3 1 },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x9754#16 0 },
      { inst := .ldr .W64 .X64 false (.gpr 2#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0xf#16 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 19#5) (.gpr 8#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 6 (.sym "memset" false) 3 1 },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x9856#16 0 },
      { inst := .ldr .W64 .X64 false (.gpr 2#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0xf#16 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 19#5) (.gpr 8#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 6 (.sym "memset" false) 3 1 },
      { inst := .ldr .W64 .X64 false (.gpr 2#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff8#64) },
      { inst := .ldr .W64 .X64 false (.gpr 12#5) (.Offset (.sp) 0x30#64) }
    ],
    term := none }

-- Block 2 (%0=x20, %1=x2, %2=slot3, %3=x19, %4=x21, %5=x22)
@[expose] def sendMTFValues_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .pure (.const32 0xf#32) [],  -- %8
      .pure .zext32to64 [0],  -- %9
      .call 6 [2, 0, 8] 1,  -- %10
      .pure (.const32 0x944e#32) [],  -- %11
      .pure (.const32 0xf#32) [],  -- %12
      .pure .zext32to64 [1],  -- %13
      .pure .add64 [10, 0],  -- %14
      .pure .zext32to64 [2],  -- %15
      .call 6 [1, 0, 13] 1,  -- %16
      .pure (.const32 0x9550#32) [],  -- %17
      .pure (.const32 0xf#32) [],  -- %18
      .pure .zext32to64 [1],  -- %19
      .pure .add64 [16, 0],  -- %20
      .pure .zext32to64 [2],  -- %21
      .call 6 [1, 0, 19] 1,  -- %22
      .pure (.const32 0x9652#32) [],  -- %23
      .pure (.const32 0xf#32) [],  -- %24
      .pure .zext32to64 [1],  -- %25
      .pure .add64 [22, 0],  -- %26
      .pure .zext32to64 [2],  -- %27
      .call 6 [1, 0, 25] 1,  -- %28
      .pure (.const32 0x9754#32) [],  -- %29
      .pure (.const32 0xf#32) [],  -- %30
      .pure .zext32to64 [1],  -- %31
      .pure .add64 [28, 0],  -- %32
      .pure .zext32to64 [2],  -- %33
      .call 6 [1, 0, 31] 1,  -- %34
      .pure (.const32 0x9856#32) [],  -- %35
      .pure (.const32 0xf#32) [],  -- %36
      .pure .zext32to64 [1],  -- %37
      .pure .add64 [34, 0],  -- %38
      .pure .zext32to64 [2],  -- %39
      .call 6 [1, 0, 37] 1,  -- %40
      .pure (.allocaAddr 0 28) [],  -- %41
      .load .X64 false true 0  -- %42
    ],
    term := .jump 3 [39, 38, 37, 40, 0, 40, 42] }

theorem sendMTFValues_blk2_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_2 sendMTFValues_blk_2 = true := by
  decide +kernel

theorem sendMTFValues_blk2_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 2 sendMTFValues_blk_2 == some sendMTFValues_ir_2) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_3 : List (BitVec 8) :=
  [0x6d#8, 0x9e#8, 0x42#8, 0xb9#8, 0xbf#8, 0x01#8, 0x00#8, 0x71#8, 0xcc#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_3 : FnMachBlock :=
  { startOff := 224,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 13#5) (.Offset (.gpr 19#5) 0x29c#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 13#5) 0#12 false }
    ],
    term := some { inst := .bCond .GT 0x18#64 } }

-- Block 3 (%0=x19, %1=x21, %2=x22, %3=slot3, %4=x12, %5=x2, %6=x20)
@[expose] def sendMTFValues_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x29c#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .load .W32 false false 0,  -- %9
      .pure (.const32 0x0#32) [],  -- %10
      .pure .sub32 [1, 0],  -- %11
      .pure .subFlags32 [2, 1],  -- %12
      .pure .zext32to64 [3]  -- %13
    ],
    term := .condBr (.flags .GT 1) 5 [0, 13, 12, 11, 9, 10, 8, 7] 4 [10, 13, 12, 11, 7] }

theorem sendMTFValues_blk3_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_3 sendMTFValues_blk_3 = true := by
  decide +kernel

theorem sendMTFValues_blk3_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 3 sendMTFValues_blk_3 == some sendMTFValues_ir_3) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_4 : List (BitVec 8) :=
  [0x20#8, 0x77#8, 0x81#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xa2#8, 0x83#8, 0x5f#8, 0xf8#8, 0xec#8, 0x1b#8, 0x40#8, 0xf9#8, 0x6d#8, 0x9e#8, 0x42#8, 0xb9#8]

@[expose] def sendMTFValues_blk_4 : FnMachBlock :=
  { startOff := 236,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0xbb9#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_bz__AssertH__fail" false) 1 0 },
      { inst := .ldr .W64 .X64 false (.gpr 2#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff8#64) },
      { inst := .ldr .W64 .X64 false (.gpr 12#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldr .W32 .W32 false (.gpr 13#5) (.Offset (.gpr 19#5) 0x29c#64) }
    ],
    term := none }

-- Block 4 (%0=slot3, %1=x19, %2=x21, %3=x22, %4=x20)
@[expose] def sendMTFValues_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xbb9#32) [],  -- %5
      .pure .zext32to64 [0],  -- %6
      .call 0 [0] 0,  -- call (void)
      .pure (.allocaAddr 0 28) [],  -- %7
      .load .X64 false true 0,  -- %8
      .pure (.const64 0x29c#64) [],  -- %9
      .pure .add64 [8, 0],  -- %10
      .load .W32 false false 0,  -- %11
      .pure .zext32to64 [0]  -- %12
    ],
    term := .jump 5 [0, 11, 10, 9, 4, 12, 12, 8] }

theorem sendMTFValues_blk4_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_4 sendMTFValues_blk_4 = true := by
  decide +kernel

theorem sendMTFValues_blk4_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 4 sendMTFValues_blk_4 == some sendMTFValues_ir_4) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_5 : List (BitVec 8) :=
  [0xbf#8, 0x21#8, 0x03#8, 0x71#8, 0x68#8, 0x02#8, 0x15#8, 0x8b#8, 0xf6#8, 0x23#8, 0x00#8, 0xa9#8, 0x8a#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_5 : FnMachBlock :=
  { startOff := 256,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 13#5) 200#12 false },
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 19#5) (.gpr 21#5) .LSL 0 },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 8#5) (.Offset (.sp) 0x0#64) }
    ],
    term := some { inst := .bCond .GE 0x10#64 } }

-- Block 5 (%0=x13, %1=x19, %2=x21, %3=x22, %4=x12, %5=slot3, %6=x2, %7=x20)
@[expose] def sendMTFValues_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [7],  -- %8
      .pure (.const32 0xc8#32) [],  -- %9
      .pure .sub32 [1, 0],  -- %10
      .pure .subFlags32 [2, 1],  -- %11
      .pure .add64 [10, 9]  -- %12
    ],
    term := .condBr (.flags .GE 1) 7 [12, 11, 8, 7, 6, 9, 0, 5] 6 [11, 12, 8, 7, 6, 9, 0, 5] }

theorem sendMTFValues_blk5_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_5 sendMTFValues_blk_5 = true := by
  decide +kernel

theorem sendMTFValues_blk5_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 5 sendMTFValues_blk_5 == some sendMTFValues_ir_5) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_6 : List (BitVec 8) :=
  [0xe7#8, 0x03#8, 0x1f#8, 0x2a#8, 0x48#8, 0x00#8, 0x80#8, 0x52#8, 0x0f#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def sendMTFValues_blk_6 : FnMachBlock :=
  { startOff := 272,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x2#16 0 }
    ],
    term := some { inst := .b 0x3c#64 } }

-- Block 6 (%0=x19, %1=x13, %2=x12, %3=slot3, %4=x2, %5=slot0, %6=slot1, %7=x20)
@[expose] def sendMTFValues_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %8
      .pure (.const32 0x0#32) [],  -- %9
      .pure .or32 [1, 0],  -- %10
      .pure (.const32 0x2#32) [],  -- %11
      .pure .zext32to64 [0],  -- %12
      .pure .zext32to64 [2]  -- %13
    ],
    term := .jump 12 [1, 13, 0, 12, 11, 10, 9, 8, 7, 6] }

theorem sendMTFValues_blk6_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_6 sendMTFValues_blk_6 = true := by
  decide +kernel

theorem sendMTFValues_blk6_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 6 sendMTFValues_blk_6 == some sendMTFValues_ir_6) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_7 : List (BitVec 8) :=
  [0xbf#8, 0x61#8, 0x09#8, 0x71#8, 0x82#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_7 : FnMachBlock :=
  { startOff := 284,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 13#5) 600#12 false }
    ],
    term := some { inst := .bCond .CS 0x10#64 } }

-- Block 7 (%0=x13, %1=x19, %2=x12, %3=slot3, %4=x2, %5=slot0, %6=slot1, %7=x20)
@[expose] def sendMTFValues_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [7],  -- %8
      .pure (.const32 0x258#32) [],  -- %9
      .pure .sub32 [1, 0],  -- %10
      .pure .subFlags32 [2, 1]  -- %11
    ],
    term := .condBr (.flags .CS 0) 9 [11, 10, 9, 8, 7, 6, 5, 4] 8 [10, 11, 9, 8, 7, 6, 5, 4] }

theorem sendMTFValues_blk7_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_7 sendMTFValues_blk_7 = true := by
  decide +kernel

theorem sendMTFValues_blk7_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 7 sendMTFValues_blk_7 == some sendMTFValues_ir_7) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_8 : List (BitVec 8) :=
  [0xe7#8, 0x03#8, 0x1f#8, 0x2a#8, 0x68#8, 0x00#8, 0x80#8, 0x52#8, 0x0a#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def sendMTFValues_blk_8 : FnMachBlock :=
  { startOff := 292,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x3#16 0 }
    ],
    term := some { inst := .b 0x28#64 } }

-- Block 8 (%0=x19, %1=x13, %2=x12, %3=slot3, %4=x2, %5=slot0, %6=slot1, %7=x20)
@[expose] def sendMTFValues_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %8
      .pure (.const32 0x0#32) [],  -- %9
      .pure .or32 [1, 0],  -- %10
      .pure (.const32 0x3#32) [],  -- %11
      .pure .zext32to64 [0],  -- %12
      .pure .zext32to64 [2]  -- %13
    ],
    term := .jump 12 [1, 13, 0, 12, 11, 10, 9, 8, 7, 6] }

theorem sendMTFValues_blk8_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_8 sendMTFValues_blk_8 = true := by
  decide +kernel

theorem sendMTFValues_blk8_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 8 sendMTFValues_blk_8 == some sendMTFValues_ir_8) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_9 : List (BitVec 8) :=
  [0xbf#8, 0xc1#8, 0x12#8, 0x71#8, 0x82#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_9 : FnMachBlock :=
  { startOff := 304,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 13#5) 1200#12 false }
    ],
    term := some { inst := .bCond .CS 0x10#64 } }

-- Block 9 (%0=x13, %1=x19, %2=x12, %3=slot3, %4=x2, %5=slot0, %6=slot1, %7=x20)
@[expose] def sendMTFValues_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [7],  -- %8
      .pure (.const32 0x4b0#32) [],  -- %9
      .pure .sub32 [1, 0],  -- %10
      .pure .subFlags32 [2, 1]  -- %11
    ],
    term := .condBr (.flags .CS 0) 11 [11, 10, 9, 8, 7, 6, 5, 4] 10 [10, 11, 9, 8, 7, 6, 5, 4] }

theorem sendMTFValues_blk9_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_9 sendMTFValues_blk_9 = true := by
  decide +kernel

theorem sendMTFValues_blk9_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 9 sendMTFValues_blk_9 == some sendMTFValues_ir_9) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_10 : List (BitVec 8) :=
  [0xe7#8, 0x03#8, 0x1f#8, 0x2a#8, 0x88#8, 0x00#8, 0x80#8, 0x52#8, 0x05#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def sendMTFValues_blk_10 : FnMachBlock :=
  { startOff := 312,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x4#16 0 }
    ],
    term := some { inst := .b 0x14#64 } }

-- Block 10 (%0=x19, %1=x13, %2=x12, %3=slot3, %4=x2, %5=slot0, %6=slot1, %7=x20)
@[expose] def sendMTFValues_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %8
      .pure (.const32 0x0#32) [],  -- %9
      .pure .or32 [1, 0],  -- %10
      .pure (.const32 0x4#32) [],  -- %11
      .pure .zext32to64 [0],  -- %12
      .pure .zext32to64 [2]  -- %13
    ],
    term := .jump 12 [1, 13, 0, 12, 11, 10, 9, 8, 7, 6] }

theorem sendMTFValues_blk10_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_10 sendMTFValues_blk_10 = true := by
  decide +kernel

theorem sendMTFValues_blk10_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 10 sendMTFValues_blk_10 == some sendMTFValues_ir_10) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_11 : List (BitVec 8) :=
  [0xbf#8, 0x7d#8, 0x25#8, 0x71#8, 0xa8#8, 0x00#8, 0x80#8, 0x52#8, 0xe7#8, 0x97#8, 0x9f#8, 0x1a#8, 0x08#8, 0x95#8, 0x88#8, 0x1a#8]

@[expose] def sendMTFValues_blk_11 : FnMachBlock :=
  { startOff := 324,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 13#5) 2399#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x5#16 0 },
      { inst := .condSelect .W32 .CSINC (.gpr 7#5) (.xzr) (.xzr) .LS },
      { inst := .condSelect .W32 .CSINC (.gpr 8#5) (.gpr 8#5) (.gpr 8#5) .LS }
    ],
    term := none }

-- Block 11 (%0=x13, %1=x19, %2=x12, %3=slot3, %4=x2, %5=slot0, %6=slot1, %7=x20)
@[expose] def sendMTFValues_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [7],  -- %8
      .pure (.const32 0x95f#32) [],  -- %9
      .pure .sub32 [1, 0],  -- %10
      .pure .subFlags32 [2, 1],  -- %11
      .pure (.const32 0x5#32) [],  -- %12
      .pure (.const32 0x0#32) [],  -- %13
      .pure (.const32 0x0#32) [],  -- %14
      .pure (.csinc32 .LS) [1, 0, 3],  -- %15
      .pure (.csinc32 .LS) [3, 3, 4],  -- %16
      .pure .zext32to64 [0],  -- %17
      .pure .zext32to64 [2]  -- %18
    ],
    term := .jump 12 [1, 17, 0, 18, 16, 15, 14, 13, 12, 11] }

theorem sendMTFValues_blk11_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_11 sendMTFValues_blk_11 = true := by
  decide +kernel

theorem sendMTFValues_blk11_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 11 sendMTFValues_blk_11 == some sendMTFValues_ir_11) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_12 : List (BitVec 8) :=
  [0x49#8, 0x20#8, 0x80#8, 0x52#8, 0x2a#8, 0x0b#8, 0xe8#8, 0xd2#8, 0xf5#8, 0x03#8, 0x08#8, 0x2a#8, 0x09#8, 0x4d#8, 0xa9#8, 0x9b#8, 0x48#8, 0x01#8, 0x67#8, 0x9e#8, 0x48#8, 0x49#8, 0x92#8, 0x52#8, 0xeb#8, 0x03#8, 0x1f#8, 0x2a#8, 0x7c#8, 0x92#8, 0x0a#8, 0x91#8, 0xf8#8, 0x01#8, 0x80#8, 0x52#8, 0x36#8, 0x00#8, 0xc0#8, 0xd2#8, 0xf9#8, 0x03#8, 0x15#8, 0xaa#8, 0xe7#8, 0x2f#8, 0x00#8, 0xb9#8, 0x37#8, 0x01#8, 0x08#8, 0x8b#8, 0x06#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def sendMTFValues_blk_12 : FnMachBlock :=
  { startOff := 340,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x102#16 0 },
      { inst := .moveWide .W64 .MOVZ (.gpr 10#5) 0x4059#16 48 },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .dataProc3 .W64 .UMADDL (.gpr 9#5) (.gpr 8#5) (.gpr 9#5) (.gpr 19#5) },
      { inst := .fmovGprVec true 1#2 0#2 7#3 10#5 8#5 },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x924a#16 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 28#5) (.gpr 19#5) 676#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 24#5) 0xf#16 0 },
      { inst := .moveWide .W64 .MOVZ (.gpr 22#5) 0x1#16 32 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .str .W32 (.gpr 7#5) (.Offset (.sp) 0x2c#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 23#5) (.gpr 9#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .b 0x18#64 } }

-- Block 12 (%0=x8, %1=x19, %2=x7, %3=x13, %4=x12, %5=slot3, %6=x2, %7=slot0, %8=slot1, %9=x20)
@[expose] def sendMTFValues_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x102#32) [],  -- %10
      .pure (.const64 0x4059000000000000#64) [],  -- %11
      .pure (.const32 0x0#32) [],  -- %12
      .pure .trunc64to32 [12],  -- %13
      .pure .or32 [1, 0],  -- %14
      .pure .trunc64to32 [14],  -- %15
      .pure .umaddl [0, 5, 14],  -- %16
      .pure .fmovDFrom64 [5],  -- %17
      .pure (.const32 0x924a#32) [],  -- %18
      .pure (.const32 0x0#32) [],  -- %19
      .pure (.const32 0x0#32) [],  -- %20
      .pure .or32 [1, 0],  -- %21
      .pure (.const64 0x2a4#64) [],  -- %22
      .pure .add64 [21, 0],  -- %23
      .pure (.const32 0xf#32) [],  -- %24
      .pure (.const64 0x100000000#64) [],  -- %25
      .pure (.const64 0x0#64) [],  -- %26
      .pure .zext32to64 [12],  -- %27
      .pure .or64 [1, 0],  -- %28
      .pure (.allocaAddr 0 24) [],  -- %29
      .pure .trunc64to32 [27],  -- %30
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [12],  -- %31
      .pure .add64 [15, 0],  -- %32
      .pure .zext32to64 [11],  -- %33
      .pure .zext32to64 [19],  -- %34
      .pure .zext32to64 [10]  -- %35
    ],
    term := .jump 14 [32, 7, 2, 31, 12, 10, 34, 18, 33, 30, 1, 3, 29, 28, 0, 27, 26] }

theorem sendMTFValues_blk12_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_12 sendMTFValues_blk_12 = true := by
  decide +kernel

theorem sendMTFValues_blk12_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 12 sendMTFValues_blk_12 == some sendMTFValues_ir_12) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_13 : List (BitVec 8) :=
  [0x39#8, 0x07#8, 0x00#8, 0xf1#8, 0xad#8, 0x01#8, 0x1a#8, 0x4b#8, 0xf7#8, 0x0a#8, 0x04#8, 0xd1#8, 0x6b#8, 0x07#8, 0x00#8, 0x11#8, 0xad#8, 0x09#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_13 : FnMachBlock :=
  { startOff := 396,
    insts := [
      { inst := .addSubImm .W64 .SUBS (.gpr 25#5) (.gpr 25#5) 1#12 false },
      { inst := .addSubShift .W32 .SUB (.gpr 13#5) (.gpr 13#5) (.gpr 26#5) .LSL 0 },
      { inst := .addSubImm .W64 .SUB (.gpr 23#5) (.gpr 23#5) 258#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 11#5) (.gpr 27#5) 1#12 false }
    ],
    term := some { inst := .bCond .LE 0x134#64 } }

-- Block 13 (%0=x25, %1=x13, %2=x26, %3=x23, %4=x27, %5=x12, %6=x19, %7=x2, %8=slot0, %9=x7, %10=x21, %11=x28, %12=x22, %13=v8, %14=slot3, %15=slot1, %16=x20, %17=x24)
@[expose] def sendMTFValues_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .v128, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %18
      .pure .sub64 [18, 0],  -- %19
      .pure .subFlags64 [19, 1],  -- %20
      .pure .trunc64to32 [19],  -- %21
      .pure .trunc64to32 [19],  -- %22
      .pure .sub32 [1, 0],  -- %23
      .pure (.const64 0x102#64) [],  -- %24
      .pure .sub64 [21, 0],  -- %25
      .pure .trunc64to32 [21],  -- %26
      .pure (.const32 0x1#32) [],  -- %27
      .pure .add32 [1, 0],  -- %28
      .pure .zext32to64 [5],  -- %29
      .pure .zext32to64 [1]  -- %30
    ],
    term := .condBr (.flags .LE 10) 30 [25, 24, 23, 22, 21, 20, 15, 16, 14] 14 [1, 11, 0, 25, 19, 18, 24, 17, 21, 16, 20, 5, 23, 22, 13, 15, 14] }

theorem sendMTFValues_blk13_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_13 sendMTFValues_blk_13 = true := by
  decide +kernel

theorem sendMTFValues_blk13_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 13 sendMTFValues_blk_13 == some sendMTFValues_ir_13) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_14 : List (BitVec 8) :=
  [0xa9#8, 0x0d#8, 0xd9#8, 0x1a#8, 0x68#8, 0x05#8, 0x00#8, 0x51#8, 0x3f#8, 0x05#8, 0x00#8, 0x71#8, 0x00#8, 0xa1#8, 0x4c#8, 0x7a#8, 0x8d#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_14 : FnMachBlock :=
  { startOff := 416,
    insts := [
      { inst := .dataProc2 .W32 .SDIV (.gpr 9#5) (.gpr 13#5) (.gpr 25#5) },
      { inst := .addSubImm .W32 .SUB (.gpr 8#5) (.gpr 11#5) 1#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 1#12 false },
      { inst := .condCompareReg .W32 true (.gpr 8#5) (.gpr 12#5) 0#4 .GE }
    ],
    term := some { inst := .bCond .LE 0x10#64 } }

-- Block 14 (%0=x13, %1=x25, %2=x11, %3=x12, %4=x28, %5=x22, %6=x19, %7=v8, %8=x7, %9=slot3, %10=x21, %11=x23, %12=x2, %13=slot0, %14=x24, %15=slot1, %16=x20)
@[expose] def sendMTFValues_ir_14 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .v128, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [16],  -- %17
      .pure .trunc64to32 [16],  -- %18
      .pure .sdiv32 [1, 0],  -- %19
      .pure .trunc64to32 [17],  -- %20
      .pure (.const32 0x1#32) [],  -- %21
      .pure .sub32 [1, 0],  -- %22
      .pure (.const32 0x1#32) [],  -- %23
      .pure .sub32 [4, 0],  -- %24
      .pure .subFlags32 [5, 1],  -- %25
      .pure .trunc64to32 [22],  -- %26
      .pure (.ccmp32 .GE 0#4) [4, 0, 1],  -- %27
      .pure .zext32to64 [5],  -- %28
      .pure .zext32to64 [9],  -- %29
      .pure .zext32to64 [7]  -- %30
    ],
    term := .condBr (.flags .LE 3) 16 [2, 26, 25, 1, 27, 28, 24, 29, 20, 30, 23, 22, 21, 19, 18, 17, 16, 15, 14] 15 [0, 24, 29, 28, 30, 23, 22, 21, 27, 19, 18, 17, 16, 20, 26, 25, 15, 14] }

theorem sendMTFValues_blk14_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_14 sendMTFValues_blk_14 = true := by
  decide +kernel

theorem sendMTFValues_blk14_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 14 sendMTFValues_blk_14 == some sendMTFValues_ir_14) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_15 : List (BitVec 8) :=
  [0xfa#8, 0x03#8, 0x1f#8, 0x2a#8, 0xfb#8, 0x03#8, 0x08#8, 0x2a#8, 0x1a#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def sendMTFValues_blk_15 : FnMachBlock :=
  { startOff := 436,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .b 0x68#64 } }

-- Block 15 (%0=x8, %1=x19, %2=x25, %3=x11, %4=x13, %5=v8, %6=x7, %7=slot3, %8=x12, %9=x23, %10=x2, %11=slot0, %12=x24, %13=x21, %14=x28, %15=x22, %16=slot1, %17=x20)
@[expose] def sendMTFValues_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .v128, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %18
      .pure (.const32 0x0#32) [],  -- %19
      .pure .or32 [1, 0],  -- %20
      .pure (.const32 0x0#32) [],  -- %21
      .pure .trunc64to32 [21],  -- %22
      .pure .or32 [1, 0],  -- %23
      .pure .zext32to64 [3],  -- %24
      .pure .zext32to64 [1]  -- %25
    ],
    term := .jump 23 [24, 1, 23, 22, 0, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8] }

theorem sendMTFValues_blk15_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_15 sendMTFValues_blk_15 = true := by
  decide +kernel

theorem sendMTFValues_blk15_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 15 sendMTFValues_blk_15 == some sendMTFValues_ir_15) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_16 : List (BitVec 8) :=
  [0x1b#8, 0x7d#8, 0x40#8, 0x93#8, 0x08#8, 0x7d#8, 0x60#8, 0x93#8, 0xfa#8, 0x03#8, 0x1f#8, 0x2a#8]

@[expose] def sendMTFValues_blk_16 : FnMachBlock :=
  { startOff := 448,
    insts := [
      { inst := .bitfield .W64 .SBFM (.gpr 27#5) (.gpr 8#5) 0 31 },
      { inst := .bitfield .W64 .SBFM (.gpr 8#5) (.gpr 8#5) 32 31 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := none }

-- Block 16 (%0=x8, %1=x28, %2=x22, %3=x9, %4=x12, %5=x11, %6=x19, %7=x25, %8=x21, %9=x13, %10=v8, %11=x7, %12=slot3, %13=x23, %14=x2, %15=slot0, %16=x24, %17=slot1, %18=x20)
@[expose] def sendMTFValues_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .v128, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.sbfm64 0 31) [18],  -- %19
      .pure (.sbfm64 32 31) [19],  -- %20
      .pure (.const32 0x0#32) [],  -- %21
      .pure (.const32 0x0#32) [],  -- %22
      .pure .or32 [1, 0],  -- %23
      .pure .zext32to64 [0]  -- %24
    ],
    term := .jump 17 [23, 5, 4, 22, 0, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6] }

theorem sendMTFValues_blk16_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_16 sendMTFValues_blk_16 = true := by
  decide +kernel

theorem sendMTFValues_blk16_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 16 sendMTFValues_blk_16 == some sendMTFValues_ir_16) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_17 : List (BitVec 8) :=
  [0x8a#8, 0x7b#8, 0x7b#8, 0xb8#8, 0x08#8, 0x01#8, 0x16#8, 0x8b#8, 0x5a#8, 0x01#8, 0x1a#8, 0x0b#8, 0x5f#8, 0x03#8, 0x09#8, 0x6b#8, 0x60#8, 0xb3#8, 0x4c#8, 0xfa#8, 0x7b#8, 0x07#8, 0x00#8, 0x91#8, 0x4b#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def sendMTFValues_blk_17 : FnMachBlock :=
  { startOff := 460,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.RegOffset (.gpr 28#5) (.gpr 27#5) .UXTX 2) },
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 22#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 26#5) (.gpr 10#5) (.gpr 26#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 26#5) (.gpr 9#5) .LSL 0 },
      { inst := .condCompareReg .W64 true (.gpr 27#5) (.gpr 12#5) 0#4 .LT },
      { inst := .addSubImm .W64 .ADD (.gpr 27#5) (.gpr 27#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0xffffffffffffffe8#64 } }

-- Block 17 (%0=x28, %1=x27, %2=x8, %3=x22, %4=x26, %5=x9, %6=x12, %7=x11, %8=x19, %9=x25, %10=x21, %11=x13, %12=v8, %13=x7, %14=slot3, %15=x23, %16=x2, %17=slot0, %18=x24, %19=slot1, %20=x20)
@[expose] def sendMTFValues_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .v128, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [19],  -- %21
      .pure .add64 [21, 0],  -- %22
      .load .W32 false false 0,  -- %23
      .pure .add64 [21, 20],  -- %24
      .pure .trunc64to32 [20],  -- %25
      .pure .add32 [2, 0],  -- %26
      .pure .trunc64to32 [21],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1],  -- %29
      .pure (.ccmp64 .LT 0#4) [28, 23, 0],  -- %30
      .pure (.const64 0x1#64) [],  -- %31
      .pure .add64 [30, 0],  -- %32
      .pure .zext32to64 [6],  -- %33
      .pure .zext32to64 [7]  -- %34
    ],
    term := .condBr (.flags .LT 4) 17 [34, 2, 10, 31, 1, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14] 18 [27, 2, 26, 25, 24, 0, 23, 22, 21, 20, 28, 19, 18, 17, 16, 10, 34, 31, 15, 14] }

theorem sendMTFValues_blk17_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_17 sendMTFValues_blk_17 = true := by
  decide +kernel

theorem sendMTFValues_blk17_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 17 sendMTFValues_blk_17 == some sendMTFValues_ir_17) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_18 : List (BitVec 8) :=
  [0x7f#8, 0x01#8, 0x1b#8, 0x6b#8, 0xca#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_18 : FnMachBlock :=
  { startOff := 488,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 11#5) (.gpr 27#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GE 0x38#64 } }

-- Block 18 (%0=x11, %1=x27, %2=x19, %3=x25, %4=x21, %5=x26, %6=x13, %7=v8, %8=x7, %9=slot3, %10=x12, %11=x23, %12=x2, %13=slot0, %14=x24, %15=x8, %16=x28, %17=x22, %18=slot1, %19=x20)
@[expose] def sendMTFValues_ir_18 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .v128, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [19],  -- %20
      .pure .trunc64to32 [19],  -- %21
      .pure .sub32 [1, 0],  -- %22
      .pure .subFlags32 [2, 1]  -- %23
    ],
    term := .condBr (.flags .GE 0) 23 [21, 18, 20, 23, 22, 17, 16, 15, 14, 13, 12, 11, 10, 9, 19, 7, 6, 5, 4] 19 [20, 19, 21, 18, 23, 22, 17, 16, 15, 14, 13, 12, 8, 11, 10, 9, 7, 6, 5, 4] }

theorem sendMTFValues_blk18_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_18 sendMTFValues_blk_18 = true := by
  decide +kernel

theorem sendMTFValues_blk18_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 18 sendMTFValues_blk_18 == some sendMTFValues_ir_18) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_19 : List (BitVec 8) :=
  [0x3f#8, 0x03#8, 0x15#8, 0xeb#8, 0x80#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_19 : FnMachBlock :=
  { startOff := 496,
    insts := [
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 25#5) (.gpr 21#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x30#64 } }

-- Block 19 (%0=x25, %1=x21, %2=x19, %3=x26, %4=x11, %5=x27, %6=x13, %7=v8, %8=x7, %9=slot3, %10=x12, %11=x23, %12=x8, %13=x2, %14=slot0, %15=x24, %16=x28, %17=x22, %18=slot1, %19=x20)
@[expose] def sendMTFValues_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .v128, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .sub64 [19, 18],  -- %20
      .pure .subFlags64 [20, 19]  -- %21
    ],
    term := .condBr (.flags .EQ 0) 23 [19, 18, 21, 17, 16, 15, 14, 13, 12, 11, 10, 8, 7, 6, 20, 5, 4, 3, 2] 20 [21, 19, 20, 18, 17, 16, 15, 14, 13, 12, 11, 9, 10, 8, 7, 6, 5, 4, 3, 2] }

theorem sendMTFValues_blk19_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_19 sendMTFValues_blk_19 = true := by
  decide +kernel

theorem sendMTFValues_blk19_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 19 sendMTFValues_blk_19 == some sendMTFValues_ir_19) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_20 : List (BitVec 8) :=
  [0x3f#8, 0x07#8, 0x00#8, 0xf1#8, 0x40#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_20 : FnMachBlock :=
  { startOff := 504,
    insts := [
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 25#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x28#64 } }

-- Block 20 (%0=x25, %1=x19, %2=x21, %3=x26, %4=x11, %5=x27, %6=x13, %7=v8, %8=x7, %9=slot3, %10=x12, %11=x8, %12=x23, %13=x2, %14=slot0, %15=x24, %16=x28, %17=x22, %18=slot1, %19=x20)
@[expose] def sendMTFValues_ir_20 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .v128, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %20
      .pure .sub64 [20, 0],  -- %21
      .pure .subFlags64 [21, 1]  -- %22
    ],
    term := .condBr (.flags .EQ 0) 23 [21, 19, 22, 18, 17, 16, 15, 14, 13, 12, 10, 9, 8, 7, 20, 6, 5, 4, 3] 21 [20, 22, 21, 11, 17, 19, 18, 16, 15, 14, 13, 12, 10, 9, 8, 7, 6, 5, 4, 3] }

theorem sendMTFValues_blk20_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_20 sendMTFValues_blk_20 = true := by
  decide +kernel

theorem sendMTFValues_blk20_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 20 sendMTFValues_blk_20 == some sendMTFValues_ir_20) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_21 : List (BitVec 8) :=
  [0xa9#8, 0x02#8, 0x19#8, 0x4b#8, 0x29#8, 0x05#8, 0x01#8, 0x12#8, 0x3f#8, 0x05#8, 0x00#8, 0x71#8, 0xc1#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_21 : FnMachBlock :=
  { startOff := 512,
    insts := [
      { inst := .addSubShift .W32 .SUB (.gpr 9#5) (.gpr 21#5) (.gpr 25#5) .LSL 0 },
      { inst := .logicalImm .W32 .AND (.gpr 9#5) (.gpr 9#5) 0x8000000180000001#64 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0x18#64 } }

-- Block 21 (%0=x21, %1=x25, %2=x19, %3=x8, %4=x27, %5=x26, %6=x11, %7=x13, %8=v8, %9=x7, %10=slot3, %11=x12, %12=x23, %13=x2, %14=slot0, %15=x24, %16=x28, %17=x22, %18=slot1, %19=x20)
@[expose] def sendMTFValues_ir_21 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .v128, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [19],  -- %20
      .pure .trunc64to32 [19],  -- %21
      .pure .sub32 [1, 0],  -- %22
      .pure (.const32 0x80000001#32) [],  -- %23
      .pure .and32 [1, 0],  -- %24
      .pure (.const32 0x1#32) [],  -- %25
      .pure .sub32 [1, 0],  -- %26
      .pure .subFlags32 [2, 1]  -- %27
    ],
    term := .condBr (.flags .NE 0) 23 [25, 22, 26, 21, 23, 20, 19, 18, 17, 16, 15, 14, 13, 12, 27, 11, 10, 9, 8] 22 [24, 25, 23, 22, 26, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 27, 11, 10, 9, 8] }

theorem sendMTFValues_blk21_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_21 sendMTFValues_blk_21 = true := by
  decide +kernel

theorem sendMTFValues_blk21_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 21 sendMTFValues_blk_21 == some sendMTFValues_ir_21) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_22 : List (BitVec 8) :=
  [0x08#8, 0xfd#8, 0x5e#8, 0x93#8, 0x69#8, 0x82#8, 0x0a#8, 0x91#8, 0x7b#8, 0x07#8, 0x00#8, 0x51#8, 0x28#8, 0x69#8, 0x68#8, 0xb8#8, 0x5a#8, 0x03#8, 0x08#8, 0x4b#8]

@[expose] def sendMTFValues_blk_22 : FnMachBlock :=
  { startOff := 528,
    insts := [
      { inst := .bitfield .W64 .SBFM (.gpr 8#5) (.gpr 8#5) 30 63 },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 19#5) 672#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 27#5) (.gpr 27#5) 1#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.RegOffset (.gpr 9#5) (.gpr 8#5) .UXTX 0) },
      { inst := .addSubShift .W32 .SUB (.gpr 26#5) (.gpr 26#5) (.gpr 8#5) .LSL 0 }
    ],
    term := none }

-- Block 22 (%0=x8, %1=x19, %2=x27, %3=x26, %4=x25, %5=x11, %6=x13, %7=v8, %8=x7, %9=slot3, %10=x12, %11=x23, %12=x2, %13=slot0, %14=x24, %15=x21, %16=x28, %17=x22, %18=slot1, %19=x20)
@[expose] def sendMTFValues_ir_22 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .v128, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.asr64Imm 30) [19],  -- %20
      .pure (.const64 0x2a0#64) [],  -- %21
      .pure .add64 [20, 0],  -- %22
      .pure .trunc64to32 [20],  -- %23
      .pure (.const32 0x1#32) [],  -- %24
      .pure .sub32 [1, 0],  -- %25
      .pure .add64 [3, 5],  -- %26
      .load .W32 false false 0,  -- %27
      .pure .trunc64to32 [24],  -- %28
      .pure .sub32 [0, 1],  -- %29
      .pure .zext32to64 [0],  -- %30
      .pure .zext32to64 [5]  -- %31
    ],
    term := .jump 23 [30, 1, 27, 26, 0, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12] }

theorem sendMTFValues_blk22_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_22 sendMTFValues_blk_22 = true := by
  decide +kernel

theorem sendMTFValues_blk22_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 22 sendMTFValues_blk_22 == some sendMTFValues_ir_22) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_23 : List (BitVec 8) :=
  [0x68#8, 0x92#8, 0x42#8, 0xb9#8, 0x1f#8, 0x0d#8, 0x00#8, 0x71#8, 0xea#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_23 : FnMachBlock :=
  { startOff := 548,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x290#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 3#12 false }
    ],
    term := some { inst := .bCond .GE 0x3c#64 } }

-- Block 23 (%0=x19, %1=x26, %2=x25, %3=x11, %4=x27, %5=x13, %6=v8, %7=x7, %8=slot3, %9=x12, %10=x23, %11=x2, %12=slot0, %13=x24, %14=x21, %15=x28, %16=x22, %17=slot1, %18=x20)
@[expose] def sendMTFValues_ir_23 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .v128, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x290#64) [],  -- %19
      .pure .add64 [19, 0],  -- %20
      .load .W32 false false 0,  -- %21
      .pure (.const32 0x3#32) [],  -- %22
      .pure .sub32 [1, 0],  -- %23
      .pure .subFlags32 [2, 1]  -- %24
    ],
    term := .condBr (.flags .GE 0) 28 [23, 24, 22, 21, 20, 19, 18, 17, 16, 14, 12, 11, 10, 9, 8, 7, 6] 24 [15, 22, 19, 23, 14, 20, 21, 24, 13, 12, 17, 11, 10, 9, 8, 18, 16, 7, 6] }

theorem sendMTFValues_blk23_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_23 sendMTFValues_blk_23 = true := by
  decide +kernel

theorem sendMTFValues_blk23_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 23 sendMTFValues_blk_23 == some sendMTFValues_ir_23) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_24 : List (BitVec 8) :=
  [0x9f#8, 0x05#8, 0x00#8, 0x31#8, 0xcb#8, 0xfa#8, 0xff#8, 0x54#8]

@[expose] def sendMTFValues_blk_24 : FnMachBlock :=
  { startOff := 560,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 12#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0xffffffffffffff58#64 } }

-- Block 24 (%0=x12, %1=x25, %2=x13, %3=x26, %4=x23, %5=x27, %6=x11, %7=x19, %8=x2, %9=slot0, %10=x7, %11=x24, %12=x21, %13=x28, %14=x22, %15=v8, %16=slot3, %17=slot1, %18=x20)
@[expose] def sendMTFValues_ir_24 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .v128, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [18],  -- %19
      .pure (.const32 0x1#32) [],  -- %20
      .pure .add32 [1, 0],  -- %21
      .pure .addFlags32 [2, 1]  -- %22
    ],
    term := .condBr (.flags .LT 0) 13 [21, 20, 19, 18, 17, 22, 15, 14, 13, 12, 10, 9, 8, 7, 6, 5, 4, 11] 25 [17, 16, 11, 18, 14, 21, 20, 19, 22, 15, 13, 12, 10, 9, 8, 7, 6, 5, 4] }

theorem sendMTFValues_blk24_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_24 sendMTFValues_blk_24 = true := by
  decide +kernel

theorem sendMTFValues_blk24_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 24 sendMTFValues_blk_24 == some sendMTFValues_ir_24) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_25 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x1b#8, 0x2a#8, 0x69#8, 0x7d#8, 0x40#8, 0x93#8, 0xea#8, 0x03#8, 0x1f#8, 0xaa#8, 0x08#8, 0x7d#8, 0x40#8, 0x93#8]

@[expose] def sendMTFValues_blk_25 : FnMachBlock :=
  { startOff := 568,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .bitfield .W64 .SBFM (.gpr 9#5) (.gpr 11#5) 0 31 },
      { inst := .logicalShift .W64 .ORR (.gpr 10#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .bitfield .W64 .SBFM (.gpr 8#5) (.gpr 8#5) 0 31 }
    ],
    term := none }

-- Block 25 (%0=x27, %1=x11, %2=x24, %3=x23, %4=x2, %5=x25, %6=x13, %7=x26, %8=x12, %9=x19, %10=slot0, %11=x7, %12=x21, %13=x28, %14=x22, %15=v8, %16=slot3, %17=slot1, %18=x20)
@[expose] def sendMTFValues_ir_25 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .v128, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %19
      .pure .trunc64to32 [19],  -- %20
      .pure .or32 [1, 0],  -- %21
      .pure (.sbfm64 0 31) [20],  -- %22
      .pure (.const64 0x0#64) [],  -- %23
      .pure (.const64 0x0#64) [],  -- %24
      .pure .or64 [1, 0],  -- %25
      .pure .zext32to64 [4],  -- %26
      .pure (.sbfm64 0 31) [0]  -- %27
    ],
    term := .jump 26 [2, 0, 5, 25, 24, 23, 22, 21, 20, 27, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9] }

theorem sendMTFValues_blk25_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_25 sendMTFValues_blk_25 = true := by
  decide +kernel

theorem sendMTFValues_blk25_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 25 sendMTFValues_blk_25 == some sendMTFValues_ir_25) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_26 : List (BitVec 8) :=
  [0x5f#8, 0x01#8, 0x08#8, 0xeb#8, 0x48#8, 0xd1#8, 0x49#8, 0xfa#8, 0x0b#8, 0xb3#8, 0x9f#8, 0x1a#8, 0xeb#8, 0x6a#8, 0x2a#8, 0x38#8, 0x4a#8, 0x05#8, 0x00#8, 0x91#8, 0x5f#8, 0x00#8, 0x0a#8, 0xeb#8, 0x41#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def sendMTFValues_blk_26 : FnMachBlock :=
  { startOff := 584,
    insts := [
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 10#5) (.gpr 8#5) .LSL 0 },
      { inst := .condCompareReg .W64 true (.gpr 10#5) (.gpr 9#5) 8#4 .LE },
      { inst := .condSelect .W32 .CSEL (.gpr 11#5) (.gpr 24#5) (.xzr) .LT },
      { inst := .str .B8 (.gpr 11#5) (.RegOffset (.gpr 23#5) (.gpr 10#5) .UXTX 0) },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 2#5) (.gpr 10#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffe8#64 } }

-- Block 26 (%0=x10, %1=x8, %2=x9, %3=x24, %4=x23, %5=x2, %6=x25, %7=x13, %8=x26, %9=x27, %10=x12, %11=x19, %12=slot0, %13=x7, %14=x21, %15=x28, %16=x22, %17=v8, %18=slot3, %19=slot1, %20=x20)
@[expose] def sendMTFValues_ir_26 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .v128, .i64, .i64, .i64],
    ops := [
      .pure .sub64 [20, 19],  -- %21
      .pure .subFlags64 [21, 20],  -- %22
      .pure (.ccmp64 .LE 8#4) [22, 20, 0],  -- %23
      .pure .trunc64to32 [20],  -- %24
      .pure (.const32 0x0#32) [],  -- %25
      .pure (.csel32 .LT) [1, 0, 2],  -- %26
      .pure .add64 [22, 26],  -- %27
      .store .B8 0 1,  -- effect
      .pure (.const64 0x1#64) [],  -- %28
      .pure .add64 [28, 0],  -- %29
      .pure .sub64 [24, 0],  -- %30
      .pure .subFlags64 [25, 1]  -- %31
    ],
    term := .condBr (.flags .NE 0) 26 [2, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11] 27 [25, 24, 23, 27, 22, 21, 20, 26, 19, 18, 17, 16, 15, 14, 13, 12, 11, 28] }

theorem sendMTFValues_blk26_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_26 sendMTFValues_blk_26 = true := by
  decide +kernel

theorem sendMTFValues_blk26_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 26 sendMTFValues_blk_26 == some sendMTFValues_ir_26) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_27 : List (BitVec 8) :=
  [0xca#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def sendMTFValues_blk_27 : FnMachBlock :=
  { startOff := 612,
    insts := [
    ],
    term := some { inst := .b 0xffffffffffffff28#64 } }

-- Block 27 (%0=x25, %1=x13, %2=x26, %3=x23, %4=x27, %5=x12, %6=x19, %7=x2, %8=slot0, %9=x7, %10=x21, %11=x28, %12=x22, %13=v8, %14=slot3, %15=slot1, %16=x20, %17=x24)
@[expose] def sendMTFValues_ir_27 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .v128, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 13 [17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }

theorem sendMTFValues_blk27_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_27 sendMTFValues_blk_27 = true := by
  decide +kernel

theorem sendMTFValues_blk27_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 27 sendMTFValues_blk_27 == some sendMTFValues_ir_27) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_28 : List (BitVec 8) :=
  [0x40#8, 0x03#8, 0x22#8, 0x1e#8, 0x61#8, 0x9e#8, 0x42#8, 0xbd#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x01#8, 0x40#8, 0xf9#8, 0x01#8, 0x00#8, 0x00#8, 0x90#8, 0x21#8, 0x00#8, 0x00#8, 0x91#8, 0x21#8, 0xd8#8, 0x21#8, 0x5e#8, 0xe2#8, 0x03#8, 0x19#8, 0x2a#8, 0xe3#8, 0x03#8, 0x0b#8, 0xaa#8, 0xe4#8, 0x03#8, 0x1b#8, 0x2a#8, 0xe5#8, 0x03#8, 0x1a#8, 0x2a#8, 0xeb#8, 0x13#8, 0x00#8, 0xf9#8, 0x00#8, 0xc0#8, 0x22#8, 0x1e#8, 0xed#8, 0x1b#8, 0x00#8, 0xb9#8, 0x21#8, 0xc0#8, 0x22#8, 0x1e#8, 0x00#8, 0x08#8, 0x68#8, 0x1e#8, 0x00#8, 0x18#8, 0x61#8, 0x1e#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xeb#8, 0x13#8, 0x40#8, 0xf9#8, 0xed#8, 0x1b#8, 0x40#8, 0xb9#8, 0xa2#8, 0x83#8, 0x5f#8, 0xf8#8, 0xec#8, 0x1b#8, 0x40#8, 0xf9#8, 0xe7#8, 0x2f#8, 0x40#8, 0xb9#8, 0x9f#8, 0x05#8, 0x00#8, 0x31#8, 0x2b#8, 0xf6#8, 0xff#8, 0x54#8]

@[expose] def sendMTFValues_blk_28 : FnMachBlock :=
  { startOff := 616,
    insts := [
      { inst := .fmovGprVec false 0#2 0#2 2#3 26#5 0#5 },
      { inst := .ldrSimd .S32 1#5 (.Offset (.gpr 19#5) 0x29c#64) },
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 7 (.sym "stderr" false) (0) (.gpr 8#5) },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 8#5) 0x0#64), reloc := .ldstLo12 7 (.sym "stderr" false) (0) .ldst64Lo12 },
      { inst := .nop, reloc := .adrpAdd 8 (.atom str1_1_offa2AtomId 0) 0 (.gpr 1#5) },
      { inst := .simdIntToFpScalar false false 1#5 1#5 },
      { inst := .logicalShift .W32 .ORR (.gpr 2#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 3#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 4#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .str .X64 (.gpr 11#5) (.Offset (.sp) 0x20#64) },
      { inst := .fpDataProc1 0#2 5#6 0#5 0#5 },
      { inst := .str .W32 (.gpr 13#5) (.Offset (.sp) 0x18#64) },
      { inst := .fpDataProc1 0#2 5#6 1#5 1#5 },
      { inst := .fpDataProc2 1#2 8#5 0#4 0#5 0#5 },
      { inst := .fpDataProc2 1#2 1#5 1#4 0#5 0#5 },
      { inst := .bl 0x0#64, reloc := .call26 4 (.sym "fprintf" false) 8 0 0x1#8 0 1 0 },
      { inst := .ldr .W64 .X64 false (.gpr 11#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldr .W32 .W32 false (.gpr 13#5) (.Offset (.sp) 0x18#64) },
      { inst := .ldr .W64 .X64 false (.gpr 2#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff8#64) },
      { inst := .ldr .W64 .X64 false (.gpr 12#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldr .W32 .W32 false (.gpr 7#5) (.Offset (.sp) 0x2c#64) },
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 12#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0xfffffffffffffec4#64 } }

-- Block 28 (%0=x26, %1=x19, %2=x25, %3=x11, %4=x27, %5=x13, %6=v8, %7=x7, %8=slot3, %9=x23, %10=slot0, %11=x24, %12=x21, %13=x28, %14=x22, %15=slot1, %16=x20)
@[expose] def sendMTFValues_ir_28 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .v128, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [16],  -- %17
      .pure (.intToFp false false false false 0) [0],  -- %18
      .pure (.const64 0x29c#64) [],  -- %19
      .pure .add64 [18, 0],  -- %20
      .load .W32 false true 0,  -- %21
      .pure .fmovDFrom64 [0],  -- %22
      .pure (.symAddr 7 0) [],  -- %23
      .load .X64 false true 0,  -- %24
      .pure (.symAddr 8 0) [],  -- %25
      .pure (.intToFp true false false false 0) [3],  -- %26
      .pure (.const32 0x0#32) [],  -- %27
      .pure .trunc64to32 [25],  -- %28
      .pure .or32 [1, 0],  -- %29
      .pure (.const64 0x0#64) [],  -- %30
      .pure .or64 [0, 27],  -- %31
      .pure (.const32 0x0#32) [],  -- %32
      .pure .trunc64to32 [28],  -- %33
      .pure .or32 [1, 0],  -- %34
      .pure (.const32 0x0#32) [],  -- %35
      .pure .trunc64to32 [35],  -- %36
      .pure .or32 [1, 0],  -- %37
      .pure (.allocaAddr 0 12) [],  -- %38
      .store .X64 0 35,  -- effect
      .pure (.fpDataProc1 0#2 5#6) [20],  -- %39
      .pure (.allocaAddr 0 4) [],  -- %40
      .pure .trunc64to32 [35],  -- %41
      .store .W32 1 0,  -- effect
      .pure (.fpDataProc1 0#2 5#6) [15],  -- %42
      .pure (.fpDataProc2 1#2 0#4) [3, 36],  -- %43
      .pure (.fpDataProc2 1#2 1#4) [0, 1],  -- %44
      .pure .zext32to64 [15],  -- %45
      .pure .zext32to64 [11],  -- %46
      .pure .zext32to64 [9],  -- %47
      .undef64,  -- %48
      .call 4 [24, 23, 3, 17, 2, 1, 0, 41, 4] 0,  -- call (void)
      .pure .fmov64FromD [42],  -- %49
      .undef64,  -- %50
      .pure .fmovDFrom64 [1],  -- %51
      .pure .fmovHiDFrom64 [0, 1],  -- %52
      .pure (.allocaAddr 0 12) [],  -- %53
      .load .X64 false true 0,  -- %54
      .pure (.allocaAddr 0 4) [],  -- %55
      .load .W32 false false 0,  -- %56
      .pure (.allocaAddr 0 28) [],  -- %57
      .load .X64 false true 0,  -- %58
      .pure (.allocaAddr 0 24) [],  -- %59
      .load .W32 false false 0,  -- %60
      .pure .trunc64to32 [2],  -- %61
      .pure (.const32 0x1#32) [],  -- %62
      .pure .add32 [1, 0],  -- %63
      .pure .addFlags32 [2, 1],  -- %64
      .pure .zext32to64 [8],  -- %65
      .pure .zext32to64 [5],  -- %66
      .pure .zext32to64 [10],  -- %67
      .pure .zext32to64 [7]  -- %68
    ],
    term := .condBr (.flags .LT 4) 13 [66, 3, 68, 59, 64, 10, 67, 60, 58, 2, 56, 55, 54, 16, 60, 53, 52, 57] 29 [64, 14, 57, 59, 60, 66, 1, 68, 10, 67, 58, 0, 56, 55, 54, 16, 60, 53, 52] }

theorem sendMTFValues_blk28_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_28 sendMTFValues_blk_28 = true := by
  decide +kernel

theorem sendMTFValues_blk28_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 28 sendMTFValues_blk_28 == some sendMTFValues_ir_28) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_29 : List (BitVec 8) :=
  [0xdb#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def sendMTFValues_blk_29 : FnMachBlock :=
  { startOff := 716,
    insts := [
    ],
    term := some { inst := .b 0xffffffffffffff6c#64 } }

-- Block 29 (%0=x27, %1=x11, %2=x24, %3=x23, %4=x2, %5=x25, %6=x13, %7=x26, %8=x12, %9=x19, %10=slot0, %11=x7, %12=x21, %13=x28, %14=x22, %15=v8, %16=slot3, %17=slot1, %18=x20)
@[expose] def sendMTFValues_ir_29 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .v128, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 25 [18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }

theorem sendMTFValues_blk29_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_29 sendMTFValues_blk_29 = true := by
  decide +kernel

theorem sendMTFValues_blk29_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 29 sendMTFValues_blk_29 == some sendMTFValues_ir_29) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_30 : List (BitVec 8) :=
  [0x08#8, 0x37#8, 0x99#8, 0x52#8, 0x9f#8, 0x09#8, 0x00#8, 0x31#8, 0x09#8, 0x31#8, 0x96#8, 0x52#8, 0x78#8, 0x02#8, 0x08#8, 0x8b#8, 0x48#8, 0xf4#8, 0x7e#8, 0xd3#8, 0xfc#8, 0x03#8, 0x40#8, 0xf9#8, 0x7e#8, 0xa2#8, 0x1a#8, 0x91#8, 0x79#8, 0x02#8, 0x09#8, 0x8b#8, 0xba#8, 0xa3#8, 0x00#8, 0xd1#8, 0xe8#8, 0x0f#8, 0x00#8, 0xf9#8, 0xe8#8, 0xd3#8, 0x87#8, 0x1a#8, 0x1b#8, 0x81#8, 0x80#8, 0x52#8, 0xff#8, 0x23#8, 0x00#8, 0xb9#8, 0xe8#8, 0x17#8, 0x00#8, 0xb9#8, 0x08#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def sendMTFValues_blk_30 : FnMachBlock :=
  { startOff := 720,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0xc9b8#16 0 },
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 12#5) 2#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0xb188#16 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 24#5) (.gpr 19#5) (.gpr 8#5) .LSL 0 },
      { inst := .bitfield .W64 .UBFM (.gpr 8#5) (.gpr 2#5) 62 61 },
      { inst := .ldr .W64 .X64 false (.gpr 28#5) (.Offset (.sp) 0x0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 30#5) (.gpr 19#5) 1704#12 false },
      { inst := .addSubShift .W64 .ADD (.gpr 25#5) (.gpr 19#5) (.gpr 9#5) .LSL 0 },
      { inst := .addSubImm .W64 .SUB (.gpr 26#5) (.gpr 29#5) 40#12 false },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x18#64) },
      { inst := .condSelect .W32 .CSEL (.gpr 8#5) (.xzr) (.gpr 7#5) .LE },
      { inst := .moveWide .W32 .MOVZ (.gpr 27#5) 0x408#16 0 },
      { inst := .str .W32 (.xzr) (.Offset (.sp) 0x20#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.sp) 0x14#64) }
    ],
    term := some { inst := .b 0x20#64 } }

-- Block 30 (%0=x12, %1=x19, %2=x2, %3=slot0, %4=x7, %5=x21, %6=slot1, %7=slot3, %8=x20)
@[expose] def sendMTFValues_ir_30 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xc9b8#32) [],  -- %9
      .pure .trunc64to32 [9],  -- %10
      .pure (.const32 0x2#32) [],  -- %11
      .pure .add32 [1, 0],  -- %12
      .pure .addFlags32 [2, 1],  -- %13
      .pure (.const32 0xb188#32) [],  -- %14
      .pure .zext32to64 [5],  -- %15
      .pure .add64 [14, 0],  -- %16
      .pure (.shl64Imm 2) [14],  -- %17
      .pure (.const64 0x6a8#64) [],  -- %18
      .pure .add64 [17, 0],  -- %19
      .pure .zext32to64 [5],  -- %20
      .pure .add64 [19, 0],  -- %21
      .pure (.allocaAddr 0 4) [],  -- %22
      .store .X64 0 5,  -- effect
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [19],  -- %24
      .pure (.csel32 .LE) [1, 0, 11],  -- %25
      .pure (.const32 0x408#32) [],  -- %26
      .pure (.allocaAddr 0 12) [],  -- %27
      .pure (.const32 0x0#32) [],  -- %28
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %29
      .store .W32 0 4,  -- effect
      .pure .zext32to64 [3]  -- %30
    ],
    term := .jump 32 [25, 9, 29, 24, 23, 22, 26, 27, 14, 11, 0, 27] }

theorem sendMTFValues_blk30_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_30 sendMTFValues_blk_30 = true := by
  decide +kernel

theorem sendMTFValues_blk30_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 30 sendMTFValues_blk_30 == some sendMTFValues_ir_30) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_31 : List (BitVec 8) :=
  [0xe8#8, 0x23#8, 0x40#8, 0xb9#8, 0xe7#8, 0x2f#8, 0x40#8, 0xb9#8, 0x7e#8, 0xa2#8, 0x1a#8, 0x91#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8, 0x1f#8, 0x11#8, 0x00#8, 0x71#8, 0xe8#8, 0x23#8, 0x00#8, 0xb9#8, 0x80#8, 0x70#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_31 : FnMachBlock :=
  { startOff := 780,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldr .W32 .W32 false (.gpr 7#5) (.Offset (.sp) 0x2c#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 30#5) (.gpr 19#5) 1704#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 4#12 false },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.sp) 0x20#64) }
    ],
    term := some { inst := .bCond .EQ 0xe10#64 } }

-- Block 31 (%0=x19, %1=x22, %2=x21, %3=x25, %4=x20, %5=slot1, %6=slot3, %7=x28, %8=x24, %9=x27, %10=slot0)
@[expose] def sendMTFValues_ir_31 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 12) [],  -- %11
      .load .W32 false false 0,  -- %12
      .pure (.allocaAddr 0 24) [],  -- %13
      .load .W32 false false 0,  -- %14
      .pure (.const64 0x6a8#64) [],  -- %15
      .pure .add64 [15, 0],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure .add32 [5, 0],  -- %18
      .pure (.const32 0x4#32) [],  -- %19
      .pure .sub32 [1, 0],  -- %20
      .pure .subFlags32 [2, 1],  -- %21
      .pure (.allocaAddr 0 12) [],  -- %22
      .store .W32 0 4,  -- effect
      .pure .zext32to64 [8]  -- %23
    ],
    term := .condBr (.flags .EQ 2) 104 [22, 21, 23, 19, 7, 17, 13] 32 [21, 20, 23, 18, 17, 19, 0, 16, 15, 7, 14, 13] }

theorem sendMTFValues_blk31_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_31 sendMTFValues_blk_31 = true := by
  decide +kernel

theorem sendMTFValues_blk31_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 31 sendMTFValues_blk_31 == some sendMTFValues_ir_31) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_32 : List (BitVec 8) :=
  [0xe8#8, 0x1b#8, 0x40#8, 0xf9#8, 0xbf#8, 0xff#8, 0x3d#8, 0xa9#8, 0xbf#8, 0x83#8, 0x1e#8, 0xf8#8, 0x1f#8, 0x05#8, 0x00#8, 0x31#8, 0xab#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_32 : FnMachBlock :=
  { startOff := 808,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x30#64) },
      { inst := .stp .W64 (.xzr) (.xzr) (.Offset (.gpr 29#5) 0xffffffffffffffd8#64) },
      { inst := .str .X64 (.xzr) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe8#64) },
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x34#64 } }

-- Block 32 (%0=x21, %1=x25, %2=x19, %3=slot1, %4=slot3, %5=x20, %6=x7, %7=x28, %8=x24, %9=x30, %10=x27, %11=slot0)
@[expose] def sendMTFValues_ir_32 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 28) [],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.allocaAddr 0 52) [],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure (.const64 0x0#64) [],  -- %16
      .storePair64 2 1 0,  -- effect
      .pure (.allocaAddr 0 68) [],  -- %17
      .pure (.const64 0x0#64) [],  -- %18
      .store .X64 1 0,  -- effect
      .pure .trunc64to32 [5],  -- %19
      .pure (.const32 0x1#32) [],  -- %20
      .pure .add32 [1, 0],  -- %21
      .pure .addFlags32 [2, 1]  -- %22
    ],
    term := .condBr (.flags .LT 0) 34 [22, 20, 19, 18, 17, 16, 21, 15, 14, 13, 12, 11] 33 [21, 20, 22, 19, 18, 17, 15, 14, 12, 11] }

theorem sendMTFValues_blk32_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_32 sendMTFValues_blk_32 = true := by
  decide +kernel

theorem sendMTFValues_blk32_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 32 sendMTFValues_blk_32 == some sendMTFValues_ir_32) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_33 : List (BitVec 8) :=
  [0xf6#8, 0x0f#8, 0x40#8, 0xf9#8, 0xe0#8, 0x03#8, 0x19#8, 0xaa#8, 0xe1#8, 0x03#8, 0x1f#8, 0x2a#8, 0xe2#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x08#8, 0xb2#8, 0x96#8, 0x52#8, 0xe1#8, 0x03#8, 0x1f#8, 0x2a#8, 0xe2#8, 0x03#8, 0x16#8, 0xaa#8, 0x60#8, 0x02#8, 0x08#8, 0x8b#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe7#8, 0x2f#8, 0x40#8, 0xb9#8, 0x7e#8, 0xa2#8, 0x1a#8, 0x91#8]

@[expose] def sendMTFValues_blk_33 : FnMachBlock :=
  { startOff := 828,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 22#5) (.Offset (.sp) 0x18#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 6 (.sym "memset" false) 3 1 },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0xb590#16 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 19#5) (.gpr 8#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 6 (.sym "memset" false) 3 1 },
      { inst := .ldr .W32 .W32 false (.gpr 7#5) (.Offset (.sp) 0x2c#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 30#5) (.gpr 19#5) 1704#12 false }
    ],
    term := none }

-- Block 33 (%0=x25, %1=x19, %2=x21, %3=slot1, %4=slot3, %5=x20, %6=x28, %7=x24, %8=x27, %9=slot0)
@[expose] def sendMTFValues_ir_33 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 4) [],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 12],  -- %13
      .pure (.const32 0x0#32) [],  -- %14
      .pure (.const32 0x0#32) [],  -- %15
      .pure .or32 [1, 0],  -- %16
      .pure (.const64 0x0#64) [],  -- %17
      .pure .or64 [0, 6],  -- %18
      .pure .zext32to64 [2],  -- %19
      .call 6 [6, 0, 1] 1,  -- %20
      .pure (.const32 0xb590#32) [],  -- %21
      .pure (.const32 0x0#32) [],  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure .or32 [1, 0],  -- %24
      .pure (.const64 0x0#64) [],  -- %25
      .pure .or64 [0, 14],  -- %26
      .pure .zext32to64 [5],  -- %27
      .pure .add64 [26, 0],  -- %28
      .pure .zext32to64 [4],  -- %29
      .call 6 [1, 0, 3] 1,  -- %30
      .pure (.allocaAddr 0 24) [],  -- %31
      .load .W32 false false 0,  -- %32
      .pure (.const64 0x6a8#64) [],  -- %33
      .pure .add64 [32, 0],  -- %34
      .pure .zext32to64 [2]  -- %35
    ],
    term := .jump 34 [33, 34, 32, 31, 30, 0, 35, 29, 28, 1, 27, 26] }

theorem sendMTFValues_blk33_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_33 sendMTFValues_blk_33 = true := by
  decide +kernel

theorem sendMTFValues_blk33_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 33 sendMTFValues_blk_33 == some sendMTFValues_ir_33) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_34 : List (BitVec 8) :=
  [0xbf#8, 0x0a#8, 0x00#8, 0x71#8, 0x57#8, 0x00#8, 0x80#8, 0x52#8, 0x40#8, 0x07#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_34 : FnMachBlock :=
  { startOff := 876,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 2#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 23#5) 0x2#16 0 }
    ],
    term := some { inst := .bCond .EQ 0xe8#64 } }

-- Block 34 (%0=x21, %1=x19, %2=slot1, %3=slot3, %4=x20, %5=x7, %6=x25, %7=x28, %8=x24, %9=x30, %10=x27, %11=slot0)
@[expose] def sendMTFValues_ir_34 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [11],  -- %12
      .pure (.const32 0x2#32) [],  -- %13
      .pure .sub32 [1, 0],  -- %14
      .pure .subFlags32 [2, 1],  -- %15
      .pure (.const32 0x2#32) [],  -- %16
      .pure .zext32to64 [0],  -- %17
      .pure .zext32to64 [1]  -- %18
    ],
    term := .condBr (.flags .EQ 3) 49 [17, 16, 15, 14, 13, 18, 12, 11, 10, 9, 1, 8, 7] 35 [18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 0, 8, 7] }

theorem sendMTFValues_blk34_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_34 sendMTFValues_blk_34 = true := by
  decide +kernel

theorem sendMTFValues_blk34_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 34 sendMTFValues_blk_34 == some sendMTFValues_ir_34) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_35 : List (BitVec 8) :=
  [0xe8#8, 0x1b#8, 0x40#8, 0xf9#8, 0x1f#8, 0x05#8, 0x00#8, 0x31#8, 0x0b#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_35 : FnMachBlock :=
  { startOff := 888,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x30#64) },
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x20#64 } }

-- Block 35 (%0=x21, %1=x19, %2=slot1, %3=slot3, %4=x20, %5=x7, %6=x25, %7=x28, %8=x24, %9=x30, %10=x23, %11=x27, %12=slot0)
@[expose] def sendMTFValues_ir_35 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 28) [],  -- %13
      .load .X64 false true 0,  -- %14
      .pure .trunc64to32 [0],  -- %15
      .pure (.const32 0x1#32) [],  -- %16
      .pure .add32 [1, 0],  -- %17
      .pure .addFlags32 [2, 1]  -- %18
    ],
    term := .condBr (.flags .LT 0) 37 [18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6] 36 [17, 18, 16, 15, 14, 12, 11, 10, 8, 7, 6] }

theorem sendMTFValues_blk35_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_35 sendMTFValues_blk_35 = true := by
  decide +kernel

theorem sendMTFValues_blk35_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 35 sendMTFValues_blk_35 == some sendMTFValues_ir_35) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_36 : List (BitVec 8) :=
  [0x08#8, 0x33#8, 0x97#8, 0x52#8, 0xe2#8, 0x0f#8, 0x40#8, 0xf9#8, 0xe1#8, 0x03#8, 0x1f#8, 0x2a#8, 0x60#8, 0x02#8, 0x08#8, 0x8b#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe7#8, 0x2f#8, 0x40#8, 0xb9#8, 0x7e#8, 0xa2#8, 0x1a#8, 0x91#8]

@[expose] def sendMTFValues_blk_36 : FnMachBlock :=
  { startOff := 900,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0xb998#16 0 },
      { inst := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.sp) 0x18#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 19#5) (.gpr 8#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 6 (.sym "memset" false) 3 1 },
      { inst := .ldr .W32 .W32 false (.gpr 7#5) (.Offset (.sp) 0x2c#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 30#5) (.gpr 19#5) 1704#12 false }
    ],
    term := none }

-- Block 36 (%0=x19, %1=x21, %2=slot1, %3=slot3, %4=x20, %5=x25, %6=x28, %7=x24, %8=x23, %9=x27, %10=slot0)
@[expose] def sendMTFValues_ir_36 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xb998#32) [],  -- %11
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
    term := .jump 37 [24, 25, 23, 22, 21, 0, 20, 19, 18, 1, 17, 16, 15] }

theorem sendMTFValues_blk36_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_36 sendMTFValues_blk_36 = true := by
  decide +kernel

theorem sendMTFValues_blk36_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 36 sendMTFValues_blk_36 == some sendMTFValues_ir_36) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_37 : List (BitVec 8) :=
  [0xbf#8, 0x0e#8, 0x00#8, 0x71#8, 0xc0#8, 0x05#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_37 : FnMachBlock :=
  { startOff := 928,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 3#12 false }
    ],
    term := some { inst := .bCond .EQ 0xb8#64 } }

-- Block 37 (%0=x21, %1=x19, %2=slot1, %3=slot3, %4=x20, %5=x7, %6=x25, %7=x28, %8=x24, %9=x30, %10=x23, %11=x27, %12=slot0)
@[expose] def sendMTFValues_ir_37 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [12],  -- %13
      .pure (.const32 0x3#32) [],  -- %14
      .pure .sub32 [1, 0],  -- %15
      .pure .subFlags32 [2, 1]  -- %16
    ],
    term := .condBr (.flags .EQ 0) 49 [15, 14, 13, 12, 11, 16, 10, 9, 8, 7, 6, 5, 4] 38 [16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem sendMTFValues_blk37_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_37 sendMTFValues_blk_37 = true := by
  decide +kernel

theorem sendMTFValues_blk37_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 37 sendMTFValues_blk_37 == some sendMTFValues_ir_37) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_38 : List (BitVec 8) :=
  [0xe8#8, 0x1b#8, 0x40#8, 0xf9#8, 0x1f#8, 0x05#8, 0x00#8, 0x31#8, 0x0b#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_38 : FnMachBlock :=
  { startOff := 936,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x30#64) },
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x20#64 } }

-- Block 38 (%0=x21, %1=x19, %2=slot1, %3=slot3, %4=x20, %5=x7, %6=x25, %7=x28, %8=x24, %9=x30, %10=x23, %11=x27, %12=slot0)
@[expose] def sendMTFValues_ir_38 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 28) [],  -- %13
      .load .X64 false true 0,  -- %14
      .pure .trunc64to32 [0],  -- %15
      .pure (.const32 0x1#32) [],  -- %16
      .pure .add32 [1, 0],  -- %17
      .pure .addFlags32 [2, 1]  -- %18
    ],
    term := .condBr (.flags .LT 0) 40 [18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6] 39 [17, 18, 16, 15, 14, 12, 11, 10, 8, 7, 6] }

theorem sendMTFValues_blk38_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_38 sendMTFValues_blk_38 = true := by
  decide +kernel

theorem sendMTFValues_blk38_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 38 sendMTFValues_blk_38 == some sendMTFValues_ir_38) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_39 : List (BitVec 8) :=
  [0x08#8, 0xb4#8, 0x97#8, 0x52#8, 0xe2#8, 0x0f#8, 0x40#8, 0xf9#8, 0xe1#8, 0x03#8, 0x1f#8, 0x2a#8, 0x60#8, 0x02#8, 0x08#8, 0x8b#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe7#8, 0x2f#8, 0x40#8, 0xb9#8, 0x7e#8, 0xa2#8, 0x1a#8, 0x91#8]

@[expose] def sendMTFValues_blk_39 : FnMachBlock :=
  { startOff := 948,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0xbda0#16 0 },
      { inst := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.sp) 0x18#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 19#5) (.gpr 8#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 6 (.sym "memset" false) 3 1 },
      { inst := .ldr .W32 .W32 false (.gpr 7#5) (.Offset (.sp) 0x2c#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 30#5) (.gpr 19#5) 1704#12 false }
    ],
    term := none }

-- Block 39 (%0=x19, %1=x21, %2=slot1, %3=slot3, %4=x20, %5=x25, %6=x28, %7=x24, %8=x23, %9=x27, %10=slot0)
@[expose] def sendMTFValues_ir_39 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xbda0#32) [],  -- %11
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
    term := .jump 40 [24, 25, 23, 22, 21, 0, 20, 19, 18, 1, 17, 16, 15] }

theorem sendMTFValues_blk39_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_39 sendMTFValues_blk_39 = true := by
  decide +kernel

theorem sendMTFValues_blk39_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 39 sendMTFValues_blk_39 == some sendMTFValues_ir_39) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_40 : List (BitVec 8) :=
  [0xbf#8, 0x12#8, 0x00#8, 0x71#8, 0x40#8, 0x04#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_40 : FnMachBlock :=
  { startOff := 976,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 4#12 false }
    ],
    term := some { inst := .bCond .EQ 0x88#64 } }

-- Block 40 (%0=x21, %1=x19, %2=slot1, %3=slot3, %4=x20, %5=x7, %6=x25, %7=x28, %8=x24, %9=x30, %10=x23, %11=x27, %12=slot0)
@[expose] def sendMTFValues_ir_40 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [12],  -- %13
      .pure (.const32 0x4#32) [],  -- %14
      .pure .sub32 [1, 0],  -- %15
      .pure .subFlags32 [2, 1]  -- %16
    ],
    term := .condBr (.flags .EQ 0) 49 [15, 14, 13, 12, 11, 16, 10, 9, 8, 7, 6, 5, 4] 41 [16, 15, 14, 13, 12, 11, 8, 10, 9, 7, 6, 5, 4] }

theorem sendMTFValues_blk40_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_40 sendMTFValues_blk_40 = true := by
  decide +kernel

theorem sendMTFValues_blk40_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 40 sendMTFValues_blk_40 == some sendMTFValues_ir_40) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_41 : List (BitVec 8) :=
  [0xe8#8, 0x1b#8, 0x40#8, 0xf9#8, 0x1f#8, 0x05#8, 0x00#8, 0x31#8, 0x0b#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_41 : FnMachBlock :=
  { startOff := 984,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x30#64) },
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x20#64 } }

-- Block 41 (%0=x21, %1=x19, %2=slot1, %3=slot3, %4=x20, %5=x7, %6=x24, %7=x25, %8=x28, %9=x30, %10=x23, %11=x27, %12=slot0)
@[expose] def sendMTFValues_ir_41 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 28) [],  -- %13
      .load .X64 false true 0,  -- %14
      .pure .trunc64to32 [0],  -- %15
      .pure (.const32 0x1#32) [],  -- %16
      .pure .add32 [1, 0],  -- %17
      .pure .addFlags32 [2, 1]  -- %18
    ],
    term := .condBr (.flags .LT 0) 43 [18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6] 42 [17, 18, 16, 15, 14, 12, 11, 10, 8, 7, 6] }

theorem sendMTFValues_blk41_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_41 sendMTFValues_blk_41 = true := by
  decide +kernel

theorem sendMTFValues_blk41_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 41 sendMTFValues_blk_41 == some sendMTFValues_ir_41) = true := by
  decide +kernel

@[expose] def sendMTFValues_shard0_chunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append (List.append [([], sendMTFValues_blkBytes_0), ([], sendMTFValues_blkBytes_1), ([], sendMTFValues_blkBytes_2), ([], sendMTFValues_blkBytes_3), ([], sendMTFValues_blkBytes_4), ([], sendMTFValues_blkBytes_5), ([], sendMTFValues_blkBytes_6), ([], sendMTFValues_blkBytes_7), ([], sendMTFValues_blkBytes_8), ([], sendMTFValues_blkBytes_9)] [([], sendMTFValues_blkBytes_10), ([], sendMTFValues_blkBytes_11), ([], sendMTFValues_blkBytes_12), ([], sendMTFValues_blkBytes_13), ([], sendMTFValues_blkBytes_14), ([], sendMTFValues_blkBytes_15), ([], sendMTFValues_blkBytes_16), ([], sendMTFValues_blkBytes_17), ([], sendMTFValues_blkBytes_18), ([], sendMTFValues_blkBytes_19), ([], sendMTFValues_blkBytes_20)]) (List.append [([], sendMTFValues_blkBytes_21), ([], sendMTFValues_blkBytes_22), ([], sendMTFValues_blkBytes_23), ([], sendMTFValues_blkBytes_24), ([], sendMTFValues_blkBytes_25), ([], sendMTFValues_blkBytes_26), ([], sendMTFValues_blkBytes_27), ([], sendMTFValues_blkBytes_28), ([], sendMTFValues_blkBytes_29), ([], sendMTFValues_blkBytes_30)] [([], sendMTFValues_blkBytes_31), ([], sendMTFValues_blkBytes_32), ([], sendMTFValues_blkBytes_33), ([], sendMTFValues_blkBytes_34), ([], sendMTFValues_blkBytes_35), ([], sendMTFValues_blkBytes_36), ([], sendMTFValues_blkBytes_37), ([], sendMTFValues_blkBytes_38), ([], sendMTFValues_blkBytes_39), ([], sendMTFValues_blkBytes_40), ([], sendMTFValues_blkBytes_41)]))

@[expose] def sendMTFValues_shard0_blks : List FnMachBlock :=
  (List.append (List.append [sendMTFValues_blk_0, sendMTFValues_blk_1, sendMTFValues_blk_2, sendMTFValues_blk_3, sendMTFValues_blk_4, sendMTFValues_blk_5, sendMTFValues_blk_6, sendMTFValues_blk_7, sendMTFValues_blk_8, sendMTFValues_blk_9] [sendMTFValues_blk_10, sendMTFValues_blk_11, sendMTFValues_blk_12, sendMTFValues_blk_13, sendMTFValues_blk_14, sendMTFValues_blk_15, sendMTFValues_blk_16, sendMTFValues_blk_17, sendMTFValues_blk_18, sendMTFValues_blk_19, sendMTFValues_blk_20]) (List.append [sendMTFValues_blk_21, sendMTFValues_blk_22, sendMTFValues_blk_23, sendMTFValues_blk_24, sendMTFValues_blk_25, sendMTFValues_blk_26, sendMTFValues_blk_27, sendMTFValues_blk_28, sendMTFValues_blk_29, sendMTFValues_blk_30] [sendMTFValues_blk_31, sendMTFValues_blk_32, sendMTFValues_blk_33, sendMTFValues_blk_34, sendMTFValues_blk_35, sendMTFValues_blk_36, sendMTFValues_blk_37, sendMTFValues_blk_38, sendMTFValues_blk_39, sendMTFValues_blk_40, sendMTFValues_blk_41]))

@[expose] def sendMTFValues_shard0_irs : List BasicBlock :=
  (List.append (List.append [sendMTFValues_ir_0, sendMTFValues_ir_1, sendMTFValues_ir_2, sendMTFValues_ir_3, sendMTFValues_ir_4, sendMTFValues_ir_5, sendMTFValues_ir_6, sendMTFValues_ir_7, sendMTFValues_ir_8, sendMTFValues_ir_9] [sendMTFValues_ir_10, sendMTFValues_ir_11, sendMTFValues_ir_12, sendMTFValues_ir_13, sendMTFValues_ir_14, sendMTFValues_ir_15, sendMTFValues_ir_16, sendMTFValues_ir_17, sendMTFValues_ir_18, sendMTFValues_ir_19, sendMTFValues_ir_20]) (List.append [sendMTFValues_ir_21, sendMTFValues_ir_22, sendMTFValues_ir_23, sendMTFValues_ir_24, sendMTFValues_ir_25, sendMTFValues_ir_26, sendMTFValues_ir_27, sendMTFValues_ir_28, sendMTFValues_ir_29, sendMTFValues_ir_30] [sendMTFValues_ir_31, sendMTFValues_ir_32, sendMTFValues_ir_33, sendMTFValues_ir_34, sendMTFValues_ir_35, sendMTFValues_ir_36, sendMTFValues_ir_37, sendMTFValues_ir_38, sendMTFValues_ir_39, sendMTFValues_ir_40, sendMTFValues_ir_41]))

theorem sendMTFValues_shard0_mach :
    ListForall2 (fun (p : List (BitVec 8) × List (BitVec 8)) (b : FnMachBlock) => checkFnMachBlockBytes sendMTFValuesAtom.relocs p.2 b = true)
      sendMTFValues_shard0_chunks sendMTFValues_shard0_blks :=
  (ListForall2.append (ListForall2.append (.cons sendMTFValues_blk0_mach (.cons sendMTFValues_blk1_mach (.cons sendMTFValues_blk2_mach (.cons sendMTFValues_blk3_mach (.cons sendMTFValues_blk4_mach (.cons sendMTFValues_blk5_mach (.cons sendMTFValues_blk6_mach (.cons sendMTFValues_blk7_mach (.cons sendMTFValues_blk8_mach (.cons sendMTFValues_blk9_mach .nil)))))))))) (.cons sendMTFValues_blk10_mach (.cons sendMTFValues_blk11_mach (.cons sendMTFValues_blk12_mach (.cons sendMTFValues_blk13_mach (.cons sendMTFValues_blk14_mach (.cons sendMTFValues_blk15_mach (.cons sendMTFValues_blk16_mach (.cons sendMTFValues_blk17_mach (.cons sendMTFValues_blk18_mach (.cons sendMTFValues_blk19_mach (.cons sendMTFValues_blk20_mach .nil)))))))))))) (ListForall2.append (.cons sendMTFValues_blk21_mach (.cons sendMTFValues_blk22_mach (.cons sendMTFValues_blk23_mach (.cons sendMTFValues_blk24_mach (.cons sendMTFValues_blk25_mach (.cons sendMTFValues_blk26_mach (.cons sendMTFValues_blk27_mach (.cons sendMTFValues_blk28_mach (.cons sendMTFValues_blk29_mach (.cons sendMTFValues_blk30_mach .nil)))))))))) (.cons sendMTFValues_blk31_mach (.cons sendMTFValues_blk32_mach (.cons sendMTFValues_blk33_mach (.cons sendMTFValues_blk34_mach (.cons sendMTFValues_blk35_mach (.cons sendMTFValues_blk36_mach (.cons sendMTFValues_blk37_mach (.cons sendMTFValues_blk38_mach (.cons sendMTFValues_blk39_mach (.cons sendMTFValues_blk40_mach (.cons sendMTFValues_blk41_mach .nil)))))))))))))

theorem sendMTFValues_shard0_lift :
    ListForall2 (fun (p : FnMachBlock × Nat) (ir : BasicBlock) => (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints p.2 p.1 .sysv == some ir) = true)
      (sendMTFValues_shard0_blks.zipIdx 0) sendMTFValues_shard0_irs :=
  (ListForall2.append_zipIdx 21 (ListForall2.append_zipIdx 10 (.cons sendMTFValues_blk0_lift (.cons sendMTFValues_blk1_lift (.cons sendMTFValues_blk2_lift (.cons sendMTFValues_blk3_lift (.cons sendMTFValues_blk4_lift (.cons sendMTFValues_blk5_lift (.cons sendMTFValues_blk6_lift (.cons sendMTFValues_blk7_lift (.cons sendMTFValues_blk8_lift (.cons sendMTFValues_blk9_lift .nil)))))))))) (.cons sendMTFValues_blk10_lift (.cons sendMTFValues_blk11_lift (.cons sendMTFValues_blk12_lift (.cons sendMTFValues_blk13_lift (.cons sendMTFValues_blk14_lift (.cons sendMTFValues_blk15_lift (.cons sendMTFValues_blk16_lift (.cons sendMTFValues_blk17_lift (.cons sendMTFValues_blk18_lift (.cons sendMTFValues_blk19_lift (.cons sendMTFValues_blk20_lift .nil)))))))))))) (ListForall2.append_zipIdx 31 (.cons sendMTFValues_blk21_lift (.cons sendMTFValues_blk22_lift (.cons sendMTFValues_blk23_lift (.cons sendMTFValues_blk24_lift (.cons sendMTFValues_blk25_lift (.cons sendMTFValues_blk26_lift (.cons sendMTFValues_blk27_lift (.cons sendMTFValues_blk28_lift (.cons sendMTFValues_blk29_lift (.cons sendMTFValues_blk30_lift .nil)))))))))) (.cons sendMTFValues_blk31_lift (.cons sendMTFValues_blk32_lift (.cons sendMTFValues_blk33_lift (.cons sendMTFValues_blk34_lift (.cons sendMTFValues_blk35_lift (.cons sendMTFValues_blk36_lift (.cons sendMTFValues_blk37_lift (.cons sendMTFValues_blk38_lift (.cons sendMTFValues_blk39_lift (.cons sendMTFValues_blk40_lift (.cons sendMTFValues_blk41_lift .nil)))))))))))))

end Bzip2ProofLib.Decomp.sendMTFValues
