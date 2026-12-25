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

@[expose] def sendMTFValues_blkBytes_58 : List (BitVec 8) :=
  [0x6c#8, 0xc1#8, 0x40#8, 0x79#8, 0x4e#8, 0x79#8, 0x6c#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x79#8, 0x2c#8, 0xb8#8, 0x6b#8, 0xc5#8, 0x40#8, 0x79#8, 0x4c#8, 0x79#8, 0x6b#8, 0xb8#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x4c#8, 0x79#8, 0x2b#8, 0xb8#8]

@[expose] def sendMTFValues_blk_58 : FnMachBlock :=
  { startOff := 2000,
    insts := [
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x60#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .ldr .W32 .H16 false (.gpr 11#5) (.Offset (.gpr 11#5) 0x62#64) },
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.RegOffset (.gpr 10#5) (.gpr 11#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.RegOffset (.gpr 10#5) (.gpr 11#5) .UXTX 2) }
    ],
    term := none }

-- Block 58 (%0=x11, %1=x10, %2=x19, %3=x9, %4=x13, %5=x8, %6=x22, %7=x7, %8=x28, %9=x24, %10=x4, %11=x5, %12=x6, %13=x21, %14=x20, %15=x25, %16=x30, %17=x23, %18=x27, %19=slot1, %20=slot3, %21=slot0)
@[expose] def sendMTFValues_ir_58 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x60#64) [],  -- %22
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
      .pure (.const64 0x62#64) [],  -- %34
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
      .store .W32 0 3  -- effect
    ],
    term := .jump 59 [43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24] }

theorem sendMTFValues_blk58_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_58 sendMTFValues_blk_58 = true := by
  decide +kernel

theorem sendMTFValues_blk58_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 58 sendMTFValues_blk_58 == some sendMTFValues_ir_58) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_59 : List (BitVec 8) :=
  [0x6b#8, 0x9e#8, 0x42#8, 0xb9#8, 0x2a#8, 0x05#8, 0x00#8, 0x11#8, 0xa8#8, 0x01#8, 0x08#8, 0x0b#8, 0xd6#8, 0x06#8, 0x00#8, 0x91#8, 0x5f#8, 0x01#8, 0x0b#8, 0x6b#8, 0xea#8, 0x39#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_59 : FnMachBlock :=
  { startOff := 2032,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 19#5) 0x29c#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 10#5) (.gpr 9#5) 1#12 false },
      { inst := .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 13#5) (.gpr 8#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 22#5) (.gpr 22#5) 1#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 10#5) (.gpr 11#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GE 0x73c#64 } }

-- Block 59 (%0=x19, %1=x9, %2=x13, %3=x8, %4=x22, %5=x7, %6=x28, %7=x24, %8=x4, %9=x5, %10=x6, %11=x21, %12=x20, %13=x25, %14=x30, %15=x23, %16=x27, %17=slot1, %18=slot3, %19=slot0)
@[expose] def sendMTFValues_ir_59 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x29c#64) [],  -- %20
      .pure .add64 [20, 0],  -- %21
      .load .W32 false false 0,  -- %22
      .pure .trunc64to32 [21],  -- %23
      .pure (.const32 0x1#32) [],  -- %24
      .pure .add32 [1, 0],  -- %25
      .pure .trunc64to32 [23],  -- %26
      .pure .trunc64to32 [23],  -- %27
      .pure .add32 [1, 0],  -- %28
      .pure (.const64 0x1#64) [],  -- %29
      .pure .add64 [25, 0],  -- %30
      .pure .sub32 [5, 8],  -- %31
      .pure .subFlags32 [6, 9],  -- %32
      .pure .zext32to64 [4],  -- %33
      .pure .zext32to64 [8],  -- %34
      .pure .zext32to64 [12],  -- %35
      .pure .zext32to64 [7]  -- %36
    ],
    term := .condBr (.flags .GE 4) 88 [3, 36, 28, 27, 26, 31, 25, 24, 23, 6, 19, 18, 29, 30, 20, 17] 60 [2, 1, 31, 30, 29, 25, 24, 22, 6, 21, 20, 23, 36, 0, 28, 27, 26, 19, 18, 17] }

theorem sendMTFValues_blk59_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_59 sendMTFValues_blk_59 = true := by
  decide +kernel

theorem sendMTFValues_blk59_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 59 sendMTFValues_blk_59 == some sendMTFValues_ir_59) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_60 : List (BitVec 8) :=
  [0x49#8, 0xc5#8, 0x00#8, 0x11#8, 0x6c#8, 0x05#8, 0x00#8, 0x51#8, 0x3f#8, 0x01#8, 0x0c#8, 0x6b#8, 0x29#8, 0xb1#8, 0x8c#8, 0x1a#8, 0x2c#8, 0x01#8, 0x0a#8, 0x4b#8, 0x9f#8, 0xc5#8, 0x00#8, 0x71#8, 0xec#8, 0x13#8, 0x87#8, 0x1a#8, 0x0c#8, 0x2c#8, 0x00#8, 0x36#8]

@[expose] def sendMTFValues_blk_60 : FnMachBlock :=
  { startOff := 2056,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 10#5) 49#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 12#5) (.gpr 11#5) 1#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 9#5) (.gpr 12#5) .LSL 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 9#5) (.gpr 9#5) (.gpr 12#5) .LT },
      { inst := .addSubShift .W32 .SUB (.gpr 12#5) (.gpr 9#5) (.gpr 10#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 12#5) 49#12 false },
      { inst := .condSelect .W32 .CSEL (.gpr 12#5) (.xzr) (.gpr 7#5) .NE }
    ],
    term := some { inst := .tbz .W32 false (.gpr 12#5) 0 0x580#64 } }

-- Block 60 (%0=x10, %1=x11, %2=x7, %3=x28, %4=x24, %5=x21, %6=x20, %7=x30, %8=x22, %9=x23, %10=x27, %11=x25, %12=x19, %13=x8, %14=x4, %15=x5, %16=x6, %17=slot1, %18=slot3, %19=slot0)
@[expose] def sendMTFValues_ir_60 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [19],  -- %20
      .pure (.const32 0x31#32) [],  -- %21
      .pure .add32 [1, 0],  -- %22
      .pure .trunc64to32 [21],  -- %23
      .pure (.const32 0x1#32) [],  -- %24
      .pure .sub32 [1, 0],  -- %25
      .pure .sub32 [3, 0],  -- %26
      .pure .subFlags32 [4, 1],  -- %27
      .pure (.csel32 .LT) [5, 2, 0],  -- %28
      .pure .trunc64to32 [28],  -- %29
      .pure .sub32 [1, 0],  -- %30
      .pure (.const32 0x31#32) [],  -- %31
      .pure .sub32 [1, 0],  -- %32
      .pure .subFlags32 [2, 1],  -- %33
      .pure (.const32 0x0#32) [],  -- %34
      .pure .trunc64to32 [32],  -- %35
      .pure (.csel32 .NE) [1, 0, 2],  -- %36
      .pure .zext32to64 [0],  -- %37
      .pure .zext32to64 [9],  -- %38
      .pure .zext32to64 [2],  -- %39
      .pure .zext32to64 [3],  -- %40
      .pure .zext32to64 [12]  -- %41
    ],
    term := .condBr (.bitZero64 4 0) 67 [40, 41, 3, 38, 36, 35, 34, 33, 2, 32, 31, 30, 29, 28, 39, 37, 27, 26, 25, 24, 23, 22] 61 [38, 41, 37, 36, 34, 33, 1, 32, 31, 30, 40, 29, 0, 28, 39, 35, 24, 23, 22] }

theorem sendMTFValues_blk60_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_60 sendMTFValues_blk_60 = true := by
  decide +kernel

theorem sendMTFValues_blk60_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 60 sendMTFValues_blk_60 == some sendMTFValues_ir_60) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_61 : List (BitVec 8) :=
  [0x8d#8, 0xc7#8, 0x2a#8, 0x8b#8, 0xae#8, 0x01#8, 0x40#8, 0x79#8, 0xaf#8, 0x05#8, 0x40#8, 0x79#8, 0xb0#8, 0x09#8, 0x40#8, 0x79#8, 0xb1#8, 0x0d#8, 0x40#8, 0x79#8, 0xb2#8, 0x11#8, 0x40#8, 0x79#8, 0xa0#8, 0x15#8, 0x40#8, 0x79#8, 0x0e#8, 0x13#8, 0x0e#8, 0x8b#8, 0x0f#8, 0x13#8, 0x0f#8, 0x8b#8, 0x10#8, 0x13#8, 0x10#8, 0x8b#8, 0x11#8, 0x13#8, 0x11#8, 0x8b#8, 0x12#8, 0x13#8, 0x12#8, 0x8b#8, 0x00#8, 0x13#8, 0x00#8, 0x8b#8, 0xc1#8, 0x09#8, 0x40#8, 0x29#8, 0xe3#8, 0x11#8, 0x40#8, 0x29#8, 0xce#8, 0x09#8, 0x40#8, 0xb9#8, 0xef#8, 0x09#8, 0x40#8, 0xb9#8, 0x61#8, 0x00#8, 0x01#8, 0x0b#8, 0x82#8, 0x00#8, 0x02#8, 0x0b#8, 0xee#8, 0x01#8, 0x0e#8, 0x0b#8, 0x03#8, 0x1a#8, 0x40#8, 0x29#8, 0x25#8, 0x12#8, 0x40#8, 0x29#8, 0x10#8, 0x0a#8, 0x40#8, 0xb9#8, 0x31#8, 0x0a#8, 0x40#8, 0xb9#8, 0xcf#8, 0x00#8, 0x04#8, 0x0b#8, 0x63#8, 0x00#8, 0x05#8, 0x0b#8, 0x10#8, 0x02#8, 0x11#8, 0x0b#8, 0x4f#8, 0x00#8, 0x0f#8, 0x0b#8, 0xa2#8, 0x19#8, 0x40#8, 0x79#8, 0x21#8, 0x00#8, 0x03#8, 0x0b#8, 0x51#8, 0x0e#8, 0x40#8, 0x29#8, 0x04#8, 0x14#8, 0x40#8, 0x29#8, 0x02#8, 0x13#8, 0x02#8, 0x8b#8, 0xd0#8, 0x01#8, 0x10#8, 0x0b#8, 0x4e#8, 0x0a#8, 0x40#8, 0xb9#8, 0x12#8, 0x08#8, 0x40#8, 0xb9#8, 0x31#8, 0x02#8, 0x04#8, 0x0b#8, 0x60#8, 0x00#8, 0x05#8, 0x0b#8, 0xa5#8, 0x1d#8, 0x40#8, 0x79#8, 0x43#8, 0x10#8, 0x40#8, 0x29#8, 0xd2#8, 0x01#8, 0x12#8, 0x0b#8, 0x2e#8, 0x02#8, 0x03#8, 0x0b#8, 0x51#8, 0x08#8, 0x40#8, 0xb9#8, 0xa2#8, 0x21#8, 0x40#8, 0x79#8, 0x2e#8, 0x00#8, 0x0e#8, 0x0b#8, 0x01#8, 0x13#8, 0x05#8, 0x8b#8, 0x00#8, 0x00#8, 0x04#8, 0x0b#8, 0x51#8, 0x02#8, 0x11#8, 0x0b#8, 0x12#8, 0x13#8, 0x02#8, 0x8b#8, 0xef#8, 0x01#8, 0x00#8, 0x0b#8, 0x10#8, 0x02#8, 0x11#8, 0x0b#8, 0xb1#8, 0x25#8, 0x40#8, 0x79#8, 0xa4#8, 0x29#8, 0x40#8, 0x79#8, 0x20#8, 0x08#8, 0x40#8, 0x29#8, 0x43#8, 0x16#8, 0x40#8, 0x29#8, 0x11#8, 0x13#8, 0x11#8, 0x8b#8, 0x21#8, 0x08#8, 0x40#8, 0xb9#8, 0x52#8, 0x0a#8, 0x40#8, 0xb9#8, 0x00#8, 0x00#8, 0x03#8, 0x0b#8, 0x03#8, 0x13#8, 0x04#8, 0x8b#8, 0x42#8, 0x00#8, 0x05#8, 0x0b#8, 0x24#8, 0x16#8, 0x40#8, 0x29#8, 0x32#8, 0x00#8, 0x12#8, 0x0b#8, 0x31#8, 0x0a#8, 0x40#8, 0xb9#8]

@[expose] def sendMTFValues_blk_61 : FnMachBlock :=
  { startOff := 2088,
    insts := [
      { inst := .addSubExt .W64 .ADD (.gpr 13#5) (.gpr 28#5) (.gpr 10#5) .SXTW 1 },
      { inst := .ldr .W32 .H16 false (.gpr 14#5) (.Offset (.gpr 13#5) 0x0#64) },
      { inst := .ldr .W32 .H16 false (.gpr 15#5) (.Offset (.gpr 13#5) 0x2#64) },
      { inst := .ldr .W32 .H16 false (.gpr 16#5) (.Offset (.gpr 13#5) 0x4#64) },
      { inst := .ldr .W32 .H16 false (.gpr 17#5) (.Offset (.gpr 13#5) 0x6#64) },
      { inst := .ldr .W32 .H16 false (.gpr 18#5) (.Offset (.gpr 13#5) 0x8#64) },
      { inst := .ldr .W32 .H16 false (.gpr 0#5) (.Offset (.gpr 13#5) 0xa#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 14#5) (.gpr 24#5) (.gpr 14#5) .LSL 4 },
      { inst := .addSubShift .W64 .ADD (.gpr 15#5) (.gpr 24#5) (.gpr 15#5) .LSL 4 },
      { inst := .addSubShift .W64 .ADD (.gpr 16#5) (.gpr 24#5) (.gpr 16#5) .LSL 4 },
      { inst := .addSubShift .W64 .ADD (.gpr 17#5) (.gpr 24#5) (.gpr 17#5) .LSL 4 },
      { inst := .addSubShift .W64 .ADD (.gpr 18#5) (.gpr 24#5) (.gpr 18#5) .LSL 4 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 24#5) (.gpr 0#5) .LSL 4 },
      { inst := .ldp .W32 false (.gpr 1#5) (.gpr 2#5) (.Offset (.gpr 14#5) 0x0#64) },
      { inst := .ldp .W32 false (.gpr 3#5) (.gpr 4#5) (.Offset (.gpr 15#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.Offset (.gpr 14#5) 0x8#64) },
      { inst := .ldr .W32 .W32 false (.gpr 15#5) (.Offset (.gpr 15#5) 0x8#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 1#5) (.gpr 3#5) (.gpr 1#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 2#5) (.gpr 4#5) (.gpr 2#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 14#5) (.gpr 15#5) (.gpr 14#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 3#5) (.gpr 6#5) (.Offset (.gpr 16#5) 0x0#64) },
      { inst := .ldp .W32 false (.gpr 5#5) (.gpr 4#5) (.Offset (.gpr 17#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 16#5) (.Offset (.gpr 16#5) 0x8#64) },
      { inst := .ldr .W32 .W32 false (.gpr 17#5) (.Offset (.gpr 17#5) 0x8#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 15#5) (.gpr 6#5) (.gpr 4#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 3#5) (.gpr 3#5) (.gpr 5#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 16#5) (.gpr 16#5) (.gpr 17#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 15#5) (.gpr 2#5) (.gpr 15#5) .LSL 0 },
      { inst := .ldr .W32 .H16 false (.gpr 2#5) (.Offset (.gpr 13#5) 0xc#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 1#5) (.gpr 1#5) (.gpr 3#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 17#5) (.gpr 3#5) (.Offset (.gpr 18#5) 0x0#64) },
      { inst := .ldp .W32 false (.gpr 4#5) (.gpr 5#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 2#5) (.gpr 24#5) (.gpr 2#5) .LSL 4 },
      { inst := .addSubShift .W32 .ADD (.gpr 16#5) (.gpr 14#5) (.gpr 16#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.Offset (.gpr 18#5) 0x8#64) },
      { inst := .ldr .W32 .W32 false (.gpr 18#5) (.Offset (.gpr 0#5) 0x8#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 4#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 0#5) (.gpr 3#5) (.gpr 5#5) .LSL 0 },
      { inst := .ldr .W32 .H16 false (.gpr 5#5) (.Offset (.gpr 13#5) 0xe#64) },
      { inst := .ldp .W32 false (.gpr 3#5) (.gpr 4#5) (.Offset (.gpr 2#5) 0x0#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 18#5) (.gpr 14#5) (.gpr 18#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 14#5) (.gpr 17#5) (.gpr 3#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 17#5) (.Offset (.gpr 2#5) 0x8#64) },
      { inst := .ldr .W32 .H16 false (.gpr 2#5) (.Offset (.gpr 13#5) 0x10#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 14#5) (.gpr 1#5) (.gpr 14#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 1#5) (.gpr 24#5) (.gpr 5#5) .LSL 4 },
      { inst := .addSubShift .W32 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 4#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 18#5) (.gpr 17#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 18#5) (.gpr 24#5) (.gpr 2#5) .LSL 4 },
      { inst := .addSubShift .W32 .ADD (.gpr 15#5) (.gpr 15#5) (.gpr 0#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 16#5) (.gpr 16#5) (.gpr 17#5) .LSL 0 },
      { inst := .ldr .W32 .H16 false (.gpr 17#5) (.Offset (.gpr 13#5) 0x12#64) },
      { inst := .ldr .W32 .H16 false (.gpr 4#5) (.Offset (.gpr 13#5) 0x14#64) },
      { inst := .ldp .W32 false (.gpr 0#5) (.gpr 2#5) (.Offset (.gpr 1#5) 0x0#64) },
      { inst := .ldp .W32 false (.gpr 3#5) (.gpr 5#5) (.Offset (.gpr 18#5) 0x0#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 17#5) (.gpr 24#5) (.gpr 17#5) .LSL 4 },
      { inst := .ldr .W32 .W32 false (.gpr 1#5) (.Offset (.gpr 1#5) 0x8#64) },
      { inst := .ldr .W32 .W32 false (.gpr 18#5) (.Offset (.gpr 18#5) 0x8#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 3#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 3#5) (.gpr 24#5) (.gpr 4#5) .LSL 4 },
      { inst := .addSubShift .W32 .ADD (.gpr 2#5) (.gpr 2#5) (.gpr 5#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 4#5) (.gpr 5#5) (.Offset (.gpr 17#5) 0x0#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 18#5) (.gpr 1#5) (.gpr 18#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 17#5) (.Offset (.gpr 17#5) 0x8#64) }
    ],
    term := none }

-- Block 61 (%0=x28, %1=x10, %2=x24, %3=x21, %4=x30, %5=x22, %6=x12, %7=x23, %8=x27, %9=x25, %10=x11, %11=x19, %12=x9, %13=x8, %14=x7, %15=x20, %16=slot1, %17=slot3, %18=slot0)
@[expose] def sendMTFValues_ir_61 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [17],  -- %19
      .pure .sext32to64 [0],  -- %20
      .pure (.shl64Imm 1) [0],  -- %21
      .pure .add64 [21, 0],  -- %22
      .load .H16 false false 0,  -- %23
      .pure (.const64 0x2#64) [],  -- %24
      .pure .add64 [2, 0],  -- %25
      .load .H16 false false 0,  -- %26
      .pure (.const64 0x4#64) [],  -- %27
      .pure .add64 [5, 0],  -- %28
      .load .H16 false false 0,  -- %29
      .pure (.const64 0x6#64) [],  -- %30
      .pure .add64 [8, 0],  -- %31
      .load .H16 false false 0,  -- %32
      .pure (.const64 0x8#64) [],  -- %33
      .pure .add64 [11, 0],  -- %34
      .load .H16 false false 0,  -- %35
      .pure (.const64 0xa#64) [],  -- %36
      .pure .add64 [14, 0],  -- %37
      .load .H16 false false 0,  -- %38
      .pure .zext32to64 [15],  -- %39
      .pure (.shl64Imm 4) [0],  -- %40
      .pure .add64 [38, 0],  -- %41
      .pure .zext32to64 [15],  -- %42
      .pure (.shl64Imm 4) [0],  -- %43
      .pure .add64 [41, 0],  -- %44
      .pure .zext32to64 [15],  -- %45
      .pure (.shl64Imm 4) [0],  -- %46
      .pure .add64 [44, 0],  -- %47
      .pure .zext32to64 [15],  -- %48
      .pure (.shl64Imm 4) [0],  -- %49
      .pure .add64 [47, 0],  -- %50
      .pure .zext32to64 [15],  -- %51
      .pure (.shl64Imm 4) [0],  -- %52
      .pure .add64 [50, 0],  -- %53
      .pure .zext32to64 [15],  -- %54
      .pure (.shl64Imm 4) [0],  -- %55
      .pure .add64 [53, 0],  -- %56
      .load .X64 false true 15,  -- %57
      .pure .trunc64to32 [0],  -- %58
      .pure (.lsr64Imm 32) [1],  -- %59
      .pure .trunc64to32 [0],  -- %60
      .load .X64 false true 16,  -- %61
      .pure .trunc64to32 [0],  -- %62
      .pure (.lsr64Imm 32) [1],  -- %63
      .pure .trunc64to32 [0],  -- %64
      .pure (.const64 0x8#64) [],  -- %65
      .pure .add64 [24, 0],  -- %66
      .load .W32 false false 0,  -- %67
      .pure (.const64 0x8#64) [],  -- %68
      .pure .add64 [24, 0],  -- %69
      .load .W32 false false 0,  -- %70
      .pure .add32 [8, 12],  -- %71
      .pure .add32 [7, 11],  -- %72
      .pure .add32 [2, 5],  -- %73
      .load .X64 false true 26,  -- %74
      .pure .trunc64to32 [0],  -- %75
      .pure (.lsr64Imm 32) [1],  -- %76
      .pure .trunc64to32 [0],  -- %77
      .load .X64 false true 27,  -- %78
      .pure .trunc64to32 [0],  -- %79
      .pure (.lsr64Imm 32) [1],  -- %80
      .pure .trunc64to32 [0],  -- %81
      .pure (.const64 0x8#64) [],  -- %82
      .pure .add64 [35, 0],  -- %83
      .load .W32 false false 0,  -- %84
      .pure (.const64 0x8#64) [],  -- %85
      .pure .add64 [35, 0],  -- %86
      .load .W32 false false 0,  -- %87
      .pure .add32 [10, 6],  -- %88
      .pure .add32 [13, 9],  -- %89
      .pure .add32 [5, 2],  -- %90
      .pure .add32 [18, 2],  -- %91
      .pure (.const64 0xc#64) [],  -- %92
      .pure .add64 [70, 0],  -- %93
      .load .H16 false false 0,  -- %94
      .pure .add32 [23, 5],  -- %95
      .load .X64 false true 42,  -- %96
      .pure .trunc64to32 [0],  -- %97
      .pure (.lsr64Imm 32) [1],  -- %98
      .pure .trunc64to32 [0],  -- %99
      .load .X64 false true 43,  -- %100
      .pure .trunc64to32 [0],  -- %101
      .pure (.lsr64Imm 32) [1],  -- %102
      .pure .trunc64to32 [0],  -- %103
      .pure .zext32to64 [9],  -- %104
      .pure (.shl64Imm 4) [0],  -- %105
      .pure .add64 [103, 0],  -- %106
      .pure .add32 [33, 16],  -- %107
      .pure (.const64 0x8#64) [],  -- %108
      .pure .add64 [55, 0],  -- %109
      .load .W32 false false 0,  -- %110
      .pure (.const64 0x8#64) [],  -- %111
      .pure .add64 [55, 0],  -- %112
      .load .W32 false false 0,  -- %113
      .pure .add32 [16, 12],  -- %114
      .pure .add32 [15, 11],  -- %115
      .pure (.const64 0xe#64) [],  -- %116
      .pure .add64 [94, 0],  -- %117
      .load .H16 false false 0,  -- %118
      .load .X64 false true 12,  -- %119
      .pure .trunc64to32 [0],  -- %120
      .pure (.lsr64Imm 32) [1],  -- %121
      .pure .trunc64to32 [0],  -- %122
      .pure .add32 [12, 9],  -- %123
      .pure .add32 [9, 3],  -- %124
      .pure (.const64 0x8#64) [],  -- %125
      .pure .add64 [19, 0],  -- %126
      .load .W32 false false 0,  -- %127
      .pure (.const64 0x10#64) [],  -- %128
      .pure .add64 [106, 0],  -- %129
      .load .H16 false false 0,  -- %130
      .pure .add32 [35, 6],  -- %131
      .pure .zext32to64 [13],  -- %132
      .pure (.shl64Imm 4) [0],  -- %133
      .pure .add64 [131, 0],  -- %134
      .pure .add32 [19, 12],  -- %135
      .pure .add32 [12, 8],  -- %136
      .pure .zext32to64 [6],  -- %137
      .pure (.shl64Imm 4) [0],  -- %138
      .pure .add64 [136, 0],  -- %139
      .pure .add32 [48, 4],  -- %140
      .pure .add32 [33, 4],  -- %141
      .pure (.const64 0x12#64) [],  -- %142
      .pure .add64 [120, 0],  -- %143
      .load .H16 false false 0,  -- %144
      .pure (.const64 0x14#64) [],  -- %145
      .pure .add64 [123, 0],  -- %146
      .load .H16 false false 0,  -- %147
      .load .X64 false true 13,  -- %148
      .pure .trunc64to32 [0],  -- %149
      .pure (.lsr64Imm 32) [1],  -- %150
      .pure .trunc64to32 [0],  -- %151
      .load .X64 false true 12,  -- %152
      .pure .trunc64to32 [0],  -- %153
      .pure (.lsr64Imm 32) [1],  -- %154
      .pure .trunc64to32 [0],  -- %155
      .pure .zext32to64 [11],  -- %156
      .pure (.shl64Imm 4) [0],  -- %157
      .pure .add64 [155, 0],  -- %158
      .pure (.const64 0x8#64) [],  -- %159
      .pure .add64 [25, 0],  -- %160
      .load .W32 false false 0,  -- %161
      .pure (.const64 0x8#64) [],  -- %162
      .pure .add64 [23, 0],  -- %163
      .load .W32 false false 0,  -- %164
      .pure .add32 [15, 11],  -- %165
      .pure .zext32to64 [18],  -- %166
      .pure (.shl64Imm 4) [0],  -- %167
      .pure .add64 [165, 0],  -- %168
      .pure .add32 [17, 13],  -- %169
      .load .X64 false true 11,  -- %170
      .pure .trunc64to32 [0],  -- %171
      .pure (.lsr64Imm 32) [1],  -- %172
      .pure .trunc64to32 [0],  -- %173
      .pure .add32 [12, 9],  -- %174
      .pure (.const64 0x8#64) [],  -- %175
      .pure .add64 [17, 0],  -- %176
      .load .W32 false false 0,  -- %177
      .pure .zext32to64 [12],  -- %178
      .pure .zext32to64 [7],  -- %179
      .pure .zext32to64 [10],  -- %180
      .pure .zext32to64 [7],  -- %181
      .pure .zext32to64 [7],  -- %182
      .pure .zext32to64 [5],  -- %183
      .pure .zext32to64 [52],  -- %184
      .pure .zext32to64 [44],  -- %185
      .pure .zext32to64 [44]  -- %186
    ],
    term := .jump 62 [8, 7, 6, 5, 4, 3, 18, 164, 2, 184, 1, 0, 183, 182, 181, 180, 179, 186, 185, 178, 177, 176, 175, 174, 173, 172, 171, 170, 169, 168] }

theorem sendMTFValues_blk61_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_61 sendMTFValues_blk_61 = true := by
  decide +kernel

theorem sendMTFValues_blk61_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 61 sendMTFValues_blk_61 == some sendMTFValues_ir_61) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_62 : List (BitVec 8) :=
  [0x00#8, 0x00#8, 0x04#8, 0x0b#8, 0x42#8, 0x00#8, 0x05#8, 0x0b#8, 0x51#8, 0x02#8, 0x11#8, 0x0b#8, 0x61#8, 0x10#8, 0x40#8, 0x29#8, 0xa5#8, 0x39#8, 0x40#8, 0x79#8, 0x12#8, 0x00#8, 0x01#8, 0x0b#8, 0xa0#8, 0x2d#8, 0x40#8, 0x79#8, 0x41#8, 0x00#8, 0x04#8, 0x0b#8, 0x62#8, 0x08#8, 0x40#8, 0xb9#8, 0xa3#8, 0x31#8, 0x40#8, 0x79#8, 0xce#8, 0x01#8, 0x12#8, 0x0b#8, 0x12#8, 0x13#8, 0x00#8, 0x8b#8, 0xef#8, 0x01#8, 0x01#8, 0x0b#8, 0xa1#8, 0x35#8, 0x40#8, 0x79#8, 0x00#8, 0x13#8, 0x03#8, 0x8b#8, 0x31#8, 0x02#8, 0x02#8, 0x0b#8, 0x10#8, 0x02#8, 0x11#8, 0x0b#8, 0x01#8, 0x13#8, 0x01#8, 0x8b#8, 0x51#8, 0x0a#8, 0x40#8, 0x29#8, 0x03#8, 0x10#8, 0x40#8, 0x29#8, 0x52#8, 0x0a#8, 0x40#8, 0xb9#8, 0x00#8, 0x08#8, 0x40#8, 0xb9#8, 0x31#8, 0x02#8, 0x03#8, 0x0b#8, 0x52#8, 0x02#8, 0x00#8, 0x0b#8, 0x00#8, 0x13#8, 0x05#8, 0x8b#8, 0x23#8, 0x14#8, 0x40#8, 0x29#8, 0x42#8, 0x00#8, 0x04#8, 0x0b#8, 0xa4#8, 0x3d#8, 0x40#8, 0x79#8, 0x21#8, 0x08#8, 0x40#8, 0xb9#8, 0x31#8, 0x02#8, 0x03#8, 0x0b#8, 0x04#8, 0x13#8, 0x04#8, 0x8b#8, 0x42#8, 0x00#8, 0x05#8, 0x0b#8, 0x03#8, 0x18#8, 0x40#8, 0x29#8, 0x00#8, 0x08#8, 0x40#8, 0xb9#8, 0x52#8, 0x02#8, 0x01#8, 0x0b#8, 0xa5#8, 0x4d#8, 0x40#8, 0x79#8, 0x41#8, 0x00#8, 0x06#8, 0x0b#8, 0x52#8, 0x02#8, 0x00#8, 0x0b#8, 0x31#8, 0x02#8, 0x03#8, 0x0b#8, 0x82#8, 0x00#8, 0x40#8, 0x29#8, 0xa3#8, 0x41#8, 0x40#8, 0x79#8, 0x05#8, 0x13#8, 0x05#8, 0x8b#8, 0x31#8, 0x02#8, 0x02#8, 0x0b#8, 0x82#8, 0x08#8, 0x40#8, 0xb9#8, 0xa4#8, 0x45#8, 0x40#8, 0x79#8, 0xce#8, 0x01#8, 0x11#8, 0x0b#8, 0x31#8, 0x00#8, 0x00#8, 0x0b#8, 0x00#8, 0x13#8, 0x03#8, 0x8b#8, 0xef#8, 0x01#8, 0x11#8, 0x0b#8, 0x51#8, 0x02#8, 0x02#8, 0x0b#8, 0x12#8, 0x13#8, 0x04#8, 0x8b#8, 0x10#8, 0x02#8, 0x11#8, 0x0b#8, 0xb1#8, 0x49#8, 0x40#8, 0x79#8, 0x01#8, 0x08#8, 0x40#8, 0x29#8, 0x43#8, 0x12#8, 0x40#8, 0x29#8, 0x11#8, 0x13#8, 0x11#8, 0x8b#8, 0x00#8, 0x08#8, 0x40#8, 0xb9#8, 0x52#8, 0x0a#8, 0x40#8, 0xb9#8, 0x21#8, 0x00#8, 0x03#8, 0x0b#8, 0x42#8, 0x00#8, 0x04#8, 0x0b#8, 0x12#8, 0x00#8, 0x12#8, 0x0b#8, 0x23#8, 0x12#8, 0x40#8, 0x29#8, 0x31#8, 0x0a#8, 0x40#8, 0xb9#8, 0xa0#8, 0x51#8, 0x40#8, 0x79#8]

@[expose] def sendMTFValues_blk_62 : FnMachBlock :=
  { startOff := 2344,
    insts := [
      { inst := .addSubShift .W32 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 4#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 2#5) (.gpr 2#5) (.gpr 5#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 18#5) (.gpr 17#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 1#5) (.gpr 4#5) (.Offset (.gpr 3#5) 0x0#64) },
      { inst := .ldr .W32 .H16 false (.gpr 5#5) (.Offset (.gpr 13#5) 0x1c#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 18#5) (.gpr 0#5) (.gpr 1#5) .LSL 0 },
      { inst := .ldr .W32 .H16 false (.gpr 0#5) (.Offset (.gpr 13#5) 0x16#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 1#5) (.gpr 2#5) (.gpr 4#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.Offset (.gpr 3#5) 0x8#64) },
      { inst := .ldr .W32 .H16 false (.gpr 3#5) (.Offset (.gpr 13#5) 0x18#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 14#5) (.gpr 14#5) (.gpr 18#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 18#5) (.gpr 24#5) (.gpr 0#5) .LSL 4 },
      { inst := .addSubShift .W32 .ADD (.gpr 15#5) (.gpr 15#5) (.gpr 1#5) .LSL 0 },
      { inst := .ldr .W32 .H16 false (.gpr 1#5) (.Offset (.gpr 13#5) 0x1a#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 24#5) (.gpr 3#5) .LSL 4 },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 2#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 16#5) (.gpr 16#5) (.gpr 17#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 1#5) (.gpr 24#5) (.gpr 1#5) .LSL 4 },
      { inst := .ldp .W32 false (.gpr 17#5) (.gpr 2#5) (.Offset (.gpr 18#5) 0x0#64) },
      { inst := .ldp .W32 false (.gpr 3#5) (.gpr 4#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 18#5) (.Offset (.gpr 18#5) 0x8#64) },
      { inst := .ldr .W32 .W32 false (.gpr 0#5) (.Offset (.gpr 0#5) 0x8#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 3#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 18#5) (.gpr 18#5) (.gpr 0#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 24#5) (.gpr 5#5) .LSL 4 },
      { inst := .ldp .W32 false (.gpr 3#5) (.gpr 5#5) (.Offset (.gpr 1#5) 0x0#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 2#5) (.gpr 2#5) (.gpr 4#5) .LSL 0 },
      { inst := .ldr .W32 .H16 false (.gpr 4#5) (.Offset (.gpr 13#5) 0x1e#64) },
      { inst := .ldr .W32 .W32 false (.gpr 1#5) (.Offset (.gpr 1#5) 0x8#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 3#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 4#5) (.gpr 24#5) (.gpr 4#5) .LSL 4 },
      { inst := .addSubShift .W32 .ADD (.gpr 2#5) (.gpr 2#5) (.gpr 5#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 3#5) (.gpr 6#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 0#5) (.Offset (.gpr 0#5) 0x8#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 18#5) (.gpr 18#5) (.gpr 1#5) .LSL 0 },
      { inst := .ldr .W32 .H16 false (.gpr 5#5) (.Offset (.gpr 13#5) 0x26#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 1#5) (.gpr 2#5) (.gpr 6#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 18#5) (.gpr 18#5) (.gpr 0#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 3#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 2#5) (.gpr 0#5) (.Offset (.gpr 4#5) 0x0#64) },
      { inst := .ldr .W32 .H16 false (.gpr 3#5) (.Offset (.gpr 13#5) 0x20#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 5#5) (.gpr 24#5) (.gpr 5#5) .LSL 4 },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 2#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.Offset (.gpr 4#5) 0x8#64) },
      { inst := .ldr .W32 .H16 false (.gpr 4#5) (.Offset (.gpr 13#5) 0x22#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 14#5) (.gpr 14#5) (.gpr 17#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 1#5) (.gpr 0#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 24#5) (.gpr 3#5) .LSL 4 },
      { inst := .addSubShift .W32 .ADD (.gpr 15#5) (.gpr 15#5) (.gpr 17#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 18#5) (.gpr 2#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 18#5) (.gpr 24#5) (.gpr 4#5) .LSL 4 },
      { inst := .addSubShift .W32 .ADD (.gpr 16#5) (.gpr 16#5) (.gpr 17#5) .LSL 0 },
      { inst := .ldr .W32 .H16 false (.gpr 17#5) (.Offset (.gpr 13#5) 0x24#64) },
      { inst := .ldp .W32 false (.gpr 1#5) (.gpr 2#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .ldp .W32 false (.gpr 3#5) (.gpr 4#5) (.Offset (.gpr 18#5) 0x0#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 17#5) (.gpr 24#5) (.gpr 17#5) .LSL 4 },
      { inst := .ldr .W32 .W32 false (.gpr 0#5) (.Offset (.gpr 0#5) 0x8#64) },
      { inst := .ldr .W32 .W32 false (.gpr 18#5) (.Offset (.gpr 18#5) 0x8#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 1#5) (.gpr 1#5) (.gpr 3#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 2#5) (.gpr 2#5) (.gpr 4#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 18#5) (.gpr 0#5) (.gpr 18#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 3#5) (.gpr 4#5) (.Offset (.gpr 17#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 17#5) (.Offset (.gpr 17#5) 0x8#64) },
      { inst := .ldr .W32 .H16 false (.gpr 0#5) (.Offset (.gpr 13#5) 0x28#64) }
    ],
    term := none }

-- Block 62 (%0=x0, %1=x4, %2=x2, %3=x5, %4=x18, %5=x17, %6=x3, %7=x13, %8=x14, %9=x24, %10=x15, %11=x16, %12=x21, %13=x30, %14=x22, %15=x12, %16=x23, %17=x28, %18=x10, %19=x27, %20=x25, %21=x11, %22=x19, %23=x9, %24=x8, %25=x7, %26=x20, %27=slot1, %28=slot3, %29=slot0)
@[expose] def sendMTFValues_ir_62 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [29],  -- %30
      .pure .trunc64to32 [29],  -- %31
      .pure .add32 [1, 0],  -- %32
      .pure .trunc64to32 [30],  -- %33
      .pure .trunc64to32 [30],  -- %34
      .pure .add32 [1, 0],  -- %35
      .pure .trunc64to32 [31],  -- %36
      .pure .trunc64to32 [31],  -- %37
      .pure .add32 [1, 0],  -- %38
      .load .X64 false true 32,  -- %39
      .pure .trunc64to32 [0],  -- %40
      .pure (.lsr64Imm 32) [1],  -- %41
      .pure .trunc64to32 [0],  -- %42
      .pure (.const64 0x1c#64) [],  -- %43
      .pure .add64 [36, 0],  -- %44
      .load .H16 false false 0,  -- %45
      .pure .add32 [13, 5],  -- %46
      .pure (.const64 0x16#64) [],  -- %47
      .pure .add64 [40, 0],  -- %48
      .load .H16 false false 0,  -- %49
      .pure .add32 [14, 7],  -- %50
      .pure (.const64 0x8#64) [],  -- %51
      .pure .add64 [45, 0],  -- %52
      .load .W32 false false 0,  -- %53
      .pure (.const64 0x18#64) [],  -- %54
      .pure .add64 [47, 0],  -- %55
      .load .H16 false false 0,  -- %56
      .pure .trunc64to32 [48],  -- %57
      .pure .add32 [0, 11],  -- %58
      .pure .zext32to64 [9],  -- %59
      .pure (.shl64Imm 4) [0],  -- %60
      .pure .add64 [51, 0],  -- %61
      .pure .trunc64to32 [51],  -- %62
      .pure .add32 [0, 12],  -- %63
      .pure (.const64 0x1a#64) [],  -- %64
      .pure .add64 [57, 0],  -- %65
      .load .H16 false false 0,  -- %66
      .pure .zext32to64 [10],  -- %67
      .pure (.shl64Imm 4) [0],  -- %68
      .pure .add64 [59, 0],  -- %69
      .pure .add32 [31, 16],  -- %70
      .pure .trunc64to32 [59],  -- %71
      .pure .add32 [0, 1],  -- %72
      .pure .zext32to64 [6],  -- %73
      .pure (.shl64Imm 4) [0],  -- %74
      .pure .add64 [65, 0],  -- %75
      .load .X64 false true 14,  -- %76
      .pure .trunc64to32 [0],  -- %77
      .pure (.lsr64Imm 32) [1],  -- %78
      .pure .trunc64to32 [0],  -- %79
      .load .X64 false true 10,  -- %80
      .pure .trunc64to32 [0],  -- %81
      .pure (.lsr64Imm 32) [1],  -- %82
      .pure .trunc64to32 [0],  -- %83
      .pure (.const64 0x8#64) [],  -- %84
      .pure .add64 [23, 0],  -- %85
      .load .W32 false false 0,  -- %86
      .pure (.const64 0x8#64) [],  -- %87
      .pure .add64 [18, 0],  -- %88
      .load .W32 false false 0,  -- %89
      .pure .add32 [12, 8],  -- %90
      .pure .add32 [4, 1],  -- %91
      .pure .zext32to64 [46],  -- %92
      .pure (.shl64Imm 4) [0],  -- %93
      .pure .add64 [84, 0],  -- %94
      .load .X64 false true 19,  -- %95
      .pure .trunc64to32 [0],  -- %96
      .pure (.lsr64Imm 32) [1],  -- %97
      .pure .trunc64to32 [0],  -- %98
      .pure .add32 [19, 15],  -- %99
      .pure (.const64 0x1e#64) [],  -- %100
      .pure .add64 [93, 0],  -- %101
      .load .H16 false false 0,  -- %102
      .pure (.const64 0x8#64) [],  -- %103
      .pure .add64 [28, 0],  -- %104
      .load .W32 false false 0,  -- %105
      .pure .add32 [15, 9],  -- %106
      .pure .zext32to64 [4],  -- %107
      .pure (.shl64Imm 4) [0],  -- %108
      .pure .add64 [99, 0],  -- %109
      .pure .add32 [10, 11],  -- %110
      .load .X64 false true 16,  -- %111
      .pure .trunc64to32 [0],  -- %112
      .pure (.lsr64Imm 32) [1],  -- %113
      .pure .trunc64to32 [0],  -- %114
      .pure (.const64 0x8#64) [],  -- %115
      .pure .add64 [21, 0],  -- %116
      .load .W32 false false 0,  -- %117
      .pure .add32 [26, 12],  -- %118
      .pure (.const64 0x26#64) [],  -- %119
      .pure .add64 [112, 0],  -- %120
      .load .H16 false false 0,  -- %121
      .pure .add32 [11, 7],  -- %122
      .pure .add32 [4, 5],  -- %123
      .pure .add32 [17, 11],  -- %124
      .load .X64 false true 15,  -- %125
      .pure .trunc64to32 [0],  -- %126
      .pure (.lsr64Imm 32) [1],  -- %127
      .pure .trunc64to32 [0],  -- %128
      .pure (.const64 0x20#64) [],  -- %129
      .pure .add64 [122, 0],  -- %130
      .load .H16 false false 0,  -- %131
      .pure .zext32to64 [10],  -- %132
      .pure (.shl64Imm 4) [0],  -- %133
      .pure .add64 [124, 0],  -- %134
      .pure .add32 [10, 8],  -- %135
      .pure (.const64 0x8#64) [],  -- %136
      .pure .add64 [27, 0],  -- %137
      .load .W32 false false 0,  -- %138
      .pure (.const64 0x22#64) [],  -- %139
      .pure .add64 [132, 0],  -- %140
      .load .H16 false false 0,  -- %141
      .pure .add32 [83, 6],  -- %142
      .pure .add32 [20, 14],  -- %143
      .pure .zext32to64 [12],  -- %144
      .pure (.shl64Imm 4) [0],  -- %145
      .pure .add64 [136, 0],  -- %146
      .pure .add32 [83, 3],  -- %147
      .pure .add32 [24, 9],  -- %148
      .pure .zext32to64 [7],  -- %149
      .pure (.shl64Imm 4) [0],  -- %150
      .pure .add64 [141, 0],  -- %151
      .pure .add32 [79, 3],  -- %152
      .pure (.const64 0x24#64) [],  -- %153
      .pure .add64 [146, 0],  -- %154
      .load .H16 false false 0,  -- %155
      .load .X64 false true 9,  -- %156
      .pure .trunc64to32 [0],  -- %157
      .pure (.lsr64Imm 32) [1],  -- %158
      .pure .trunc64to32 [0],  -- %159
      .load .X64 false true 8,  -- %160
      .pure .trunc64to32 [0],  -- %161
      .pure (.lsr64Imm 32) [1],  -- %162
      .pure .trunc64to32 [0],  -- %163
      .pure .zext32to64 [8],  -- %164
      .pure (.shl64Imm 4) [0],  -- %165
      .pure .add64 [156, 0],  -- %166
      .pure (.const64 0x8#64) [],  -- %167
      .pure .add64 [21, 0],  -- %168
      .load .W32 false false 0,  -- %169
      .pure (.const64 0x8#64) [],  -- %170
      .pure .add64 [19, 0],  -- %171
      .load .W32 false false 0,  -- %172
      .pure .add32 [15, 11],  -- %173
      .pure .add32 [14, 10],  -- %174
      .pure .add32 [5, 2],  -- %175
      .load .X64 false true 9,  -- %176
      .pure .trunc64to32 [0],  -- %177
      .pure (.lsr64Imm 32) [1],  -- %178
      .pure .trunc64to32 [0],  -- %179
      .pure (.const64 0x8#64) [],  -- %180
      .pure .add64 [14, 0],  -- %181
      .load .W32 false false 0,  -- %182
      .pure (.const64 0x28#64) [],  -- %183
      .pure .add64 [176, 0],  -- %184
      .load .H16 false false 0,  -- %185
      .pure .zext32to64 [12],  -- %186
      .pure .zext32to64 [9],  -- %187
      .pure .zext32to64 [13],  -- %188
      .pure .zext32to64 [9],  -- %189
      .pure .zext32to64 [14],  -- %190
      .pure .zext32to64 [8],  -- %191
      .pure .zext32to64 [6],  -- %192
      .pure .zext32to64 [50],  -- %193
      .pure .zext32to64 [46],  -- %194
      .pure .zext32to64 [42]  -- %195
    ],
    term := .jump 63 [9, 8, 7, 6, 5, 4, 61, 186, 3, 188, 2, 1, 0, 183, 182, 181, 180, 179, 178, 177, 176, 175, 174, 173, 172, 171, 170, 169, 168, 167, 166] }

theorem sendMTFValues_blk62_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_62 sendMTFValues_blk_62 = true := by
  decide +kernel

theorem sendMTFValues_blk62_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 62 sendMTFValues_blk_62 == some sendMTFValues_ir_62) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_63 : List (BitVec 8) :=
  [0x21#8, 0x00#8, 0x03#8, 0x0b#8, 0x42#8, 0x00#8, 0x04#8, 0x0b#8, 0x51#8, 0x02#8, 0x11#8, 0x0b#8, 0xa3#8, 0x10#8, 0x40#8, 0x29#8, 0x12#8, 0x13#8, 0x00#8, 0x8b#8, 0xa0#8, 0x55#8, 0x40#8, 0x79#8, 0x21#8, 0x00#8, 0x03#8, 0x0b#8, 0xa3#8, 0x08#8, 0x40#8, 0xb9#8, 0x00#8, 0x13#8, 0x00#8, 0x8b#8, 0x45#8, 0x1a#8, 0x40#8, 0x29#8, 0x52#8, 0x0a#8, 0x40#8, 0xb9#8, 0x31#8, 0x02#8, 0x03#8, 0x0b#8, 0x42#8, 0x00#8, 0x04#8, 0x0b#8, 0xa4#8, 0x59#8, 0x40#8, 0x79#8, 0x31#8, 0x02#8, 0x12#8, 0x0b#8, 0x21#8, 0x00#8, 0x05#8, 0x0b#8, 0x42#8, 0x00#8, 0x06#8, 0x0b#8, 0x03#8, 0x48#8, 0x40#8, 0x29#8, 0x00#8, 0x08#8, 0x40#8, 0xb9#8, 0xa5#8, 0x65#8, 0x40#8, 0x79#8, 0x21#8, 0x00#8, 0x03#8, 0x0b#8, 0xa3#8, 0x5d#8, 0x40#8, 0x79#8, 0x52#8, 0x00#8, 0x12#8, 0x0b#8, 0xce#8, 0x01#8, 0x01#8, 0x0b#8, 0x01#8, 0x13#8, 0x04#8, 0x8b#8, 0xef#8, 0x01#8, 0x12#8, 0x0b#8, 0x31#8, 0x02#8, 0x00#8, 0x0b#8, 0x12#8, 0x13#8, 0x03#8, 0x8b#8, 0x05#8, 0x13#8, 0x05#8, 0x8b#8, 0x10#8, 0x02#8, 0x11#8, 0x0b#8, 0xb1#8, 0x61#8, 0x40#8, 0x79#8, 0x20#8, 0x08#8, 0x40#8, 0x29#8, 0x43#8, 0x12#8, 0x40#8, 0x29#8, 0x11#8, 0x13#8, 0x11#8, 0x8b#8, 0x21#8, 0x08#8, 0x40#8, 0xb9#8, 0x52#8, 0x0a#8, 0x40#8, 0xb9#8, 0x00#8, 0x00#8, 0x03#8, 0x0b#8, 0x42#8, 0x00#8, 0x04#8, 0x0b#8, 0x32#8, 0x00#8, 0x12#8, 0x0b#8, 0x23#8, 0x12#8, 0x40#8, 0x29#8, 0x31#8, 0x0a#8, 0x40#8, 0xb9#8, 0xa1#8, 0x69#8, 0x40#8, 0x79#8, 0x00#8, 0x00#8, 0x03#8, 0x0b#8, 0x51#8, 0x02#8, 0x11#8, 0x0b#8, 0x01#8, 0x13#8, 0x01#8, 0x8b#8, 0xa3#8, 0x48#8, 0x40#8, 0x29#8, 0x42#8, 0x00#8, 0x04#8, 0x0b#8, 0xa4#8, 0x6d#8, 0x40#8, 0x79#8, 0x00#8, 0x00#8, 0x03#8, 0x0b#8, 0xa3#8, 0x08#8, 0x40#8, 0xb9#8, 0x52#8, 0x00#8, 0x12#8, 0x0b#8, 0xa5#8, 0x71#8, 0x40#8, 0x79#8, 0x04#8, 0x13#8, 0x04#8, 0x8b#8, 0x31#8, 0x02#8, 0x03#8, 0x0b#8, 0x22#8, 0x0c#8, 0x40#8, 0x29#8, 0x21#8, 0x08#8, 0x40#8, 0xb9#8, 0x00#8, 0x00#8, 0x02#8, 0x0b#8, 0x02#8, 0x13#8, 0x05#8, 0x8b#8, 0x52#8, 0x02#8, 0x03#8, 0x0b#8, 0x83#8, 0x14#8, 0x40#8, 0x29#8, 0x31#8, 0x02#8, 0x01#8, 0x0b#8, 0x81#8, 0x08#8, 0x40#8, 0xb9#8, 0x00#8, 0x00#8, 0x03#8, 0x0b#8, 0x52#8, 0x02#8, 0x05#8, 0x0b#8]

@[expose] def sendMTFValues_blk_63 : FnMachBlock :=
  { startOff := 2600,
    insts := [
      { inst := .addSubShift .W32 .ADD (.gpr 1#5) (.gpr 1#5) (.gpr 3#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 2#5) (.gpr 2#5) (.gpr 4#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 18#5) (.gpr 17#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 3#5) (.gpr 4#5) (.Offset (.gpr 5#5) 0x0#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 18#5) (.gpr 24#5) (.gpr 0#5) .LSL 4 },
      { inst := .ldr .W32 .H16 false (.gpr 0#5) (.Offset (.gpr 13#5) 0x2a#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 1#5) (.gpr 1#5) (.gpr 3#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 3#5) (.Offset (.gpr 5#5) 0x8#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 24#5) (.gpr 0#5) .LSL 4 },
      { inst := .ldp .W32 false (.gpr 5#5) (.gpr 6#5) (.Offset (.gpr 18#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 18#5) (.Offset (.gpr 18#5) 0x8#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 3#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 2#5) (.gpr 2#5) (.gpr 4#5) .LSL 0 },
      { inst := .ldr .W32 .H16 false (.gpr 4#5) (.Offset (.gpr 13#5) 0x2c#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 18#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 1#5) (.gpr 1#5) (.gpr 5#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 2#5) (.gpr 2#5) (.gpr 6#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 3#5) (.gpr 18#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 0#5) (.Offset (.gpr 0#5) 0x8#64) },
      { inst := .ldr .W32 .H16 false (.gpr 5#5) (.Offset (.gpr 13#5) 0x32#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 1#5) (.gpr 1#5) (.gpr 3#5) .LSL 0 },
      { inst := .ldr .W32 .H16 false (.gpr 3#5) (.Offset (.gpr 13#5) 0x2e#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 18#5) (.gpr 2#5) (.gpr 18#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 14#5) (.gpr 14#5) (.gpr 1#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 1#5) (.gpr 24#5) (.gpr 4#5) .LSL 4 },
      { inst := .addSubShift .W32 .ADD (.gpr 15#5) (.gpr 15#5) (.gpr 18#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 0#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 18#5) (.gpr 24#5) (.gpr 3#5) .LSL 4 },
      { inst := .addSubShift .W64 .ADD (.gpr 5#5) (.gpr 24#5) (.gpr 5#5) .LSL 4 },
      { inst := .addSubShift .W32 .ADD (.gpr 16#5) (.gpr 16#5) (.gpr 17#5) .LSL 0 },
      { inst := .ldr .W32 .H16 false (.gpr 17#5) (.Offset (.gpr 13#5) 0x30#64) },
      { inst := .ldp .W32 false (.gpr 0#5) (.gpr 2#5) (.Offset (.gpr 1#5) 0x0#64) },
      { inst := .ldp .W32 false (.gpr 3#5) (.gpr 4#5) (.Offset (.gpr 18#5) 0x0#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 17#5) (.gpr 24#5) (.gpr 17#5) .LSL 4 },
      { inst := .ldr .W32 .W32 false (.gpr 1#5) (.Offset (.gpr 1#5) 0x8#64) },
      { inst := .ldr .W32 .W32 false (.gpr 18#5) (.Offset (.gpr 18#5) 0x8#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 3#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 2#5) (.gpr 2#5) (.gpr 4#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 18#5) (.gpr 1#5) (.gpr 18#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 3#5) (.gpr 4#5) (.Offset (.gpr 17#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 17#5) (.Offset (.gpr 17#5) 0x8#64) },
      { inst := .ldr .W32 .H16 false (.gpr 1#5) (.Offset (.gpr 13#5) 0x34#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 3#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 18#5) (.gpr 17#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 1#5) (.gpr 24#5) (.gpr 1#5) .LSL 4 },
      { inst := .ldp .W32 false (.gpr 3#5) (.gpr 18#5) (.Offset (.gpr 5#5) 0x0#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 2#5) (.gpr 2#5) (.gpr 4#5) .LSL 0 },
      { inst := .ldr .W32 .H16 false (.gpr 4#5) (.Offset (.gpr 13#5) 0x36#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 3#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 3#5) (.Offset (.gpr 5#5) 0x8#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 18#5) (.gpr 2#5) (.gpr 18#5) .LSL 0 },
      { inst := .ldr .W32 .H16 false (.gpr 5#5) (.Offset (.gpr 13#5) 0x38#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 4#5) (.gpr 24#5) (.gpr 4#5) .LSL 4 },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 3#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 2#5) (.gpr 3#5) (.Offset (.gpr 1#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 1#5) (.Offset (.gpr 1#5) 0x8#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 2#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 2#5) (.gpr 24#5) (.gpr 5#5) .LSL 4 },
      { inst := .addSubShift .W32 .ADD (.gpr 18#5) (.gpr 18#5) (.gpr 3#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 3#5) (.gpr 5#5) (.Offset (.gpr 4#5) 0x0#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 1#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 1#5) (.Offset (.gpr 4#5) 0x8#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 3#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 18#5) (.gpr 18#5) (.gpr 5#5) .LSL 0 }
    ],
    term := none }

-- Block 63 (%0=x1, %1=x3, %2=x2, %3=x4, %4=x18, %5=x17, %6=x5, %7=x24, %8=x0, %9=x13, %10=x14, %11=x15, %12=x16, %13=x21, %14=x30, %15=x22, %16=x12, %17=x23, %18=x28, %19=x10, %20=x27, %21=x25, %22=x11, %23=x19, %24=x9, %25=x8, %26=x7, %27=x20, %28=slot1, %29=slot3, %30=slot0)
@[expose] def sendMTFValues_ir_63 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [30],  -- %31
      .pure .trunc64to32 [30],  -- %32
      .pure .add32 [1, 0],  -- %33
      .pure .trunc64to32 [31],  -- %34
      .pure .trunc64to32 [31],  -- %35
      .pure .add32 [1, 0],  -- %36
      .pure .trunc64to32 [32],  -- %37
      .pure .trunc64to32 [32],  -- %38
      .pure .add32 [1, 0],  -- %39
      .load .X64 false true 33,  -- %40
      .pure .trunc64to32 [0],  -- %41
      .pure (.lsr64Imm 32) [1],  -- %42
      .pure .trunc64to32 [0],  -- %43
      .pure (.shl64Imm 4) [35],  -- %44
      .pure .add64 [37, 0],  -- %45
      .pure (.const64 0x2a#64) [],  -- %46
      .pure .add64 [37, 0],  -- %47
      .load .H16 false false 0,  -- %48
      .pure .add32 [15, 7],  -- %49
      .pure (.const64 0x8#64) [],  -- %50
      .pure .add64 [44, 0],  -- %51
      .load .W32 false false 0,  -- %52
      .pure .zext32to64 [4],  -- %53
      .pure (.shl64Imm 4) [0],  -- %54
      .pure .add64 [47, 0],  -- %55
      .load .X64 false true 10,  -- %56
      .pure .trunc64to32 [0],  -- %57
      .pure (.lsr64Imm 32) [1],  -- %58
      .pure .trunc64to32 [0],  -- %59
      .pure (.const64 0x8#64) [],  -- %60
      .pure .add64 [15, 0],  -- %61
      .load .W32 false false 0,  -- %62
      .pure .add32 [23, 10],  -- %63
      .pure .add32 [27, 20],  -- %64
      .pure (.const64 0x2c#64) [],  -- %65
      .pure .add64 [56, 0],  -- %66
      .load .H16 false false 0,  -- %67
      .pure .add32 [4, 5],  -- %68
      .pure .add32 [19, 11],  -- %69
      .pure .add32 [5, 10],  -- %70
      .load .X64 false true 15,  -- %71
      .pure .trunc64to32 [0],  -- %72
      .pure (.lsr64Imm 32) [1],  -- %73
      .pure .trunc64to32 [0],  -- %74
      .pure (.const64 0x8#64) [],  -- %75
      .pure .add64 [20, 0],  -- %76
      .load .W32 false false 0,  -- %77
      .pure (.const64 0x32#64) [],  -- %78
      .pure .add64 [69, 0],  -- %79
      .load .H16 false false 0,  -- %80
      .pure .add32 [11, 8],  -- %81
      .pure (.const64 0x2e#64) [],  -- %82
      .pure .add64 [73, 0],  -- %83
      .load .H16 false false 0,  -- %84
      .pure .add32 [14, 10],  -- %85
      .pure .trunc64to32 [75],  -- %86
      .pure .add32 [0, 5],  -- %87
      .pure .zext32to64 [20],  -- %88
      .pure (.shl64Imm 4) [0],  -- %89
      .pure .add64 [82, 0],  -- %90
      .pure .trunc64to32 [79],  -- %91
      .pure .add32 [0, 6],  -- %92
      .pure .add32 [24, 15],  -- %93
      .pure .zext32to64 [9],  -- %94
      .pure (.shl64Imm 4) [0],  -- %95
      .pure .add64 [88, 0],  -- %96
      .pure .zext32to64 [16],  -- %97
      .pure (.shl64Imm 4) [0],  -- %98
      .pure .add64 [91, 0],  -- %99
      .pure .trunc64to32 [87],  -- %100
      .pure .add32 [0, 7],  -- %101
      .pure (.const64 0x30#64) [],  -- %102
      .pure .add64 [93, 0],  -- %103
      .load .H16 false false 0,  -- %104
      .load .X64 false true 14,  -- %105
      .pure .trunc64to32 [0],  -- %106
      .pure (.lsr64Imm 32) [1],  -- %107
      .pure .trunc64to32 [0],  -- %108
      .load .X64 false true 12,  -- %109
      .pure .trunc64to32 [0],  -- %110
      .pure (.lsr64Imm 32) [1],  -- %111
      .pure .trunc64to32 [0],  -- %112
      .pure .zext32to64 [8],  -- %113
      .pure (.shl64Imm 4) [0],  -- %114
      .pure .add64 [107, 0],  -- %115
      .pure (.const64 0x8#64) [],  -- %116
      .pure .add64 [26, 0],  -- %117
      .load .W32 false false 0,  -- %118
      .pure (.const64 0x8#64) [],  -- %119
      .pure .add64 [23, 0],  -- %120
      .load .W32 false false 0,  -- %121
      .pure .add32 [15, 11],  -- %122
      .pure .add32 [14, 10],  -- %123
      .pure .add32 [5, 2],  -- %124
      .load .X64 false true 9,  -- %125
      .pure .trunc64to32 [0],  -- %126
      .pure (.lsr64Imm 32) [1],  -- %127
      .pure .trunc64to32 [0],  -- %128
      .pure (.const64 0x8#64) [],  -- %129
      .pure .add64 [14, 0],  -- %130
      .load .W32 false false 0,  -- %131
      .pure (.const64 0x34#64) [],  -- %132
      .pure .add64 [123, 0],  -- %133
      .load .H16 false false 0,  -- %134
      .pure .add32 [12, 8],  -- %135
      .pure .add32 [11, 4],  -- %136
      .pure .zext32to64 [2],  -- %137
      .pure (.shl64Imm 4) [0],  -- %138
      .pure .add64 [131, 0],  -- %139
      .load .X64 false true 40,  -- %140
      .pure .trunc64to32 [0],  -- %141
      .pure (.lsr64Imm 32) [1],  -- %142
      .pure .trunc64to32 [0],  -- %143
      .pure .add32 [20, 15],  -- %144
      .pure (.const64 0x36#64) [],  -- %145
      .pure .add64 [136, 0],  -- %146
      .load .H16 false false 0,  -- %147
      .pure .add32 [12, 6],  -- %148
      .pure (.const64 0x8#64) [],  -- %149
      .pure .add64 [50, 0],  -- %150
      .load .W32 false false 0,  -- %151
      .pure .add32 [7, 8],  -- %152
      .pure (.const64 0x38#64) [],  -- %153
      .pure .add64 [144, 0],  -- %154
      .load .H16 false false 0,  -- %155
      .pure .zext32to64 [8],  -- %156
      .pure (.shl64Imm 4) [0],  -- %157
      .pure .add64 [150, 0],  -- %158
      .pure .add32 [22, 7],  -- %159
      .load .X64 false true 20,  -- %160
      .pure .trunc64to32 [0],  -- %161
      .pure (.lsr64Imm 32) [1],  -- %162
      .pure .trunc64to32 [0],  -- %163
      .pure (.const64 0x8#64) [],  -- %164
      .pure .add64 [25, 0],  -- %165
      .load .W32 false false 0,  -- %166
      .pure .add32 [18, 5],  -- %167
      .pure .zext32to64 [12],  -- %168
      .pure (.shl64Imm 4) [0],  -- %169
      .pure .add64 [162, 0],  -- %170
      .pure .add32 [18, 7],  -- %171
      .load .X64 false true 13,  -- %172
      .pure .trunc64to32 [0],  -- %173
      .pure (.lsr64Imm 32) [1],  -- %174
      .pure .trunc64to32 [0],  -- %175
      .pure .add32 [16, 9],  -- %176
      .pure (.const64 0x8#64) [],  -- %177
      .pure .add64 [19, 0],  -- %178
      .load .W32 false false 0,  -- %179
      .pure .add32 [12, 6],  -- %180
      .pure .add32 [9, 5],  -- %181
      .pure .zext32to64 [5],  -- %182
      .pure .zext32to64 [3],  -- %183
      .pure .zext32to64 [2],  -- %184
      .pure .zext32to64 [4],  -- %185
      .pure .zext32to64 [98],  -- %186
      .pure .zext32to64 [94],  -- %187
      .pure .zext32to64 [86]  -- %188
    ],
    term := .jump 64 [6, 5, 18, 179, 4, 3, 2, 1, 181, 0, 175, 174, 173, 172, 171, 170, 169, 168, 167, 166, 165, 164, 163, 162, 161, 160, 159, 158] }

theorem sendMTFValues_blk63_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_63 sendMTFValues_blk_63 = true := by
  decide +kernel

theorem sendMTFValues_blk63_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 63 sendMTFValues_blk_63 == some sendMTFValues_ir_63) = true := by
  decide +kernel

@[expose] def sendMTFValues_shard2_chunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], sendMTFValues_blkBytes_58), ([], sendMTFValues_blkBytes_59), ([], sendMTFValues_blkBytes_60), ([], sendMTFValues_blkBytes_61), ([], sendMTFValues_blkBytes_62), ([], sendMTFValues_blkBytes_63)]

@[expose] def sendMTFValues_shard2_blks : List FnMachBlock :=
  [sendMTFValues_blk_58, sendMTFValues_blk_59, sendMTFValues_blk_60, sendMTFValues_blk_61, sendMTFValues_blk_62, sendMTFValues_blk_63]

@[expose] def sendMTFValues_shard2_irs : List BasicBlock :=
  [sendMTFValues_ir_58, sendMTFValues_ir_59, sendMTFValues_ir_60, sendMTFValues_ir_61, sendMTFValues_ir_62, sendMTFValues_ir_63]

theorem sendMTFValues_shard2_mach :
    ListForall2 (fun (p : List (BitVec 8) × List (BitVec 8)) (b : FnMachBlock) => checkFnMachBlockBytes sendMTFValuesAtom.relocs p.2 b = true)
      sendMTFValues_shard2_chunks sendMTFValues_shard2_blks :=
  (.cons sendMTFValues_blk58_mach (.cons sendMTFValues_blk59_mach (.cons sendMTFValues_blk60_mach (.cons sendMTFValues_blk61_mach (.cons sendMTFValues_blk62_mach (.cons sendMTFValues_blk63_mach .nil))))))

theorem sendMTFValues_shard2_lift :
    ListForall2 (fun (p : FnMachBlock × Nat) (ir : BasicBlock) => (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints p.2 p.1 .sysv == some ir) = true)
      (sendMTFValues_shard2_blks.zipIdx 58) sendMTFValues_shard2_irs :=
  (.cons sendMTFValues_blk58_lift (.cons sendMTFValues_blk59_lift (.cons sendMTFValues_blk60_lift (.cons sendMTFValues_blk61_lift (.cons sendMTFValues_blk62_lift (.cons sendMTFValues_blk63_lift .nil))))))

end Bzip2ProofLib.Decomp.sendMTFValues
