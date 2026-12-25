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

@[expose] def sendMTFValues_blkBytes_130 : List (BitVec 8) :=
  [0x2b#8, 0x11#8, 0x5f#8, 0x38#8, 0x2c#8, 0x21#8, 0x5f#8, 0x38#8, 0x7f#8, 0x01#8, 0x00#8, 0x71#8, 0x2b#8, 0x31#8, 0x5f#8, 0x38#8, 0xed#8, 0x07#8, 0x9f#8, 0x1a#8, 0x9f#8, 0x01#8, 0x00#8, 0x71#8, 0x2c#8, 0x41#8, 0x5f#8, 0x38#8, 0xad#8, 0x05#8, 0x9f#8, 0x1a#8, 0x7f#8, 0x01#8, 0x00#8, 0x71#8, 0x2b#8, 0x51#8, 0x5f#8, 0x38#8, 0xad#8, 0x05#8, 0x9f#8, 0x1a#8, 0x9f#8, 0x01#8, 0x00#8, 0x71#8, 0x2c#8, 0x61#8, 0x5f#8, 0x38#8, 0xad#8, 0x05#8, 0x9f#8, 0x1a#8, 0x7f#8, 0x01#8, 0x00#8, 0x71#8, 0x2b#8, 0x71#8, 0x5f#8, 0x38#8, 0xad#8, 0x05#8, 0x9f#8, 0x1a#8, 0x9f#8, 0x01#8, 0x00#8, 0x71#8, 0x2c#8, 0x81#8, 0x5f#8, 0x38#8, 0xad#8, 0x05#8, 0x9f#8, 0x1a#8, 0x7f#8, 0x01#8, 0x00#8, 0x71#8, 0x2b#8, 0x91#8, 0x5f#8, 0x38#8, 0xad#8, 0x05#8, 0x9f#8, 0x1a#8, 0x9f#8, 0x01#8, 0x00#8, 0x71#8, 0x2c#8, 0xa1#8, 0x5f#8, 0x38#8, 0xad#8, 0x05#8, 0x9f#8, 0x1a#8, 0x7f#8, 0x01#8, 0x00#8, 0x71#8, 0x2b#8, 0xb1#8, 0x5f#8, 0x38#8, 0xad#8, 0x05#8, 0x9f#8, 0x1a#8, 0x9f#8, 0x01#8, 0x00#8, 0x71#8, 0x2c#8, 0xc1#8, 0x5f#8, 0x38#8, 0xad#8, 0x05#8, 0x9f#8, 0x1a#8, 0x7f#8, 0x01#8, 0x00#8, 0x71#8, 0x2b#8, 0xd1#8, 0x5f#8, 0x38#8, 0xad#8, 0x05#8, 0x9f#8, 0x1a#8, 0x9f#8, 0x01#8, 0x00#8, 0x71#8, 0x2c#8, 0xe1#8, 0x5f#8, 0x38#8, 0xad#8, 0x05#8, 0x9f#8, 0x1a#8, 0x7f#8, 0x01#8, 0x00#8, 0x71#8, 0x2b#8, 0xf1#8, 0x5f#8, 0x38#8, 0xad#8, 0x05#8, 0x9f#8, 0x1a#8, 0x9f#8, 0x01#8, 0x00#8, 0x71#8, 0x2c#8, 0x05#8, 0x41#8, 0x38#8, 0xad#8, 0x05#8, 0x9f#8, 0x1a#8, 0x7f#8, 0x01#8, 0x00#8, 0x71#8, 0xab#8, 0x05#8, 0x9f#8, 0x1a#8, 0x9f#8, 0x01#8, 0x00#8, 0x71#8, 0x6b#8, 0x05#8, 0x9f#8, 0x1a#8, 0x4b#8, 0x69#8, 0x28#8, 0x38#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8, 0x1f#8, 0x41#8, 0x00#8, 0xf1#8, 0xa1#8, 0xf9#8, 0xff#8, 0x54#8]

@[expose] def sendMTFValues_blk_130 : FnMachBlock :=
  { startOff := 4824,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 11#5) (.UnscaledOffset (.gpr 9#5) 0xfffffffffffffff1#64) },
      { inst := .ldr .W32 .B8 false (.gpr 12#5) (.UnscaledOffset (.gpr 9#5) 0xfffffffffffffff2#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 11#5) 0#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 11#5) (.UnscaledOffset (.gpr 9#5) 0xfffffffffffffff3#64) },
      { inst := .condSelect .W32 .CSINC (.gpr 13#5) (.xzr) (.xzr) .EQ },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 12#5) 0#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 12#5) (.UnscaledOffset (.gpr 9#5) 0xfffffffffffffff4#64) },
      { inst := .condSelect .W32 .CSINC (.gpr 13#5) (.gpr 13#5) (.xzr) .EQ },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 11#5) 0#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 11#5) (.UnscaledOffset (.gpr 9#5) 0xfffffffffffffff5#64) },
      { inst := .condSelect .W32 .CSINC (.gpr 13#5) (.gpr 13#5) (.xzr) .EQ },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 12#5) 0#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 12#5) (.UnscaledOffset (.gpr 9#5) 0xfffffffffffffff6#64) },
      { inst := .condSelect .W32 .CSINC (.gpr 13#5) (.gpr 13#5) (.xzr) .EQ },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 11#5) 0#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 11#5) (.UnscaledOffset (.gpr 9#5) 0xfffffffffffffff7#64) },
      { inst := .condSelect .W32 .CSINC (.gpr 13#5) (.gpr 13#5) (.xzr) .EQ },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 12#5) 0#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 12#5) (.UnscaledOffset (.gpr 9#5) 0xfffffffffffffff8#64) },
      { inst := .condSelect .W32 .CSINC (.gpr 13#5) (.gpr 13#5) (.xzr) .EQ },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 11#5) 0#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 11#5) (.UnscaledOffset (.gpr 9#5) 0xfffffffffffffff9#64) },
      { inst := .condSelect .W32 .CSINC (.gpr 13#5) (.gpr 13#5) (.xzr) .EQ },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 12#5) 0#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 12#5) (.UnscaledOffset (.gpr 9#5) 0xfffffffffffffffa#64) },
      { inst := .condSelect .W32 .CSINC (.gpr 13#5) (.gpr 13#5) (.xzr) .EQ },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 11#5) 0#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 11#5) (.UnscaledOffset (.gpr 9#5) 0xfffffffffffffffb#64) },
      { inst := .condSelect .W32 .CSINC (.gpr 13#5) (.gpr 13#5) (.xzr) .EQ },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 12#5) 0#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 12#5) (.UnscaledOffset (.gpr 9#5) 0xfffffffffffffffc#64) },
      { inst := .condSelect .W32 .CSINC (.gpr 13#5) (.gpr 13#5) (.xzr) .EQ },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 11#5) 0#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 11#5) (.UnscaledOffset (.gpr 9#5) 0xfffffffffffffffd#64) },
      { inst := .condSelect .W32 .CSINC (.gpr 13#5) (.gpr 13#5) (.xzr) .EQ },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 12#5) 0#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 12#5) (.UnscaledOffset (.gpr 9#5) 0xfffffffffffffffe#64) },
      { inst := .condSelect .W32 .CSINC (.gpr 13#5) (.gpr 13#5) (.xzr) .EQ },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 11#5) 0#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 11#5) (.UnscaledOffset (.gpr 9#5) 0xffffffffffffffff#64) },
      { inst := .condSelect .W32 .CSINC (.gpr 13#5) (.gpr 13#5) (.xzr) .EQ },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 12#5) 0#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 12#5) (.PostIndex (.gpr 9#5) 0x10#64) },
      { inst := .condSelect .W32 .CSINC (.gpr 13#5) (.gpr 13#5) (.xzr) .EQ },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 11#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 11#5) (.gpr 13#5) (.xzr) .EQ },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 12#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 11#5) (.gpr 11#5) (.xzr) .EQ },
      { inst := .str .B8 (.gpr 11#5) (.RegOffset (.gpr 10#5) (.gpr 8#5) .UXTX 0) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 16#12 false }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffff34#64 } }

-- Block 130 (%0=x9, %1=x8, %2=x19, %3=x21, %4=x22, %5=x20, %6=slot0, %7=slot3, %8=x25)
@[expose] def sendMTFValues_ir_130 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xfffffffffffffff1#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .load .B8 false false 0,  -- %11
      .pure (.const64 0xfffffffffffffff2#64) [],  -- %12
      .pure .add64 [12, 0],  -- %13
      .load .B8 false false 0,  -- %14
      .pure (.const32 0x0#32) [],  -- %15
      .pure .sub32 [4, 0],  -- %16
      .pure .subFlags32 [5, 1],  -- %17
      .pure (.const64 0xfffffffffffffff3#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .load .B8 false false 0,  -- %20
      .pure (.const32 0x0#32) [],  -- %21
      .pure (.const32 0x0#32) [],  -- %22
      .pure (.csinc32 .EQ) [1, 0, 5],  -- %23
      .pure (.const32 0x0#32) [],  -- %24
      .pure .sub32 [10, 0],  -- %25
      .pure .subFlags32 [11, 1],  -- %26
      .pure (.const64 0xfffffffffffffff4#64) [],  -- %27
      .pure .add64 [27, 0],  -- %28
      .load .B8 false false 0,  -- %29
      .pure (.const32 0x0#32) [],  -- %30
      .pure (.csinc32 .EQ) [7, 0, 4],  -- %31
      .pure (.const32 0x0#32) [],  -- %32
      .pure .sub32 [12, 0],  -- %33
      .pure .subFlags32 [13, 1],  -- %34
      .pure (.const64 0xfffffffffffffff5#64) [],  -- %35
      .pure .add64 [35, 0],  -- %36
      .load .B8 false false 0,  -- %37
      .pure (.const32 0x0#32) [],  -- %38
      .pure (.csinc32 .EQ) [7, 0, 4],  -- %39
      .pure (.const32 0x0#32) [],  -- %40
      .pure .sub32 [11, 0],  -- %41
      .pure .subFlags32 [12, 1],  -- %42
      .pure (.const64 0xfffffffffffffff6#64) [],  -- %43
      .pure .add64 [43, 0],  -- %44
      .load .B8 false false 0,  -- %45
      .pure (.const32 0x0#32) [],  -- %46
      .pure (.csinc32 .EQ) [7, 0, 4],  -- %47
      .pure (.const32 0x0#32) [],  -- %48
      .pure .sub32 [11, 0],  -- %49
      .pure .subFlags32 [12, 1],  -- %50
      .pure (.const64 0xfffffffffffffff7#64) [],  -- %51
      .pure .add64 [51, 0],  -- %52
      .load .B8 false false 0,  -- %53
      .pure (.const32 0x0#32) [],  -- %54
      .pure (.csinc32 .EQ) [7, 0, 4],  -- %55
      .pure (.const32 0x0#32) [],  -- %56
      .pure .sub32 [11, 0],  -- %57
      .pure .subFlags32 [12, 1],  -- %58
      .pure (.const64 0xfffffffffffffff8#64) [],  -- %59
      .pure .add64 [59, 0],  -- %60
      .load .B8 false false 0,  -- %61
      .pure (.const32 0x0#32) [],  -- %62
      .pure (.csinc32 .EQ) [7, 0, 4],  -- %63
      .pure (.const32 0x0#32) [],  -- %64
      .pure .sub32 [11, 0],  -- %65
      .pure .subFlags32 [12, 1],  -- %66
      .pure (.const64 0xfffffffffffffff9#64) [],  -- %67
      .pure .add64 [67, 0],  -- %68
      .load .B8 false false 0,  -- %69
      .pure (.const32 0x0#32) [],  -- %70
      .pure (.csinc32 .EQ) [7, 0, 4],  -- %71
      .pure (.const32 0x0#32) [],  -- %72
      .pure .sub32 [11, 0],  -- %73
      .pure .subFlags32 [12, 1],  -- %74
      .pure (.const64 0xfffffffffffffffa#64) [],  -- %75
      .pure .add64 [75, 0],  -- %76
      .load .B8 false false 0,  -- %77
      .pure (.const32 0x0#32) [],  -- %78
      .pure (.csinc32 .EQ) [7, 0, 4],  -- %79
      .pure (.const32 0x0#32) [],  -- %80
      .pure .sub32 [11, 0],  -- %81
      .pure .subFlags32 [12, 1],  -- %82
      .pure (.const64 0xfffffffffffffffb#64) [],  -- %83
      .pure .add64 [83, 0],  -- %84
      .load .B8 false false 0,  -- %85
      .pure (.const32 0x0#32) [],  -- %86
      .pure (.csinc32 .EQ) [7, 0, 4],  -- %87
      .pure (.const32 0x0#32) [],  -- %88
      .pure .sub32 [11, 0],  -- %89
      .pure .subFlags32 [12, 1],  -- %90
      .pure (.const64 0xfffffffffffffffc#64) [],  -- %91
      .pure .add64 [91, 0],  -- %92
      .load .B8 false false 0,  -- %93
      .pure (.const32 0x0#32) [],  -- %94
      .pure (.csinc32 .EQ) [7, 0, 4],  -- %95
      .pure (.const32 0x0#32) [],  -- %96
      .pure .sub32 [11, 0],  -- %97
      .pure .subFlags32 [12, 1],  -- %98
      .pure (.const64 0xfffffffffffffffd#64) [],  -- %99
      .pure .add64 [99, 0],  -- %100
      .load .B8 false false 0,  -- %101
      .pure (.const32 0x0#32) [],  -- %102
      .pure (.csinc32 .EQ) [7, 0, 4],  -- %103
      .pure (.const32 0x0#32) [],  -- %104
      .pure .sub32 [11, 0],  -- %105
      .pure .subFlags32 [12, 1],  -- %106
      .pure (.const64 0xfffffffffffffffe#64) [],  -- %107
      .pure .add64 [107, 0],  -- %108
      .load .B8 false false 0,  -- %109
      .pure (.const32 0x0#32) [],  -- %110
      .pure (.csinc32 .EQ) [7, 0, 4],  -- %111
      .pure (.const32 0x0#32) [],  -- %112
      .pure .sub32 [11, 0],  -- %113
      .pure .subFlags32 [12, 1],  -- %114
      .pure (.const64 0xffffffffffffffff#64) [],  -- %115
      .pure .add64 [115, 0],  -- %116
      .load .B8 false false 0,  -- %117
      .pure (.const32 0x0#32) [],  -- %118
      .pure (.csinc32 .EQ) [7, 0, 4],  -- %119
      .pure (.const32 0x0#32) [],  -- %120
      .pure .sub32 [11, 0],  -- %121
      .pure .subFlags32 [12, 1],  -- %122
      .pure (.const64 0x10#64) [],  -- %123
      .pure .add64 [123, 0],  -- %124
      .load .B8 false false 124,  -- %125
      .pure (.const32 0x0#32) [],  -- %126
      .pure (.csinc32 .EQ) [7, 0, 4],  -- %127
      .pure (.const32 0x0#32) [],  -- %128
      .pure .sub32 [11, 0],  -- %129
      .pure .subFlags32 [12, 1],  -- %130
      .pure (.const32 0x0#32) [],  -- %131
      .pure (.csinc32 .EQ) [4, 0, 1],  -- %132
      .pure (.const32 0x0#32) [],  -- %133
      .pure .sub32 [8, 0],  -- %134
      .pure .subFlags32 [9, 1],  -- %135
      .pure (.const32 0x0#32) [],  -- %136
      .pure (.csinc32 .EQ) [4, 0, 1],  -- %137
      .pure (.allocaAddr 0 36) [],  -- %138
      .pure .add64 [0, 137],  -- %139
      .store .B8 0 2,  -- effect
      .pure (.const64 0x1#64) [],  -- %140
      .pure .add64 [139, 0],  -- %141
      .pure (.const64 0x10#64) [],  -- %142
      .pure .sub64 [1, 0],  -- %143
      .pure .subFlags64 [2, 1]  -- %144
    ],
    term := .condBr (.flags .NE 0) 130 [20, 3, 142, 141, 140, 139, 138, 137, 136] 131 [142, 141, 140, 139, 138, 137, 136] }

theorem sendMTFValues_blk130_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_130 sendMTFValues_blk_130 = true := by
  decide +kernel

theorem sendMTFValues_blk130_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 130 sendMTFValues_blk_130 == some sendMTFValues_ir_130) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_131 : List (BitVec 8) :=
  [0xe8#8, 0xe3#8, 0x40#8, 0x39#8, 0x78#8, 0x76#8, 0x40#8, 0xb9#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xe2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xe7#8, 0x40#8, 0x39#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xe2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xeb#8, 0x40#8, 0x39#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xe2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xef#8, 0x40#8, 0x39#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xe2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xf3#8, 0x40#8, 0x39#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xe2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xf7#8, 0x40#8, 0x39#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xe2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xfb#8, 0x40#8, 0x39#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xe2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xff#8, 0x40#8, 0x39#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xe2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x03#8, 0x41#8, 0x39#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xe2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x07#8, 0x41#8, 0x39#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xe2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x0b#8, 0x41#8, 0x39#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8]

@[expose] def sendMTFValues_blk_131 : FnMachBlock :=
  { startOff := 5032,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.sp) 0x38#64) },
      { inst := .ldr .W32 .W32 false (.gpr 24#5) (.Offset (.gpr 19#5) 0x74#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 2#5) (.xzr) (.xzr) .EQ },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.sp) 0x39#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 2#5) (.xzr) (.xzr) .EQ },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.sp) 0x3a#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 2#5) (.xzr) (.xzr) .EQ },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.sp) 0x3b#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 2#5) (.xzr) (.xzr) .EQ },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.sp) 0x3c#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 2#5) (.xzr) (.xzr) .EQ },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.sp) 0x3d#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 2#5) (.xzr) (.xzr) .EQ },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.sp) 0x3e#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 2#5) (.xzr) (.xzr) .EQ },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.sp) 0x3f#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 2#5) (.xzr) (.xzr) .EQ },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.sp) 0x40#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 2#5) (.xzr) (.xzr) .EQ },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.sp) 0x41#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 2#5) (.xzr) (.xzr) .EQ },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.sp) 0x42#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 }
    ],
    term := none }

-- Block 131 (%0=x19, %1=x21, %2=x22, %3=x20, %4=slot0, %5=slot3, %6=x25)
@[expose] def sendMTFValues_ir_131 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 36) [],  -- %7
      .load .B8 false false 0,  -- %8
      .pure (.const64 0x74#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .load .W32 false false 0,  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 12],  -- %13
      .pure (.const32 0x1#32) [],  -- %14
      .pure (.const32 0x0#32) [],  -- %15
      .pure .sub32 [7, 0],  -- %16
      .pure .subFlags32 [8, 1],  -- %17
      .pure (.const32 0x0#32) [],  -- %18
      .pure (.const32 0x0#32) [],  -- %19
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %20
      .pure .zext32to64 [6],  -- %21
      .pure .zext32to64 [1],  -- %22
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 37) [],  -- %23
      .load .B8 false false 0,  -- %24
      .pure (.const64 0x0#64) [],  -- %25
      .pure .or64 [0, 25],  -- %26
      .pure (.const32 0x1#32) [],  -- %27
      .pure (.const32 0x0#32) [],  -- %28
      .pure .sub32 [4, 0],  -- %29
      .pure .subFlags32 [5, 1],  -- %30
      .pure (.const32 0x0#32) [],  -- %31
      .pure (.const32 0x0#32) [],  -- %32
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %33
      .pure .zext32to64 [6],  -- %34
      .pure .zext32to64 [1],  -- %35
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 38) [],  -- %36
      .load .B8 false false 0,  -- %37
      .pure (.const64 0x0#64) [],  -- %38
      .pure .or64 [0, 38],  -- %39
      .pure (.const32 0x1#32) [],  -- %40
      .pure (.const32 0x0#32) [],  -- %41
      .pure .sub32 [4, 0],  -- %42
      .pure .subFlags32 [5, 1],  -- %43
      .pure (.const32 0x0#32) [],  -- %44
      .pure (.const32 0x0#32) [],  -- %45
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %46
      .pure .zext32to64 [6],  -- %47
      .pure .zext32to64 [1],  -- %48
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 39) [],  -- %49
      .load .B8 false false 0,  -- %50
      .pure (.const64 0x0#64) [],  -- %51
      .pure .or64 [0, 51],  -- %52
      .pure (.const32 0x1#32) [],  -- %53
      .pure (.const32 0x0#32) [],  -- %54
      .pure .sub32 [4, 0],  -- %55
      .pure .subFlags32 [5, 1],  -- %56
      .pure (.const32 0x0#32) [],  -- %57
      .pure (.const32 0x0#32) [],  -- %58
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %59
      .pure .zext32to64 [6],  -- %60
      .pure .zext32to64 [1],  -- %61
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 40) [],  -- %62
      .load .B8 false false 0,  -- %63
      .pure (.const64 0x0#64) [],  -- %64
      .pure .or64 [0, 64],  -- %65
      .pure (.const32 0x1#32) [],  -- %66
      .pure (.const32 0x0#32) [],  -- %67
      .pure .sub32 [4, 0],  -- %68
      .pure .subFlags32 [5, 1],  -- %69
      .pure (.const32 0x0#32) [],  -- %70
      .pure (.const32 0x0#32) [],  -- %71
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %72
      .pure .zext32to64 [6],  -- %73
      .pure .zext32to64 [1],  -- %74
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 41) [],  -- %75
      .load .B8 false false 0,  -- %76
      .pure (.const64 0x0#64) [],  -- %77
      .pure .or64 [0, 77],  -- %78
      .pure (.const32 0x1#32) [],  -- %79
      .pure (.const32 0x0#32) [],  -- %80
      .pure .sub32 [4, 0],  -- %81
      .pure .subFlags32 [5, 1],  -- %82
      .pure (.const32 0x0#32) [],  -- %83
      .pure (.const32 0x0#32) [],  -- %84
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %85
      .pure .zext32to64 [6],  -- %86
      .pure .zext32to64 [1],  -- %87
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 42) [],  -- %88
      .load .B8 false false 0,  -- %89
      .pure (.const64 0x0#64) [],  -- %90
      .pure .or64 [0, 90],  -- %91
      .pure (.const32 0x1#32) [],  -- %92
      .pure (.const32 0x0#32) [],  -- %93
      .pure .sub32 [4, 0],  -- %94
      .pure .subFlags32 [5, 1],  -- %95
      .pure (.const32 0x0#32) [],  -- %96
      .pure (.const32 0x0#32) [],  -- %97
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %98
      .pure .zext32to64 [6],  -- %99
      .pure .zext32to64 [1],  -- %100
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 43) [],  -- %101
      .load .B8 false false 0,  -- %102
      .pure (.const64 0x0#64) [],  -- %103
      .pure .or64 [0, 103],  -- %104
      .pure (.const32 0x1#32) [],  -- %105
      .pure (.const32 0x0#32) [],  -- %106
      .pure .sub32 [4, 0],  -- %107
      .pure .subFlags32 [5, 1],  -- %108
      .pure (.const32 0x0#32) [],  -- %109
      .pure (.const32 0x0#32) [],  -- %110
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %111
      .pure .zext32to64 [6],  -- %112
      .pure .zext32to64 [1],  -- %113
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 44) [],  -- %114
      .load .B8 false false 0,  -- %115
      .pure (.const64 0x0#64) [],  -- %116
      .pure .or64 [0, 116],  -- %117
      .pure (.const32 0x1#32) [],  -- %118
      .pure (.const32 0x0#32) [],  -- %119
      .pure .sub32 [4, 0],  -- %120
      .pure .subFlags32 [5, 1],  -- %121
      .pure (.const32 0x0#32) [],  -- %122
      .pure (.const32 0x0#32) [],  -- %123
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %124
      .pure .zext32to64 [6],  -- %125
      .pure .zext32to64 [1],  -- %126
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 45) [],  -- %127
      .load .B8 false false 0,  -- %128
      .pure (.const64 0x0#64) [],  -- %129
      .pure .or64 [0, 129],  -- %130
      .pure (.const32 0x1#32) [],  -- %131
      .pure (.const32 0x0#32) [],  -- %132
      .pure .sub32 [4, 0],  -- %133
      .pure .subFlags32 [5, 1],  -- %134
      .pure (.const32 0x0#32) [],  -- %135
      .pure (.const32 0x0#32) [],  -- %136
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %137
      .pure .zext32to64 [6],  -- %138
      .pure .zext32to64 [1],  -- %139
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 46) [],  -- %140
      .load .B8 false false 0,  -- %141
      .pure (.const64 0x0#64) [],  -- %142
      .pure .or64 [0, 142],  -- %143
      .pure (.const32 0x1#32) [],  -- %144
      .pure .zext32to64 [3],  -- %145
      .pure .zext32to64 [1],  -- %146
      .pure .zext32to64 [135]  -- %147
    ],
    term := .jump 132 [2, 4, 1, 147, 0, 146, 145, 144, 143, 142, 141] }

theorem sendMTFValues_blk131_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_131 sendMTFValues_blk_131 = true := by
  decide +kernel

theorem sendMTFValues_blk131_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 131 sendMTFValues_blk_131 == some sendMTFValues_ir_131) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_132 : List (BitVec 8) :=
  [0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xe2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x0f#8, 0x41#8, 0x39#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xe2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x13#8, 0x41#8, 0x39#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xe2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x17#8, 0x41#8, 0x39#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xe2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x1b#8, 0x41#8, 0x39#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xe2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x1f#8, 0x41#8, 0x39#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xe2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf7#8, 0xe3#8, 0x00#8, 0x91#8, 0xfa#8, 0x11#8, 0x80#8, 0x52#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def sendMTFValues_blk_132 : FnMachBlock :=
  { startOff := 5288,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 2#5) (.xzr) (.xzr) .EQ },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.sp) 0x43#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 2#5) (.xzr) (.xzr) .EQ },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.sp) 0x44#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 2#5) (.xzr) (.xzr) .EQ },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.sp) 0x45#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 2#5) (.xzr) (.xzr) .EQ },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.sp) 0x46#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 2#5) (.xzr) (.xzr) .EQ },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.sp) 0x47#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 2#5) (.xzr) (.xzr) .EQ },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 23#5) (.sp) 56#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 26#5) 0x8f#16 0 }
    ],
    term := some { inst := .b 0x10#64 } }

-- Block 132 (%0=x8, %1=x0, %2=x1, %3=x19, %4=x24, %5=x21, %6=x22, %7=x20, %8=slot0, %9=slot3, %10=x25)
@[expose] def sendMTFValues_ir_132 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [10],  -- %11
      .pure (.const32 0x0#32) [],  -- %12
      .pure .sub32 [1, 0],  -- %13
      .pure .subFlags32 [2, 1],  -- %14
      .pure (.const32 0x0#32) [],  -- %15
      .pure (.const32 0x0#32) [],  -- %16
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %17
      .pure .zext32to64 [0],  -- %18
      .call 3 [17, 16, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 47) [],  -- %19
      .load .B8 false false 0,  -- %20
      .pure (.const64 0x0#64) [],  -- %21
      .pure .or64 [0, 18],  -- %22
      .pure (.const32 0x1#32) [],  -- %23
      .pure (.const32 0x0#32) [],  -- %24
      .pure .sub32 [4, 0],  -- %25
      .pure .subFlags32 [5, 1],  -- %26
      .pure (.const32 0x0#32) [],  -- %27
      .pure (.const32 0x0#32) [],  -- %28
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %29
      .pure .zext32to64 [6],  -- %30
      .pure .zext32to64 [1],  -- %31
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 48) [],  -- %32
      .load .B8 false false 0,  -- %33
      .pure (.const64 0x0#64) [],  -- %34
      .pure .or64 [0, 31],  -- %35
      .pure (.const32 0x1#32) [],  -- %36
      .pure (.const32 0x0#32) [],  -- %37
      .pure .sub32 [4, 0],  -- %38
      .pure .subFlags32 [5, 1],  -- %39
      .pure (.const32 0x0#32) [],  -- %40
      .pure (.const32 0x0#32) [],  -- %41
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %42
      .pure .zext32to64 [6],  -- %43
      .pure .zext32to64 [1],  -- %44
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 49) [],  -- %45
      .load .B8 false false 0,  -- %46
      .pure (.const64 0x0#64) [],  -- %47
      .pure .or64 [0, 44],  -- %48
      .pure (.const32 0x1#32) [],  -- %49
      .pure (.const32 0x0#32) [],  -- %50
      .pure .sub32 [4, 0],  -- %51
      .pure .subFlags32 [5, 1],  -- %52
      .pure (.const32 0x0#32) [],  -- %53
      .pure (.const32 0x0#32) [],  -- %54
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %55
      .pure .zext32to64 [6],  -- %56
      .pure .zext32to64 [1],  -- %57
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 50) [],  -- %58
      .load .B8 false false 0,  -- %59
      .pure (.const64 0x0#64) [],  -- %60
      .pure .or64 [0, 57],  -- %61
      .pure (.const32 0x1#32) [],  -- %62
      .pure (.const32 0x0#32) [],  -- %63
      .pure .sub32 [4, 0],  -- %64
      .pure .subFlags32 [5, 1],  -- %65
      .pure (.const32 0x0#32) [],  -- %66
      .pure (.const32 0x0#32) [],  -- %67
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %68
      .pure .zext32to64 [6],  -- %69
      .pure .zext32to64 [1],  -- %70
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 51) [],  -- %71
      .load .B8 false false 0,  -- %72
      .pure (.const64 0x0#64) [],  -- %73
      .pure .or64 [0, 70],  -- %74
      .pure (.const32 0x1#32) [],  -- %75
      .pure (.const32 0x0#32) [],  -- %76
      .pure .sub32 [4, 0],  -- %77
      .pure .subFlags32 [5, 1],  -- %78
      .pure (.const32 0x0#32) [],  -- %79
      .pure (.const32 0x0#32) [],  -- %80
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %81
      .pure .zext32to64 [6],  -- %82
      .pure .zext32to64 [1],  -- %83
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const32 0x8f#32) [],  -- %84
      .pure (.allocaAddr 0 36) [],  -- %85
      .pure .zext32to64 [1]  -- %86
    ],
    term := .jump 134 [1, 0, 83, 82, 81, 80, 79, 78, 77, 76] }

theorem sendMTFValues_blk132_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_132 sendMTFValues_blk_132 = true := by
  decide +kernel

theorem sendMTFValues_blk132_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 132 sendMTFValues_blk_132 == some sendMTFValues_ir_132) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_133 : List (BitVec 8) :=
  [0x5a#8, 0x43#8, 0x00#8, 0x91#8, 0x5f#8, 0x3f#8, 0x06#8, 0xf1#8, 0xa0#8, 0x0c#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_133 : FnMachBlock :=
  { startOff := 5432,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 26#5) (.gpr 26#5) 16#12 false },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 26#5) 399#12 false }
    ],
    term := some { inst := .bCond .EQ 0x194#64 } }

-- Block 133 (%0=x26, %1=x19, %2=x23, %3=x24, %4=x21, %5=x22, %6=x20, %7=slot0, %8=slot3, %9=x25)
@[expose] def sendMTFValues_ir_133 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .pure (.const64 0x18f#64) [],  -- %12
      .pure .sub64 [1, 0],  -- %13
      .pure .subFlags64 [2, 1]  -- %14
    ],
    term := .condBr (.flags .EQ 0) 137 [13, 11, 10, 9, 8, 7, 6, 5] 134 [12, 3, 13, 11, 10, 9, 8, 7, 6, 5] }

theorem sendMTFValues_blk133_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_133 sendMTFValues_blk_133 = true := by
  decide +kernel

theorem sendMTFValues_blk133_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 133 sendMTFValues_blk_133 == some sendMTFValues_ir_133) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_134 : List (BitVec 8) :=
  [0xe8#8, 0x16#8, 0x40#8, 0x38#8, 0x88#8, 0xff#8, 0xff#8, 0x34#8]

@[expose] def sendMTFValues_blk_134 : FnMachBlock :=
  { startOff := 5444,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.PostIndex (.gpr 23#5) 0x1#64) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 8#5) 0xfffffffffffffff0#64 } }

-- Block 134 (%0=x23, %1=x26, %2=x19, %3=x24, %4=x21, %5=x22, %6=x20, %7=slot0, %8=slot3, %9=x25)
@[expose] def sendMTFValues_ir_134 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .load .B8 false false 11  -- %12
    ],
    term := .condBr (.eqZero32 0) 133 [11, 10, 1, 9, 8, 7, 6, 5, 4, 3] 135 [10, 11, 1, 9, 8, 7, 6, 5, 4, 3] }

theorem sendMTFValues_blk134_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_134 sendMTFValues_blk_134 = true := by
  decide +kernel

theorem sendMTFValues_blk134_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 134 sendMTFValues_blk_134 == some sendMTFValues_ir_134) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_135 : List (BitVec 8) :=
  [0x7b#8, 0x02#8, 0x1a#8, 0x8b#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x68#8, 0x13#8, 0x5f#8, 0x38#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xe2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0x23#8, 0x5f#8, 0x38#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xe2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0x33#8, 0x5f#8, 0x38#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xe2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0x43#8, 0x5f#8, 0x38#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xe2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0x53#8, 0x5f#8, 0x38#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xe2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0x63#8, 0x5f#8, 0x38#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xe2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0x73#8, 0x5f#8, 0x38#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xe2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0x83#8, 0x5f#8, 0x38#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xe2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0x93#8, 0x5f#8, 0x38#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xe2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0xa3#8, 0x5f#8, 0x38#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xe2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0xb3#8, 0x5f#8, 0x38#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8]

@[expose] def sendMTFValues_blk_135 : FnMachBlock :=
  { startOff := 5452,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 27#5) (.gpr 19#5) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.UnscaledOffset (.gpr 27#5) 0xfffffffffffffff1#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 2#5) (.xzr) (.xzr) .EQ },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.UnscaledOffset (.gpr 27#5) 0xfffffffffffffff2#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 2#5) (.xzr) (.xzr) .EQ },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.UnscaledOffset (.gpr 27#5) 0xfffffffffffffff3#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 2#5) (.xzr) (.xzr) .EQ },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.UnscaledOffset (.gpr 27#5) 0xfffffffffffffff4#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 2#5) (.xzr) (.xzr) .EQ },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.UnscaledOffset (.gpr 27#5) 0xfffffffffffffff5#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 2#5) (.xzr) (.xzr) .EQ },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.UnscaledOffset (.gpr 27#5) 0xfffffffffffffff6#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 2#5) (.xzr) (.xzr) .EQ },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.UnscaledOffset (.gpr 27#5) 0xfffffffffffffff7#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 2#5) (.xzr) (.xzr) .EQ },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.UnscaledOffset (.gpr 27#5) 0xfffffffffffffff8#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 2#5) (.xzr) (.xzr) .EQ },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.UnscaledOffset (.gpr 27#5) 0xfffffffffffffff9#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 2#5) (.xzr) (.xzr) .EQ },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.UnscaledOffset (.gpr 27#5) 0xfffffffffffffffa#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 2#5) (.xzr) (.xzr) .EQ },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.UnscaledOffset (.gpr 27#5) 0xfffffffffffffffb#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 }
    ],
    term := none }

-- Block 135 (%0=x19, %1=x26, %2=x23, %3=x24, %4=x21, %5=x22, %6=x20, %7=slot0, %8=slot3, %9=x25)
@[expose] def sendMTFValues_ir_135 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [9, 8],  -- %10
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 11],  -- %12
      .pure (.const32 0x1#32) [],  -- %13
      .pure (.const64 0xfffffffffffffff1#64) [],  -- %14
      .pure .add64 [4, 0],  -- %15
      .load .B8 false false 0,  -- %16
      .pure (.const32 0x0#32) [],  -- %17
      .pure .sub32 [1, 0],  -- %18
      .pure .subFlags32 [2, 1],  -- %19
      .pure (.const32 0x0#32) [],  -- %20
      .pure (.const32 0x0#32) [],  -- %21
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %22
      .pure .zext32to64 [9],  -- %23
      .pure .zext32to64 [1],  -- %24
      .call 3 [12, 1, 0] 0,  -- call (void)
      .pure (.const64 0xfffffffffffffff2#64) [],  -- %25
      .pure .add64 [15, 0],  -- %26
      .load .B8 false false 0,  -- %27
      .pure (.const64 0x0#64) [],  -- %28
      .pure .or64 [0, 28],  -- %29
      .pure (.const32 0x1#32) [],  -- %30
      .pure (.const32 0x0#32) [],  -- %31
      .pure .sub32 [4, 0],  -- %32
      .pure .subFlags32 [5, 1],  -- %33
      .pure (.const32 0x0#32) [],  -- %34
      .pure (.const32 0x0#32) [],  -- %35
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %36
      .pure .zext32to64 [6],  -- %37
      .pure .zext32to64 [1],  -- %38
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0xfffffffffffffff3#64) [],  -- %39
      .pure .add64 [29, 0],  -- %40
      .load .B8 false false 0,  -- %41
      .pure (.const64 0x0#64) [],  -- %42
      .pure .or64 [0, 42],  -- %43
      .pure (.const32 0x1#32) [],  -- %44
      .pure (.const32 0x0#32) [],  -- %45
      .pure .sub32 [4, 0],  -- %46
      .pure .subFlags32 [5, 1],  -- %47
      .pure (.const32 0x0#32) [],  -- %48
      .pure (.const32 0x0#32) [],  -- %49
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %50
      .pure .zext32to64 [6],  -- %51
      .pure .zext32to64 [1],  -- %52
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0xfffffffffffffff4#64) [],  -- %53
      .pure .add64 [43, 0],  -- %54
      .load .B8 false false 0,  -- %55
      .pure (.const64 0x0#64) [],  -- %56
      .pure .or64 [0, 56],  -- %57
      .pure (.const32 0x1#32) [],  -- %58
      .pure (.const32 0x0#32) [],  -- %59
      .pure .sub32 [4, 0],  -- %60
      .pure .subFlags32 [5, 1],  -- %61
      .pure (.const32 0x0#32) [],  -- %62
      .pure (.const32 0x0#32) [],  -- %63
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %64
      .pure .zext32to64 [6],  -- %65
      .pure .zext32to64 [1],  -- %66
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0xfffffffffffffff5#64) [],  -- %67
      .pure .add64 [57, 0],  -- %68
      .load .B8 false false 0,  -- %69
      .pure (.const64 0x0#64) [],  -- %70
      .pure .or64 [0, 70],  -- %71
      .pure (.const32 0x1#32) [],  -- %72
      .pure (.const32 0x0#32) [],  -- %73
      .pure .sub32 [4, 0],  -- %74
      .pure .subFlags32 [5, 1],  -- %75
      .pure (.const32 0x0#32) [],  -- %76
      .pure (.const32 0x0#32) [],  -- %77
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %78
      .pure .zext32to64 [6],  -- %79
      .pure .zext32to64 [1],  -- %80
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0xfffffffffffffff6#64) [],  -- %81
      .pure .add64 [71, 0],  -- %82
      .load .B8 false false 0,  -- %83
      .pure (.const64 0x0#64) [],  -- %84
      .pure .or64 [0, 84],  -- %85
      .pure (.const32 0x1#32) [],  -- %86
      .pure (.const32 0x0#32) [],  -- %87
      .pure .sub32 [4, 0],  -- %88
      .pure .subFlags32 [5, 1],  -- %89
      .pure (.const32 0x0#32) [],  -- %90
      .pure (.const32 0x0#32) [],  -- %91
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %92
      .pure .zext32to64 [6],  -- %93
      .pure .zext32to64 [1],  -- %94
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0xfffffffffffffff7#64) [],  -- %95
      .pure .add64 [85, 0],  -- %96
      .load .B8 false false 0,  -- %97
      .pure (.const64 0x0#64) [],  -- %98
      .pure .or64 [0, 98],  -- %99
      .pure (.const32 0x1#32) [],  -- %100
      .pure (.const32 0x0#32) [],  -- %101
      .pure .sub32 [4, 0],  -- %102
      .pure .subFlags32 [5, 1],  -- %103
      .pure (.const32 0x0#32) [],  -- %104
      .pure (.const32 0x0#32) [],  -- %105
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %106
      .pure .zext32to64 [6],  -- %107
      .pure .zext32to64 [1],  -- %108
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0xfffffffffffffff8#64) [],  -- %109
      .pure .add64 [99, 0],  -- %110
      .load .B8 false false 0,  -- %111
      .pure (.const64 0x0#64) [],  -- %112
      .pure .or64 [0, 112],  -- %113
      .pure (.const32 0x1#32) [],  -- %114
      .pure (.const32 0x0#32) [],  -- %115
      .pure .sub32 [4, 0],  -- %116
      .pure .subFlags32 [5, 1],  -- %117
      .pure (.const32 0x0#32) [],  -- %118
      .pure (.const32 0x0#32) [],  -- %119
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %120
      .pure .zext32to64 [6],  -- %121
      .pure .zext32to64 [1],  -- %122
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0xfffffffffffffff9#64) [],  -- %123
      .pure .add64 [113, 0],  -- %124
      .load .B8 false false 0,  -- %125
      .pure (.const64 0x0#64) [],  -- %126
      .pure .or64 [0, 126],  -- %127
      .pure (.const32 0x1#32) [],  -- %128
      .pure (.const32 0x0#32) [],  -- %129
      .pure .sub32 [4, 0],  -- %130
      .pure .subFlags32 [5, 1],  -- %131
      .pure (.const32 0x0#32) [],  -- %132
      .pure (.const32 0x0#32) [],  -- %133
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %134
      .pure .zext32to64 [6],  -- %135
      .pure .zext32to64 [1],  -- %136
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0xfffffffffffffffa#64) [],  -- %137
      .pure .add64 [127, 0],  -- %138
      .load .B8 false false 0,  -- %139
      .pure (.const64 0x0#64) [],  -- %140
      .pure .or64 [0, 140],  -- %141
      .pure (.const32 0x1#32) [],  -- %142
      .pure (.const32 0x0#32) [],  -- %143
      .pure .sub32 [4, 0],  -- %144
      .pure .subFlags32 [5, 1],  -- %145
      .pure (.const32 0x0#32) [],  -- %146
      .pure (.const32 0x0#32) [],  -- %147
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %148
      .pure .zext32to64 [6],  -- %149
      .pure .zext32to64 [1],  -- %150
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0xfffffffffffffffb#64) [],  -- %151
      .pure .add64 [141, 0],  -- %152
      .load .B8 false false 0,  -- %153
      .pure (.const64 0x0#64) [],  -- %154
      .pure .or64 [0, 154],  -- %155
      .pure (.const32 0x1#32) [],  -- %156
      .pure .zext32to64 [3],  -- %157
      .pure .zext32to64 [1]  -- %158
    ],
    term := .jump 136 [1, 3, 0, 148, 158, 157, 156, 155, 154, 153, 152, 151, 150, 149] }

theorem sendMTFValues_blk135_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_135 sendMTFValues_blk_135 = true := by
  decide +kernel

theorem sendMTFValues_blk135_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 135 sendMTFValues_blk_135 == some sendMTFValues_ir_135) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_136 : List (BitVec 8) :=
  [0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xe2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0xc3#8, 0x5f#8, 0x38#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xe2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0xd3#8, 0x5f#8, 0x38#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xe2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0xe3#8, 0x5f#8, 0x38#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xe2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0xf3#8, 0x5f#8, 0x38#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xe2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0x03#8, 0x40#8, 0x39#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xe2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x9a#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def sendMTFValues_blk_136 : FnMachBlock :=
  { startOff := 5708,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 2#5) (.xzr) (.xzr) .EQ },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.UnscaledOffset (.gpr 27#5) 0xfffffffffffffffc#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 2#5) (.xzr) (.xzr) .EQ },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.UnscaledOffset (.gpr 27#5) 0xfffffffffffffffd#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 2#5) (.xzr) (.xzr) .EQ },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.UnscaledOffset (.gpr 27#5) 0xfffffffffffffffe#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 2#5) (.xzr) (.xzr) .EQ },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.UnscaledOffset (.gpr 27#5) 0xffffffffffffffff#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 2#5) (.xzr) (.xzr) .EQ },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 27#5) 0x0#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 2#5) (.xzr) (.xzr) .EQ },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 }
    ],
    term := some { inst := .b 0xfffffffffffffe68#64 } }

-- Block 136 (%0=x8, %1=x0, %2=x1, %3=x27, %4=x19, %5=x26, %6=x23, %7=x24, %8=x21, %9=x22, %10=x20, %11=slot0, %12=slot3, %13=x25)
@[expose] def sendMTFValues_ir_136 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [13],  -- %14
      .pure (.const32 0x0#32) [],  -- %15
      .pure .sub32 [1, 0],  -- %16
      .pure .subFlags32 [2, 1],  -- %17
      .pure (.const32 0x0#32) [],  -- %18
      .pure (.const32 0x0#32) [],  -- %19
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %20
      .pure .zext32to64 [0],  -- %21
      .call 3 [20, 19, 0] 0,  -- call (void)
      .pure (.const64 0xfffffffffffffffc#64) [],  -- %22
      .pure .add64 [19, 0],  -- %23
      .load .B8 false false 0,  -- %24
      .pure (.const64 0x0#64) [],  -- %25
      .pure .or64 [0, 21],  -- %26
      .pure (.const32 0x1#32) [],  -- %27
      .pure (.const32 0x0#32) [],  -- %28
      .pure .sub32 [4, 0],  -- %29
      .pure .subFlags32 [5, 1],  -- %30
      .pure (.const32 0x0#32) [],  -- %31
      .pure (.const32 0x0#32) [],  -- %32
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %33
      .pure .zext32to64 [6],  -- %34
      .pure .zext32to64 [1],  -- %35
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0xfffffffffffffffd#64) [],  -- %36
      .pure .add64 [33, 0],  -- %37
      .load .B8 false false 0,  -- %38
      .pure (.const64 0x0#64) [],  -- %39
      .pure .or64 [0, 35],  -- %40
      .pure (.const32 0x1#32) [],  -- %41
      .pure (.const32 0x0#32) [],  -- %42
      .pure .sub32 [4, 0],  -- %43
      .pure .subFlags32 [5, 1],  -- %44
      .pure (.const32 0x0#32) [],  -- %45
      .pure (.const32 0x0#32) [],  -- %46
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %47
      .pure .zext32to64 [6],  -- %48
      .pure .zext32to64 [1],  -- %49
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0xfffffffffffffffe#64) [],  -- %50
      .pure .add64 [47, 0],  -- %51
      .load .B8 false false 0,  -- %52
      .pure (.const64 0x0#64) [],  -- %53
      .pure .or64 [0, 49],  -- %54
      .pure (.const32 0x1#32) [],  -- %55
      .pure (.const32 0x0#32) [],  -- %56
      .pure .sub32 [4, 0],  -- %57
      .pure .subFlags32 [5, 1],  -- %58
      .pure (.const32 0x0#32) [],  -- %59
      .pure (.const32 0x0#32) [],  -- %60
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %61
      .pure .zext32to64 [6],  -- %62
      .pure .zext32to64 [1],  -- %63
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0xffffffffffffffff#64) [],  -- %64
      .pure .add64 [61, 0],  -- %65
      .load .B8 false false 0,  -- %66
      .pure (.const64 0x0#64) [],  -- %67
      .pure .or64 [0, 63],  -- %68
      .pure (.const32 0x1#32) [],  -- %69
      .pure (.const32 0x0#32) [],  -- %70
      .pure .sub32 [4, 0],  -- %71
      .pure .subFlags32 [5, 1],  -- %72
      .pure (.const32 0x0#32) [],  -- %73
      .pure (.const32 0x0#32) [],  -- %74
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %75
      .pure .zext32to64 [6],  -- %76
      .pure .zext32to64 [1],  -- %77
      .call 3 [9, 1, 0] 0,  -- call (void)
      .load .B8 false false 74,  -- %78
      .pure (.const64 0x0#64) [],  -- %79
      .pure .or64 [0, 75],  -- %80
      .pure (.const32 0x1#32) [],  -- %81
      .pure (.const32 0x0#32) [],  -- %82
      .pure .sub32 [4, 0],  -- %83
      .pure .subFlags32 [5, 1],  -- %84
      .pure (.const32 0x0#32) [],  -- %85
      .pure (.const32 0x0#32) [],  -- %86
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %87
      .pure .zext32to64 [6],  -- %88
      .pure .zext32to64 [1],  -- %89
      .call 3 [9, 1, 0] 0  -- call (void)
    ],
    term := .jump 133 [84, 85, 83, 82, 81, 80, 79, 78, 77, 76] }

theorem sendMTFValues_blk136_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_136 sendMTFValues_blk_136 = true := by
  decide +kernel

theorem sendMTFValues_blk136_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 136 sendMTFValues_blk_136 == some sendMTFValues_ir_136) = true := by
  decide +kernel

@[expose] def sendMTFValues_shard5_chunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], sendMTFValues_blkBytes_130), ([], sendMTFValues_blkBytes_131), ([], sendMTFValues_blkBytes_132), ([], sendMTFValues_blkBytes_133), ([], sendMTFValues_blkBytes_134), ([], sendMTFValues_blkBytes_135), ([], sendMTFValues_blkBytes_136)]

@[expose] def sendMTFValues_shard5_blks : List FnMachBlock :=
  [sendMTFValues_blk_130, sendMTFValues_blk_131, sendMTFValues_blk_132, sendMTFValues_blk_133, sendMTFValues_blk_134, sendMTFValues_blk_135, sendMTFValues_blk_136]

@[expose] def sendMTFValues_shard5_irs : List BasicBlock :=
  [sendMTFValues_ir_130, sendMTFValues_ir_131, sendMTFValues_ir_132, sendMTFValues_ir_133, sendMTFValues_ir_134, sendMTFValues_ir_135, sendMTFValues_ir_136]

theorem sendMTFValues_shard5_mach :
    ListForall2 (fun (p : List (BitVec 8) × List (BitVec 8)) (b : FnMachBlock) => checkFnMachBlockBytes sendMTFValuesAtom.relocs p.2 b = true)
      sendMTFValues_shard5_chunks sendMTFValues_shard5_blks :=
  (.cons sendMTFValues_blk130_mach (.cons sendMTFValues_blk131_mach (.cons sendMTFValues_blk132_mach (.cons sendMTFValues_blk133_mach (.cons sendMTFValues_blk134_mach (.cons sendMTFValues_blk135_mach (.cons sendMTFValues_blk136_mach .nil)))))))

theorem sendMTFValues_shard5_lift :
    ListForall2 (fun (p : FnMachBlock × Nat) (ir : BasicBlock) => (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints p.2 p.1 .sysv == some ir) = true)
      (sendMTFValues_shard5_blks.zipIdx 130) sendMTFValues_shard5_irs :=
  (.cons sendMTFValues_blk130_lift (.cons sendMTFValues_blk131_lift (.cons sendMTFValues_blk132_lift (.cons sendMTFValues_blk133_lift (.cons sendMTFValues_blk134_lift (.cons sendMTFValues_blk135_lift (.cons sendMTFValues_blk136_lift .nil)))))))

end Bzip2ProofLib.Decomp.sendMTFValues
