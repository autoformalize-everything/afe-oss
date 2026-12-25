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

@[expose] def sendMTFValues_blkBytes_64 : List (BitVec 8) :=
  [0x31#8, 0x02#8, 0x01#8, 0x0b#8, 0x44#8, 0x0c#8, 0x40#8, 0x29#8, 0xa1#8, 0x75#8, 0x40#8, 0x79#8, 0x42#8, 0x08#8, 0x40#8, 0xb9#8, 0xa5#8, 0x81#8, 0x40#8, 0x79#8, 0x52#8, 0x02#8, 0x03#8, 0x0b#8, 0xa3#8, 0x79#8, 0x40#8, 0x79#8, 0x00#8, 0x00#8, 0x04#8, 0x0b#8, 0xce#8, 0x01#8, 0x00#8, 0x0b#8, 0xef#8, 0x01#8, 0x12#8, 0x0b#8, 0x12#8, 0x13#8, 0x01#8, 0x8b#8, 0x00#8, 0x13#8, 0x03#8, 0x8b#8, 0x31#8, 0x02#8, 0x02#8, 0x0b#8, 0xa1#8, 0x7d#8, 0x40#8, 0x79#8, 0x10#8, 0x02#8, 0x11#8, 0x0b#8, 0x51#8, 0x0a#8, 0x40#8, 0x29#8, 0x03#8, 0x10#8, 0x40#8, 0x29#8, 0x01#8, 0x13#8, 0x01#8, 0x8b#8, 0x52#8, 0x0a#8, 0x40#8, 0xb9#8, 0x00#8, 0x08#8, 0x40#8, 0xb9#8, 0x31#8, 0x02#8, 0x03#8, 0x0b#8, 0x52#8, 0x02#8, 0x00#8, 0x0b#8, 0x42#8, 0x00#8, 0x04#8, 0x0b#8, 0x23#8, 0x00#8, 0x40#8, 0x29#8, 0x04#8, 0x13#8, 0x05#8, 0x8b#8, 0x21#8, 0x08#8, 0x40#8, 0xb9#8, 0x31#8, 0x02#8, 0x03#8, 0x0b#8, 0xa3#8, 0x85#8, 0x40#8, 0x79#8, 0x40#8, 0x00#8, 0x00#8, 0x0b#8, 0x82#8, 0x14#8, 0x40#8, 0x29#8, 0x52#8, 0x02#8, 0x01#8, 0x0b#8, 0x01#8, 0x13#8, 0x03#8, 0x8b#8, 0xa3#8, 0x89#8, 0x40#8, 0x79#8, 0x31#8, 0x02#8, 0x02#8, 0x0b#8, 0x00#8, 0x00#8, 0x05#8, 0x0b#8, 0x82#8, 0x08#8, 0x40#8, 0xb9#8, 0x24#8, 0x14#8, 0x40#8, 0x29#8, 0x03#8, 0x13#8, 0x03#8, 0x8b#8, 0x52#8, 0x02#8, 0x02#8, 0x0b#8, 0x21#8, 0x08#8, 0x40#8, 0xb9#8, 0xa2#8, 0x8d#8, 0x40#8, 0x79#8, 0x31#8, 0x02#8, 0x04#8, 0x0b#8, 0x00#8, 0x00#8, 0x05#8, 0x0b#8, 0x52#8, 0x02#8, 0x01#8, 0x0b#8, 0x64#8, 0x14#8, 0x40#8, 0x29#8, 0x01#8, 0x13#8, 0x02#8, 0x8b#8, 0xa2#8, 0x91#8, 0x40#8, 0x79#8, 0x63#8, 0x08#8, 0x40#8, 0xb9#8, 0x31#8, 0x02#8, 0x04#8, 0x0b#8, 0x02#8, 0x13#8, 0x02#8, 0x8b#8, 0x52#8, 0x02#8, 0x03#8, 0x0b#8, 0x24#8, 0x18#8, 0x40#8, 0x29#8, 0x21#8, 0x08#8, 0x40#8, 0xb9#8, 0x00#8, 0x00#8, 0x05#8, 0x0b#8, 0xa5#8, 0xa1#8, 0x40#8, 0x79#8, 0x52#8, 0x02#8, 0x01#8, 0x0b#8, 0x31#8, 0x02#8, 0x04#8, 0x0b#8, 0x00#8, 0x00#8, 0x06#8, 0x0b#8, 0x43#8, 0x04#8, 0x40#8, 0x29#8, 0xa4#8, 0x95#8, 0x40#8, 0x79#8, 0x42#8, 0x08#8, 0x40#8, 0xb9#8, 0x05#8, 0x13#8, 0x05#8, 0x8b#8, 0x31#8, 0x02#8, 0x03#8, 0x0b#8, 0xa3#8, 0x99#8, 0x40#8, 0x79#8]

@[expose] def sendMTFValues_blk_64 : FnMachBlock :=
  { startOff := 2856,
    insts := [
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 1#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 4#5) (.gpr 3#5) (.Offset (.gpr 2#5) 0x0#64) },
      { inst := .ldr .W32 .H16 false (.gpr 1#5) (.Offset (.gpr 13#5) 0x3a#64) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.Offset (.gpr 2#5) 0x8#64) },
      { inst := .ldr .W32 .H16 false (.gpr 5#5) (.Offset (.gpr 13#5) 0x40#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 18#5) (.gpr 18#5) (.gpr 3#5) .LSL 0 },
      { inst := .ldr .W32 .H16 false (.gpr 3#5) (.Offset (.gpr 13#5) 0x3c#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 4#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 14#5) (.gpr 14#5) (.gpr 0#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 15#5) (.gpr 15#5) (.gpr 18#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 18#5) (.gpr 24#5) (.gpr 1#5) .LSL 4 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 24#5) (.gpr 3#5) .LSL 4 },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 2#5) .LSL 0 },
      { inst := .ldr .W32 .H16 false (.gpr 1#5) (.Offset (.gpr 13#5) 0x3e#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 16#5) (.gpr 16#5) (.gpr 17#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 17#5) (.gpr 2#5) (.Offset (.gpr 18#5) 0x0#64) },
      { inst := .ldp .W32 false (.gpr 3#5) (.gpr 4#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 1#5) (.gpr 24#5) (.gpr 1#5) .LSL 4 },
      { inst := .ldr .W32 .W32 false (.gpr 18#5) (.Offset (.gpr 18#5) 0x8#64) },
      { inst := .ldr .W32 .W32 false (.gpr 0#5) (.Offset (.gpr 0#5) 0x8#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 3#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 18#5) (.gpr 18#5) (.gpr 0#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 2#5) (.gpr 2#5) (.gpr 4#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 3#5) (.gpr 0#5) (.Offset (.gpr 1#5) 0x0#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 4#5) (.gpr 24#5) (.gpr 5#5) .LSL 4 },
      { inst := .ldr .W32 .W32 false (.gpr 1#5) (.Offset (.gpr 1#5) 0x8#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 3#5) .LSL 0 },
      { inst := .ldr .W32 .H16 false (.gpr 3#5) (.Offset (.gpr 13#5) 0x42#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 0#5) (.gpr 2#5) (.gpr 0#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 2#5) (.gpr 5#5) (.Offset (.gpr 4#5) 0x0#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 18#5) (.gpr 18#5) (.gpr 1#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 1#5) (.gpr 24#5) (.gpr 3#5) .LSL 4 },
      { inst := .ldr .W32 .H16 false (.gpr 3#5) (.Offset (.gpr 13#5) 0x44#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 2#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 5#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.Offset (.gpr 4#5) 0x8#64) },
      { inst := .ldp .W32 false (.gpr 4#5) (.gpr 5#5) (.Offset (.gpr 1#5) 0x0#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 3#5) (.gpr 24#5) (.gpr 3#5) .LSL 4 },
      { inst := .addSubShift .W32 .ADD (.gpr 18#5) (.gpr 18#5) (.gpr 2#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 1#5) (.Offset (.gpr 1#5) 0x8#64) },
      { inst := .ldr .W32 .H16 false (.gpr 2#5) (.Offset (.gpr 13#5) 0x46#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 4#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 5#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 18#5) (.gpr 18#5) (.gpr 1#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 4#5) (.gpr 5#5) (.Offset (.gpr 3#5) 0x0#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 1#5) (.gpr 24#5) (.gpr 2#5) .LSL 4 },
      { inst := .ldr .W32 .H16 false (.gpr 2#5) (.Offset (.gpr 13#5) 0x48#64) },
      { inst := .ldr .W32 .W32 false (.gpr 3#5) (.Offset (.gpr 3#5) 0x8#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 4#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 2#5) (.gpr 24#5) (.gpr 2#5) .LSL 4 },
      { inst := .addSubShift .W32 .ADD (.gpr 18#5) (.gpr 18#5) (.gpr 3#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 4#5) (.gpr 6#5) (.Offset (.gpr 1#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 1#5) (.Offset (.gpr 1#5) 0x8#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 5#5) .LSL 0 },
      { inst := .ldr .W32 .H16 false (.gpr 5#5) (.Offset (.gpr 13#5) 0x50#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 18#5) (.gpr 18#5) (.gpr 1#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 4#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 6#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 3#5) (.gpr 1#5) (.Offset (.gpr 2#5) 0x0#64) },
      { inst := .ldr .W32 .H16 false (.gpr 4#5) (.Offset (.gpr 13#5) 0x4a#64) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.Offset (.gpr 2#5) 0x8#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 5#5) (.gpr 24#5) (.gpr 5#5) .LSL 4 },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 3#5) .LSL 0 },
      { inst := .ldr .W32 .H16 false (.gpr 3#5) (.Offset (.gpr 13#5) 0x4c#64) }
    ],
    term := none }

-- Block 64 (%0=x17, %1=x1, %2=x2, %3=x13, %4=x18, %5=x0, %6=x14, %7=x15, %8=x24, %9=x16, %10=x21, %11=x30, %12=x22, %13=x12, %14=x23, %15=x28, %16=x10, %17=x27, %18=x25, %19=x11, %20=x19, %21=x9, %22=x8, %23=x7, %24=x20, %25=slot1, %26=slot3, %27=slot0)
@[expose] def sendMTFValues_ir_64 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [27],  -- %28
      .pure .trunc64to32 [27],  -- %29
      .pure .add32 [1, 0],  -- %30
      .load .X64 false true 28,  -- %31
      .pure .trunc64to32 [0],  -- %32
      .pure (.lsr64Imm 32) [1],  -- %33
      .pure .trunc64to32 [0],  -- %34
      .pure (.const64 0x3a#64) [],  -- %35
      .pure .add64 [32, 0],  -- %36
      .load .H16 false false 0,  -- %37
      .pure (.const64 0x8#64) [],  -- %38
      .pure .add64 [36, 0],  -- %39
      .load .W32 false false 0,  -- %40
      .pure (.const64 0x40#64) [],  -- %41
      .pure .add64 [38, 0],  -- %42
      .load .H16 false false 0,  -- %43
      .pure .trunc64to32 [39],  -- %44
      .pure .add32 [0, 10],  -- %45
      .pure (.const64 0x3c#64) [],  -- %46
      .pure .add64 [43, 0],  -- %47
      .load .H16 false false 0,  -- %48
      .pure .trunc64to32 [43],  -- %49
      .pure .add32 [0, 17],  -- %50
      .pure .trunc64to32 [44],  -- %51
      .pure .add32 [0, 1],  -- %52
      .pure .trunc64to32 [45],  -- %53
      .pure .add32 [0, 8],  -- %54
      .pure .zext32to64 [17],  -- %55
      .pure (.shl64Imm 4) [0],  -- %56
      .pure .add64 [48, 0],  -- %57
      .pure .zext32to64 [9],  -- %58
      .pure (.shl64Imm 4) [0],  -- %59
      .pure .add64 [51, 0],  -- %60
      .pure .add32 [30, 20],  -- %61
      .pure (.const64 0x3e#64) [],  -- %62
      .pure .add64 [59, 0],  -- %63
      .load .H16 false false 0,  -- %64
      .pure .trunc64to32 [55],  -- %65
      .pure .add32 [0, 4],  -- %66
      .load .X64 false true 9,  -- %67
      .pure .trunc64to32 [0],  -- %68
      .pure (.lsr64Imm 32) [1],  -- %69
      .pure .trunc64to32 [0],  -- %70
      .load .X64 false true 10,  -- %71
      .pure .trunc64to32 [0],  -- %72
      .pure (.lsr64Imm 32) [1],  -- %73
      .pure .trunc64to32 [0],  -- %74
      .pure .zext32to64 [10],  -- %75
      .pure (.shl64Imm 4) [0],  -- %76
      .pure .add64 [68, 0],  -- %77
      .pure (.const64 0x8#64) [],  -- %78
      .pure .add64 [21, 0],  -- %79
      .load .W32 false false 0,  -- %80
      .pure (.const64 0x8#64) [],  -- %81
      .pure .add64 [21, 0],  -- %82
      .load .W32 false false 0,  -- %83
      .pure .add32 [15, 11],  -- %84
      .pure .add32 [4, 1],  -- %85
      .pure .add32 [15, 11],  -- %86
      .load .X64 false true 9,  -- %87
      .pure .trunc64to32 [0],  -- %88
      .pure (.lsr64Imm 32) [1],  -- %89
      .pure .trunc64to32 [0],  -- %90
      .pure .zext32to64 [47],  -- %91
      .pure (.shl64Imm 4) [0],  -- %92
      .pure .add64 [84, 0],  -- %93
      .pure (.const64 0x8#64) [],  -- %94
      .pure .add64 [17, 0],  -- %95
      .load .W32 false false 0,  -- %96
      .pure .add32 [12, 8],  -- %97
      .pure (.const64 0x42#64) [],  -- %98
      .pure .add64 [95, 0],  -- %99
      .load .H16 false false 0,  -- %100
      .pure .add32 [14, 10],  -- %101
      .load .X64 false true 8,  -- %102
      .pure .trunc64to32 [0],  -- %103
      .pure (.lsr64Imm 32) [1],  -- %104
      .pure .trunc64to32 [0],  -- %105
      .pure .add32 [20, 9],  -- %106
      .pure .zext32to64 [6],  -- %107
      .pure (.shl64Imm 4) [0],  -- %108
      .pure .add64 [100, 0],  -- %109
      .pure (.const64 0x44#64) [],  -- %110
      .pure .add64 [107, 0],  -- %111
      .load .H16 false false 0,  -- %112
      .pure .add32 [15, 9],  -- %113
      .pure .add32 [12, 8],  -- %114
      .pure (.const64 0x8#64) [],  -- %115
      .pure .add64 [22, 0],  -- %116
      .load .W32 false false 0,  -- %117
      .load .X64 false true 8,  -- %118
      .pure .trunc64to32 [0],  -- %119
      .pure (.lsr64Imm 32) [1],  -- %120
      .pure .trunc64to32 [0],  -- %121
      .pure .zext32to64 [9],  -- %122
      .pure (.shl64Imm 4) [0],  -- %123
      .pure .add64 [115, 0],  -- %124
      .pure .add32 [18, 7],  -- %125
      .pure (.const64 0x8#64) [],  -- %126
      .pure .add64 [17, 0],  -- %127
      .load .W32 false false 0,  -- %128
      .pure (.const64 0x46#64) [],  -- %129
      .pure .add64 [126, 0],  -- %130
      .load .H16 false false 0,  -- %131
      .pure .add32 [18, 12],  -- %132
      .pure .add32 [18, 11],  -- %133
      .pure .add32 [8, 5],  -- %134
      .load .X64 false true 10,  -- %135
      .pure .trunc64to32 [0],  -- %136
      .pure (.lsr64Imm 32) [1],  -- %137
      .pure .trunc64to32 [0],  -- %138
      .pure .zext32to64 [7],  -- %139
      .pure (.shl64Imm 4) [0],  -- %140
      .pure .add64 [132, 0],  -- %141
      .pure (.const64 0x48#64) [],  -- %142
      .pure .add64 [139, 0],  -- %143
      .load .H16 false false 0,  -- %144
      .pure (.const64 0x8#64) [],  -- %145
      .pure .add64 [21, 0],  -- %146
      .load .W32 false false 0,  -- %147
      .pure .add32 [15, 11],  -- %148
      .pure .zext32to64 [4],  -- %149
      .pure (.shl64Imm 4) [0],  -- %150
      .pure .add64 [142, 0],  -- %151
      .pure .add32 [17, 4],  -- %152
      .load .X64 false true 11,  -- %153
      .pure .trunc64to32 [0],  -- %154
      .pure (.lsr64Imm 32) [1],  -- %155
      .pure .trunc64to32 [0],  -- %156
      .pure (.const64 0x8#64) [],  -- %157
      .pure .add64 [16, 0],  -- %158
      .load .W32 false false 0,  -- %159
      .pure .add32 [26, 21],  -- %160
      .pure (.const64 0x50#64) [],  -- %161
      .pure .add64 [158, 0],  -- %162
      .load .H16 false false 0,  -- %163
      .pure .add32 [11, 4],  -- %164
      .pure .add32 [16, 10],  -- %165
      .pure .add32 [5, 9],  -- %166
      .load .X64 false true 15,  -- %167
      .pure .trunc64to32 [0],  -- %168
      .pure (.lsr64Imm 32) [1],  -- %169
      .pure .trunc64to32 [0],  -- %170
      .pure (.const64 0x4a#64) [],  -- %171
      .pure .add64 [168, 0],  -- %172
      .load .H16 false false 0,  -- %173
      .pure (.const64 0x8#64) [],  -- %174
      .pure .add64 [23, 0],  -- %175
      .load .W32 false false 0,  -- %176
      .pure .zext32to64 [13],  -- %177
      .pure (.shl64Imm 4) [0],  -- %178
      .pure .add64 [170, 0],  -- %179
      .pure .add32 [14, 11],  -- %180
      .pure (.const64 0x4c#64) [],  -- %181
      .pure .add64 [178, 0],  -- %182
      .load .H16 false false 0,  -- %183
      .pure .zext32to64 [131],  -- %184
      .pure .zext32to64 [4],  -- %185
      .pure .zext32to64 [19],  -- %186
      .pure .zext32to64 [16],  -- %187
      .pure .zext32to64 [14],  -- %188
      .pure .zext32to64 [134],  -- %189
      .pure .zext32to64 [25],  -- %190
      .pure .zext32to64 [14],  -- %191
      .pure .zext32to64 [8],  -- %192
      .pure .zext32to64 [126]  -- %193
    ],
    term := .jump 65 [9, 8, 7, 6, 185, 5, 4, 3, 2, 1, 0, 190, 14, 183, 182, 181, 180, 179, 178, 177, 176, 175, 174, 173, 172, 171, 170, 169, 168, 167, 166] }

theorem sendMTFValues_blk64_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_64 sendMTFValues_blk_64 = true := by
  decide +kernel

theorem sendMTFValues_blk64_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 64 sendMTFValues_blk_64 == some sendMTFValues_ir_64) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_65 : List (BitVec 8) :=
  [0xce#8, 0x01#8, 0x11#8, 0x0b#8, 0x11#8, 0x00#8, 0x01#8, 0x0b#8, 0x00#8, 0x13#8, 0x04#8, 0x8b#8, 0xef#8, 0x01#8, 0x11#8, 0x0b#8, 0x51#8, 0x02#8, 0x02#8, 0x0b#8, 0x12#8, 0x13#8, 0x03#8, 0x8b#8, 0x10#8, 0x02#8, 0x11#8, 0x0b#8, 0xb1#8, 0x9d#8, 0x40#8, 0x79#8, 0x01#8, 0x08#8, 0x40#8, 0x29#8, 0x43#8, 0x12#8, 0x40#8, 0x29#8, 0x11#8, 0x13#8, 0x11#8, 0x8b#8, 0x00#8, 0x08#8, 0x40#8, 0xb9#8, 0x52#8, 0x0a#8, 0x40#8, 0xb9#8, 0x21#8, 0x00#8, 0x03#8, 0x0b#8, 0x42#8, 0x00#8, 0x04#8, 0x0b#8, 0x12#8, 0x00#8, 0x12#8, 0x0b#8, 0x23#8, 0x12#8, 0x40#8, 0x29#8, 0x31#8, 0x0a#8, 0x40#8, 0xb9#8, 0xa0#8, 0xa5#8, 0x40#8, 0x79#8, 0x21#8, 0x00#8, 0x03#8, 0x0b#8, 0x51#8, 0x02#8, 0x11#8, 0x0b#8, 0x00#8, 0x13#8, 0x00#8, 0x8b#8, 0xa3#8, 0x48#8, 0x40#8, 0x29#8, 0x42#8, 0x00#8, 0x04#8, 0x0b#8, 0xa4#8, 0xa9#8, 0x40#8, 0x79#8, 0x21#8, 0x00#8, 0x03#8, 0x0b#8, 0xa3#8, 0x08#8, 0x40#8, 0xb9#8, 0x52#8, 0x00#8, 0x12#8, 0x0b#8, 0x02#8, 0x14#8, 0x40#8, 0x29#8, 0x31#8, 0x02#8, 0x03#8, 0x0b#8, 0x03#8, 0x13#8, 0x04#8, 0x8b#8, 0xa4#8, 0xad#8, 0x40#8, 0x79#8, 0x00#8, 0x08#8, 0x40#8, 0xb9#8, 0x21#8, 0x00#8, 0x02#8, 0x0b#8, 0x52#8, 0x02#8, 0x05#8, 0x0b#8, 0x04#8, 0x13#8, 0x04#8, 0x8b#8, 0x62#8, 0x14#8, 0x40#8, 0x29#8, 0x31#8, 0x02#8, 0x00#8, 0x0b#8, 0x60#8, 0x08#8, 0x40#8, 0xb9#8, 0xa3#8, 0xb1#8, 0x40#8, 0x79#8, 0x21#8, 0x00#8, 0x02#8, 0x0b#8, 0x52#8, 0x02#8, 0x05#8, 0x0b#8, 0x31#8, 0x02#8, 0x00#8, 0x0b#8, 0x82#8, 0x14#8, 0x40#8, 0x29#8, 0x00#8, 0x13#8, 0x03#8, 0x8b#8, 0xa3#8, 0xb5#8, 0x40#8, 0x79#8, 0x21#8, 0x00#8, 0x02#8, 0x0b#8, 0x82#8, 0x08#8, 0x40#8, 0xb9#8, 0x03#8, 0x13#8, 0x03#8, 0x8b#8, 0x04#8, 0x18#8, 0x40#8, 0x29#8, 0x00#8, 0x08#8, 0x40#8, 0xb9#8, 0x31#8, 0x02#8, 0x02#8, 0x0b#8, 0x52#8, 0x02#8, 0x05#8, 0x0b#8, 0x31#8, 0x02#8, 0x00#8, 0x0b#8, 0x21#8, 0x00#8, 0x04#8, 0x0b#8, 0x52#8, 0x02#8, 0x06#8, 0x0b#8, 0x62#8, 0x00#8, 0x40#8, 0x29#8, 0xa4#8, 0xb9#8, 0x40#8, 0x79#8, 0x21#8, 0x00#8, 0x02#8, 0x0b#8, 0x62#8, 0x08#8, 0x40#8, 0xb9#8, 0xa3#8, 0xbd#8, 0x40#8, 0x79#8, 0x52#8, 0x02#8, 0x00#8, 0x0b#8, 0x00#8, 0x13#8, 0x04#8, 0x8b#8, 0xce#8, 0x01#8, 0x01#8, 0x0b#8]

@[expose] def sendMTFValues_blk_65 : FnMachBlock :=
  { startOff := 3112,
    insts := [
      { inst := .addSubShift .W32 .ADD (.gpr 14#5) (.gpr 14#5) (.gpr 17#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 0#5) (.gpr 1#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 24#5) (.gpr 4#5) .LSL 4 },
      { inst := .addSubShift .W32 .ADD (.gpr 15#5) (.gpr 15#5) (.gpr 17#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 18#5) (.gpr 2#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 18#5) (.gpr 24#5) (.gpr 3#5) .LSL 4 },
      { inst := .addSubShift .W32 .ADD (.gpr 16#5) (.gpr 16#5) (.gpr 17#5) .LSL 0 },
      { inst := .ldr .W32 .H16 false (.gpr 17#5) (.Offset (.gpr 13#5) 0x4e#64) },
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
      { inst := .ldr .W32 .H16 false (.gpr 0#5) (.Offset (.gpr 13#5) 0x52#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 1#5) (.gpr 1#5) (.gpr 3#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 18#5) (.gpr 17#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 24#5) (.gpr 0#5) .LSL 4 },
      { inst := .ldp .W32 false (.gpr 3#5) (.gpr 18#5) (.Offset (.gpr 5#5) 0x0#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 2#5) (.gpr 2#5) (.gpr 4#5) .LSL 0 },
      { inst := .ldr .W32 .H16 false (.gpr 4#5) (.Offset (.gpr 13#5) 0x54#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 1#5) (.gpr 1#5) (.gpr 3#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 3#5) (.Offset (.gpr 5#5) 0x8#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 18#5) (.gpr 2#5) (.gpr 18#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 2#5) (.gpr 5#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 3#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 3#5) (.gpr 24#5) (.gpr 4#5) .LSL 4 },
      { inst := .ldr .W32 .H16 false (.gpr 4#5) (.Offset (.gpr 13#5) 0x56#64) },
      { inst := .ldr .W32 .W32 false (.gpr 0#5) (.Offset (.gpr 0#5) 0x8#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 1#5) (.gpr 1#5) (.gpr 2#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 18#5) (.gpr 18#5) (.gpr 5#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 4#5) (.gpr 24#5) (.gpr 4#5) .LSL 4 },
      { inst := .ldp .W32 false (.gpr 2#5) (.gpr 5#5) (.Offset (.gpr 3#5) 0x0#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 0#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 0#5) (.Offset (.gpr 3#5) 0x8#64) },
      { inst := .ldr .W32 .H16 false (.gpr 3#5) (.Offset (.gpr 13#5) 0x58#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 1#5) (.gpr 1#5) (.gpr 2#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 18#5) (.gpr 18#5) (.gpr 5#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 0#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 2#5) (.gpr 5#5) (.Offset (.gpr 4#5) 0x0#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 24#5) (.gpr 3#5) .LSL 4 },
      { inst := .ldr .W32 .H16 false (.gpr 3#5) (.Offset (.gpr 13#5) 0x5a#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 1#5) (.gpr 1#5) (.gpr 2#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.Offset (.gpr 4#5) 0x8#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 3#5) (.gpr 24#5) (.gpr 3#5) .LSL 4 },
      { inst := .ldp .W32 false (.gpr 4#5) (.gpr 6#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 0#5) (.Offset (.gpr 0#5) 0x8#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 2#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 18#5) (.gpr 18#5) (.gpr 5#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 0#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 1#5) (.gpr 1#5) (.gpr 4#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 18#5) (.gpr 18#5) (.gpr 6#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 2#5) (.gpr 0#5) (.Offset (.gpr 3#5) 0x0#64) },
      { inst := .ldr .W32 .H16 false (.gpr 4#5) (.Offset (.gpr 13#5) 0x5c#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 1#5) (.gpr 1#5) (.gpr 2#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.Offset (.gpr 3#5) 0x8#64) },
      { inst := .ldr .W32 .H16 false (.gpr 3#5) (.Offset (.gpr 13#5) 0x5e#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 18#5) (.gpr 18#5) (.gpr 0#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 24#5) (.gpr 4#5) .LSL 4 },
      { inst := .addSubShift .W32 .ADD (.gpr 14#5) (.gpr 14#5) (.gpr 1#5) .LSL 0 }
    ],
    term := none }

-- Block 65 (%0=x14, %1=x17, %2=x0, %3=x1, %4=x24, %5=x4, %6=x15, %7=x18, %8=x2, %9=x3, %10=x16, %11=x13, %12=x5, %13=x21, %14=x30, %15=x22, %16=x12, %17=x23, %18=x28, %19=x10, %20=x27, %21=x25, %22=x11, %23=x19, %24=x9, %25=x8, %26=x7, %27=x20, %28=slot1, %29=slot3, %30=slot0)
@[expose] def sendMTFValues_ir_65 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [30],  -- %31
      .pure .trunc64to32 [30],  -- %32
      .pure .add32 [1, 0],  -- %33
      .pure .trunc64to32 [31],  -- %34
      .pure .trunc64to32 [31],  -- %35
      .pure .add32 [1, 0],  -- %36
      .pure (.shl64Imm 4) [31],  -- %37
      .pure .add64 [33, 0],  -- %38
      .pure .trunc64to32 [32],  -- %39
      .pure .add32 [0, 3],  -- %40
      .pure .trunc64to32 [33],  -- %41
      .pure .trunc64to32 [33],  -- %42
      .pure .add32 [1, 0],  -- %43
      .pure (.shl64Imm 4) [34],  -- %44
      .pure .add64 [40, 0],  -- %45
      .pure .trunc64to32 [35],  -- %46
      .pure .add32 [0, 3],  -- %47
      .pure (.const64 0x4e#64) [],  -- %48
      .pure .add64 [37, 0],  -- %49
      .load .H16 false false 0,  -- %50
      .load .X64 false true 12,  -- %51
      .pure .trunc64to32 [0],  -- %52
      .pure (.lsr64Imm 32) [1],  -- %53
      .pure .trunc64to32 [0],  -- %54
      .load .X64 false true 9,  -- %55
      .pure .trunc64to32 [0],  -- %56
      .pure (.lsr64Imm 32) [1],  -- %57
      .pure .trunc64to32 [0],  -- %58
      .pure .zext32to64 [8],  -- %59
      .pure (.shl64Imm 4) [0],  -- %60
      .pure .add64 [56, 0],  -- %61
      .pure (.const64 0x8#64) [],  -- %62
      .pure .add64 [24, 0],  -- %63
      .load .W32 false false 0,  -- %64
      .pure (.const64 0x8#64) [],  -- %65
      .pure .add64 [20, 0],  -- %66
      .load .W32 false false 0,  -- %67
      .pure .add32 [15, 11],  -- %68
      .pure .add32 [14, 10],  -- %69
      .pure .add32 [5, 2],  -- %70
      .load .X64 false true 9,  -- %71
      .pure .trunc64to32 [0],  -- %72
      .pure (.lsr64Imm 32) [1],  -- %73
      .pure .trunc64to32 [0],  -- %74
      .pure (.const64 0x8#64) [],  -- %75
      .pure .add64 [14, 0],  -- %76
      .load .W32 false false 0,  -- %77
      .pure (.const64 0x52#64) [],  -- %78
      .pure .add64 [67, 0],  -- %79
      .load .H16 false false 0,  -- %80
      .pure .add32 [12, 8],  -- %81
      .pure .add32 [11, 4],  -- %82
      .pure .zext32to64 [2],  -- %83
      .pure (.shl64Imm 4) [0],  -- %84
      .pure .add64 [80, 0],  -- %85
      .load .X64 false true 73,  -- %86
      .pure .trunc64to32 [0],  -- %87
      .pure (.lsr64Imm 32) [1],  -- %88
      .pure .trunc64to32 [0],  -- %89
      .pure .add32 [20, 15],  -- %90
      .pure (.const64 0x54#64) [],  -- %91
      .pure .add64 [80, 0],  -- %92
      .load .H16 false false 0,  -- %93
      .pure .add32 [12, 6],  -- %94
      .pure (.const64 0x8#64) [],  -- %95
      .pure .add64 [83, 0],  -- %96
      .load .W32 false false 0,  -- %97
      .pure .add32 [7, 8],  -- %98
      .load .X64 false true 13,  -- %99
      .pure .trunc64to32 [0],  -- %100
      .pure (.lsr64Imm 32) [1],  -- %101
      .pure .trunc64to32 [0],  -- %102
      .pure .add32 [20, 5],  -- %103
      .pure .zext32to64 [10],  -- %104
      .pure (.shl64Imm 4) [0],  -- %105
      .pure .add64 [101, 0],  -- %106
      .pure (.const64 0x56#64) [],  -- %107
      .pure .add64 [96, 0],  -- %108
      .load .H16 false false 0,  -- %109
      .pure (.const64 0x8#64) [],  -- %110
      .pure .add64 [25, 0],  -- %111
      .load .W32 false false 0,  -- %112
      .pure .add32 [18, 12],  -- %113
      .pure .add32 [15, 11],  -- %114
      .pure .zext32to64 [5],  -- %115
      .pure (.shl64Imm 4) [0],  -- %116
      .pure .add64 [112, 0],  -- %117
      .load .X64 false true 11,  -- %118
      .pure .trunc64to32 [0],  -- %119
      .pure (.lsr64Imm 32) [1],  -- %120
      .pure .trunc64to32 [0],  -- %121
      .pure .add32 [18, 9],  -- %122
      .pure (.const64 0x8#64) [],  -- %123
      .pure .add64 [17, 0],  -- %124
      .load .W32 false false 0,  -- %125
      .pure (.const64 0x58#64) [],  -- %126
      .pure .add64 [115, 0],  -- %127
      .load .H16 false false 0,  -- %128
      .pure .add32 [15, 9],  -- %129
      .pure .add32 [15, 8],  -- %130
      .pure .add32 [8, 5],  -- %131
      .load .X64 false true 14,  -- %132
      .pure .trunc64to32 [0],  -- %133
      .pure (.lsr64Imm 32) [1],  -- %134
      .pure .trunc64to32 [0],  -- %135
      .pure .zext32to64 [7],  -- %136
      .pure (.shl64Imm 4) [0],  -- %137
      .pure .add64 [133, 0],  -- %138
      .pure (.const64 0x5a#64) [],  -- %139
      .pure .add64 [128, 0],  -- %140
      .load .H16 false false 0,  -- %141
      .pure .add32 [12, 8],  -- %142
      .pure (.const64 0x8#64) [],  -- %143
      .pure .add64 [26, 0],  -- %144
      .load .W32 false false 0,  -- %145
      .pure .zext32to64 [4],  -- %146
      .pure (.shl64Imm 4) [0],  -- %147
      .pure .add64 [143, 0],  -- %148
      .load .X64 false true 10,  -- %149
      .pure .trunc64to32 [0],  -- %150
      .pure (.lsr64Imm 32) [1],  -- %151
      .pure .trunc64to32 [0],  -- %152
      .pure (.const64 0x8#64) [],  -- %153
      .pure .add64 [15, 0],  -- %154
      .load .W32 false false 0,  -- %155
      .pure .add32 [24, 10],  -- %156
      .pure .add32 [26, 21],  -- %157
      .pure .add32 [1, 2],  -- %158
      .pure .add32 [16, 8],  -- %159
      .pure .add32 [2, 7],  -- %160
      .load .X64 false true 12,  -- %161
      .pure .trunc64to32 [0],  -- %162
      .pure (.lsr64Imm 32) [1],  -- %163
      .pure .trunc64to32 [0],  -- %164
      .pure (.const64 0x5c#64) [],  -- %165
      .pure .add64 [154, 0],  -- %166
      .load .H16 false false 0,  -- %167
      .pure .add32 [8, 5],  -- %168
      .pure (.const64 0x8#64) [],  -- %169
      .pure .add64 [21, 0],  -- %170
      .load .W32 false false 0,  -- %171
      .pure (.const64 0x5e#64) [],  -- %172
      .pure .add64 [161, 0],  -- %173
      .load .H16 false false 0,  -- %174
      .pure .add32 [14, 10],  -- %175
      .pure .zext32to64 [8],  -- %176
      .pure (.shl64Imm 4) [0],  -- %177
      .pure .add64 [173, 0],  -- %178
      .pure .add32 [145, 10],  -- %179
      .pure .zext32to64 [139],  -- %180
      .pure .zext32to64 [5],  -- %181
      .pure .zext32to64 [23],  -- %182
      .pure .zext32to64 [11],  -- %183
      .pure .zext32to64 [9],  -- %184
      .pure .zext32to64 [137],  -- %185
      .pure .zext32to64 [6],  -- %186
      .pure .zext32to64 [34]  -- %187
    ],
    term := .jump 66 [7, 6, 5, 4, 183, 3, 2, 176, 9, 1, 174, 173, 172, 171, 170, 169, 168, 167, 166, 165, 164, 163, 162, 161, 0, 160, 159, 158, 157] }

theorem sendMTFValues_blk65_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_65 sendMTFValues_blk_65 = true := by
  decide +kernel

theorem sendMTFValues_blk65_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 65 sendMTFValues_blk_65 == some sendMTFValues_ir_65) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_66 : List (BitVec 8) :=
  [0xef#8, 0x01#8, 0x12#8, 0x0b#8, 0x31#8, 0x02#8, 0x02#8, 0x0b#8, 0x12#8, 0x13#8, 0x03#8, 0x8b#8, 0x01#8, 0x02#8, 0x11#8, 0x0b#8, 0xb0#8, 0xc1#8, 0x40#8, 0x79#8, 0xad#8, 0xc5#8, 0x40#8, 0x79#8, 0x11#8, 0x08#8, 0x40#8, 0x29#8, 0x43#8, 0x12#8, 0x40#8, 0x29#8, 0x10#8, 0x13#8, 0x10#8, 0x8b#8, 0x00#8, 0x08#8, 0x40#8, 0xb9#8, 0x52#8, 0x0a#8, 0x40#8, 0xb9#8, 0x0d#8, 0x13#8, 0x0d#8, 0x8b#8, 0x31#8, 0x02#8, 0x03#8, 0x0b#8, 0x42#8, 0x00#8, 0x04#8, 0x0b#8, 0x12#8, 0x00#8, 0x12#8, 0x0b#8, 0x03#8, 0x12#8, 0x40#8, 0x29#8, 0xa0#8, 0x15#8, 0x40#8, 0x29#8, 0x10#8, 0x0a#8, 0x40#8, 0xb9#8, 0x31#8, 0x02#8, 0x03#8, 0x0b#8, 0x42#8, 0x00#8, 0x04#8, 0x0b#8, 0x31#8, 0x02#8, 0x00#8, 0x0b#8, 0x40#8, 0x00#8, 0x05#8, 0x0b#8, 0xa2#8, 0x09#8, 0x40#8, 0xb9#8, 0x50#8, 0x02#8, 0x10#8, 0x0b#8, 0xcd#8, 0x01#8, 0x11#8, 0x0b#8, 0xef#8, 0x01#8, 0x00#8, 0x0b#8, 0x0e#8, 0x02#8, 0x02#8, 0x0b#8, 0xb1#8, 0x7d#8, 0x10#8, 0x53#8, 0xf0#8, 0x7d#8, 0x10#8, 0x53#8, 0x2e#8, 0x00#8, 0x0e#8, 0x0b#8, 0x30#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def sendMTFValues_blk_66 : FnMachBlock :=
  { startOff := 3368,
    insts := [
      { inst := .addSubShift .W32 .ADD (.gpr 15#5) (.gpr 15#5) (.gpr 18#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 2#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 18#5) (.gpr 24#5) (.gpr 3#5) .LSL 4 },
      { inst := .addSubShift .W32 .ADD (.gpr 1#5) (.gpr 16#5) (.gpr 17#5) .LSL 0 },
      { inst := .ldr .W32 .H16 false (.gpr 16#5) (.Offset (.gpr 13#5) 0x60#64) },
      { inst := .ldr .W32 .H16 false (.gpr 13#5) (.Offset (.gpr 13#5) 0x62#64) },
      { inst := .ldp .W32 false (.gpr 17#5) (.gpr 2#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .ldp .W32 false (.gpr 3#5) (.gpr 4#5) (.Offset (.gpr 18#5) 0x0#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 16#5) (.gpr 24#5) (.gpr 16#5) .LSL 4 },
      { inst := .ldr .W32 .W32 false (.gpr 0#5) (.Offset (.gpr 0#5) 0x8#64) },
      { inst := .ldr .W32 .W32 false (.gpr 18#5) (.Offset (.gpr 18#5) 0x8#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 13#5) (.gpr 24#5) (.gpr 13#5) .LSL 4 },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 3#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 2#5) (.gpr 2#5) (.gpr 4#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 18#5) (.gpr 0#5) (.gpr 18#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 3#5) (.gpr 4#5) (.Offset (.gpr 16#5) 0x0#64) },
      { inst := .ldp .W32 false (.gpr 0#5) (.gpr 5#5) (.Offset (.gpr 13#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 16#5) (.Offset (.gpr 16#5) 0x8#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 3#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 2#5) (.gpr 2#5) (.gpr 4#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 0#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 0#5) (.gpr 2#5) (.gpr 5#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.Offset (.gpr 13#5) 0x8#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 16#5) (.gpr 18#5) (.gpr 16#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 13#5) (.gpr 14#5) (.gpr 17#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 15#5) (.gpr 15#5) (.gpr 0#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 14#5) (.gpr 16#5) (.gpr 2#5) .LSL 0 },
      { inst := .bitfield .W32 .UBFM (.gpr 17#5) (.gpr 13#5) 16 31 },
      { inst := .bitfield .W32 .UBFM (.gpr 16#5) (.gpr 15#5) 16 31 },
      { inst := .addSubShift .W32 .ADD (.gpr 14#5) (.gpr 1#5) (.gpr 14#5) .LSL 0 }
    ],
    term := some { inst := .b 0xc0#64 } }

-- Block 66 (%0=x15, %1=x18, %2=x17, %3=x2, %4=x24, %5=x3, %6=x16, %7=x13, %8=x0, %9=x14, %10=x21, %11=x30, %12=x22, %13=x12, %14=x23, %15=x28, %16=x10, %17=x27, %18=x25, %19=x11, %20=x19, %21=x9, %22=x8, %23=x7, %24=x6, %25=x20, %26=slot1, %27=slot3, %28=slot0)
@[expose] def sendMTFValues_ir_66 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [28],  -- %29
      .pure .trunc64to32 [28],  -- %30
      .pure .add32 [1, 0],  -- %31
      .pure .trunc64to32 [29],  -- %32
      .pure .trunc64to32 [29],  -- %33
      .pure .add32 [1, 0],  -- %34
      .pure (.shl64Imm 4) [29],  -- %35
      .pure .add64 [31, 0],  -- %36
      .pure .trunc64to32 [30],  -- %37
      .pure .add32 [0, 3],  -- %38
      .pure (.const64 0x60#64) [],  -- %39
      .pure .add64 [32, 0],  -- %40
      .load .H16 false false 0,  -- %41
      .pure (.const64 0x62#64) [],  -- %42
      .pure .add64 [35, 0],  -- %43
      .load .H16 false false 0,  -- %44
      .load .X64 false true 36,  -- %45
      .pure .trunc64to32 [0],  -- %46
      .pure (.lsr64Imm 32) [1],  -- %47
      .pure .trunc64to32 [0],  -- %48
      .load .X64 false true 12,  -- %49
      .pure .trunc64to32 [0],  -- %50
      .pure (.lsr64Imm 32) [1],  -- %51
      .pure .trunc64to32 [0],  -- %52
      .pure .zext32to64 [11],  -- %53
      .pure (.shl64Imm 4) [0],  -- %54
      .pure .add64 [50, 0],  -- %55
      .pure (.const64 0x8#64) [],  -- %56
      .pure .add64 [48, 0],  -- %57
      .load .W32 false false 0,  -- %58
      .pure (.const64 0x8#64) [],  -- %59
      .pure .add64 [23, 0],  -- %60
      .load .W32 false false 0,  -- %61
      .pure .zext32to64 [17],  -- %62
      .pure (.shl64Imm 4) [0],  -- %63
      .pure .add64 [59, 0],  -- %64
      .pure .add32 [18, 14],  -- %65
      .pure .add32 [17, 13],  -- %66
      .pure .add32 [8, 5],  -- %67
      .load .X64 false true 12,  -- %68
      .pure .trunc64to32 [0],  -- %69
      .pure (.lsr64Imm 32) [1],  -- %70
      .pure .trunc64to32 [0],  -- %71
      .load .X64 false true 7,  -- %72
      .pure .trunc64to32 [0],  -- %73
      .pure (.lsr64Imm 32) [1],  -- %74
      .pure .trunc64to32 [0],  -- %75
      .pure (.const64 0x8#64) [],  -- %76
      .pure .add64 [21, 0],  -- %77
      .load .W32 false false 0,  -- %78
      .pure .add32 [13, 9],  -- %79
      .pure .add32 [13, 8],  -- %80
      .pure .add32 [1, 7],  -- %81
      .pure .add32 [1, 6],  -- %82
      .pure (.const64 0x8#64) [],  -- %83
      .pure .add64 [19, 0],  -- %84
      .load .W32 false false 0,  -- %85
      .pure .add32 [18, 7],  -- %86
      .pure .trunc64to32 [77],  -- %87
      .pure .add32 [0, 6],  -- %88
      .pure .add32 [57, 6],  -- %89
      .pure .add32 [3, 4],  -- %90
      .pure (.lsr32Imm 16) [2],  -- %91
      .pure (.lsr32Imm 16) [2],  -- %92
      .pure .add32 [54, 2],  -- %93
      .pure .zext32to64 [2],  -- %94
      .pure .zext32to64 [6],  -- %95
      .pure .zext32to64 [6],  -- %96
      .pure .zext32to64 [4],  -- %97
      .pure .zext32to64 [4],  -- %98
      .pure .zext32to64 [27],  -- %99
      .pure .zext32to64 [24]  -- %100
    ],
    term := .jump 77 [6, 5, 90, 89, 88, 87, 4, 86, 85, 84, 83, 82, 81, 3, 80, 79, 78, 2, 77, 96, 1, 0, 76, 75, 74, 73, 72] }

theorem sendMTFValues_blk66_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_66 sendMTFValues_blk_66 = true := by
  decide +kernel

theorem sendMTFValues_blk66_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 66 sendMTFValues_blk_66 == some sendMTFValues_ir_66) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_67 : List (BitVec 8) :=
  [0x7f#8, 0x01#8, 0x0a#8, 0x6b#8, 0x2d#8, 0x05#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_67 : FnMachBlock :=
  { startOff := 3492,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 11#5) (.gpr 10#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LE 0xa4#64 } }

-- Block 67 (%0=x11, %1=x10, %2=x9, %3=x28, %4=x21, %5=x20, %6=x30, %7=x22, %8=x12, %9=x23, %10=x27, %11=x25, %12=x19, %13=x8, %14=x7, %15=x24, %16=x4, %17=x5, %18=x6, %19=slot1, %20=slot3, %21=slot0)
@[expose] def sendMTFValues_ir_67 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [21],  -- %22
      .pure .trunc64to32 [21],  -- %23
      .pure .sub32 [1, 0],  -- %24
      .pure .subFlags32 [2, 1]  -- %25
    ],
    term := .condBr (.flags .LE 0) 76 [21, 19, 18, 17, 16, 22, 24, 15, 14, 25, 13, 23, 12, 11, 10, 9, 8, 7, 20, 6, 5, 4] 68 [24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 25, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem sendMTFValues_blk67_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_67 sendMTFValues_blk_67 = true := by
  decide +kernel

theorem sendMTFValues_blk67_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 67 sendMTFValues_blk_67 == some sendMTFValues_ir_67) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_68 : List (BitVec 8) :=
  [0x5f#8, 0x01#8, 0x09#8, 0x6b#8, 0x92#8, 0xc7#8, 0x2a#8, 0x8b#8, 0xed#8, 0x03#8, 0x1f#8, 0x2a#8, 0x40#8, 0xc1#8, 0x89#8, 0x1a#8, 0xf1#8, 0x03#8, 0x1f#8, 0x2a#8, 0xef#8, 0x03#8, 0x1f#8, 0x2a#8, 0x00#8, 0x00#8, 0x0a#8, 0x4b#8, 0xf0#8, 0x03#8, 0x1f#8, 0x2a#8, 0xee#8, 0x03#8, 0x1f#8, 0x2a#8, 0x00#8, 0x04#8, 0x00#8, 0x11#8, 0x0c#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def sendMTFValues_blk_68 : FnMachBlock :=
  { startOff := 3500,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 10#5) (.gpr 9#5) .LSL 0 },
      { inst := .addSubExt .W64 .ADD (.gpr 18#5) (.gpr 28#5) (.gpr 10#5) .SXTW 1 },
      { inst := .logicalShift .W32 .ORR (.gpr 13#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 0#5) (.gpr 10#5) (.gpr 9#5) .GT },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubShift .W32 .SUB (.gpr 0#5) (.gpr 0#5) (.gpr 10#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 0#5) (.gpr 0#5) 1#12 false }
    ],
    term := some { inst := .b 0x30#64 } }

-- Block 68 (%0=x10, %1=x9, %2=x28, %3=x21, %4=x20, %5=x30, %6=x22, %7=x12, %8=x23, %9=x27, %10=x25, %11=x11, %12=x19, %13=x8, %14=x7, %15=x24, %16=x4, %17=x5, %18=x6, %19=slot1, %20=slot3, %21=slot0)
@[expose] def sendMTFValues_ir_68 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [21],  -- %22
      .pure .trunc64to32 [21],  -- %23
      .pure .sub32 [1, 0],  -- %24
      .pure .subFlags32 [2, 1],  -- %25
      .pure .trunc64to32 [25],  -- %26
      .pure .sext32to64 [0],  -- %27
      .pure (.shl64Imm 1) [0],  -- %28
      .pure .add64 [26, 0],  -- %29
      .pure (.const32 0x0#32) [],  -- %30
      .pure (.const32 0x0#32) [],  -- %31
      .pure .or32 [1, 0],  -- %32
      .pure .trunc64to32 [32],  -- %33
      .pure .trunc64to32 [32],  -- %34
      .pure (.csel32 .GT) [1, 0, 9],  -- %35
      .pure (.const32 0x0#32) [],  -- %36
      .pure (.const32 0x0#32) [],  -- %37
      .pure .or32 [1, 0],  -- %38
      .pure (.const32 0x0#32) [],  -- %39
      .pure (.const32 0x0#32) [],  -- %40
      .pure .or32 [1, 0],  -- %41
      .pure .trunc64to32 [41],  -- %42
      .pure .sub32 [7, 0],  -- %43
      .pure (.const32 0x0#32) [],  -- %44
      .pure (.const32 0x0#32) [],  -- %45
      .pure .or32 [1, 0],  -- %46
      .pure (.const32 0x0#32) [],  -- %47
      .pure (.const32 0x0#32) [],  -- %48
      .pure .or32 [1, 0],  -- %49
      .pure (.const32 0x1#32) [],  -- %50
      .pure .add32 [7, 0],  -- %51
      .pure .zext32to64 [0],  -- %52
      .pure .zext32to64 [20],  -- %53
      .pure .zext32to64 [15],  -- %54
      .pure .zext32to64 [13],  -- %55
      .pure .zext32to64 [9],  -- %56
      .pure .zext32to64 [7]  -- %57
    ],
    term := .jump 71 [28, 54, 53, 5, 4, 3, 2, 1, 52, 51, 50, 49, 0, 55, 57, 48, 47, 46, 45, 56, 44, 43, 42, 41, 40, 39, 38, 37, 36] }

theorem sendMTFValues_blk68_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_68 sendMTFValues_blk_68 = true := by
  decide +kernel

theorem sendMTFValues_blk68_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 68 sendMTFValues_blk_68 == some sendMTFValues_ir_68) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_69 : List (BitVec 8) :=
  [0x23#8, 0x28#8, 0x54#8, 0x39#8, 0x42#8, 0x3c#8, 0x00#8, 0x12#8, 0xce#8, 0x41#8, 0x03#8, 0x0b#8, 0xce#8, 0x3d#8, 0x10#8, 0x12#8, 0x4e#8, 0x00#8, 0x0e#8, 0x2a#8]

@[expose] def sendMTFValues_blk_69 : FnMachBlock :=
  { startOff := 3544,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 3#5) (.Offset (.gpr 1#5) 0x50a#64) },
      { inst := .logicalImm .W32 .AND (.gpr 2#5) (.gpr 2#5) 0xffff0000ffff#64 },
      { inst := .addSubShift .W32 .ADD (.gpr 14#5) (.gpr 14#5) (.gpr 3#5) .LSL 16 },
      { inst := .logicalImm .W32 .AND (.gpr 14#5) (.gpr 14#5) 0xffff0000ffff0000#64 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.gpr 2#5) (.gpr 14#5) .LSL 0 }
    ],
    term := none }

-- Block 69 (%0=x1, %1=x2, %2=x14, %3=x0, %4=x13, %5=x17, %6=x21, %7=x18, %8=x20, %9=x30, %10=x22, %11=x12, %12=x15, %13=x23, %14=x28, %15=x10, %16=x27, %17=x25, %18=x11, %19=x16, %20=x19, %21=x9, %22=x8, %23=x7, %24=x24, %25=x4, %26=x5, %27=x6, %28=slot1, %29=slot3, %30=slot0)
@[expose] def sendMTFValues_ir_69 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x50a#64) [],  -- %31
      .pure .add64 [31, 0],  -- %32
      .load .B8 false false 0,  -- %33
      .pure .trunc64to32 [32],  -- %34
      .pure (.const32 0xffff#32) [],  -- %35
      .pure .and32 [1, 0],  -- %36
      .pure .trunc64to32 [34],  -- %37
      .pure (.shl32Imm 16) [4],  -- %38
      .pure .add32 [1, 0],  -- %39
      .pure (.const32 0xffff0000#32) [],  -- %40
      .pure .and32 [1, 0],  -- %41
      .pure .or32 [5, 0],  -- %42
      .pure .zext32to64 [0]  -- %43
    ],
    term := .jump 70 [43, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 0, 20, 19, 18, 17, 16, 15, 14, 13] }

theorem sendMTFValues_blk69_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_69 sendMTFValues_blk_69 = true := by
  decide +kernel

theorem sendMTFValues_blk69_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 69 sendMTFValues_blk_69 == some sendMTFValues_ir_69) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_70 : List (BitVec 8) :=
  [0x22#8, 0x00#8, 0x40#8, 0x39#8, 0x21#8, 0x08#8, 0x44#8, 0x39#8, 0x00#8, 0x04#8, 0x00#8, 0x71#8, 0xad#8, 0x01#8, 0x02#8, 0x0b#8, 0x31#8, 0x02#8, 0x01#8, 0x0b#8, 0x00#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_70 : FnMachBlock :=
  { startOff := 3564,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 2#5) (.Offset (.gpr 1#5) 0x0#64) },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.Offset (.gpr 1#5) 0x102#64) },
      { inst := .addSubImm .W32 .SUBS (.gpr 0#5) (.gpr 0#5) 1#12 false },
      { inst := .addSubShift .W32 .ADD (.gpr 13#5) (.gpr 13#5) (.gpr 2#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 1#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x60#64 } }

-- Block 70 (%0=x1, %1=x0, %2=x13, %3=x17, %4=x21, %5=x18, %6=x20, %7=x30, %8=x22, %9=x12, %10=x15, %11=x23, %12=x28, %13=x10, %14=x27, %15=x25, %16=x11, %17=x16, %18=x19, %19=x9, %20=x8, %21=x14, %22=x7, %23=x24, %24=x4, %25=x5, %26=x6, %27=slot1, %28=slot3, %29=slot0)
@[expose] def sendMTFValues_ir_70 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .B8 false false 29,  -- %30
      .pure (.const64 0x102#64) [],  -- %31
      .pure .add64 [31, 0],  -- %32
      .load .B8 false false 0,  -- %33
      .pure .trunc64to32 [32],  -- %34
      .pure (.const32 0x1#32) [],  -- %35
      .pure .sub32 [1, 0],  -- %36
      .pure .subFlags32 [2, 1],  -- %37
      .pure .trunc64to32 [35],  -- %38
      .pure .add32 [0, 8],  -- %39
      .pure .trunc64to32 [36],  -- %40
      .pure .add32 [0, 7],  -- %41
      .pure .zext32to64 [0],  -- %42
      .pure .zext32to64 [3],  -- %43
      .pure .zext32to64 [7],  -- %44
      .pure .zext32to64 [5],  -- %45
      .pure .zext32to64 [4]  -- %46
    ],
    term := .condBr (.flags .EQ 9) 77 [4, 3, 42, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 40, 19, 18, 17] 71 [41, 42, 40, 2, 1, 0, 36, 29, 39, 38, 37, 35, 25, 34, 33, 32, 31, 30, 28, 27, 26, 24, 23, 22, 21, 20, 19, 18, 17] }

theorem sendMTFValues_blk70_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_70 sendMTFValues_blk_70 = true := by
  decide +kernel

theorem sendMTFValues_blk70_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 70 sendMTFValues_blk_70 == some sendMTFValues_ir_70) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_71 : List (BitVec 8) :=
  [0x41#8, 0x26#8, 0x40#8, 0x78#8, 0xbf#8, 0x0a#8, 0x00#8, 0x71#8, 0x81#8, 0x02#8, 0x01#8, 0x8b#8, 0xe0#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def sendMTFValues_blk_71 : FnMachBlock :=
  { startOff := 3588,
    insts := [
      { inst := .ldr .W32 .H16 false (.gpr 1#5) (.PostIndex (.gpr 18#5) 0x2#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 2#12 false },
      { inst := .addSubShift .W64 .ADD (.gpr 1#5) (.gpr 20#5) (.gpr 1#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0xffffffffffffffdc#64 } }

-- Block 71 (%0=x18, %1=x21, %2=x20, %3=x0, %4=x13, %5=x17, %6=x15, %7=x16, %8=x30, %9=x22, %10=x12, %11=x23, %12=x14, %13=x28, %14=x10, %15=x27, %16=x25, %17=x11, %18=x19, %19=x9, %20=x8, %21=x7, %22=x24, %23=x4, %24=x5, %25=x6, %26=slot1, %27=slot3, %28=slot0)
@[expose] def sendMTFValues_ir_71 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x2#64) [],  -- %29
      .pure .add64 [29, 0],  -- %30
      .load .H16 false false 30,  -- %31
      .pure .trunc64to32 [30],  -- %32
      .pure (.const32 0x2#32) [],  -- %33
      .pure .sub32 [1, 0],  -- %34
      .pure .subFlags32 [2, 1],  -- %35
      .pure .zext32to64 [4],  -- %36
      .pure .add64 [34, 0]  -- %37
    ],
    term := .condBr (.flags .EQ 2) 70 [0, 34, 33, 32, 36, 7, 35, 29, 28, 27, 31, 26, 24, 23, 22, 21, 20, 30, 19, 18, 17, 25, 16, 15, 14, 13, 12, 11, 10, 9] 72 [0, 36, 31, 34, 33, 32, 30, 7, 35, 25, 29, 28, 27, 26, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9] }

theorem sendMTFValues_blk71_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_71 sendMTFValues_blk_71 = true := by
  decide +kernel

theorem sendMTFValues_blk71_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 71 sendMTFValues_blk_71 == some sendMTFValues_ir_71) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_72 : List (BitVec 8) :=
  [0x22#8, 0x10#8, 0x48#8, 0x39#8, 0xbf#8, 0x0e#8, 0x00#8, 0x71#8, 0xef#8, 0x01#8, 0x02#8, 0x0b#8, 0x60#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def sendMTFValues_blk_72 : FnMachBlock :=
  { startOff := 3604,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 2#5) (.Offset (.gpr 1#5) 0x204#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 3#12 false },
      { inst := .addSubShift .W32 .ADD (.gpr 15#5) (.gpr 15#5) (.gpr 2#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0xffffffffffffffcc#64 } }

-- Block 72 (%0=x1, %1=x21, %2=x15, %3=x0, %4=x13, %5=x17, %6=x16, %7=x18, %8=x20, %9=x14, %10=x30, %11=x22, %12=x12, %13=x23, %14=x28, %15=x10, %16=x27, %17=x25, %18=x11, %19=x19, %20=x9, %21=x8, %22=x7, %23=x24, %24=x4, %25=x5, %26=x6, %27=slot1, %28=slot3, %29=slot0)
@[expose] def sendMTFValues_ir_72 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x204#64) [],  -- %30
      .pure .add64 [30, 0],  -- %31
      .load .B8 false false 0,  -- %32
      .pure .trunc64to32 [31],  -- %33
      .pure (.const32 0x3#32) [],  -- %34
      .pure .sub32 [1, 0],  -- %35
      .pure .subFlags32 [2, 1],  -- %36
      .pure .trunc64to32 [34],  -- %37
      .pure .add32 [0, 5],  -- %38
      .pure .zext32to64 [0],  -- %39
      .pure .zext32to64 [1]  -- %40
    ],
    term := .condBr (.flags .EQ 4) 70 [40, 37, 36, 35, 39, 33, 32, 30, 29, 28, 1, 27, 26, 25, 24, 23, 22, 34, 21, 20, 19, 31, 18, 17, 16, 15, 14, 13, 12, 11] 73 [40, 39, 34, 37, 36, 35, 31, 33, 32, 30, 29, 28, 0, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11] }

theorem sendMTFValues_blk72_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_72 sendMTFValues_blk_72 = true := by
  decide +kernel

theorem sendMTFValues_blk72_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 72 sendMTFValues_blk_72 == some sendMTFValues_ir_72) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_73 : List (BitVec 8) :=
  [0x22#8, 0x18#8, 0x4c#8, 0x39#8, 0xbf#8, 0x12#8, 0x00#8, 0x71#8, 0x10#8, 0x02#8, 0x02#8, 0x0b#8, 0xe0#8, 0xfd#8, 0xff#8, 0x54#8]

@[expose] def sendMTFValues_blk_73 : FnMachBlock :=
  { startOff := 3620,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 2#5) (.Offset (.gpr 1#5) 0x306#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 4#12 false },
      { inst := .addSubShift .W32 .ADD (.gpr 16#5) (.gpr 16#5) (.gpr 2#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0xffffffffffffffbc#64 } }

-- Block 73 (%0=x1, %1=x21, %2=x16, %3=x0, %4=x13, %5=x17, %6=x14, %7=x18, %8=x20, %9=x30, %10=x22, %11=x12, %12=x15, %13=x23, %14=x28, %15=x10, %16=x27, %17=x25, %18=x11, %19=x19, %20=x9, %21=x8, %22=x7, %23=x24, %24=x4, %25=x5, %26=x6, %27=slot1, %28=slot3, %29=slot0)
@[expose] def sendMTFValues_ir_73 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x306#64) [],  -- %30
      .pure .add64 [30, 0],  -- %31
      .load .B8 false false 0,  -- %32
      .pure .trunc64to32 [31],  -- %33
      .pure (.const32 0x4#32) [],  -- %34
      .pure .sub32 [1, 0],  -- %35
      .pure .subFlags32 [2, 1],  -- %36
      .pure .trunc64to32 [34],  -- %37
      .pure .add32 [0, 5],  -- %38
      .pure .zext32to64 [0],  -- %39
      .pure .zext32to64 [1]  -- %40
    ],
    term := .condBr (.flags .EQ 4) 70 [40, 37, 36, 35, 39, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 1, 21, 20, 19, 34, 18, 17, 16, 15, 14, 13, 12, 11] 74 [40, 39, 34, 37, 36, 35, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 0, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11] }

theorem sendMTFValues_blk73_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_73 sendMTFValues_blk_73 = true := by
  decide +kernel

theorem sendMTFValues_blk73_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 73 sendMTFValues_blk_73 == some sendMTFValues_ir_73) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_74 : List (BitVec 8) :=
  [0x22#8, 0x20#8, 0x50#8, 0x39#8, 0xbf#8, 0x16#8, 0x00#8, 0x71#8, 0xc2#8, 0x01#8, 0x02#8, 0x0b#8, 0xc1#8, 0xfc#8, 0xff#8, 0x54#8]

@[expose] def sendMTFValues_blk_74 : FnMachBlock :=
  { startOff := 3636,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 2#5) (.Offset (.gpr 1#5) 0x408#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 5#12 false },
      { inst := .addSubShift .W32 .ADD (.gpr 2#5) (.gpr 14#5) (.gpr 2#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffff98#64 } }

-- Block 74 (%0=x1, %1=x21, %2=x14, %3=x0, %4=x13, %5=x17, %6=x18, %7=x20, %8=x30, %9=x22, %10=x12, %11=x15, %12=x23, %13=x28, %14=x10, %15=x27, %16=x25, %17=x11, %18=x16, %19=x19, %20=x9, %21=x8, %22=x7, %23=x24, %24=x4, %25=x5, %26=x6, %27=slot1, %28=slot3, %29=slot0)
@[expose] def sendMTFValues_ir_74 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x408#64) [],  -- %30
      .pure .add64 [30, 0],  -- %31
      .load .B8 false false 0,  -- %32
      .pure .trunc64to32 [31],  -- %33
      .pure (.const32 0x5#32) [],  -- %34
      .pure .sub32 [1, 0],  -- %35
      .pure .subFlags32 [2, 1],  -- %36
      .pure .trunc64to32 [34],  -- %37
      .pure .add32 [0, 5],  -- %38
      .pure .zext32to64 [0],  -- %39
      .pure .zext32to64 [1]  -- %40
    ],
    term := .condBr (.flags .NE 4) 69 [40, 1, 38, 37, 36, 35, 39, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11] 75 [38, 0, 40, 37, 36, 35, 39, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11] }

theorem sendMTFValues_blk74_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_74 sendMTFValues_blk_74 = true := by
  decide +kernel

theorem sendMTFValues_blk74_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 74 sendMTFValues_blk_74 == some sendMTFValues_ir_74) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_75 : List (BitVec 8) :=
  [0x4e#8, 0x3c#8, 0x00#8, 0x33#8, 0xe9#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def sendMTFValues_blk_75 : FnMachBlock :=
  { startOff := 3652,
    insts := [
      { inst := .bitfield .W32 .BFM (.gpr 14#5) (.gpr 2#5) 0 15 }
    ],
    term := some { inst := .b 0xffffffffffffffa4#64 } }

-- Block 75 (%0=x14, %1=x2, %2=x1, %3=x0, %4=x13, %5=x17, %6=x21, %7=x18, %8=x20, %9=x30, %10=x22, %11=x12, %12=x15, %13=x23, %14=x28, %15=x10, %16=x27, %17=x25, %18=x11, %19=x16, %20=x19, %21=x9, %22=x8, %23=x7, %24=x24, %25=x4, %26=x5, %27=x6, %28=slot1, %29=slot3, %30=slot0)
@[expose] def sendMTFValues_ir_75 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [30],  -- %31
      .pure .trunc64to32 [30],  -- %32
      .pure (.bfm32 0 15) [1, 0],  -- %33
      .pure .zext32to64 [0]  -- %34
    ],
    term := .jump 70 [32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 0, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem sendMTFValues_blk75_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_75 sendMTFValues_blk_75 = true := by
  decide +kernel

theorem sendMTFValues_blk75_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 75 sendMTFValues_blk_75 == some sendMTFValues_ir_75) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_76 : List (BitVec 8) :=
  [0xed#8, 0x03#8, 0x1f#8, 0x2a#8, 0xf1#8, 0x03#8, 0x1f#8, 0x2a#8, 0xef#8, 0x03#8, 0x1f#8, 0x2a#8, 0xf0#8, 0x03#8, 0x1f#8, 0x2a#8, 0xee#8, 0x03#8, 0x1f#8, 0x2a#8]

@[expose] def sendMTFValues_blk_76 : FnMachBlock :=
  { startOff := 3660,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 13#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := none }

-- Block 76 (%0=x21, %1=x30, %2=x22, %3=x12, %4=x23, %5=x28, %6=x10, %7=x27, %8=x25, %9=x11, %10=x19, %11=x9, %12=x8, %13=x7, %14=x24, %15=x4, %16=x5, %17=x6, %18=x20, %19=slot1, %20=slot3, %21=slot0)
@[expose] def sendMTFValues_ir_76 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure .or32 [1, 0],  -- %24
      .pure (.const32 0x0#32) [],  -- %25
      .pure (.const32 0x0#32) [],  -- %26
      .pure .or32 [1, 0],  -- %27
      .pure (.const32 0x0#32) [],  -- %28
      .pure (.const32 0x0#32) [],  -- %29
      .pure .or32 [1, 0],  -- %30
      .pure (.const32 0x0#32) [],  -- %31
      .pure (.const32 0x0#32) [],  -- %32
      .pure .or32 [1, 0],  -- %33
      .pure (.const32 0x0#32) [],  -- %34
      .pure (.const32 0x0#32) [],  -- %35
      .pure .or32 [1, 0],  -- %36
      .pure .zext32to64 [9],  -- %37
      .pure .zext32to64 [13],  -- %38
      .pure .zext32to64 [8],  -- %39
      .pure .zext32to64 [6],  -- %40
      .pure .zext32to64 [4]  -- %41
    ],
    term := .jump 77 [4, 3, 41, 40, 39, 38, 2, 37, 36, 35, 34, 33, 32, 1, 31, 30, 29, 0, 28, 27, 26, 25, 24, 23, 22, 21, 20] }

theorem sendMTFValues_blk76_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_76 sendMTFValues_blk_76 = true := by
  decide +kernel

theorem sendMTFValues_blk76_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 76 sendMTFValues_blk_76 == some sendMTFValues_ir_76) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_77 : List (BitVec 8) :=
  [0x32#8, 0x3e#8, 0x00#8, 0x12#8, 0xad#8, 0x3d#8, 0x00#8, 0x12#8, 0xbf#8, 0x01#8, 0x12#8, 0x6b#8, 0xf1#8, 0x97#8, 0x9f#8, 0x1a#8, 0xad#8, 0x31#8, 0x92#8, 0x1a#8, 0xbf#8, 0x0a#8, 0x00#8, 0x71#8, 0xa0#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_77 : FnMachBlock :=
  { startOff := 3680,
    insts := [
      { inst := .logicalImm .W32 .AND (.gpr 18#5) (.gpr 17#5) 0xffff0000ffff#64 },
      { inst := .logicalImm .W32 .AND (.gpr 13#5) (.gpr 13#5) 0xffff0000ffff#64 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 13#5) (.gpr 18#5) .LSL 0 },
      { inst := .condSelect .W32 .CSINC (.gpr 17#5) (.xzr) (.xzr) .LS },
      { inst := .condSelect .W32 .CSEL (.gpr 13#5) (.gpr 13#5) (.gpr 18#5) .CC },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 2#12 false }
    ],
    term := some { inst := .bCond .EQ 0x74#64 } }

-- Block 77 (%0=x17, %1=x13, %2=x21, %3=x30, %4=x22, %5=x12, %6=x15, %7=x23, %8=x28, %9=x10, %10=x27, %11=x25, %12=x11, %13=x16, %14=x19, %15=x9, %16=x8, %17=x14, %18=x7, %19=x24, %20=x4, %21=x5, %22=x6, %23=x20, %24=slot1, %25=slot3, %26=slot0)
@[expose] def sendMTFValues_ir_77 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [26],  -- %27
      .pure (.const32 0xffff#32) [],  -- %28
      .pure .and32 [1, 0],  -- %29
      .pure .trunc64to32 [28],  -- %30
      .pure (.const32 0xffff#32) [],  -- %31
      .pure .and32 [1, 0],  -- %32
      .pure .sub32 [0, 3],  -- %33
      .pure .subFlags32 [1, 4],  -- %34
      .pure (.const32 0x0#32) [],  -- %35
      .pure (.const32 0x0#32) [],  -- %36
      .pure (.csinc32 .LS) [1, 0, 2],  -- %37
      .pure (.csel32 .CC) [5, 8, 3],  -- %38
      .pure .trunc64to32 [36],  -- %39
      .pure (.const32 0x2#32) [],  -- %40
      .pure .sub32 [1, 0],  -- %41
      .pure .subFlags32 [2, 1],  -- %42
      .pure .zext32to64 [5],  -- %43
      .pure .zext32to64 [5],  -- %44
      .pure .zext32to64 [6],  -- %45
      .pure .zext32to64 [8]  -- %46
    ],
    term := .condBr (.flags .EQ 4) 83 [3, 43, 42, 41, 38, 37, 36, 35, 34, 32, 31, 2, 30, 28, 27, 26, 25, 24, 44, 23, 39, 22, 21, 20] 78 [40, 1, 39, 0, 44, 43, 42, 41, 33, 38, 37, 36, 35, 34, 29, 32, 31, 30, 28, 27, 26, 25, 24, 23, 22, 21, 20] }

theorem sendMTFValues_blk77_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_77 sendMTFValues_blk_77 = true := by
  decide +kernel

theorem sendMTFValues_blk77_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 77 sendMTFValues_blk_77 == some sendMTFValues_ir_77) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_78 : List (BitVec 8) :=
  [0xef#8, 0x3d#8, 0x00#8, 0x12#8, 0xbf#8, 0x01#8, 0x0f#8, 0x6b#8, 0xad#8, 0x31#8, 0x8f#8, 0x1a#8, 0xf1#8, 0x82#8, 0x91#8, 0x1a#8, 0xbf#8, 0x0e#8, 0x00#8, 0x71#8, 0xe0#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_78 : FnMachBlock :=
  { startOff := 3708,
    insts := [
      { inst := .logicalImm .W32 .AND (.gpr 15#5) (.gpr 15#5) 0xffff0000ffff#64 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 13#5) (.gpr 15#5) .LSL 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 13#5) (.gpr 13#5) (.gpr 15#5) .CC },
      { inst := .condSelect .W32 .CSEL (.gpr 17#5) (.gpr 23#5) (.gpr 17#5) .HI },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 3#12 false }
    ],
    term := some { inst := .bCond .EQ 0x5c#64 } }

-- Block 78 (%0=x15, %1=x13, %2=x23, %3=x17, %4=x21, %5=x30, %6=x22, %7=x12, %8=x16, %9=x28, %10=x10, %11=x27, %12=x25, %13=x11, %14=x14, %15=x19, %16=x9, %17=x8, %18=x7, %19=x24, %20=x4, %21=x5, %22=x6, %23=x20, %24=slot1, %25=slot3, %26=slot0)
@[expose] def sendMTFValues_ir_78 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [26],  -- %27
      .pure (.const32 0xffff#32) [],  -- %28
      .pure .and32 [1, 0],  -- %29
      .pure .trunc64to32 [28],  -- %30
      .pure .sub32 [0, 1],  -- %31
      .pure .subFlags32 [1, 2],  -- %32
      .pure .trunc64to32 [31],  -- %33
      .pure (.csel32 .CC) [0, 4, 1],  -- %34
      .pure .trunc64to32 [32],  -- %35
      .pure .trunc64to32 [32],  -- %36
      .pure (.csel32 .HI) [1, 0, 4],  -- %37
      .pure .trunc64to32 [33],  -- %38
      .pure (.const32 0x3#32) [],  -- %39
      .pure .sub32 [1, 0],  -- %40
      .pure .subFlags32 [2, 1],  -- %41
      .pure .zext32to64 [4],  -- %42
      .pure .zext32to64 [8],  -- %43
      .pure .zext32to64 [9],  -- %44
      .pure .zext32to64 [7]  -- %45
    ],
    term := .condBr (.flags .EQ 4) 83 [3, 40, 39, 38, 36, 35, 34, 33, 32, 30, 29, 2, 28, 27, 26, 25, 24, 23, 41, 22, 43, 21, 20, 19] 79 [37, 1, 0, 41, 31, 40, 39, 38, 36, 35, 34, 33, 32, 30, 29, 28, 27, 26, 25, 24, 23, 22, 43, 21, 20, 19] }

theorem sendMTFValues_blk78_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_78 sendMTFValues_blk_78 = true := by
  decide +kernel

theorem sendMTFValues_blk78_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 78 sendMTFValues_blk_78 == some sendMTFValues_ir_78) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_79 : List (BitVec 8) :=
  [0x0f#8, 0x3e#8, 0x00#8, 0x12#8, 0xbf#8, 0x01#8, 0x0f#8, 0x6b#8, 0xaf#8, 0x31#8, 0x8f#8, 0x1a#8, 0x6d#8, 0x00#8, 0x80#8, 0x52#8, 0xb1#8, 0x81#8, 0x91#8, 0x1a#8, 0xbf#8, 0x12#8, 0x00#8, 0x71#8, 0x61#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_79 : FnMachBlock :=
  { startOff := 3732,
    insts := [
      { inst := .logicalImm .W32 .AND (.gpr 15#5) (.gpr 16#5) 0xffff0000ffff#64 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 13#5) (.gpr 15#5) .LSL 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 15#5) (.gpr 13#5) (.gpr 15#5) .CC },
      { inst := .moveWide .W32 .MOVZ (.gpr 13#5) 0x3#16 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 17#5) (.gpr 13#5) (.gpr 17#5) .HI },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 4#12 false }
    ],
    term := some { inst := .bCond .NE 0xc#64 } }

-- Block 79 (%0=x16, %1=x13, %2=x17, %3=x21, %4=x14, %5=x30, %6=x22, %7=x12, %8=x28, %9=x10, %10=x27, %11=x25, %12=x11, %13=x19, %14=x9, %15=x8, %16=x7, %17=x24, %18=x4, %19=x5, %20=x6, %21=x20, %22=x23, %23=slot1, %24=slot3, %25=slot0)
@[expose] def sendMTFValues_ir_79 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0xffff#32) [],  -- %27
      .pure .and32 [1, 0],  -- %28
      .pure .trunc64to32 [27],  -- %29
      .pure .sub32 [0, 1],  -- %30
      .pure .subFlags32 [1, 2],  -- %31
      .pure .trunc64to32 [30],  -- %32
      .pure (.csel32 .CC) [0, 4, 1],  -- %33
      .pure (.const32 0x3#32) [],  -- %34
      .pure .trunc64to32 [32],  -- %35
      .pure (.csel32 .HI) [1, 0, 4],  -- %36
      .pure .trunc64to32 [33],  -- %37
      .pure (.const32 0x4#32) [],  -- %38
      .pure .sub32 [1, 0],  -- %39
      .pure .subFlags32 [2, 1],  -- %40
      .pure .zext32to64 [7],  -- %41
      .pure .zext32to64 [5],  -- %42
      .pure .zext32to64 [9],  -- %43
      .pure .zext32to64 [7]  -- %44
    ],
    term := .condBr (.flags .NE 4) 81 [40, 3, 2, 41, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19] 80 [1, 0, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 41, 23, 22, 21, 20, 19] }

theorem sendMTFValues_blk79_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_79 sendMTFValues_blk_79 = true := by
  decide +kernel

theorem sendMTFValues_blk79_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 79 sendMTFValues_blk_79 == some sendMTFValues_ir_79) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_80 : List (BitVec 8) :=
  [0xed#8, 0x03#8, 0x0f#8, 0x2a#8, 0x0e#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def sendMTFValues_blk_80 : FnMachBlock :=
  { startOff := 3760,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 13#5) (.xzr) (.gpr 15#5) .LSL 0 }
    ],
    term := some { inst := .b 0x38#64 } }

-- Block 80 (%0=x15, %1=x17, %2=x30, %3=x22, %4=x12, %5=x28, %6=x10, %7=x27, %8=x25, %9=x11, %10=x19, %11=x9, %12=x8, %13=x7, %14=x24, %15=x4, %16=x5, %17=x6, %18=x21, %19=x20, %20=x23, %21=slot1, %22=slot3, %23=slot0)
@[expose] def sendMTFValues_ir_80 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %24
      .pure .trunc64to32 [24],  -- %25
      .pure .or32 [1, 0],  -- %26
      .pure .zext32to64 [0]  -- %27
    ],
    term := .jump 83 [26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 0, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem sendMTFValues_blk80_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_80 sendMTFValues_blk_80 = true := by
  decide +kernel

theorem sendMTFValues_blk80_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 80 sendMTFValues_blk_80 == some sendMTFValues_ir_80) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_81 : List (BitVec 8) :=
  [0xd0#8, 0x3d#8, 0x00#8, 0x12#8, 0xff#8, 0x01#8, 0x10#8, 0x6b#8, 0xed#8, 0x31#8, 0x90#8, 0x1a#8, 0x1f#8, 0x02#8, 0x0f#8, 0x6b#8, 0x8f#8, 0x00#8, 0x80#8, 0x52#8, 0xf1#8, 0x31#8, 0x91#8, 0x1a#8, 0xbf#8, 0x16#8, 0x00#8, 0x71#8, 0xc0#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_81 : FnMachBlock :=
  { startOff := 3768,
    insts := [
      { inst := .logicalImm .W32 .AND (.gpr 16#5) (.gpr 14#5) 0xffff0000ffff#64 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 15#5) (.gpr 16#5) .LSL 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 13#5) (.gpr 15#5) (.gpr 16#5) .CC },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 16#5) (.gpr 15#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 15#5) 0x4#16 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 17#5) (.gpr 15#5) (.gpr 17#5) .CC },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 5#12 false }
    ],
    term := some { inst := .bCond .EQ 0x18#64 } }

-- Block 81 (%0=x14, %1=x15, %2=x17, %3=x21, %4=x30, %5=x22, %6=x12, %7=x28, %8=x10, %9=x27, %10=x25, %11=x11, %12=x19, %13=x9, %14=x8, %15=x7, %16=x24, %17=x4, %18=x5, %19=x6, %20=x20, %21=x23, %22=slot1, %23=slot3, %24=slot0)
@[expose] def sendMTFValues_ir_81 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [24],  -- %25
      .pure (.const32 0xffff#32) [],  -- %26
      .pure .and32 [1, 0],  -- %27
      .pure .trunc64to32 [26],  -- %28
      .pure .sub32 [0, 1],  -- %29
      .pure .subFlags32 [1, 2],  -- %30
      .pure .trunc64to32 [29],  -- %31
      .pure (.csel32 .CC) [0, 4, 1],  -- %32
      .pure .trunc64to32 [31],  -- %33
      .pure .sub32 [6, 0],  -- %34
      .pure .subFlags32 [7, 1],  -- %35
      .pure (.const32 0x4#32) [],  -- %36
      .pure .trunc64to32 [34],  -- %37
      .pure (.csel32 .CC) [1, 0, 2],  -- %38
      .pure .trunc64to32 [35],  -- %39
      .pure (.const32 0x5#32) [],  -- %40
      .pure .sub32 [1, 0],  -- %41
      .pure .subFlags32 [2, 1],  -- %42
      .pure .zext32to64 [4],  -- %43
      .pure .zext32to64 [11],  -- %44
      .pure .zext32to64 [12],  -- %45
      .pure .zext32to64 [7]  -- %46
    ],
    term := .condBr (.flags .EQ 4) 83 [3, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 2, 32, 31, 30, 29, 28, 27, 43, 26, 25, 24, 23, 22] 82 [46, 1, 0, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 43, 26, 25, 24, 23, 22] }

theorem sendMTFValues_blk81_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_81 sendMTFValues_blk_81 = true := by
  decide +kernel

theorem sendMTFValues_blk81_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 81 sendMTFValues_blk_81 == some sendMTFValues_ir_81) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_82 : List (BitVec 8) :=
  [0xce#8, 0x7d#8, 0x10#8, 0x53#8, 0xbf#8, 0x01#8, 0x0e#8, 0x6b#8, 0xad#8, 0x31#8, 0x8e#8, 0x1a#8, 0xae#8, 0x00#8, 0x80#8, 0x52#8, 0xd1#8, 0x81#8, 0x91#8, 0x1a#8]

@[expose] def sendMTFValues_blk_82 : FnMachBlock :=
  { startOff := 3800,
    insts := [
      { inst := .bitfield .W32 .UBFM (.gpr 14#5) (.gpr 14#5) 16 31 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 13#5) (.gpr 14#5) .LSL 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 13#5) (.gpr 13#5) (.gpr 14#5) .CC },
      { inst := .moveWide .W32 .MOVZ (.gpr 14#5) 0x5#16 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 17#5) (.gpr 14#5) (.gpr 17#5) .HI }
    ],
    term := none }

-- Block 82 (%0=x14, %1=x13, %2=x17, %3=x30, %4=x22, %5=x12, %6=x28, %7=x10, %8=x27, %9=x25, %10=x11, %11=x19, %12=x9, %13=x8, %14=x7, %15=x24, %16=x4, %17=x5, %18=x6, %19=x21, %20=x20, %21=x23, %22=slot1, %23=slot3, %24=slot0)
@[expose] def sendMTFValues_ir_82 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [24],  -- %25
      .pure (.lsr32Imm 16) [0],  -- %26
      .pure .trunc64to32 [25],  -- %27
      .pure .sub32 [0, 1],  -- %28
      .pure .subFlags32 [1, 2],  -- %29
      .pure .trunc64to32 [28],  -- %30
      .pure (.csel32 .CC) [0, 4, 1],  -- %31
      .pure (.const32 0x5#32) [],  -- %32
      .pure .trunc64to32 [30],  -- %33
      .pure (.csel32 .HI) [1, 0, 4],  -- %34
      .pure .zext32to64 [0],  -- %35
      .pure .zext32to64 [4]  -- %36
    ],
    term := .jump 83 [1, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12] }

theorem sendMTFValues_blk82_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_82 sendMTFValues_blk_82 = true := by
  decide +kernel

theorem sendMTFValues_blk82_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 82 sendMTFValues_blk_82 == some sendMTFValues_ir_82) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_83 : List (BitVec 8) :=
  [0x4f#8, 0xdb#8, 0x71#8, 0xb8#8, 0x2e#8, 0x7e#8, 0x40#8, 0x93#8, 0xd1#8, 0x6b#8, 0x36#8, 0x38#8, 0xef#8, 0x05#8, 0x00#8, 0x11#8, 0x4f#8, 0xdb#8, 0x31#8, 0xb8#8, 0x4c#8, 0xae#8, 0x07#8, 0x37#8]

@[expose] def sendMTFValues_blk_83 : FnMachBlock :=
  { startOff := 3820,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 15#5) (.RegOffset (.gpr 26#5) (.gpr 17#5) .SXTW 2) },
      { inst := .bitfield .W64 .SBFM (.gpr 14#5) (.gpr 17#5) 0 31 },
      { inst := .str .B8 (.gpr 17#5) (.RegOffset (.gpr 30#5) (.gpr 22#5) .UXTX 0) },
      { inst := .addSubImm .W32 .ADD (.gpr 15#5) (.gpr 15#5) 1#12 false },
      { inst := .str .W32 (.gpr 15#5) (.RegOffset (.gpr 26#5) (.gpr 17#5) .SXTW 2) }
    ],
    term := some { inst := .tbz .W32 true (.gpr 12#5) 0 0xfffffffffffff5c8#64 } }

-- Block 83 (%0=x17, %1=x30, %2=x22, %3=x12, %4=x28, %5=x10, %6=x27, %7=x25, %8=x11, %9=x19, %10=x9, %11=x13, %12=x8, %13=x7, %14=x24, %15=x4, %16=x5, %17=x6, %18=x21, %19=x20, %20=x23, %21=slot1, %22=slot3, %23=slot0)
@[expose] def sendMTFValues_ir_83 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 52) [],  -- %24
      .pure .trunc64to32 [24],  -- %25
      .pure .sext32to64 [0],  -- %26
      .pure (.shl64Imm 2) [0],  -- %27
      .pure .add64 [3, 0],  -- %28
      .load .W32 false false 0,  -- %29
      .pure (.sbfm64 0 31) [29],  -- %30
      .pure .add64 [29, 28],  -- %31
      .pure .trunc64to32 [31],  -- %32
      .store .B8 1 0,  -- effect
      .pure (.const32 0x1#32) [],  -- %33
      .pure .add32 [4, 0],  -- %34
      .pure (.allocaAddr 0 52) [],  -- %35
      .pure .trunc64to32 [35],  -- %36
      .pure .sext32to64 [0],  -- %37
      .pure (.shl64Imm 2) [0],  -- %38
      .pure .add64 [3, 0],  -- %39
      .store .W32 0 5  -- effect
    ],
    term := .condBr (.bitOne64 36 0) 54 [35, 34, 9, 33, 32, 30, 29, 28, 27, 37, 26, 25, 24, 23, 22, 21, 20, 38, 19, 18, 17, 16] 84 [31, 34, 30, 29, 28, 27, 37, 9, 33, 32, 35, 26, 25, 24, 23, 22, 21, 20, 38, 19, 18, 17, 16] }

theorem sendMTFValues_blk83_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_83 sendMTFValues_blk_83 = true := by
  decide +kernel

theorem sendMTFValues_blk83_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 83 sendMTFValues_blk_83 == some sendMTFValues_ir_83) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_84 : List (BitVec 8) :=
  [0x7f#8, 0x01#8, 0x0a#8, 0x6b#8, 0x4d#8, 0xc7#8, 0xff#8, 0x54#8]

@[expose] def sendMTFValues_blk_84 : FnMachBlock :=
  { startOff := 3844,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 11#5) (.gpr 10#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LE 0xfffffffffffff8e8#64 } }

-- Block 84 (%0=x11, %1=x10, %2=x19, %3=x9, %4=x13, %5=x8, %6=x22, %7=x14, %8=x27, %9=x25, %10=x28, %11=x7, %12=x24, %13=x4, %14=x5, %15=x6, %16=x21, %17=x20, %18=x30, %19=x23, %20=slot1, %21=slot3, %22=slot0)
@[expose] def sendMTFValues_ir_84 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [22],  -- %23
      .pure .trunc64to32 [22],  -- %24
      .pure .sub32 [1, 0],  -- %25
      .pure .subFlags32 [2, 1]  -- %26
    ],
    term := .condBr (.flags .LE 0) 59 [24, 23, 22, 21, 20, 15, 16, 14, 13, 12, 11, 10, 9, 17, 8, 7, 18, 6, 5, 4] 85 [25, 23, 19, 18, 17, 16, 24, 22, 21, 20, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem sendMTFValues_blk84_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_84 sendMTFValues_blk_84 = true := by
  decide +kernel

theorem sendMTFValues_blk84_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 84 sendMTFValues_blk_84 == some sendMTFValues_ir_84) = true := by
  decide +kernel

@[expose] def sendMTFValues_shard3_chunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append [([], sendMTFValues_blkBytes_64), ([], sendMTFValues_blkBytes_65), ([], sendMTFValues_blkBytes_66), ([], sendMTFValues_blkBytes_67), ([], sendMTFValues_blkBytes_68), ([], sendMTFValues_blkBytes_69), ([], sendMTFValues_blkBytes_70), ([], sendMTFValues_blkBytes_71), ([], sendMTFValues_blkBytes_72), ([], sendMTFValues_blkBytes_73)] [([], sendMTFValues_blkBytes_74), ([], sendMTFValues_blkBytes_75), ([], sendMTFValues_blkBytes_76), ([], sendMTFValues_blkBytes_77), ([], sendMTFValues_blkBytes_78), ([], sendMTFValues_blkBytes_79), ([], sendMTFValues_blkBytes_80), ([], sendMTFValues_blkBytes_81), ([], sendMTFValues_blkBytes_82), ([], sendMTFValues_blkBytes_83), ([], sendMTFValues_blkBytes_84)])

@[expose] def sendMTFValues_shard3_blks : List FnMachBlock :=
  (List.append [sendMTFValues_blk_64, sendMTFValues_blk_65, sendMTFValues_blk_66, sendMTFValues_blk_67, sendMTFValues_blk_68, sendMTFValues_blk_69, sendMTFValues_blk_70, sendMTFValues_blk_71, sendMTFValues_blk_72, sendMTFValues_blk_73] [sendMTFValues_blk_74, sendMTFValues_blk_75, sendMTFValues_blk_76, sendMTFValues_blk_77, sendMTFValues_blk_78, sendMTFValues_blk_79, sendMTFValues_blk_80, sendMTFValues_blk_81, sendMTFValues_blk_82, sendMTFValues_blk_83, sendMTFValues_blk_84])

@[expose] def sendMTFValues_shard3_irs : List BasicBlock :=
  (List.append [sendMTFValues_ir_64, sendMTFValues_ir_65, sendMTFValues_ir_66, sendMTFValues_ir_67, sendMTFValues_ir_68, sendMTFValues_ir_69, sendMTFValues_ir_70, sendMTFValues_ir_71, sendMTFValues_ir_72, sendMTFValues_ir_73] [sendMTFValues_ir_74, sendMTFValues_ir_75, sendMTFValues_ir_76, sendMTFValues_ir_77, sendMTFValues_ir_78, sendMTFValues_ir_79, sendMTFValues_ir_80, sendMTFValues_ir_81, sendMTFValues_ir_82, sendMTFValues_ir_83, sendMTFValues_ir_84])

theorem sendMTFValues_shard3_mach :
    ListForall2 (fun (p : List (BitVec 8) × List (BitVec 8)) (b : FnMachBlock) => checkFnMachBlockBytes sendMTFValuesAtom.relocs p.2 b = true)
      sendMTFValues_shard3_chunks sendMTFValues_shard3_blks :=
  (ListForall2.append (.cons sendMTFValues_blk64_mach (.cons sendMTFValues_blk65_mach (.cons sendMTFValues_blk66_mach (.cons sendMTFValues_blk67_mach (.cons sendMTFValues_blk68_mach (.cons sendMTFValues_blk69_mach (.cons sendMTFValues_blk70_mach (.cons sendMTFValues_blk71_mach (.cons sendMTFValues_blk72_mach (.cons sendMTFValues_blk73_mach .nil)))))))))) (.cons sendMTFValues_blk74_mach (.cons sendMTFValues_blk75_mach (.cons sendMTFValues_blk76_mach (.cons sendMTFValues_blk77_mach (.cons sendMTFValues_blk78_mach (.cons sendMTFValues_blk79_mach (.cons sendMTFValues_blk80_mach (.cons sendMTFValues_blk81_mach (.cons sendMTFValues_blk82_mach (.cons sendMTFValues_blk83_mach (.cons sendMTFValues_blk84_mach .nil))))))))))))

theorem sendMTFValues_shard3_lift :
    ListForall2 (fun (p : FnMachBlock × Nat) (ir : BasicBlock) => (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints p.2 p.1 .sysv == some ir) = true)
      (sendMTFValues_shard3_blks.zipIdx 64) sendMTFValues_shard3_irs :=
  (ListForall2.append_zipIdx 74 (.cons sendMTFValues_blk64_lift (.cons sendMTFValues_blk65_lift (.cons sendMTFValues_blk66_lift (.cons sendMTFValues_blk67_lift (.cons sendMTFValues_blk68_lift (.cons sendMTFValues_blk69_lift (.cons sendMTFValues_blk70_lift (.cons sendMTFValues_blk71_lift (.cons sendMTFValues_blk72_lift (.cons sendMTFValues_blk73_lift .nil)))))))))) (.cons sendMTFValues_blk74_lift (.cons sendMTFValues_blk75_lift (.cons sendMTFValues_blk76_lift (.cons sendMTFValues_blk77_lift (.cons sendMTFValues_blk78_lift (.cons sendMTFValues_blk79_lift (.cons sendMTFValues_blk80_lift (.cons sendMTFValues_blk81_lift (.cons sendMTFValues_blk82_lift (.cons sendMTFValues_blk83_lift (.cons sendMTFValues_blk84_lift .nil))))))))))))

end Bzip2ProofLib.Decomp.sendMTFValues
