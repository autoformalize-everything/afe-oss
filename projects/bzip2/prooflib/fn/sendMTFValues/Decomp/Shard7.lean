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

@[expose] def sendMTFValues_blkBytes_162 : List (BitVec 8) :=
  [0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x67#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x6b#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x6f#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x73#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x77#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x7b#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x7f#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x83#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x87#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x8b#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x8f#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x93#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x97#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8]

@[expose] def sendMTFValues_blk_162 : FnMachBlock :=
  { startOff := 6768,
    insts := [
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x32#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x34#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x36#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x38#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x3a#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x3c#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x3e#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x40#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x42#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x44#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x46#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x48#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x4a#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) }
    ],
    term := none }

-- Block 162 (%0=x0, %1=x1, %2=x2, %3=x26, %4=x19, %5=x23, %6=x28, %7=slot0, %8=slot3, %9=x24, %10=x22, %11=x21, %12=x20, %13=x27, %14=x25)
@[expose] def sendMTFValues_ir_162 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i32, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .call 3 [14, 13, 12] 0,  -- call (void)
      .pure (.const64 0x32#64) [],  -- %15
      .pure .add64 [12, 0],  -- %16
      .load .H16 false false 0,  -- %17
      .pure (.const64 0x0#64) [],  -- %18
      .pure .or64 [0, 14],  -- %19
      .pure .zext32to64 [2],  -- %20
      .pure .add64 [15, 0],  -- %21
      .load .B8 false false 0,  -- %22
      .pure .zext32to64 [5],  -- %23
      .pure (.shl64Imm 2) [0],  -- %24
      .pure .add64 [18, 0],  -- %25
      .load .W32 false false 0,  -- %26
      .pure .zext32to64 [4],  -- %27
      .pure .zext32to64 [1],  -- %28
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x34#64) [],  -- %29
      .pure .add64 [26, 0],  -- %30
      .load .H16 false false 0,  -- %31
      .pure (.const64 0x0#64) [],  -- %32
      .pure .or64 [0, 28],  -- %33
      .pure .zext32to64 [2],  -- %34
      .pure .add64 [29, 0],  -- %35
      .load .B8 false false 0,  -- %36
      .pure .zext32to64 [5],  -- %37
      .pure (.shl64Imm 2) [0],  -- %38
      .pure .add64 [32, 0],  -- %39
      .load .W32 false false 0,  -- %40
      .pure .zext32to64 [4],  -- %41
      .pure .zext32to64 [1],  -- %42
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x36#64) [],  -- %43
      .pure .add64 [40, 0],  -- %44
      .load .H16 false false 0,  -- %45
      .pure (.const64 0x0#64) [],  -- %46
      .pure .or64 [0, 42],  -- %47
      .pure .zext32to64 [2],  -- %48
      .pure .add64 [43, 0],  -- %49
      .load .B8 false false 0,  -- %50
      .pure .zext32to64 [5],  -- %51
      .pure (.shl64Imm 2) [0],  -- %52
      .pure .add64 [46, 0],  -- %53
      .load .W32 false false 0,  -- %54
      .pure .zext32to64 [4],  -- %55
      .pure .zext32to64 [1],  -- %56
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x38#64) [],  -- %57
      .pure .add64 [54, 0],  -- %58
      .load .H16 false false 0,  -- %59
      .pure (.const64 0x0#64) [],  -- %60
      .pure .or64 [0, 56],  -- %61
      .pure .zext32to64 [2],  -- %62
      .pure .add64 [57, 0],  -- %63
      .load .B8 false false 0,  -- %64
      .pure .zext32to64 [5],  -- %65
      .pure (.shl64Imm 2) [0],  -- %66
      .pure .add64 [60, 0],  -- %67
      .load .W32 false false 0,  -- %68
      .pure .zext32to64 [4],  -- %69
      .pure .zext32to64 [1],  -- %70
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x3a#64) [],  -- %71
      .pure .add64 [68, 0],  -- %72
      .load .H16 false false 0,  -- %73
      .pure (.const64 0x0#64) [],  -- %74
      .pure .or64 [0, 70],  -- %75
      .pure .zext32to64 [2],  -- %76
      .pure .add64 [71, 0],  -- %77
      .load .B8 false false 0,  -- %78
      .pure .zext32to64 [5],  -- %79
      .pure (.shl64Imm 2) [0],  -- %80
      .pure .add64 [74, 0],  -- %81
      .load .W32 false false 0,  -- %82
      .pure .zext32to64 [4],  -- %83
      .pure .zext32to64 [1],  -- %84
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x3c#64) [],  -- %85
      .pure .add64 [82, 0],  -- %86
      .load .H16 false false 0,  -- %87
      .pure (.const64 0x0#64) [],  -- %88
      .pure .or64 [0, 84],  -- %89
      .pure .zext32to64 [2],  -- %90
      .pure .add64 [85, 0],  -- %91
      .load .B8 false false 0,  -- %92
      .pure .zext32to64 [5],  -- %93
      .pure (.shl64Imm 2) [0],  -- %94
      .pure .add64 [88, 0],  -- %95
      .load .W32 false false 0,  -- %96
      .pure .zext32to64 [4],  -- %97
      .pure .zext32to64 [1],  -- %98
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x3e#64) [],  -- %99
      .pure .add64 [96, 0],  -- %100
      .load .H16 false false 0,  -- %101
      .pure (.const64 0x0#64) [],  -- %102
      .pure .or64 [0, 98],  -- %103
      .pure .zext32to64 [2],  -- %104
      .pure .add64 [99, 0],  -- %105
      .load .B8 false false 0,  -- %106
      .pure .zext32to64 [5],  -- %107
      .pure (.shl64Imm 2) [0],  -- %108
      .pure .add64 [102, 0],  -- %109
      .load .W32 false false 0,  -- %110
      .pure .zext32to64 [4],  -- %111
      .pure .zext32to64 [1],  -- %112
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x40#64) [],  -- %113
      .pure .add64 [110, 0],  -- %114
      .load .H16 false false 0,  -- %115
      .pure (.const64 0x0#64) [],  -- %116
      .pure .or64 [0, 112],  -- %117
      .pure .zext32to64 [2],  -- %118
      .pure .add64 [113, 0],  -- %119
      .load .B8 false false 0,  -- %120
      .pure .zext32to64 [5],  -- %121
      .pure (.shl64Imm 2) [0],  -- %122
      .pure .add64 [116, 0],  -- %123
      .load .W32 false false 0,  -- %124
      .pure .zext32to64 [4],  -- %125
      .pure .zext32to64 [1],  -- %126
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x42#64) [],  -- %127
      .pure .add64 [124, 0],  -- %128
      .load .H16 false false 0,  -- %129
      .pure (.const64 0x0#64) [],  -- %130
      .pure .or64 [0, 126],  -- %131
      .pure .zext32to64 [2],  -- %132
      .pure .add64 [127, 0],  -- %133
      .load .B8 false false 0,  -- %134
      .pure .zext32to64 [5],  -- %135
      .pure (.shl64Imm 2) [0],  -- %136
      .pure .add64 [130, 0],  -- %137
      .load .W32 false false 0,  -- %138
      .pure .zext32to64 [4],  -- %139
      .pure .zext32to64 [1],  -- %140
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x44#64) [],  -- %141
      .pure .add64 [138, 0],  -- %142
      .load .H16 false false 0,  -- %143
      .pure (.const64 0x0#64) [],  -- %144
      .pure .or64 [0, 140],  -- %145
      .pure .zext32to64 [2],  -- %146
      .pure .add64 [141, 0],  -- %147
      .load .B8 false false 0,  -- %148
      .pure .zext32to64 [5],  -- %149
      .pure (.shl64Imm 2) [0],  -- %150
      .pure .add64 [144, 0],  -- %151
      .load .W32 false false 0,  -- %152
      .pure .zext32to64 [4],  -- %153
      .pure .zext32to64 [1],  -- %154
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x46#64) [],  -- %155
      .pure .add64 [152, 0],  -- %156
      .load .H16 false false 0,  -- %157
      .pure (.const64 0x0#64) [],  -- %158
      .pure .or64 [0, 154],  -- %159
      .pure .zext32to64 [2],  -- %160
      .pure .add64 [155, 0],  -- %161
      .load .B8 false false 0,  -- %162
      .pure .zext32to64 [5],  -- %163
      .pure (.shl64Imm 2) [0],  -- %164
      .pure .add64 [158, 0],  -- %165
      .load .W32 false false 0,  -- %166
      .pure .zext32to64 [4],  -- %167
      .pure .zext32to64 [1],  -- %168
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x48#64) [],  -- %169
      .pure .add64 [166, 0],  -- %170
      .load .H16 false false 0,  -- %171
      .pure (.const64 0x0#64) [],  -- %172
      .pure .or64 [0, 168],  -- %173
      .pure .zext32to64 [2],  -- %174
      .pure .add64 [169, 0],  -- %175
      .load .B8 false false 0,  -- %176
      .pure .zext32to64 [5],  -- %177
      .pure (.shl64Imm 2) [0],  -- %178
      .pure .add64 [172, 0],  -- %179
      .load .W32 false false 0,  -- %180
      .pure .zext32to64 [4],  -- %181
      .pure .zext32to64 [1],  -- %182
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x4a#64) [],  -- %183
      .pure .add64 [180, 0],  -- %184
      .load .H16 false false 0,  -- %185
      .pure (.const64 0x0#64) [],  -- %186
      .pure .or64 [0, 182],  -- %187
      .pure .zext32to64 [2],  -- %188
      .pure .add64 [183, 0],  -- %189
      .load .B8 false false 0,  -- %190
      .pure .zext32to64 [5],  -- %191
      .pure .zext32to64 [1]  -- %192
    ],
    term := .jump 163 [186, 1, 5, 0, 189, 188, 187, 185, 184, 183, 182, 181, 180, 179, 178] }

theorem sendMTFValues_blk162_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_162 sendMTFValues_blk_162 = true := by
  decide +kernel

theorem sendMTFValues_blk162_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 162 sendMTFValues_blk_162 == some sendMTFValues_ir_162) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_163 : List (BitVec 8) :=
  [0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x9b#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x9f#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0xa3#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0xa7#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0xab#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0xaf#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0xb3#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0xb7#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0xbb#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0xbf#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0xc3#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0xc7#8, 0x40#8, 0x79#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x6a#8, 0x68#8, 0x38#8, 0x82#8, 0x7b#8, 0x68#8, 0xb8#8, 0xfc#8, 0x03#8, 0x40#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x4c#8, 0x20#8, 0x80#8, 0x52#8]

@[expose] def sendMTFValues_blk_163 : FnMachBlock :=
  { startOff := 7024,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x4c#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x4e#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x50#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x52#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x54#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x56#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x58#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x5a#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x5c#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x5e#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x60#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x62#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTX 2) },
      { inst := .ldr .W64 .X64 false (.gpr 28#5) (.Offset (.sp) 0x0#64) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 12#5) 0x102#16 0 }
    ],
    term := none }

-- Block 163 (%0=x28, %1=x8, %2=x0, %3=x1, %4=x26, %5=x19, %6=x23, %7=slot0, %8=slot3, %9=x24, %10=x22, %11=x21, %12=x20, %13=x27, %14=x25)
@[expose] def sendMTFValues_ir_163 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i32, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [13],  -- %15
      .pure .add64 [15, 0],  -- %16
      .load .W32 false false 0,  -- %17
      .pure .zext32to64 [0],  -- %18
      .call 3 [16, 15, 0] 0,  -- call (void)
      .pure (.const64 0x4c#64) [],  -- %19
      .pure .add64 [15, 0],  -- %20
      .load .H16 false false 0,  -- %21
      .pure (.const64 0x0#64) [],  -- %22
      .pure .or64 [0, 17],  -- %23
      .pure .zext32to64 [2],  -- %24
      .pure .add64 [18, 0],  -- %25
      .load .B8 false false 0,  -- %26
      .pure .zext32to64 [5],  -- %27
      .pure (.shl64Imm 2) [0],  -- %28
      .pure .add64 [28, 0],  -- %29
      .load .W32 false false 0,  -- %30
      .pure .zext32to64 [4],  -- %31
      .pure .zext32to64 [1],  -- %32
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x4e#64) [],  -- %33
      .pure .add64 [29, 0],  -- %34
      .load .H16 false false 0,  -- %35
      .pure (.const64 0x0#64) [],  -- %36
      .pure .or64 [0, 31],  -- %37
      .pure .zext32to64 [2],  -- %38
      .pure .add64 [32, 0],  -- %39
      .load .B8 false false 0,  -- %40
      .pure .zext32to64 [5],  -- %41
      .pure (.shl64Imm 2) [0],  -- %42
      .pure .add64 [42, 0],  -- %43
      .load .W32 false false 0,  -- %44
      .pure .zext32to64 [4],  -- %45
      .pure .zext32to64 [1],  -- %46
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x50#64) [],  -- %47
      .pure .add64 [43, 0],  -- %48
      .load .H16 false false 0,  -- %49
      .pure (.const64 0x0#64) [],  -- %50
      .pure .or64 [0, 45],  -- %51
      .pure .zext32to64 [2],  -- %52
      .pure .add64 [46, 0],  -- %53
      .load .B8 false false 0,  -- %54
      .pure .zext32to64 [5],  -- %55
      .pure (.shl64Imm 2) [0],  -- %56
      .pure .add64 [56, 0],  -- %57
      .load .W32 false false 0,  -- %58
      .pure .zext32to64 [4],  -- %59
      .pure .zext32to64 [1],  -- %60
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x52#64) [],  -- %61
      .pure .add64 [57, 0],  -- %62
      .load .H16 false false 0,  -- %63
      .pure (.const64 0x0#64) [],  -- %64
      .pure .or64 [0, 59],  -- %65
      .pure .zext32to64 [2],  -- %66
      .pure .add64 [60, 0],  -- %67
      .load .B8 false false 0,  -- %68
      .pure .zext32to64 [5],  -- %69
      .pure (.shl64Imm 2) [0],  -- %70
      .pure .add64 [70, 0],  -- %71
      .load .W32 false false 0,  -- %72
      .pure .zext32to64 [4],  -- %73
      .pure .zext32to64 [1],  -- %74
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x54#64) [],  -- %75
      .pure .add64 [71, 0],  -- %76
      .load .H16 false false 0,  -- %77
      .pure (.const64 0x0#64) [],  -- %78
      .pure .or64 [0, 73],  -- %79
      .pure .zext32to64 [2],  -- %80
      .pure .add64 [74, 0],  -- %81
      .load .B8 false false 0,  -- %82
      .pure .zext32to64 [5],  -- %83
      .pure (.shl64Imm 2) [0],  -- %84
      .pure .add64 [84, 0],  -- %85
      .load .W32 false false 0,  -- %86
      .pure .zext32to64 [4],  -- %87
      .pure .zext32to64 [1],  -- %88
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x56#64) [],  -- %89
      .pure .add64 [85, 0],  -- %90
      .load .H16 false false 0,  -- %91
      .pure (.const64 0x0#64) [],  -- %92
      .pure .or64 [0, 87],  -- %93
      .pure .zext32to64 [2],  -- %94
      .pure .add64 [88, 0],  -- %95
      .load .B8 false false 0,  -- %96
      .pure .zext32to64 [5],  -- %97
      .pure (.shl64Imm 2) [0],  -- %98
      .pure .add64 [98, 0],  -- %99
      .load .W32 false false 0,  -- %100
      .pure .zext32to64 [4],  -- %101
      .pure .zext32to64 [1],  -- %102
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x58#64) [],  -- %103
      .pure .add64 [99, 0],  -- %104
      .load .H16 false false 0,  -- %105
      .pure (.const64 0x0#64) [],  -- %106
      .pure .or64 [0, 101],  -- %107
      .pure .zext32to64 [2],  -- %108
      .pure .add64 [102, 0],  -- %109
      .load .B8 false false 0,  -- %110
      .pure .zext32to64 [5],  -- %111
      .pure (.shl64Imm 2) [0],  -- %112
      .pure .add64 [112, 0],  -- %113
      .load .W32 false false 0,  -- %114
      .pure .zext32to64 [4],  -- %115
      .pure .zext32to64 [1],  -- %116
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x5a#64) [],  -- %117
      .pure .add64 [113, 0],  -- %118
      .load .H16 false false 0,  -- %119
      .pure (.const64 0x0#64) [],  -- %120
      .pure .or64 [0, 115],  -- %121
      .pure .zext32to64 [2],  -- %122
      .pure .add64 [116, 0],  -- %123
      .load .B8 false false 0,  -- %124
      .pure .zext32to64 [5],  -- %125
      .pure (.shl64Imm 2) [0],  -- %126
      .pure .add64 [126, 0],  -- %127
      .load .W32 false false 0,  -- %128
      .pure .zext32to64 [4],  -- %129
      .pure .zext32to64 [1],  -- %130
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x5c#64) [],  -- %131
      .pure .add64 [127, 0],  -- %132
      .load .H16 false false 0,  -- %133
      .pure (.const64 0x0#64) [],  -- %134
      .pure .or64 [0, 129],  -- %135
      .pure .zext32to64 [2],  -- %136
      .pure .add64 [130, 0],  -- %137
      .load .B8 false false 0,  -- %138
      .pure .zext32to64 [5],  -- %139
      .pure (.shl64Imm 2) [0],  -- %140
      .pure .add64 [140, 0],  -- %141
      .load .W32 false false 0,  -- %142
      .pure .zext32to64 [4],  -- %143
      .pure .zext32to64 [1],  -- %144
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x5e#64) [],  -- %145
      .pure .add64 [141, 0],  -- %146
      .load .H16 false false 0,  -- %147
      .pure (.const64 0x0#64) [],  -- %148
      .pure .or64 [0, 143],  -- %149
      .pure .zext32to64 [2],  -- %150
      .pure .add64 [144, 0],  -- %151
      .load .B8 false false 0,  -- %152
      .pure .zext32to64 [5],  -- %153
      .pure (.shl64Imm 2) [0],  -- %154
      .pure .add64 [154, 0],  -- %155
      .load .W32 false false 0,  -- %156
      .pure .zext32to64 [4],  -- %157
      .pure .zext32to64 [1],  -- %158
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x60#64) [],  -- %159
      .pure .add64 [155, 0],  -- %160
      .load .H16 false false 0,  -- %161
      .pure (.const64 0x0#64) [],  -- %162
      .pure .or64 [0, 157],  -- %163
      .pure .zext32to64 [2],  -- %164
      .pure .add64 [158, 0],  -- %165
      .load .B8 false false 0,  -- %166
      .pure .zext32to64 [5],  -- %167
      .pure (.shl64Imm 2) [0],  -- %168
      .pure .add64 [168, 0],  -- %169
      .load .W32 false false 0,  -- %170
      .pure .zext32to64 [4],  -- %171
      .pure .zext32to64 [1],  -- %172
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const64 0x62#64) [],  -- %173
      .pure .add64 [169, 0],  -- %174
      .load .H16 false false 0,  -- %175
      .pure (.const64 0x0#64) [],  -- %176
      .pure .or64 [0, 171],  -- %177
      .pure .zext32to64 [2],  -- %178
      .pure .add64 [172, 0],  -- %179
      .load .B8 false false 0,  -- %180
      .pure .zext32to64 [5],  -- %181
      .pure (.shl64Imm 2) [0],  -- %182
      .pure .add64 [182, 0],  -- %183
      .load .W32 false false 0,  -- %184
      .pure .zext32to64 [4],  -- %185
      .pure .zext32to64 [1],  -- %186
      .call 3 [9, 1, 0] 0,  -- call (void)
      .pure (.const32 0x102#32) [],  -- %187
      .pure .zext32to64 [0]  -- %188
    ],
    term := .jump 164 [183, 180, 179, 178, 177, 181, 0, 176, 175, 174, 181] }

theorem sendMTFValues_blk163_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_163 sendMTFValues_blk_163 = true := by
  decide +kernel

theorem sendMTFValues_blk163_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 163 sendMTFValues_blk_163 == some sendMTFValues_ir_163) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_164 : List (BitVec 8) :=
  [0x6b#8, 0xa2#8, 0x1a#8, 0x91#8]

@[expose] def sendMTFValues_blk_164 : FnMachBlock :=
  { startOff := 7280,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 11#5) (.gpr 19#5) 1704#12 false }
    ],
    term := none }

-- Block 164 (%0=x19, %1=slot3, %2=x24, %3=x22, %4=x21, %5=x28, %6=x12, %7=x20, %8=x27, %9=x25, %10=slot0)
@[expose] def sendMTFValues_ir_164 : BasicBlock :=
  { params := [.i64, .i32, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x6a8#64) [],  -- %11
      .pure .add64 [11, 0]  -- %12
    ],
    term := .jump 165 [11, 12, 10, 9, 0, 8, 7, 6, 5, 4, 3, 2] }

theorem sendMTFValues_blk164_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_164 sendMTFValues_blk_164 = true := by
  decide +kernel

theorem sendMTFValues_blk164_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 164 sendMTFValues_blk_164 == some sendMTFValues_ir_164) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_165 : List (BitVec 8) :=
  [0xa8#8, 0x83#8, 0x5f#8, 0xb8#8, 0x7a#8, 0x9e#8, 0x42#8, 0xb9#8, 0x18#8, 0x07#8, 0x00#8, 0x91#8, 0x17#8, 0x05#8, 0x00#8, 0x11#8, 0xff#8, 0x02#8, 0x1a#8, 0x6b#8, 0x0a#8, 0x05#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_165 : FnMachBlock :=
  { startOff := 7284,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff8#64) },
      { inst := .ldr .W32 .W32 false (.gpr 26#5) (.Offset (.gpr 19#5) 0x29c#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 24#5) (.gpr 24#5) 1#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 23#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 23#5) (.gpr 26#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GE 0xa0#64 } }

-- Block 165 (%0=slot3, %1=x19, %2=x24, %3=x22, %4=x11, %5=x21, %6=x28, %7=x12, %8=x20, %9=x27, %10=x25, %11=slot0)
@[expose] def sendMTFValues_ir_165 : BasicBlock :=
  { params := [.i32, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x29c#64) [],  -- %12
      .pure .add64 [11, 0],  -- %13
      .load .W32 false false 0,  -- %14
      .pure (.const64 0x1#64) [],  -- %15
      .pure .add64 [13, 0],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure .add32 [17, 0],  -- %18
      .pure .sub32 [0, 4],  -- %19
      .pure .subFlags32 [1, 5],  -- %20
      .pure .zext32to64 [2],  -- %21
      .pure .zext32to64 [7]  -- %22
    ],
    term := .condBr (.flags .GE 2) 173 [6, 19, 21] 166 [1, 0, 18, 6, 17, 21, 16, 15, 14, 13, 12, 19, 11] }

theorem sendMTFValues_blk165_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_165 sendMTFValues_blk_165 = true := by
  decide +kernel

theorem sendMTFValues_blk165_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 165 sendMTFValues_blk_165 == some sendMTFValues_ir_165) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_166 : List (BitVec 8) :=
  [0xe8#8, 0xc6#8, 0x00#8, 0x11#8, 0x49#8, 0x07#8, 0x00#8, 0x51#8, 0x6a#8, 0x69#8, 0x78#8, 0x38#8, 0x1f#8, 0x01#8, 0x09#8, 0x6b#8, 0x08#8, 0xb1#8, 0x89#8, 0x1a#8, 0xbf#8, 0x02#8, 0x0a#8, 0x6b#8, 0xa8#8, 0x83#8, 0x1f#8, 0xb8#8, 0xa8#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_166 : FnMachBlock :=
  { startOff := 7308,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 23#5) 49#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 26#5) 1#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 10#5) (.RegOffset (.gpr 11#5) (.gpr 24#5) .UXTX 0) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 9#5) .LSL 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 8#5) (.gpr 8#5) (.gpr 9#5) .LT },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 21#5) (.gpr 10#5) .LSL 0 },
      { inst := .str .W32 (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff8#64) }
    ],
    term := some { inst := .bCond .HI 0x14#64 } }

-- Block 166 (%0=x23, %1=x26, %2=x11, %3=x24, %4=x21, %5=x19, %6=x28, %7=x12, %8=x20, %9=x27, %10=x25, %11=x22, %12=slot0)
@[expose] def sendMTFValues_ir_166 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [12],  -- %13
      .pure (.const32 0x31#32) [],  -- %14
      .pure .add32 [1, 0],  -- %15
      .pure .trunc64to32 [14],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure .sub32 [1, 0],  -- %18
      .pure .add64 [16, 15],  -- %19
      .load .B8 false false 0,  -- %20
      .pure .sub32 [5, 2],  -- %21
      .pure .subFlags32 [6, 3],  -- %22
      .pure (.csel32 .LT) [7, 4, 0],  -- %23
      .pure .trunc64to32 [19],  -- %24
      .pure .sub32 [0, 4],  -- %25
      .pure .subFlags32 [1, 5]  -- %26
    ],
    term := .condBr (.flags .HI 0) 168 [3, 26, 24, 23, 20, 21, 19, 18, 17, 16, 25, 15, 22, 14] 167 [21, 3, 26, 23, 20, 18, 17, 16, 25, 15, 22, 14] }

theorem sendMTFValues_blk166_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_166 sendMTFValues_blk_166 = true := by
  decide +kernel

theorem sendMTFValues_blk166_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 166 sendMTFValues_blk_166 == some sendMTFValues_ir_166) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_167 : List (BitVec 8) :=
  [0xc0#8, 0x77#8, 0x81#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x4c#8, 0x20#8, 0x80#8, 0x52#8, 0x6b#8, 0xa2#8, 0x1a#8, 0x91#8]

@[expose] def sendMTFValues_blk_167 : FnMachBlock :=
  { startOff := 7340,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0xbbe#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_bz__AssertH__fail" false) 1 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 12#5) 0x102#16 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 11#5) (.gpr 19#5) 1704#12 false }
    ],
    term := none }

-- Block 167 (%0=x19, %1=slot3, %2=x23, %3=x24, %4=x28, %5=x20, %6=x27, %7=x25, %8=x26, %9=x22, %10=x21, %11=slot0)
@[expose] def sendMTFValues_ir_167 : BasicBlock :=
  { params := [.i64, .i32, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xbbe#32) [],  -- %12
      .pure .zext32to64 [0],  -- %13
      .call 0 [0] 0,  -- call (void)
      .pure (.const32 0x102#32) [],  -- %14
      .pure (.const64 0x6a8#64) [],  -- %15
      .pure .add64 [15, 0],  -- %16
      .pure .zext32to64 [2]  -- %17
    ],
    term := .jump 168 [16, 15, 1, 14, 13, 17, 0, 12, 11, 10, 9, 8, 7, 6] }

theorem sendMTFValues_blk167_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_167 sendMTFValues_blk_167 = true := by
  decide +kernel

theorem sendMTFValues_blk167_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 167 sendMTFValues_blk_167 == some sendMTFValues_ir_167) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_168 : List (BitVec 8) :=
  [0xa8#8, 0x83#8, 0x5f#8, 0xb8#8, 0x08#8, 0x01#8, 0x17#8, 0x4b#8, 0x1f#8, 0xc5#8, 0x00#8, 0x71#8, 0xe8#8, 0x2f#8, 0x40#8, 0xb9#8, 0xe8#8, 0x13#8, 0x88#8, 0x1a#8, 0x08#8, 0xdd#8, 0x07#8, 0x37#8]

@[expose] def sendMTFValues_blk_168 : FnMachBlock :=
  { startOff := 7356,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff8#64) },
      { inst := .addSubShift .W32 .SUB (.gpr 8#5) (.gpr 8#5) (.gpr 23#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 49#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.sp) 0x2c#64) },
      { inst := .condSelect .W32 .CSEL (.gpr 8#5) (.xzr) (.gpr 8#5) .NE }
    ],
    term := some { inst := .tbz .W32 true (.gpr 8#5) 0 0xfffffffffffffba0#64 } }

-- Block 168 (%0=slot3, %1=x23, %2=x11, %3=x24, %4=x28, %5=x19, %6=x12, %7=x20, %8=x27, %9=x25, %10=x26, %11=x22, %12=x21, %13=slot0)
@[expose] def sendMTFValues_ir_168 : BasicBlock :=
  { params := [.i32, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [12],  -- %14
      .pure .sub32 [14, 0],  -- %15
      .pure (.const32 0x31#32) [],  -- %16
      .pure .sub32 [1, 0],  -- %17
      .pure .subFlags32 [2, 1],  -- %18
      .pure (.allocaAddr 0 24) [],  -- %19
      .load .W32 false false 0,  -- %20
      .pure (.const32 0x0#32) [],  -- %21
      .pure (.csel32 .NE) [0, 1, 3],  -- %22
      .pure .zext32to64 [0]  -- %23
    ],
    term := .condBr (.bitOne64 0 0) 160 [21, 20, 19, 22, 18, 17, 16, 15, 14, 10, 23, 12, 11] 169 [13, 22, 23, 18, 20, 19, 12, 21, 11, 17, 16, 15, 14, 10] }

theorem sendMTFValues_blk168_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_168 sendMTFValues_blk_168 = true := by
  decide +kernel

theorem sendMTFValues_blk168_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 168 sendMTFValues_blk_168 == some sendMTFValues_ir_168) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_169 : List (BitVec 8) :=
  [0x5f#8, 0x03#8, 0x17#8, 0x6b#8, 0xed#8, 0xfc#8, 0xff#8, 0x54#8]

@[expose] def sendMTFValues_blk_169 : FnMachBlock :=
  { startOff := 7380,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 26#5) (.gpr 23#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LE 0xffffffffffffff9c#64 } }

-- Block 169 (%0=x26, %1=x23, %2=slot3, %3=x19, %4=x24, %5=x28, %6=x22, %7=x11, %8=x21, %9=x12, %10=x20, %11=x27, %12=x25, %13=slot0)
@[expose] def sendMTFValues_ir_169 : BasicBlock :=
  { params := [.i64, .i64, .i32, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [13],  -- %14
      .pure .trunc64to32 [13],  -- %15
      .pure .sub32 [1, 0],  -- %16
      .pure .subFlags32 [2, 1]  -- %17
    ],
    term := .condBr (.flags .LE 0) 165 [15, 14, 13, 11, 10, 9, 12, 8, 7, 6, 5, 4] 170 [15, 12, 16, 10, 13, 14, 8, 7, 6, 5, 11, 9, 4] }

theorem sendMTFValues_blk169_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_169 sendMTFValues_blk_169 = true := by
  decide +kernel

theorem sendMTFValues_blk169_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 169 sendMTFValues_blk_169 == some sendMTFValues_ir_169) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_170 : List (BitVec 8) :=
  [0xa8#8, 0x83#8, 0x5f#8, 0xb8#8, 0x9a#8, 0xc7#8, 0x37#8, 0x8b#8, 0xff#8, 0x02#8, 0x08#8, 0x6b#8, 0xe8#8, 0xc2#8, 0x88#8, 0x1a#8, 0x08#8, 0x01#8, 0x17#8, 0x4b#8, 0x17#8, 0x05#8, 0x00#8, 0x11#8]

@[expose] def sendMTFValues_blk_170 : FnMachBlock :=
  { startOff := 7388,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff8#64) },
      { inst := .addSubExt .W64 .ADD (.gpr 26#5) (.gpr 28#5) (.gpr 23#5) .SXTW 1 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 23#5) (.gpr 8#5) .LSL 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 8#5) (.gpr 23#5) (.gpr 8#5) .GT },
      { inst := .addSubShift .W32 .SUB (.gpr 8#5) (.gpr 8#5) (.gpr 23#5) .LSL 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 23#5) (.gpr 8#5) 1#12 false }
    ],
    term := none }

-- Block 170 (%0=slot3, %1=x28, %2=x23, %3=x11, %4=x24, %5=x19, %6=x12, %7=x20, %8=x27, %9=x25, %10=x22, %11=x21, %12=slot0)
@[expose] def sendMTFValues_ir_170 : BasicBlock :=
  { params := [.i32, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [10],  -- %13
      .pure .sext32to64 [0],  -- %14
      .pure (.shl64Imm 1) [0],  -- %15
      .pure .add64 [14, 0],  -- %16
      .pure .trunc64to32 [14],  -- %17
      .pure .sub32 [0, 17],  -- %18
      .pure .subFlags32 [1, 18],  -- %19
      .pure .trunc64to32 [17],  -- %20
      .pure (.csel32 .GT) [0, 20, 1],  -- %21
      .pure .trunc64to32 [19],  -- %22
      .pure .sub32 [1, 0],  -- %23
      .pure (.const32 0x1#32) [],  -- %24
      .pure .add32 [1, 0],  -- %25
      .pure .zext32to64 [0]  -- %26
    ],
    term := .jump 171 [23, 22, 10, 21, 20, 19, 18, 17, 0, 26, 16, 15, 25, 14] }

theorem sendMTFValues_blk170_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_170 sendMTFValues_blk_170 = true := by
  decide +kernel

theorem sendMTFValues_blk170_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 170 sendMTFValues_blk_170 == some sendMTFValues_ir_170) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_171 : List (BitVec 8) :=
  [0x68#8, 0x69#8, 0x78#8, 0x38#8, 0x4a#8, 0x27#8, 0x40#8, 0x78#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x09#8, 0x51#8, 0xac#8, 0x9b#8, 0x08#8, 0x65#8, 0xbb#8, 0x9b#8, 0x21#8, 0x69#8, 0x6a#8, 0x38#8, 0x02#8, 0x79#8, 0x6a#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x4c#8, 0x20#8, 0x80#8, 0x52#8, 0x6b#8, 0xa2#8, 0x1a#8, 0x91#8, 0xf7#8, 0x06#8, 0x00#8, 0x71#8, 0xa1#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def sendMTFValues_blk_171 : FnMachBlock :=
  { startOff := 7412,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 11#5) (.gpr 24#5) .UXTX 0) },
      { inst := .ldr .W32 .H16 false (.gpr 10#5) (.PostIndex (.gpr 26#5) 0x2#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .dataProc3 .W64 .UMADDL (.gpr 9#5) (.gpr 8#5) (.gpr 12#5) (.gpr 20#5) },
      { inst := .dataProc3 .W64 .UMADDL (.gpr 8#5) (.gpr 8#5) (.gpr 27#5) (.gpr 25#5) },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 9#5) (.gpr 10#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 8#5) (.gpr 10#5) .UXTX 2) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsWAtomId 0) 3 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 12#5) 0x102#16 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 11#5) (.gpr 19#5) 1704#12 false },
      { inst := .addSubImm .W32 .SUBS (.gpr 23#5) (.gpr 23#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffd4#64 } }

-- Block 171 (%0=x11, %1=x24, %2=x26, %3=x19, %4=x12, %5=x20, %6=x27, %7=x25, %8=x23, %9=slot3, %10=x22, %11=x21, %12=x28, %13=slot0)
@[expose] def sendMTFValues_ir_171 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i32, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [13, 12],  -- %14
      .load .B8 false false 0,  -- %15
      .pure (.const64 0x2#64) [],  -- %16
      .pure .add64 [14, 0],  -- %17
      .load .H16 false false 15,  -- %18
      .pure (.const64 0x0#64) [],  -- %19
      .pure .or64 [0, 16],  -- %20
      .pure .trunc64to32 [16],  -- %21
      .pure .umaddl [6, 0, 16],  -- %22
      .pure .trunc64to32 [16],  -- %23
      .pure .umaddl [8, 0, 16],  -- %24
      .pure .zext32to64 [6],  -- %25
      .pure .add64 [3, 0],  -- %26
      .load .B8 false false 0,  -- %27
      .pure .zext32to64 [9],  -- %28
      .pure (.shl64Imm 2) [0],  -- %29
      .pure .add64 [5, 0],  -- %30
      .load .W32 false false 0,  -- %31
      .pure .zext32to64 [4],  -- %32
      .pure .zext32to64 [1],  -- %33
      .call 3 [13, 1, 0] 0,  -- call (void)
      .pure (.const32 0x102#32) [],  -- %34
      .pure (.const64 0x6a8#64) [],  -- %35
      .pure .add64 [32, 0],  -- %36
      .pure .trunc64to32 [28],  -- %37
      .pure (.const32 0x1#32) [],  -- %38
      .pure .sub32 [1, 0],  -- %39
      .pure .subFlags32 [2, 1],  -- %40
      .pure .zext32to64 [6],  -- %41
      .pure .zext32to64 [2],  -- %42
      .pure .zext32to64 [8]  -- %43
    ],
    term := .condBr (.flags .NE 3) 171 [7, 42, 26, 40, 2, 38, 37, 36, 1, 34, 33, 32, 31, 30] 172 [34, 40, 42, 33, 7, 32, 31, 0, 38, 37, 36, 30] }

theorem sendMTFValues_blk171_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_171 sendMTFValues_blk_171 = true := by
  decide +kernel

theorem sendMTFValues_blk171_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 171 sendMTFValues_blk_171 == some sendMTFValues_ir_171) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_172 : List (BitVec 8) :=
  [0xd4#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def sendMTFValues_blk_172 : FnMachBlock :=
  { startOff := 7460,
    insts := [
    ],
    term := some { inst := .b 0xffffffffffffff50#64 } }

-- Block 172 (%0=slot3, %1=x19, %2=x24, %3=x22, %4=x11, %5=x21, %6=x28, %7=x12, %8=x20, %9=x27, %10=x25, %11=slot0)
@[expose] def sendMTFValues_ir_172 : BasicBlock :=
  { params := [.i32, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 165 [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }

theorem sendMTFValues_blk172_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_172 sendMTFValues_blk_172 = true := by
  decide +kernel

theorem sendMTFValues_blk172_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 172 sendMTFValues_blk_172 == some sendMTFValues_ir_172) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_173 : List (BitVec 8) :=
  [0x17#8, 0x00#8, 0x00#8, 0x90#8, 0x1f#8, 0x03#8, 0x16#8, 0x6b#8, 0x60#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_173 : FnMachBlock :=
  { startOff := 7464,
    insts := [
      { inst := .adr true (.gpr 23#5) 0x0#64, reloc := .adrpPage 7 (.sym "stderr" false) (0) (.gpr 23#5) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 24#5) (.gpr 22#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0xc#64 } }

-- Block 173 (%0=x24, %1=x22, %2=x19)
@[expose] def sendMTFValues_ir_173 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [2],  -- %3
      .pure .trunc64to32 [2],  -- %4
      .pure .sub32 [1, 0],  -- %5
      .pure .subFlags32 [2, 1]  -- %6
    ],
    term := .condBr (.flags .EQ 0) 175 [4] 174 [4] }

theorem sendMTFValues_blk173_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_173 sendMTFValues_blk_173 = true := by
  decide +kernel

theorem sendMTFValues_blk173_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 173 sendMTFValues_blk_173 == some sendMTFValues_ir_173) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_174 : List (BitVec 8) :=
  [0xe0#8, 0x77#8, 0x81#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

@[expose] def sendMTFValues_blk_174 : FnMachBlock :=
  { startOff := 7476,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0xbbf#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_bz__AssertH__fail" false) 1 0 }
    ],
    term := none }

-- Block 174 (%0=x19)
@[expose] def sendMTFValues_ir_174 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const32 0xbbf#32) [],  -- %1
      .pure .zext32to64 [0],  -- %2
      .call 0 [0] 0  -- call (void)
    ],
    term := .jump 175 [2] }

theorem sendMTFValues_blk174_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_174 sendMTFValues_blk_174 = true := by
  decide +kernel

theorem sendMTFValues_blk174_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 174 sendMTFValues_blk_174 == some sendMTFValues_ir_174) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_175 : List (BitVec 8) :=
  [0x68#8, 0x92#8, 0x42#8, 0xb9#8, 0x1f#8, 0x0d#8, 0x00#8, 0x71#8, 0xca#8, 0x05#8, 0x00#8, 0x54#8]

@[expose] def sendMTFValues_blk_175 : FnMachBlock :=
  { startOff := 7484,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x290#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 3#12 false }
    ],
    term := some { inst := .bCond .GE 0xb8#64 } }

-- Block 175 (%0=x19)
@[expose] def sendMTFValues_ir_175 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x290#64) [],  -- %1
      .pure .add64 [1, 0],  -- %2
      .load .W32 false false 0,  -- %3
      .pure (.const32 0x3#32) [],  -- %4
      .pure .sub32 [1, 0],  -- %5
      .pure .subFlags32 [2, 1]  -- %6
    ],
    term := .condBr (.flags .GE 0) 183 [6] 176 [] }

theorem sendMTFValues_blk175_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_175 sendMTFValues_blk_175 = true := by
  decide +kernel

theorem sendMTFValues_blk175_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 175 sendMTFValues_blk_175 == some sendMTFValues_ir_175) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_176 : List (BitVec 8) :=
  [0xf4#8, 0x4f#8, 0x4c#8, 0xa9#8, 0xe8#8, 0x33#8, 0x40#8, 0xfd#8, 0xf6#8, 0x57#8, 0x4b#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x4a#8, 0xa9#8, 0xfa#8, 0x67#8, 0x49#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x48#8, 0xa9#8, 0xfd#8, 0x7b#8, 0x47#8, 0xa9#8, 0xff#8, 0x43#8, 0x03#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def sendMTFValues_blk_176 : FnMachBlock :=
  { startOff := 7496,
    insts := [
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0xc0#64) },
      { inst := .ldrSimd .D64 8#5 (.Offset (.sp) 0x60#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0xb0#64) },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0xa0#64) },
      { inst := .ldp .W64 false (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x90#64) },
      { inst := .ldp .W64 false (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x80#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x70#64) },
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 208#12 false }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

-- Block 176 (no params)
@[expose] def sendMTFValues_ir_176 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

theorem sendMTFValues_blk176_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_176 sendMTFValues_blk_176 = true := by
  decide +kernel

theorem sendMTFValues_blk176_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 176 sendMTFValues_blk_176 == some sendMTFValues_ir_176) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_177 : List (BitVec 8) :=
  [0xf8#8, 0x03#8, 0x1f#8, 0x2a#8, 0x1f#8, 0x03#8, 0x16#8, 0x6b#8, 0x01#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def sendMTFValues_blk_177 : FnMachBlock :=
  { startOff := 7532,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 24#5) (.gpr 22#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffc0#64 } }

-- Block 177 (%0=x22, %1=x19)
@[expose] def sendMTFValues_ir_177 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %2
      .pure (.const32 0x0#32) [],  -- %3
      .pure .or32 [1, 0],  -- %4
      .pure .trunc64to32 [4],  -- %5
      .pure .sub32 [1, 0],  -- %6
      .pure .subFlags32 [2, 1]  -- %7
    ],
    term := .condBr (.flags .NE 0) 174 [6] 178 [6] }

theorem sendMTFValues_blk177_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_177 sendMTFValues_blk_177 = true := by
  decide +kernel

theorem sendMTFValues_blk177_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 177 sendMTFValues_blk_177 == some sendMTFValues_ir_177) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_178 : List (BitVec 8) :=
  [0xf1#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def sendMTFValues_blk_178 : FnMachBlock :=
  { startOff := 7544,
    insts := [
    ],
    term := some { inst := .b 0xffffffffffffffc4#64 } }

-- Block 178 (%0=x19)
@[expose] def sendMTFValues_ir_178 : BasicBlock :=
  { params := [.i64],
    ops := [
    ],
    term := .jump 175 [0] }

theorem sendMTFValues_blk178_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_178 sendMTFValues_blk_178 = true := by
  decide +kernel

theorem sendMTFValues_blk178_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 178 sendMTFValues_blk_178 == some sendMTFValues_ir_178) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_179 : List (BitVec 8) :=
  [0x00#8, 0x01#8, 0x40#8, 0xf9#8, 0x62#8, 0x6e#8, 0x40#8, 0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x90#8, 0x21#8, 0x00#8, 0x00#8, 0x91#8, 0x63#8, 0x9e#8, 0x42#8, 0xb9#8, 0x64#8, 0x7e#8, 0x40#8, 0xb9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xab#8, 0xf8#8, 0xff#8, 0x17#8]

@[expose] def sendMTFValues_blk_179 : FnMachBlock :=
  { startOff := 7548,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 8#5) 0x0#64), reloc := .ldstLo12 7 (.sym "stderr" false) (0) .ldst64Lo12 },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.Offset (.gpr 19#5) 0x6c#64) },
      { inst := .nop, reloc := .adrpAdd 11 (.atom str1_1_off62AtomId 0) 0 (.gpr 1#5) },
      { inst := .ldr .W32 .W32 false (.gpr 3#5) (.Offset (.gpr 19#5) 0x29c#64) },
      { inst := .ldr .W32 .W32 false (.gpr 4#5) (.Offset (.gpr 19#5) 0x7c#64) },
      { inst := .bl 0x0#64, reloc := .call26 4 (.sym "fprintf" false) 8 0 0x0#8 0 1 0 }
    ],
    term := some { inst := .b 0xffffffffffffe2ac#64 } }

-- Block 179 (%0=x19, %1=x20, %2=x22)
@[expose] def sendMTFValues_ir_179 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.symAddr 7 0) [],  -- %3
      .load .X64 false true 0,  -- %4
      .pure (.const64 0x6c#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .W32 false false 0,  -- %7
      .pure (.symAddr 11 0) [],  -- %8
      .pure (.const64 0x29c#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .load .W32 false false 0,  -- %11
      .pure (.const64 0x7c#64) [],  -- %12
      .pure .add64 [12, 0],  -- %13
      .load .W32 false false 0,  -- %14
      .pure .zext32to64 [7],  -- %15
      .pure .zext32to64 [4],  -- %16
      .pure .zext32to64 [2],  -- %17
      .undef64,  -- %18
      .undef64,  -- %19
      .undef64,  -- %20
      .undef64,  -- %21
      .undef64,  -- %22
      .pure .fmovDFrom64 [1],  -- %23
      .pure .fmovHiDFrom64 [0, 1],  -- %24
      .call 4 [20, 16, 9, 8, 7, 6, 5, 4, 0] 0  -- call (void)
    ],
    term := .jump 1 [24, 23, 22] }

theorem sendMTFValues_blk179_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_179 sendMTFValues_blk_179 = true := by
  decide +kernel

theorem sendMTFValues_blk179_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 179 sendMTFValues_blk_179 == some sendMTFValues_ir_179) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_180 : List (BitVec 8) :=
  [0x68#8, 0x76#8, 0x40#8, 0xb9#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x01#8, 0x00#8, 0x00#8, 0x90#8, 0x21#8, 0x00#8, 0x00#8, 0x91#8, 0x20#8, 0x01#8, 0x40#8, 0xf9#8, 0x02#8, 0x01#8, 0x18#8, 0x4b#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x4a#8, 0xfe#8, 0xff#8, 0x17#8]

@[expose] def sendMTFValues_blk_180 : FnMachBlock :=
  { startOff := 7580,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x74#64) },
      { inst := .adr true (.gpr 9#5) 0x0#64, reloc := .adrpPage 7 (.sym "stderr" false) (0) (.gpr 9#5) },
      { inst := .nop, reloc := .adrpAdd 12 (.atom str1_1_off10aAtomId 0) 0 (.gpr 1#5) },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 9#5) 0x0#64), reloc := .ldstLo12 7 (.sym "stderr" false) (0) .ldst64Lo12 },
      { inst := .addSubShift .W32 .SUB (.gpr 2#5) (.gpr 8#5) (.gpr 24#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 4 (.sym "fprintf" false) 8 0 0x0#8 0 1 0 }
    ],
    term := some { inst := .b 0xfffffffffffff928#64 } }

-- Block 180 (%0=x19, %1=x24, %2=x21, %3=x22, %4=x20, %5=slot0, %6=slot3, %7=x25)
@[expose] def sendMTFValues_ir_180 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x74#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .load .W32 false false 0,  -- %10
      .pure (.symAddr 12 0) [],  -- %11
      .pure (.symAddr 7 0) [],  -- %12
      .load .X64 false true 0,  -- %13
      .pure .trunc64to32 [12],  -- %14
      .pure .sub32 [4, 0],  -- %15
      .pure .zext32to64 [0],  -- %16
      .undef64,  -- %17
      .undef64,  -- %18
      .undef64,  -- %19
      .undef64,  -- %20
      .undef64,  -- %21
      .undef64,  -- %22
      .undef64,  -- %23
      .pure .fmovDFrom64 [1],  -- %24
      .pure .fmovHiDFrom64 [0, 1],  -- %25
      .call 4 [12, 14, 9, 8, 7, 6, 5, 4, 0] 0  -- call (void)
    ],
    term := .jump 138 [25, 23, 22, 21, 20, 19, 18] }

theorem sendMTFValues_blk180_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_180 sendMTFValues_blk_180 = true := by
  decide +kernel

theorem sendMTFValues_blk180_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 180 sendMTFValues_blk_180 == some sendMTFValues_ir_180) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_181 : List (BitVec 8) :=
  [0x68#8, 0x76#8, 0x40#8, 0xb9#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x01#8, 0x00#8, 0x00#8, 0x90#8, 0x21#8, 0x00#8, 0x00#8, 0x91#8, 0x20#8, 0x01#8, 0x40#8, 0xf9#8, 0x02#8, 0x01#8, 0x17#8, 0x4b#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0xfe#8, 0xff#8, 0x17#8]

@[expose] def sendMTFValues_blk_181 : FnMachBlock :=
  { startOff := 7612,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x74#64) },
      { inst := .adr true (.gpr 9#5) 0x0#64, reloc := .adrpPage 7 (.sym "stderr" false) (0) (.gpr 9#5) },
      { inst := .nop, reloc := .adrpAdd 13 (.atom str1_1_off124AtomId 0) 0 (.gpr 1#5) },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 9#5) 0x0#64), reloc := .ldstLo12 7 (.sym "stderr" false) (0) .ldst64Lo12 },
      { inst := .addSubShift .W32 .SUB (.gpr 2#5) (.gpr 8#5) (.gpr 23#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 4 (.sym "fprintf" false) 8 0 0x0#8 0 1 0 }
    ],
    term := some { inst := .b 0xfffffffffffff9a0#64 } }

-- Block 181 (%0=x19, %1=x23, %2=x20, %3=x21, %4=slot0, %5=x22, %6=slot3, %7=x25)
@[expose] def sendMTFValues_ir_181 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x74#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .load .W32 false false 0,  -- %10
      .pure (.symAddr 13 0) [],  -- %11
      .pure (.symAddr 7 0) [],  -- %12
      .load .X64 false true 0,  -- %13
      .pure .trunc64to32 [12],  -- %14
      .pure .sub32 [4, 0],  -- %15
      .pure .zext32to64 [0],  -- %16
      .undef64,  -- %17
      .undef64,  -- %18
      .undef64,  -- %19
      .undef64,  -- %20
      .undef64,  -- %21
      .undef64,  -- %22
      .undef64,  -- %23
      .pure .fmovDFrom64 [1],  -- %24
      .pure .fmovHiDFrom64 [0, 1],  -- %25
      .call 4 [12, 14, 9, 8, 7, 6, 5, 4, 0] 0  -- call (void)
    ],
    term := .jump 146 [25, 23, 22, 21, 20, 19, 18] }

theorem sendMTFValues_blk181_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_181 sendMTFValues_blk_181 = true := by
  decide +kernel

theorem sendMTFValues_blk181_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 181 sendMTFValues_blk_181 == some sendMTFValues_ir_181) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_182 : List (BitVec 8) :=
  [0x68#8, 0x76#8, 0x40#8, 0xb9#8, 0xe9#8, 0x23#8, 0x40#8, 0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x90#8, 0x21#8, 0x00#8, 0x00#8, 0x91#8, 0xe0#8, 0x02#8, 0x40#8, 0xf9#8, 0x02#8, 0x01#8, 0x09#8, 0x4b#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x92#8, 0xfe#8, 0xff#8, 0x17#8]

@[expose] def sendMTFValues_blk_182 : FnMachBlock :=
  { startOff := 7644,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x74#64) },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.sp) 0x20#64) },
      { inst := .nop, reloc := .adrpAdd 14 (.atom str1_1_off133AtomId 0) 0 (.gpr 1#5) },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 23#5) 0x0#64), reloc := .ldstLo12 7 (.sym "stderr" false) (0) .ldst64Lo12 },
      { inst := .addSubShift .W32 .SUB (.gpr 2#5) (.gpr 8#5) (.gpr 9#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 4 (.sym "fprintf" false) 8 0 0x0#8 0 1 0 }
    ],
    term := some { inst := .b 0xfffffffffffffa48#64 } }

-- Block 182 (%0=x19, %1=slot0, %2=x22, %3=x21, %4=x20, %5=x25)
@[expose] def sendMTFValues_ir_182 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x74#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .load .W32 false false 0,  -- %8
      .pure (.allocaAddr 0 12) [],  -- %9
      .load .W32 false false 0,  -- %10
      .pure (.symAddr 14 0) [],  -- %11
      .pure (.symAddr 7 0) [],  -- %12
      .load .X64 false true 0,  -- %13
      .pure .sub32 [5, 3],  -- %14
      .pure .zext32to64 [0],  -- %15
      .undef64,  -- %16
      .undef64,  -- %17
      .undef64,  -- %18
      .undef64,  -- %19
      .undef64,  -- %20
      .undef64,  -- %21
      .undef64,  -- %22
      .pure .fmovDFrom64 [1],  -- %23
      .pure .fmovHiDFrom64 [0, 1],  -- %24
      .call 4 [11, 13, 9, 8, 7, 6, 5, 4, 0] 0  -- call (void)
    ],
    term := .jump 158 [24, 23, 22, 21, 20, 19] }

theorem sendMTFValues_blk182_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_182 sendMTFValues_blk_182 = true := by
  decide +kernel

theorem sendMTFValues_blk182_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 182 sendMTFValues_blk_182 == some sendMTFValues_ir_182) = true := by
  decide +kernel

@[expose] def sendMTFValues_blkBytes_183 : List (BitVec 8) :=
  [0x68#8, 0x76#8, 0x40#8, 0xb9#8, 0xe0#8, 0x02#8, 0x40#8, 0xf9#8, 0x01#8, 0x00#8, 0x00#8, 0x90#8, 0x21#8, 0x00#8, 0x00#8, 0x91#8, 0xe9#8, 0x33#8, 0x40#8, 0xb9#8, 0xe8#8, 0x33#8, 0x40#8, 0xfd#8, 0xf4#8, 0x4f#8, 0x4c#8, 0xa9#8, 0xf6#8, 0x57#8, 0x4b#8, 0xa9#8, 0x02#8, 0x01#8, 0x09#8, 0x4b#8, 0xf8#8, 0x5f#8, 0x4a#8, 0xa9#8, 0xfa#8, 0x67#8, 0x49#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x48#8, 0xa9#8, 0xfd#8, 0x7b#8, 0x47#8, 0xa9#8, 0xff#8, 0x43#8, 0x03#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def sendMTFValues_blk_183 : FnMachBlock :=
  { startOff := 7676,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x74#64) },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 23#5) 0x0#64), reloc := .ldstLo12 7 (.sym "stderr" false) (0) .ldst64Lo12 },
      { inst := .nop, reloc := .adrpAdd 15 (.atom str1_1_off145AtomId 0) 0 (.gpr 1#5) },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldrSimd .D64 8#5 (.Offset (.sp) 0x60#64) },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0xc0#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0xb0#64) },
      { inst := .addSubShift .W32 .SUB (.gpr 2#5) (.gpr 8#5) (.gpr 9#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0xa0#64) },
      { inst := .ldp .W64 false (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x90#64) },
      { inst := .ldp .W64 false (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x80#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x70#64) },
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 208#12 false }
    ],
    term := some { inst := .b 0x0#64, reloc := .jump26 4 (.sym "fprintf" false) 8 0 1 } }

-- Block 183 (%0=x19)
@[expose] def sendMTFValues_ir_183 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x74#64) [],  -- %1
      .pure .add64 [1, 0],  -- %2
      .load .W32 false false 0,  -- %3
      .pure (.symAddr 7 0) [],  -- %4
      .load .X64 false true 0,  -- %5
      .pure (.symAddr 15 0) [],  -- %6
      .pure (.allocaAddr 0 28) [],  -- %7
      .load .W32 false false 0,  -- %8
      .pure .sub32 [5, 0],  -- %9
      .pure .zext32to64 [0],  -- %10
      .undef64,  -- %11
      .undef64,  -- %12
      .undef64,  -- %13
      .undef64,  -- %14
      .undef64,  -- %15
      .undef64,  -- %16
      .undef64,  -- %17
      .pure .fmovDFrom64 [1],  -- %18
      .pure .fmovHiDFrom64 [0, 1]  -- %19
    ],
    term := .tailCall 4 [14, 13, 9, 8, 7, 6, 5, 4, 0] }

theorem sendMTFValues_blk183_mach :
    checkFnMachBlockBytes sendMTFValuesAtom.relocs sendMTFValues_blkBytes_183 sendMTFValues_blk_183 = true := by
  decide +kernel

theorem sendMTFValues_blk183_lift :
    (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints 183 sendMTFValues_blk_183 == some sendMTFValues_ir_183) = true := by
  decide +kernel

@[expose] def sendMTFValues_shard7_chunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append [([], sendMTFValues_blkBytes_162), ([], sendMTFValues_blkBytes_163), ([], sendMTFValues_blkBytes_164), ([], sendMTFValues_blkBytes_165), ([], sendMTFValues_blkBytes_166), ([], sendMTFValues_blkBytes_167), ([], sendMTFValues_blkBytes_168), ([], sendMTFValues_blkBytes_169), ([], sendMTFValues_blkBytes_170), ([], sendMTFValues_blkBytes_171), ([], sendMTFValues_blkBytes_172)] [([], sendMTFValues_blkBytes_173), ([], sendMTFValues_blkBytes_174), ([], sendMTFValues_blkBytes_175), ([], sendMTFValues_blkBytes_176), ([], sendMTFValues_blkBytes_177), ([], sendMTFValues_blkBytes_178), ([], sendMTFValues_blkBytes_179), ([], sendMTFValues_blkBytes_180), ([], sendMTFValues_blkBytes_181), ([], sendMTFValues_blkBytes_182), ([], sendMTFValues_blkBytes_183)])

@[expose] def sendMTFValues_shard7_blks : List FnMachBlock :=
  (List.append [sendMTFValues_blk_162, sendMTFValues_blk_163, sendMTFValues_blk_164, sendMTFValues_blk_165, sendMTFValues_blk_166, sendMTFValues_blk_167, sendMTFValues_blk_168, sendMTFValues_blk_169, sendMTFValues_blk_170, sendMTFValues_blk_171, sendMTFValues_blk_172] [sendMTFValues_blk_173, sendMTFValues_blk_174, sendMTFValues_blk_175, sendMTFValues_blk_176, sendMTFValues_blk_177, sendMTFValues_blk_178, sendMTFValues_blk_179, sendMTFValues_blk_180, sendMTFValues_blk_181, sendMTFValues_blk_182, sendMTFValues_blk_183])

@[expose] def sendMTFValues_shard7_irs : List BasicBlock :=
  (List.append [sendMTFValues_ir_162, sendMTFValues_ir_163, sendMTFValues_ir_164, sendMTFValues_ir_165, sendMTFValues_ir_166, sendMTFValues_ir_167, sendMTFValues_ir_168, sendMTFValues_ir_169, sendMTFValues_ir_170, sendMTFValues_ir_171, sendMTFValues_ir_172] [sendMTFValues_ir_173, sendMTFValues_ir_174, sendMTFValues_ir_175, sendMTFValues_ir_176, sendMTFValues_ir_177, sendMTFValues_ir_178, sendMTFValues_ir_179, sendMTFValues_ir_180, sendMTFValues_ir_181, sendMTFValues_ir_182, sendMTFValues_ir_183])

theorem sendMTFValues_shard7_mach :
    ListForall2 (fun (p : List (BitVec 8) × List (BitVec 8)) (b : FnMachBlock) => checkFnMachBlockBytes sendMTFValuesAtom.relocs p.2 b = true)
      sendMTFValues_shard7_chunks sendMTFValues_shard7_blks :=
  (ListForall2.append (.cons sendMTFValues_blk162_mach (.cons sendMTFValues_blk163_mach (.cons sendMTFValues_blk164_mach (.cons sendMTFValues_blk165_mach (.cons sendMTFValues_blk166_mach (.cons sendMTFValues_blk167_mach (.cons sendMTFValues_blk168_mach (.cons sendMTFValues_blk169_mach (.cons sendMTFValues_blk170_mach (.cons sendMTFValues_blk171_mach (.cons sendMTFValues_blk172_mach .nil))))))))))) (.cons sendMTFValues_blk173_mach (.cons sendMTFValues_blk174_mach (.cons sendMTFValues_blk175_mach (.cons sendMTFValues_blk176_mach (.cons sendMTFValues_blk177_mach (.cons sendMTFValues_blk178_mach (.cons sendMTFValues_blk179_mach (.cons sendMTFValues_blk180_mach (.cons sendMTFValues_blk181_mach (.cons sendMTFValues_blk182_mach (.cons sendMTFValues_blk183_mach .nil))))))))))))

theorem sendMTFValues_shard7_lift :
    ListForall2 (fun (p : FnMachBlock × Nat) (ir : BasicBlock) => (liftFnBlockFast sendMTFValuesBlockOffs sendMTFValuesHints p.2 p.1 .sysv == some ir) = true)
      (sendMTFValues_shard7_blks.zipIdx 162) sendMTFValues_shard7_irs :=
  (ListForall2.append_zipIdx 173 (.cons sendMTFValues_blk162_lift (.cons sendMTFValues_blk163_lift (.cons sendMTFValues_blk164_lift (.cons sendMTFValues_blk165_lift (.cons sendMTFValues_blk166_lift (.cons sendMTFValues_blk167_lift (.cons sendMTFValues_blk168_lift (.cons sendMTFValues_blk169_lift (.cons sendMTFValues_blk170_lift (.cons sendMTFValues_blk171_lift (.cons sendMTFValues_blk172_lift .nil))))))))))) (.cons sendMTFValues_blk173_lift (.cons sendMTFValues_blk174_lift (.cons sendMTFValues_blk175_lift (.cons sendMTFValues_blk176_lift (.cons sendMTFValues_blk177_lift (.cons sendMTFValues_blk178_lift (.cons sendMTFValues_blk179_lift (.cons sendMTFValues_blk180_lift (.cons sendMTFValues_blk181_lift (.cons sendMTFValues_blk182_lift (.cons sendMTFValues_blk183_lift .nil))))))))))))

end Bzip2ProofLib.Decomp.sendMTFValues
