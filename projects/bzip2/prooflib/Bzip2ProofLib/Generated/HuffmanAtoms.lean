/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.ObjUnit

/-!
# `projects/bzip2/prooflib/Implementation` — AtomSep.ObjLink Atoms

- **Crate directory**: `projects/bzip2/prooflib/Implementation` (build.sh sha256:d15c735b2d31d176, ../../upstream/huffman.c sha256:bdeb45f3f535546a)
- **Object `huffman.o` (prebuilt)**: prebuilt `build/huffman.o` (2848 bytes, sha256 38bd5e431b4735296d736284a1d9692c75e998aa94b5f9faf7ef4ed80e0df90e); 4 sections (`.text`, `.text.BZ2_hbMakeCodeLengths`, `.text.BZ2_hbAssignCodes`, `.text.BZ2_hbCreateDecodeTables`), 10 symbols, 3 relocations
- **Externs**: 2 functions, 0 objects, 0 TLS; definitions looked up in 0 dependency rlibs and 0 sysroot rlibs
- **Toolchain**: rustc 1.98.1 (48a229cea 2026-09-01) / binary: rustc / commit-hash: 48a229ceaefd4985c50990b14116b6d856af0985 / commit-date: 2026-09-01 / host: x86_64-unknown-linux-gnu / release: 1.98.1 / LLVM version: 22.1.8
- **Exporter (TCB)**: `tools/rust-obj2lean/src/{trusted_common,trusted_extractor}` sha256 9c1a9d2507b400e5a266ba1314cde1051e57eb680b7ff31acbd4897f5d627ea1
- **Translation config**: `../../../afe-oss-prooflib/projects/bzip2/prooflib/Implementation/translation.toml` sha256 fa6dce0e0e1bfa0b33858f567d3ea6491014edf1c3f5ceec98fc83312188f240
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Bzip2ProofLib.Generated.HuffmanAtoms

@[expose] def bZ2_hbAssignCodesAtomId : AtomSep.ObjLink.AtomId := ⟨"huffman", 2⟩

@[expose] def bZ2_hbAssignCodesAtom : AtomSep.ObjLink.CodeAtom :=
  { id := bZ2_hbAssignCodesAtomId
    debugName := ".text.BZ2_hbAssignCodes"
    align := 4
    bytes := [0x5f#8, 0x00#8, 0x03#8, 0x6b#8, 0x4d#8, 0x00#8, 0x00#8, 0x54#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0xe8#8, 0x03#8, 0x1f#8, 0x2a#8,
      0xe9#8, 0x03#8, 0x04#8, 0x2a#8, 0x05#8, 0x00#8, 0x00#8, 0x14#8, 0x08#8, 0x79#8, 0x1f#8, 0x53#8, 0x5f#8, 0x00#8, 0x03#8, 0x6b#8,
      0x42#8, 0x04#8, 0x00#8, 0x11#8, 0x20#8, 0xff#8, 0xff#8, 0x54#8, 0x9f#8, 0x04#8, 0x00#8, 0x71#8, 0x6b#8, 0xff#8, 0xff#8, 0x54#8,
      0xea#8, 0x03#8, 0x09#8, 0xaa#8, 0xeb#8, 0x03#8, 0x01#8, 0xaa#8, 0xec#8, 0x03#8, 0x00#8, 0xaa#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8,
      0x4a#8, 0x05#8, 0x00#8, 0xf1#8, 0x8c#8, 0x11#8, 0x00#8, 0x91#8, 0x80#8, 0xfe#8, 0xff#8, 0x54#8, 0x6d#8, 0x15#8, 0x40#8, 0x38#8,
      0x5f#8, 0x00#8, 0x0d#8, 0x6b#8, 0x61#8, 0xff#8, 0xff#8, 0x54#8, 0x88#8, 0x01#8, 0x00#8, 0xb9#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8,
      0xf8#8, 0xff#8, 0xff#8, 0x17#8]
    relocs := []  }

@[expose] def bZ2_hbAssignCodesExport : AtomSep.ObjLink.ExportDef :=
  { name := "BZ2_hbAssignCodes", atom := bZ2_hbAssignCodesAtomId, offset := 0, weak := false }

end Bzip2ProofLib.Generated.HuffmanAtoms
end
