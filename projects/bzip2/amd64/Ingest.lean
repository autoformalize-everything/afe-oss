import Bzip2Amd64.Listing

/-!
# `ingest`: from an object file to `fn/<f>/Code.lean`

    lake env lean --run Ingest.lean [--check] FUNCTION OBJECT

(interpreted: linking a program would need object files that the read-only image does not have)

Reads the section `.text.FUNCTION` (`.text.unlikely.FUNCTION` if clang finds it cold) and its relocations from an ELF64 x86-64 relocatable file (clang
with -ffunction-sections), splits it into instructions with the model's own decoder, and writes the
listing. With --check it compares instead. Nothing here is trusted but the bytes, symbols and
addends it reports: Lean proves the rest in the file it writes.
-/

open X86 Bzip2Amd64

namespace Elf

def uint (b : ByteArray) (off len : Nat) : Except String Nat := do
  if off + len > b.size then throw s!"file too short at {off}"
  return (List.range len).foldr (fun i n => n * 256 + (b.get! (off + i)).toNat) 0

partial def cstring (b : ByteArray) (off : Nat) : String :=
  let rec go (i : Nat) (acc : String) : String :=
    if i < b.size && b.get! i != 0 then go (i + 1) (acc.push (Char.ofNat (b.get! i).toNat)) else acc
  go off ""

structure Section where
  name : String
  type : Nat
  offset : Nat
  size : Nat
  link : Nat
  info : Nat
  deriving Inhabited

def sections (b : ByteArray) : Except String (Array Section) := do
  unless b.extract 0 6 == ⟨#[0x7f, 0x45, 0x4c, 0x46, 2, 1]⟩ do throw "not a little-endian ELF64 file"
  unless (← uint b 16 2) == 1 && (← uint b 18 2) == 62 do throw "not an x86-64 relocatable file"
  let shoff ← uint b 40 8
  let count ← uint b 60 2
  let strtab := shoff + 64 * (← uint b 62 2)
  let names ← uint b (strtab + 24) 8
  (Array.range count).mapM fun i => do
    let h := shoff + 64 * i
    return { name := cstring b (names + (← uint b h 4)), type := ← uint b (h + 4) 4,
             offset := ← uint b (h + 24) 8, size := ← uint b (h + 32) 8,
             link := ← uint b (h + 40) 4, info := ← uint b (h + 44) 4 }

/-- A symbol's name; a section's symbol has its section's. -/
def symbolName (b : ByteArray) (ss : Array Section) (symtab : Section) (i : Nat) :
    Except String String := do
  let h := symtab.offset + 24 * i
  let some strings := ss[symtab.link]? | throw "no string table"
  if (← uint b (h + 4) 1) % 16 == 3 then
    let some s := ss[← uint b (h + 6) 2]? | throw "no such section"
    return s.name
  return cstring b (strings.offset + (← uint b h 4))

/-- The section's code, and its relocations by offset. -/
def code (b : ByteArray) (name : String) : Except String (List Byte × List (Nat × Reloc)) := do
  let ss ← sections b
  let some idx := ss.findIdx? (fun s =>
      s.name == ".text." ++ name || s.name == ".text.unlikely." ++ name) | throw s!"no section .text.{name}"
  let s := ss[idx]!
  let bytes := (b.extract s.offset (s.offset + s.size)).toList.map fun x => BitVec.ofNat 8 x.toNat
  let mut relocs := []
  for r in ss do
    if r.type == 9 && r.info == idx then throw "REL relocations are not handled"
    if r.type == 4 && r.info == idx then
      let some symtab := ss[r.link]? | throw "no symbol table"
      for i in [0 : r.size / 24] do
        let h := r.offset + 24 * i
        let raw ← uint b (h + 16) 8
        let kind ← uint b (h + 8) 4
        unless [2, 4, 10, 11].contains kind do throw s!"relocation type {kind} is not handled"
        let symbol ← symbolName b ss symtab (← uint b (h + 12) 4)
        let addend : Int := if raw < 2 ^ 63 then raw else (raw : Int) - 2 ^ 64
        relocs := (← uint b h 8, Reloc.mk kind symbol addend 0) :: relocs
  return (bytes, relocs.reverse)

end Elf

/-- The first instruction: the shortest prefix that decodes (no instruction's bytes begin another's). -/
def first (bytes : List Byte) : Option (List Byte × Instr) :=
  (List.range' 1 15).findSome? fun n =>
    if n ≤ bytes.length then (decodeBytes base (bytes.take n)).map (bytes.take n, ·) else none

def hex (digits n : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  "".pushn '0' (digits - s.length) ++ s

partial def split (relocs : List (Nat × Reloc)) (offset : Nat) (bytes : List Byte)
    (acc : Array Line) : Except String (Array Line) := do
  if bytes.isEmpty then return acc
  let some (own, insn) := first bytes
    | throw s!"no instruction at 0x{hex 1 offset}: {(bytes.take 15).map fun b => hex 2 b.toNat}"
  let here := relocs.filter fun (at_, _) => offset ≤ at_ && at_ < offset + own.length
  let reloc ← match here with
    | [] => pure none
    | [(at_, r)] =>
      if at_ + 4 ≤ offset + own.length then pure (some { r with «at» := at_ - offset })
      else throw s!"a relocation crosses an instruction at 0x{hex 1 offset}"
    | _ => throw s!"two relocations in the instruction at 0x{hex 1 offset}"
  split relocs (offset + own.length) (bytes.drop own.length)
    (acc.push { offset, bytes := own, insn, reloc })

/-- `X86.Insn.Cond.greater` as `.greater`: every constructor stands where its type is known. -/
def shorten (s : String) : String := Id.run do
  let mut out := ""
  let mut word := ""
  for c in s.toList ++ ['\n'] do
    if c.isAlphanum || c == '.' || c == '_' || c == '\'' then word := word.push c
    else
      out := out ++ (if word.startsWith "X86." then "." ++ (word.splitOn ".").getLast! else word)
      word := ""
      unless c == '\n' do out := out.push c
  return out

def Bzip2Amd64.Line.render (l : Line) : String :=
  let bytes := ", ".intercalate (l.bytes.map fun b => s!"0x{hex 2 b.toNat}")
  let insn := shorten ((repr l.insn).pretty 1000000)
  let reloc := match l.reloc with
    | none => ", none"
    | some r => s!", some ⟨{r.kind}, {repr r.symbol}, {r.addend}, {r.at}⟩"
  s!"⟨0x{hex 4 l.offset}, [{bytes}],\n    {insn}{reloc}⟩"

def render (f object : String) (lines : Array Line) : String :=
  let size := lines.foldl (fun n l => n + l.bytes.length) 0
  let relocated := lines.filter (·.reloc.isSome)
  -- Chunks, so that no term is too deep and the kernel's work is split.
  let chunks := (List.range ((lines.size + 63) / 64)).map fun i => lines.extract (64 * i) (64 * i + 64)
  let numbered := (List.range chunks.length).zip chunks
  let names (p : String) := numbered.map fun (i, _) => s!"{p}{i}"
  let joined := " ++ ".intercalate (names "part")
  let part := fun (i, (c : Array Line)) =>
    s!"def part{i} : List Line := [\n  {",\n  ".intercalate (c.toList.map Line.render)}]\n\n" ++
    s!"theorem part{i}_decodes : ∀ l ∈ part{i}, l.Certified := all_decode (by decide +kernel)\n\n" ++
    String.join (c.toList.zipIdx.filterMap fun (l, k) => if l.reloc.isSome then
      some s!"theorem part{i}_linked{k} : (part{i}[{k}]'(by decide)).DecodesLinked :=\n  fun a b c d => by kernel_rfl\n"
      else none) ++
    s!"\ntheorem part{i}_linked : AllLinked part{i} := by\n  unfold part{i}\n{"\n".intercalate (c.toList.zipIdx.map
      fun (l, k) => if l.reloc.isSome then s!"  refine .cons (.some part{i}_linked{k}) ?_" else
        "  refine .cons (.none rfl) ?_")}\n  exact .nil\n"
  let glue (rule suffix : String) := match names "part" with
    | [] => ""
    | p :: ps => ps.foldl (fun acc q => s!"({rule} {acc} {q}{suffix})") (p ++ suffix)
  s!"import Bzip2Amd64.Listing

/-!
# `{f}`: its x86-64 machine code

Generated by `Ingest.lean {f} {object}`; do not edit. {size} bytes, {lines.size} instructions,
{relocated.size} with a field for the linker.
-/

namespace Bzip2Amd64.Fn.{f}
open X86 Bzip2Amd64

{"\n".intercalate (numbered.map part)}
/-- The whole function. -/
def lines : List Line := {if chunks.isEmpty then "[]" else joined}

def size : Nat := {size}

theorem ok : Ok size lines where
  covers := by decide +kernel
  decodes := {glue "decodes_append" "_decodes"}
  linked := AllLinked.mem {glue "AllLinked.append" "_linked"}

end Bzip2Amd64.Fn.{f}
"

def main (args : List String) : IO UInt32 := do
  let check := args.contains "--check"
  match args.filter (· != "--check") with
  | [f, object] =>
    let bytes ← IO.FS.readBinFile object
    match (do let (code, relocs) ← Elf.code bytes f; split relocs 0 code #[]) with
    | .error e => IO.eprintln s!"ingest: {f}: {e}"; return 1
    | .ok lines =>
      let text := render f object lines
      let path : System.FilePath := "fn" / f / "Code.lean"
      if check then
        if (← path.pathExists) && (← IO.FS.readFile path) == text then return 0
        IO.eprintln s!"ingest: {f}: {path} is not what the object gives"; return 1
      IO.FS.createDirAll ("fn" / f)
      IO.FS.writeFile path text
      IO.println s!"{f}: {lines.size} instructions"
      return 0
  | _ => IO.eprintln "usage: ingest [--check] FUNCTION OBJECT"; return 2
