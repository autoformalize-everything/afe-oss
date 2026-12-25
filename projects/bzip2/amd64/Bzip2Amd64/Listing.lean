import X86.Proofs.Encode.RoundTrip
import X86.Proofs.Instances

/-!
# Machine code as checked instructions

A function's code is a list of `Line`s: some bytes, and the instruction they are. The generated
`fn/<f>/Code.lean` states the lines and proves `Listing.Ok`, so neither the converter
(`Ingest.lean`) nor a disassembler is trusted: the kernel runs the model's decoder on the bytes.
What stays trusted is that the bytes are the object's, which `check-task.sh` compares.
-/

namespace Bzip2Amd64
open X86 Lean Elab Tactic

/-- What clang assumes of every x86-64 processor (`-march=x86-64`), as far as decoding asks. -/
def baseFeatures : List Feature := [.fpu, .cmov, .mmx, .fxsave, .sse, .sse2]

def base : Decode.Dialect := Encode.baseline .long64 baseFeatures

/-- Four bytes that the linker fills in, `at` bytes into the instruction. -/
structure Reloc where
  /-- The ELF type: 2 is PC32, 4 is PLT32, 10 is 32, 11 is 32S. -/
  kind : Nat
  symbol : String
  addend : Int
  «at» : Nat

structure Line where
  offset : Nat
  bytes : List Byte
  /-- With a relocation, the instruction before linking (its field zero). -/
  insn : Instr
  reloc : Option Reloc := none

/-- The bytes once the linker has written `a b c d` into the field. -/
def Line.linked (l : Line) (a b c d : Byte) : List Byte :=
  match l.reloc with
  | none => l.bytes
  | some r => l.bytes.take r.at ++ [a, b, c, d] ++ l.bytes.drop (r.at + 4)

/-- On every processor that has `baseFeatures`, in 64-bit mode, the bytes are the instruction. -/
def Line.Decodes (l : Line) : Prop :=
  ∀ d : Decode.Dialect, d.mode = .long64 → baseFeatures.all d.cpu.has = true →
    decodeBytes d l.bytes = some l.insn

/-- Whatever the linker writes, the bytes are an instruction (on the base processor). -/
def Line.DecodesLinked (l : Line) : Prop :=
  ∀ a b c d : Byte, (decodeBytes base (l.linked a b c d)).isSome = true

/-- clang's long NOPs (`66 .. 2E 0F 1F 84 ..`), which align loops. The model's encoder never writes
them, so the theorem behind `Line.Decodes` does not cover them: they are decoded on the base
processor only. A proof that runs through one needs `Decodes` for it (AGENTS.md, "Gaps"). -/
def Line.Pads (l : Line) : Prop := l.insn = .move .nop ∧ decodeBytes base l.bytes = some l.insn

def Line.Certified (l : Line) : Prop := l.Decodes ∨ l.Pads

def Line.check (l : Line) : Bool :=
  (portableEncodings base l.insn).contains l.bytes ||
    (decide (l.insn = .move .nop) && decide (decodeBytes base l.bytes = some l.insn))

theorem Line.certified_of_check {l : Line} (h : l.check = true) : l.Certified := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · refine .inl fun d mode has => ?_
    have e := Encode.extends_baseline (d := d) (features := baseFeatures) has
    rw [mode] at e
    exact portableEncodingsDecode _ _ _ _ e (List.contains_iff_mem.1 h)
  · have h := Bool.and_eq_true_iff.1 h
    exact .inr ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩

/-- The lines follow each other from `start` to `stop`. -/
def contiguous (start stop : Nat) : List Line → Bool
  | [] => start == stop
  | l :: ls => l.offset == start && !l.bytes.isEmpty && contiguous (start + l.bytes.length) stop ls

-- From here on, no proof needs to look inside this, and Lean must not run the decoder to try.
attribute [irreducible] Line.Certified

theorem all_decode {lines : List Line} (h : lines.all Line.check = true) :
    ∀ l ∈ lines, l.Certified := by
  intro l m
  exact Line.certified_of_check (List.all_eq_true.1 h l m)

def Line.Linked (l : Line) : Prop := l.reloc.isSome = true → l.DecodesLinked

theorem Line.Linked.none {l : Line} (h : l.reloc.isSome = false) : l.Linked :=
  fun k => Bool.noConfusion (h.symm.trans k)

theorem Line.Linked.some {l : Line} (h : l.DecodesLinked) : l.Linked := fun _ => h

/-- Every line with a relocation decodes however it is linked. -/
inductive AllLinked : List Line → Prop
  | nil : AllLinked []
  | cons {l : Line} {ls : List Line} (h : l.Linked) (t : AllLinked ls) : AllLinked (l :: ls)

theorem AllLinked.append {ls ms : List Line} (h : AllLinked ls) (k : AllLinked ms) :
    AllLinked (ls ++ ms) := by
  induction h with
  | nil => exact k
  | cons h _ ih => exact .cons h ih

theorem AllLinked.mem {ls : List Line} (h : AllLinked ls) : ∀ l ∈ ls, l.Linked := by
  induction h with
  | nil => exact fun _ m => absurd m List.not_mem_nil
  | cons h _ ih => exact fun l m => (List.mem_cons.1 m).elim (fun e => e ▸ h) (ih l)

theorem forall_append {P : Line → Prop} {ls ms : List Line} (h : ∀ l ∈ ls, P l)
    (k : ∀ l ∈ ms, P l) : ∀ l ∈ ls ++ ms, P l :=
  fun l m => (List.mem_append.1 m).elim (h l) (k l)

theorem decodes_append {ls ms : List Line} : (∀ l ∈ ls, l.Certified) → (∀ l ∈ ms, l.Certified) →
    ∀ l ∈ ls ++ ms, l.Certified :=
  forall_append (P := Line.Certified)

/-- L0: the lines cover the code without gaps, and each one's bytes are its instruction. -/
structure Ok (size : Nat) (lines : List Line) : Prop where
  covers : contiguous 0 size lines = true
  decodes : ∀ l ∈ lines, l.Certified
  linked : ∀ l ∈ lines, l.Linked

/-- `rfl`, checked by the kernel alone. The elaborator is hundreds of times slower at running the
decoder on unknown bytes. -/
elab "kernel_rfl" : tactic => liftMetaTactic fun g => do
  let (_, g) ← g.intros
  g.withContext do
    let some (ty, lhs, _) := (← Meta.whnfR (← g.getType)).eq? | throwError "not an equation"
    g.assign (mkApp2 (mkConst ``Eq.refl [← Meta.getLevel ty]) ty lhs)
    return []

end Bzip2Amd64
