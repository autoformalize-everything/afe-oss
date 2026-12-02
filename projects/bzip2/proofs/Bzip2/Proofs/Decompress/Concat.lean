import Bzip2.Oracle.Decompress
import Bzip2.Proofs.Decompress.Stream

/-!
# Decompression proofs: concatenated streams

`agree_decompress` says that the oracle's `decompress` and the specification's `decode` agree on
every input: both succeed with the same bytes, or both fail with the same class of error
(`Agree`). Each stream is one use of `Stream.sim_decode`, and `agree_decompressFrom` is the loop
that goes from one stream to the next, in the oracle (`decompressFrom`) and in the specification
(`decodeAll`).

What is proved here is the program's loop over streams (`bzip2.c:454-482`), not the library's
decompression of one stream:
* After a stream, the bytes that follow are decoded as the next stream until none are left
  (`bzip2.c:472-481`). The oracle's `start + used ≥ input.size` and the specification's empty
  rest are the same test, because both start the next stream at the byte after the last one the
  stream took (`Stream.align`).
* A first stream whose header is wrong is `Error.magic`; a later one ends the input, whose result
  is then the bytes of the streams before it (`bzip2.c:465`, `bzip2.c:533-543`). The
  specification's `completed` is the oracle's `!first`, and its quirks are `Quirks.upstream`,
  whose `allowTrailingGarbage` is this rule. Any other error, in any stream, is the error.
* Fuel: both loops get `input.size + 1` passes, and a stream takes at least one byte, so neither
  runs out before the input does (`agree_decompressFrom` takes the bytes left as less than the
  fuel).

The specification's bits are those of the input read most significant bit first
(`bits_readerAt_zero`, `decompress.c:43-68`).
-/

namespace Bzip2.Proofs.Decompress.Concat

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Proofs.Huffman.Bits Bzip2.Proofs.Decompress.Read
  Bzip2.Proofs.Decompress.Stream

/-- The oracle's result and the specification's agree: the same bytes, or the same class of
failure (`errorOf`). -/
def Agree : Except Oracle.Error ByteArray → Except Spec.Format.Error (List UInt8) → Prop
  | .ok y, .ok z => y.data.toList = z
  | .error e, .error e' => errorOf e = some e'
  | _, _ => False

/-- The oracle's loop over streams against the specification's, from the stream at byte `start`
of `input`; the specification's `completed` is the oracle's `!first`. Each stream takes at least
one byte, so both run out of fuel only when none is left. -/
theorem agree_decompressFrom (input : ByteArray) : ∀ (fuel start : Nat) (out : ByteArray)
    (outS : List UInt8) (first : Bool), input.size - start < fuel → out.data.toList = outS →
    Agree (decompressFrom input start out first fuel)
      (Spec.Format.decodeAll .upstream fuel (bits (readerAt input start)) outS (!first)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro start out outS first hf
    omega
  | succ k ih =>
    intro start out outS first hf hout
    rw [decompressFrom, Spec.Format.decodeAll]
    have h := sim_decode input start
    cases ho : Oracle.Decompress.Stream.decode input start with
    | error e =>
      cases hp : Spec.Format.readStream .upstream (bits (readerAt input start)) with
      | ok x => rw [ho, hp] at h; exact h.elim
      | error e' =>
        rw [ho, hp] at h
        have he : errorOf e = some e' := h
        cases e with
        | magic =>
          have he' : e' = .magic := by simpa [errorOf] using he.symm
          subst he'
          cases first <;> simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Bool.not_false, Spec.Quirks.upstream_allowTrailingGarbage, Bool.false_and,
            Bool.true_and]
          · exact hout
          · exact he
        | data s =>
          have he' : e' = .data := by simpa [errorOf] using he.symm
          subst he'
          exact he
        | eof =>
          have he' : e' = .eof := by simpa [errorOf] using he.symm
          subst he'
          exact he
        | param s => simp [errorOf] at he
        | unimplemented s => simp [errorOf] at he
    | ok s =>
      obtain ⟨bytes, used⟩ := s
      cases hp : Spec.Format.readStream .upstream (bits (readerAt input start)) with
      | error e' => rw [ho, hp] at h; exact h.elim
      | ok x =>
        obtain ⟨⟨lvl, block⟩, rest⟩ := x
        rw [ho, hp] at h
        obtain ⟨⟨hb1, hused⟩, -, hrest⟩ := h
        simp only at hb1 hused hrest
        have hat : bits (readerAt input (start + used)) = [] ↔ input.size ≤ start + used := by
          rw [bits_eq_nil_iff]
          simp [BitReader.atEnd, readerAt]
        have hout' : (out ++ bytes).data.toList = outS ++ block := by
          rw [ByteArray.toList_data_append, hout, hb1]
        by_cases hend : start + used ≥ input.size
        · have hnil : rest.isEmpty = true := by
            rw [← hrest, hat.2 hend]
            rfl
          simp only [hend, ↓reduceIte, hnil]
          exact hout'
        · have hne : rest.isEmpty = false := by
            rw [← hrest]
            cases hl : bits (readerAt input (start + used)) with
            | nil => exact absurd (hat.1 hl) hend
            | cons _ _ => rfl
          simp only [hend, Bool.false_eq_true, ↓reduceIte, hne]
          have := ih (start + used) (out ++ bytes) (outS ++ block) false (by omega) hout'
          rw [hrest] at this
          exact this

/-! ### The bits of an input -/

/-- `ByteArray.get!` is the list's entry, or `0` past the end. -/
theorem get!_eq (data : ByteArray) (i : Nat) : data.get! i = data.data.toList.getD i 0 := by
  obtain ⟨a⟩ := data
  simp only [ByteArray.get!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    List.getD_eq_getElem?_getD, Array.getElem?_toList]
  rfl

/-- Bit `p` of the bytes `l`, the bits of each byte taken most significant first. -/
def bitOfList (l : List UInt8) (p : Nat) : Bool :=
  (l.getD (p / 8) 0).toNat.testBit (7 - p % 8)

theorem bits_aux : ∀ l : List UInt8,
    (List.range' 0 (l.length * 8)).map (bitOfList l) = l.flatMap Spec.Format.byteBits := by
  intro l
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.length_cons, show (l.length + 1) * 8 = 8 + l.length * 8 by omega,
      ← List.range'_append_1, List.map_append, List.flatMap_cons]
    congr 1
    rw [← ih, List.range'_eq_map_range, List.range'_eq_map_range, List.map_map, List.map_map]
    apply List.map_congr_left
    intro p _
    simp only [Function.comp, bitOfList]
    rw [show (0 + 8 + p) / 8 = p / 8 + 1 by omega, show (0 + 8 + p) % 8 = p % 8 by omega,
      List.getD_cons_succ, Nat.zero_add]

/-- The reader at the start of an input has left the specification's bits of it. -/
theorem bits_readerAt_zero (data : ByteArray) :
    bits (readerAt data 0) = Spec.Format.bits data.data.toList := by
  rw [Spec.Format.bits, ← bits_aux]
  simp only [bits, readerAt, Nat.zero_mul, Nat.sub_zero]
  rw [show data.data.toList.length * 8 = data.size * 8 by simp]
  apply List.map_congr_left
  intro p _
  simp only [bitAt, bitOfList, get!_eq]

/-- The oracle's `decompress` against the specification's `decode`: the same bytes, or the same
class of failure. -/
theorem agree_decompress (input : ByteArray) :
    Agree (Oracle.decompress input) (Spec.Format.decode input.data.toList) := by
  unfold Oracle.decompress Spec.Format.decode
  have h := agree_decompressFrom input (input.size + 1) 0 ByteArray.empty [] true (by omega) rfl
  rw [bits_readerAt_zero] at h
  simpa using h

end Bzip2.Proofs.Decompress.Concat
