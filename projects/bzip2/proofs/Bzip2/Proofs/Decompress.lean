import Bzip2.Oracle.Decompress
import Bzip2.Proofs.Decompress.Concat

/-!
# Decompression is sound and complete

The end results for decompression: the oracle's `Oracle.decompress`, which is `bzip2 -d` over a
whole input (`bzip2.c:454-482`), and the specification's `Spec.Format.decode` agree on every
input.

* `sound`: `Oracle.decompress x = .ok y → Spec.Format.Decodes x y`.
* `complete`: `Spec.Format.Decodes x y → Oracle.decompress x = .ok y`.
* `failure`: when the oracle fails, the specification fails too, with the same class of error:
  `Error.magic` is `Spec.Format.Error.magic` (`BZ_DATA_ERROR_MAGIC`), `Error.data` is `.data`
  (`BZ_DATA_ERROR`) and `Error.eof` is `.eof` (`BZ_UNEXPECTED_EOF`, which
  `BZ2_bzBuffToBuffDecompress` returns for input that ends inside a stream, `bzlib.c:1339-1342`).
  The oracle's other errors, `Error.param` and `Error.unimplemented`, never happen. So the
  oracle's error is of the class of the specification's first failure, which is what `decode`
  returns. `failure_of_spec` is the converse: when the specification fails, so does the oracle,
  with an error of that class.

The oracle works on a `ByteArray` and the specification on a `List UInt8`, so the statements take
`x.data.toList` (the bytes of `x`) for the specification's input and output.

All four come from `Concat.agree_decompress`, which says that the two results agree (`Agree`:
the same bytes, or the same class of error). The proofs are in the modules under
`Bzip2.Proofs.Decompress`:

* `Read`: the oracle's bit reads against the specification's parsers (`Sim`), and its loops.
* `Header`: the block header (`decompress.c:241-352`) against the specification's fields.
* `Symbols`: the Huffman-coded symbols, run lengths and move-to-front (`decompress.c:355-492`)
  against `readSymbols`, using the proofs about Huffman decoding (`Bzip2.Proofs.Huffman`) and
  about the run-length and move-to-front codes (`Bzip2.Proofs.Rle`).
* `Output`: the block's bytes (`decompress.c:497-580`, `bzlib.c:536-682`): the inverse
  transform (`Bzip2.Proofs.Bwt`), derandomisation, RLE1 decoding (`Bzip2.Proofs.Rle`) and the
  CRC (`Bzip2.Proofs.Crc`).
* `Block`: one block, header to CRC (`Block.sim_decodeBlock`).
* `Consume`: the specification's parsers only take bits.
* `Stream`: one stream, from its header to its combined CRC (`Stream.sim_decode`).
* `Concat`: the concatenated streams of `bzip2 -d` and the whole input (`Concat.agree_decompress`).

Not covered, because the oracle does not model them (`Bzip2.Oracle.Decompress`): `bzip2 -f`, I/O
errors, `BZ_MEM_ERROR`, and the output size limit of `BZ2_bzBuffToBuffDecompress`
(`BZ_OUTBUFF_FULL`, `bzlib.c:1343-1345`).
-/

namespace Bzip2.Proofs.Decompress

open Bzip2.Proofs.Decompress.Read Bzip2.Proofs.Decompress.Concat

/-- Soundness: when the oracle decompresses `x` to `y`, the specification decodes `x` to `y`. -/
theorem sound (x y : ByteArray) (h : Oracle.decompress x = .ok y) :
    Spec.Format.Decodes x.data.toList y.data.toList := by
  have hagree := agree_decompress x
  rw [h] at hagree
  unfold Spec.Format.Decodes
  cases hd : Spec.Format.decode x.data.toList with
  | error e => rw [hd] at hagree; exact hagree.elim
  | ok z =>
    rw [hd] at hagree
    exact congrArg Except.ok hagree.symm

/-- Completeness: when the specification decodes `x` to `y`, the oracle decompresses `x` to
`y`. -/
theorem complete (x y : ByteArray) (h : Spec.Format.Decodes x.data.toList y.data.toList) :
    Oracle.decompress x = .ok y := by
  have hagree := agree_decompress x
  unfold Spec.Format.Decodes at h
  rw [h] at hagree
  cases hd : Oracle.decompress x with
  | error e => rw [hd] at hagree; exact hagree.elim
  | ok z =>
    rw [hd] at hagree
    exact congrArg Except.ok (ByteArray.ext (Array.toList_inj.mp hagree))

/-- Failures: when the oracle fails, the specification's first failure is of the same class. The
oracle's `Error.param` and `Error.unimplemented` do not happen. -/
theorem failure (x : ByteArray) (e : Oracle.Error) (h : Oracle.decompress x = .error e) :
    match e with
    | .magic => Spec.Format.decode x.data.toList = .error .magic
    | .data _ => Spec.Format.decode x.data.toList = .error .data
    | .eof => Spec.Format.decode x.data.toList = .error .eof
    | .param _ => False
    | .unimplemented _ => False := by
  have hagree := agree_decompress x
  rw [h] at hagree
  cases hd : Spec.Format.decode x.data.toList with
  | ok z => rw [hd] at hagree; exact hagree.elim
  | error e' =>
    rw [hd] at hagree
    have he : errorOf e = some e' := hagree
    cases e with
    | magic =>
      have he' : e' = .magic := by simpa [errorOf] using he.symm
      rw [he']
    | data detail =>
      have he' : e' = .data := by simpa [errorOf] using he.symm
      rw [he']
    | eof =>
      have he' : e' = .eof := by simpa [errorOf] using he.symm
      rw [he']
    | param detail => simp [errorOf] at he
    | unimplemented what => simp [errorOf] at he

/-- The converse of `failure`: when the specification fails, so does the oracle, with an error
of that class. -/
theorem failure_of_spec (x : ByteArray) (e : Spec.Format.Error)
    (h : Spec.Format.decode x.data.toList = .error e) :
    match e with
    | .magic => Oracle.decompress x = .error .magic
    | .data => ∃ detail, Oracle.decompress x = .error (.data detail)
    | .eof => Oracle.decompress x = .error .eof := by
  have hagree := agree_decompress x
  rw [h] at hagree
  cases hd : Oracle.decompress x with
  | ok z => rw [hd] at hagree; exact hagree.elim
  | error e' =>
    rw [hd] at hagree
    have he : errorOf e' = some e := hagree
    cases e' with
    | magic =>
      have he' : e = .magic := by simpa [errorOf] using he.symm
      subst he'
      rfl
    | data detail =>
      have he' : e = .data := by simpa [errorOf] using he.symm
      subst he'
      exact ⟨detail, rfl⟩
    | eof =>
      have he' : e = .eof := by simpa [errorOf] using he.symm
      subst he'
      rfl
    | param detail => simp [errorOf] at he
    | unimplemented what => simp [errorOf] at he

end Bzip2.Proofs.Decompress
