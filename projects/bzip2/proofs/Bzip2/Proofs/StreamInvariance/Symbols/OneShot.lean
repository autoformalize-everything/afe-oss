import Batteries.Tactic.OpenPrivate
import Bzip2.Oracle.Decompress.Symbols
import Bzip2.Oracle.Stream.Decompress.Parser
import Bzip2.Proofs.Rle.Private
import Bzip2.Proofs.Huffman.Decode

/-!
# Stream invariance: the one-shot symbol loop, in public

`Symbols.decode` runs the symbol loop of `BZ2_decompress` (`decompress.c:379-490`) as the private
`Symbols.loop` and its RUNA/RUNB loop `Symbols.loop.runLength`, with private copies of the
parser's `moveToFront` and `pushRun`. To state where the resumable parser is inside that loop,
this module restates them in public, word for word (`symLoop`, `runLen`, on the parser's
`Parser.moveToFront` and `Parser.pushRun`), with `runK`, what the loop does with the outcome of a
run, and `symFrom`, what is left of a symbol's decoding after its first bits
(`decompress.c:90-101`), and proves `decode_eq`: `Symbols.decode` is the public loop.
-/

namespace Bzip2.Proofs.StreamInvariance.Symbols.OneShot

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Decompress.Huffman
  Bzip2.Oracle.Decompress.Header Bzip2.Oracle.Decompress.Symbols Bzip2.Proofs.Huffman.Decode
  Bzip2.Oracle.Stream.Decompress

open private loop loop.runLength pushRun moveToFront shiftUp
  from Bzip2.Oracle.Decompress.Symbols
open private extend from Bzip2.Oracle.Decompress.Huffman

/-- The RUNA/RUNB loop of `BZ2_decompress` (`decompress.c:392-401`), as `Symbols.loop.runLength`:
the run length and the first symbol after the run. -/
def runLen (h : Header) (c : Cursor) (sym es e : Nat) : Except Error (Nat × Nat × Cursor) :=
  if e ≥ 21 then .error (.data "Symbols: run too long")
  else
    match nextSym h c with
    | .error e => .error e
    | .ok (sym', c) =>
      let es := es + (sym + 1) * 2 ^ e
      if sym' < 2 then runLen h c sym' es (e + 1) else .ok (es, sym', c)
termination_by 21 - e

/-- The symbol loop of `BZ2_decompress` (`decompress.c:379-490`), as `Symbols.loop`. -/
def symLoop (h : Header) (nblockMAX : Nat) (c : Cursor) (sym : Nat) (tt : Array UInt32)
    (unzftab : Array UInt32) (mtf : ByteArray) : Nat → Except Error (Block × BitReader)
  | 0 => .error (.data "Symbols: too many symbols")
  | fuel + 1 =>
    if sym + 1 == h.alphaSize then .ok ({ tt, unzftab }, c.reader)
    else if sym < 2 then
      match runLen h c sym 0 0 with
      | .error e => .error e
      | .ok (es, sym, c) =>
        let uc := h.usedBytes[(mtf.get! 0).toNat]!
        if tt.size + es > nblockMAX then .error (.data "Symbols: block over the size limit")
        else
          symLoop h nblockMAX c sym (Parser.pushRun tt uc.toUInt32 es)
            (unzftab.modify uc.toNat (· + es.toUInt32)) mtf fuel
    else if tt.size ≥ nblockMAX then .error (.data "Symbols: block over the size limit")
    else
      let (i, mtf) := Parser.moveToFront mtf (sym - 1)
      let uc := h.usedBytes[i.toNat]!
      match nextSym h c with
      | .error e => .error e
      | .ok (sym', c) =>
        symLoop h nblockMAX c sym' (tt.push uc.toUInt32) (unzftab.modify uc.toNat (· + 1)) mtf
          fuel

/-- What the symbol loop does with the outcome `res` of a run (`decompress.c:404-423`): the bytes
of the run, then the loop on with `fuel`. -/
def runK (h : Header) (nblockMAX : Nat) (tt : Array UInt32) (unzftab : Array UInt32)
    (mtf : ByteArray) (fuel : Nat) (res : Except Error (Nat × Nat × Cursor)) :
    Except Error (Block × BitReader) :=
  match res with
  | .error e => .error e
  | .ok (es, sym, c) =>
    let uc := h.usedBytes[(mtf.get! 0).toNat]!
    if tt.size + es > nblockMAX then .error (.data "Symbols: block over the size limit")
    else
      symLoop h nblockMAX c sym (Parser.pushRun tt uc.toUInt32 es)
        (unzftab.modify uc.toNat (· + es.toUInt32)) mtf fuel

/-- What is left of `decodeSym` once a code `zvec` of `zn - 1` bits is known not to be complete:
one more bit, and then the loop of `decompress.c:90-101`. -/
def symFrom (t : Tables) (zn zvec : Nat) (r : BitReader) : Except Error (Nat × BitReader) :=
  match r.readBit with
  | .error e => .error e
  | .ok (b, r') => finish t zn ((zvec : Int) * 2 + if b then 1 else 0) r'

/-! ### The public copies are the private loops -/

theorem shiftUp_eq (m : ByteArray) (k : Nat) : shiftUp m k = Parser.shiftUp m k := by
  induction k generalizing m with
  | zero =>
    rw [oraclePrivate% Bzip2.Oracle.Decompress.Symbols.shiftUp.eq_1]
    rfl
  | succ k ih =>
    rw [oraclePrivate% Bzip2.Oracle.Decompress.Symbols.shiftUp.eq_2, ih]
    rfl

theorem moveToFront_eq (m : ByteArray) (k : Nat) :
    moveToFront m k = Parser.moveToFront m k := by
  rw [oraclePrivate% Bzip2.Oracle.Decompress.Symbols.moveToFront.eq_1, shiftUp_eq]
  rfl

theorem pushRun_eq (tt : Array UInt32) (b : UInt32) (n : Nat) :
    pushRun tt b n = Parser.pushRun tt b n := by
  induction n generalizing tt with
  | zero =>
    rw [oraclePrivate% Bzip2.Oracle.Decompress.Symbols.pushRun.eq_1]
    rfl
  | succ n ih =>
    rw [oraclePrivate% Bzip2.Oracle.Decompress.Symbols.pushRun.eq_2, ih]
    rfl

theorem runLength_eq (h : Header) : ∀ (k : Nat) (c : Cursor) (sym es e : Nat), 21 - e = k →
    loop.runLength h c sym es e = runLen h c sym es e := by
  intro k
  induction k with
  | zero =>
    intro c sym es e hk
    rw [oraclePrivate% Bzip2.Oracle.Decompress.Symbols.loop.runLength.eq_1, runLen,
      ite_eq_left (by omega), ite_eq_left (by omega)]
  | succ k ih =>
    intro c sym es e hk
    rw [oraclePrivate% Bzip2.Oracle.Decompress.Symbols.loop.runLength.eq_1, runLen,
      ite_eq_right (by omega), ite_eq_right (by omega)]
    rcases nextSym h c with err | ⟨sym', c'⟩
    · rfl
    · simp only
      split
      · exact ih _ _ _ _ (by omega)
      · rfl

theorem loop_eq (h : Header) (L : Nat) : ∀ (fuel : Nat) (c : Cursor) (sym : Nat)
    (tt unzftab : Array UInt32) (mtf : ByteArray),
    loop h L c sym tt unzftab mtf fuel = symLoop h L c sym tt unzftab mtf fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro c sym tt unzftab mtf
    rw [oraclePrivate% Bzip2.Oracle.Decompress.Symbols.loop.eq_1, symLoop]
  | succ fuel ih =>
    intro c sym tt unzftab mtf
    rw [oraclePrivate% Bzip2.Oracle.Decompress.Symbols.loop.eq_2, symLoop]
    split
    · rfl
    split
    · rw [runLength_eq h _ c sym 0 0 rfl]
      rcases runLen h c sym 0 0 with err | ⟨es, sym', c'⟩
      · rfl
      · simp only [pushRun_eq, ih]
    split
    · rfl
    · simp only [moveToFront_eq]
      rcases nextSym h c with err | ⟨sym', c'⟩
      · rfl
      · simp only [ih]

/-- `Symbols.decode` is the public loop `symLoop` after the first symbol. -/
theorem decode_eq (level : Nat) (h : Header) (r : BitReader) (hl : 1 ≤ level ∧ level ≤ 9) :
    decode level h r = match nextSym h { reader := r, groupsUsed := 0, groupPos := 0 } with
      | .error e => .error e
      | .ok (sym, c) =>
        symLoop h (100000 * level) c sym #[] (Array.replicate 256 0)
          (ByteArray.mk ((Array.range 256).map Nat.toUInt8)) (100000 * level + 1) := by
  unfold decode
  rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
  rcases nextSym h { reader := r, groupsUsed := 0, groupPos := 0 } with err | ⟨sym, c⟩
  · rfl
  · simp only [loop_eq, Array.emptyWithCapacity_eq]

end Bzip2.Proofs.StreamInvariance.Symbols.OneShot
