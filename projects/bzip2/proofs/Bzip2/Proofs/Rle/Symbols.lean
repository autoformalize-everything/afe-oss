import Bzip2.Spec.MtfRle2
import Bzip2.Oracle.Decompress.Symbols
import Bzip2.Proofs.Rle.Private

/-!
# MTF/RUNA-RUNB decoding: the oracle's `Symbols.decode` is the specification's `MtfRle2.decode`

`Bzip2.Oracle.Decompress.Symbols.decode` reads a block's symbols with `nextSym` and undoes the
zero-run code and the move-to-front transform as it reads them, as the loop of `BZ2_decompress`
does (`decompress.c:379-490`); `Bzip2.Spec.MtfRle2.decode` takes a list of symbols.
`decode_agrees` relates them on the symbols that `nextSym` reads (`Reads`): when `syms` are the
symbols read from the start of the block, and the specification needs more input on every
proper prefix of `syms`, then (`Agrees`)
* if `MtfRle2.decode` gives a block, the oracle gives the same block (`blockOf`: one `tt` entry
  per byte, and the byte counts `unzftab`) and the reader just after the last symbol, EOB;
* if it gives `.dataError`, the oracle fails with `Error.data`;
* if it needs more input, the oracle fails with the error of reading the next symbol, when that
  read fails.

So the oracle stops where the specification's decoding is decided, or at the first read that
fails: both check at the same symbols, the run digit with place value `N ≥ 2 * 1024 * 1024`
(`decompress.c:396`), the symbol after a run that does not fit in `nblockMAX` bytes
(`decompress.c:410`, `decompress.c:417`), an MTF symbol when the block is full
(`decompress.c:427`), and EOB (`decompress.c:383`). The fuel of `Symbols.loop` never runs out:
each pass adds at least one byte (`loop_agrees`).

Choices. The oracle reads the symbols with Huffman codes from a bit reader; the statement is
about the symbols `nextSym` returns, whatever the tables, and that they are the ones the
specification's Huffman decoding finds is left to the Huffman proofs. It assumes a header as
`Header.parse` makes it, `alphaSize = nInUse + 2` with `1 ≤ nInUse ≤ 256`, and symbols below
`alphaSize`: `Header.parse` builds every table from `alphaSize` code lengths, so the `perm`
entries that `decodeSym` returns are below `alphaSize`. The oracle's move-to-front list holds
indices into `usedBytes`, the specification's the bytes themselves (`MtfRel`). The oracle's
loops are private to their module; `Bzip2.Proofs.Rle.Private` reaches them.
-/

namespace Bzip2.Proofs.Rle.Symbols

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Decompress.Header
  Bzip2.Oracle.Decompress.Symbols Bzip2.Spec.MtfRle2

/-- `Symbols.loop`, the oracle's symbol loop (private to its module). -/
local macro "oloop" : term => `(oraclePrivate% Bzip2.Oracle.Decompress.Symbols.loop)
/-- `Symbols.loop.runLength`, the oracle's RUNA/RUNB loop (private to its module). -/
local macro "orunLength" : term =>
  `(oraclePrivate% Bzip2.Oracle.Decompress.Symbols.loop.runLength)
/-- `Symbols.pushRun` (private to its module). -/
local macro "opushRun" : term => `(oraclePrivate% Bzip2.Oracle.Decompress.Symbols.pushRun)
/-- `Symbols.moveToFront` (private to its module). -/
local macro "omoveToFront" : term =>
  `(oraclePrivate% Bzip2.Oracle.Decompress.Symbols.moveToFront)
/-- `Symbols.shiftUp` (private to its module). -/
local macro "oshiftUp" : term => `(oraclePrivate% Bzip2.Oracle.Decompress.Symbols.shiftUp)

/-! ### The symbols read, and what agreeing means -/

/-- `nextSym` reads the symbols `syms`, one after the other, from the cursor `c`, and stops at
the cursor `c'`. -/
def Reads (h : Header) : Cursor → List Nat → Cursor → Prop
  | c, [], c' => c' = c
  | c, s :: ss, c' => ∃ c₁, nextSym h c = .ok (s, c₁) ∧ Reads h c₁ ss c'

/-- How often each byte value occurs in `block`, as `Symbols.decode` counts them (`unzftab`). -/
def unzOf (block : List UInt8) : Array UInt32 :=
  Array.ofFn (n := 256) fun i => (block.count (UInt8.ofNat i)).toUInt32

/-- The `Symbols.Block` of the bytes `block`: one `tt` entry per byte, and the byte counts. -/
def blockOf (block : List UInt8) : Block :=
  { tt := (block.map UInt8.toUInt32).toArray, unzftab := unzOf block }

/-- The oracle's result `o` agrees with the specification's decoding `d` of the symbols read so
far, the cursor being `c` after them: the same block and the reader after the last symbol if
`d` is a block, a data error if `d` is one, and, if `d` needs more input, the error of reading
the next symbol when that read fails. -/
def Agrees (h : Header) (o : Except Error (Block × BitReader))
    (d : Except DecodeError (List UInt8)) (c : Cursor) : Prop :=
  match d with
  | .ok block => o = .ok (blockOf block, c.reader)
  | .error .dataError => ∃ msg, o = .error (.data msg)
  | .error .needMoreInput => ∀ e, nextSym h c = .error e → o = .error e

/-! ### The move-to-front list -/

theorem set!_toList (m : ByteArray) (i : Nat) (v : UInt8) :
    (m.set! i v).data.toList = m.data.toList.set i v := by
  rcases m with ⟨d⟩
  simp [ByteArray.set!, Array.set!]

theorem get!_eq (m : ByteArray) (i : Nat) (hi : i < m.size) :
    m.get! i = m.data.toList[i]'(by simpa using hi) := by
  rcases m with ⟨d⟩
  have hi' : i < d.size := hi
  simp [ByteArray.get!, getElem!_pos d i hi']

theorem shiftUp_toList (m : ByteArray) (k : Nat) (hk : k < m.size) :
    (oshiftUp m k).data.toList =
      m.data.toList.take 1 ++ m.data.toList.take k ++ m.data.toList.drop (k + 1) := by
  induction k generalizing m with
  | zero =>
    rw [oraclePrivate% Bzip2.Oracle.Decompress.Symbols.shiftUp.eq_1]
    simp only [List.take_zero, List.append_nil, List.take_append_drop]
  | succ k ih =>
    rw [oraclePrivate% Bzip2.Oracle.Decompress.Symbols.shiftUp.eq_2]
    have hk' : k < (m.set! (k + 1) (m.get! k)).size := by simp; omega
    rw [ih _ hk', set!_toList, get!_eq m k (by omega)]
    have hlen : k + 1 < m.data.toList.length := by simpa using hk
    rw [List.take_set_of_le (by omega), List.take_set_of_le (by omega)]
    rw [List.drop_set, ite_eq_right (by omega), Nat.sub_self,
      List.drop_eq_getElem_cons (show k + 1 < m.data.toList.length by omega),
      List.set_cons_zero, List.take_succ_eq_append_getElem (i := k) (by omega)]
    simp

theorem moveToFront_fst (m : ByteArray) (k : Nat) (hk : k < m.size) :
    (omoveToFront m k).1 = m.data.toList[k]'(by simpa using hk) := by
  rw [oraclePrivate% Bzip2.Oracle.Decompress.Symbols.moveToFront.eq_1]
  exact get!_eq m k hk

theorem moveToFront_snd (m : ByteArray) (k : Nat) (hk : k < m.size) :
    (omoveToFront m k).2.data.toList =
      m.data.toList[k]'(by simpa using hk) :: m.data.toList.eraseIdx k := by
  rw [oraclePrivate% Bzip2.Oracle.Decompress.Symbols.moveToFront.eq_1]
  rw [set!_toList, shiftUp_toList m k hk, get!_eq m k hk, List.eraseIdx_eq_take_drop_succ]
  have hlen : 0 < m.data.toList.length := by simp; omega
  generalize m.data.toList[k] = x
  revert hlen
  cases m.data.toList with
  | nil => simp
  | cons a l => intro; simp

/-- The oracle's move-to-front list `mtf` (256 indices into `usedBytes`) stands for the
specification's list `order` of bytes: its first `nInUse` entries, mapped through `usedBytes`. -/
def MtfRel (h : Header) (mtf : ByteArray) (order : List UInt8) : Prop :=
  mtf.size = 256 ∧
    (mtf.data.toList.take h.usedBytes.size).map (fun i => h.usedBytes[i.toNat]!) = order

theorem mtfRel_init (h : Header) (hu : h.usedBytes.size ≤ 256) :
    MtfRel h ⟨(Array.range 256).map Nat.toUInt8⟩ h.usedBytes.toList := by
  refine ⟨by simp [ByteArray.size], ?_⟩
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    have hi : i < h.usedBytes.size := by simpa using h2
    have hi' : i < 256 := by omega
    simp only [List.getElem_map, List.getElem_take, Array.toList_map, Array.toList_range,
      List.getElem_range, Array.getElem_toList]
    have : (i.toUInt8).toNat = i := by
      rw [Nat.toUInt8_eq, UInt8.toNat_ofNat_of_lt' (by change i < 256; omega)]
    rw [this, getElem!_pos h.usedBytes i hi]

theorem MtfRel.length {h : Header} {mtf : ByteArray} {order : List UInt8} (hr : MtfRel h mtf order)
    (hu : h.usedBytes.size ≤ 256) : order.length = h.usedBytes.size := by
  rw [← hr.2]
  simp [hr.1]
  omega

theorem MtfRel.getElem {h : Header} {mtf : ByteArray} {order : List UInt8}
    (hr : MtfRel h mtf order) (hu : h.usedBytes.size ≤ 256) (k : Nat) (hk : k < order.length) :
    order[k] = h.usedBytes[(mtf.get! k).toNat]! := by
  have hkm : k < mtf.size := by rw [hr.1]; have := hr.length hu; omega
  rw [get!_eq mtf k hkm]
  simp only [← hr.2, List.getElem_map, List.getElem_take]

theorem MtfRel.head {h : Header} {mtf : ByteArray} {order : List UInt8}
    (hr : MtfRel h mtf order) (hu : h.usedBytes.size ≤ 256) (hpos : 0 < h.usedBytes.size) :
    ∃ rest, order = h.usedBytes[(mtf.get! 0).toNat]! :: rest := by
  have hlen := hr.length hu
  cases order with
  | nil => simp at hlen; omega
  | cons a rest => exact ⟨rest, by rw [← hr.getElem hu 0 (by simp)]; rfl⟩

theorem map_eraseIdx {α β : Type} (f : α → β) (l : List α) (k : Nat) :
    (l.map f).eraseIdx k = (l.eraseIdx k).map f := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih => cases k <;> simp [ih]

theorem take_eraseIdx {α : Type} (l : List α) (n k : Nat) (h : k ≤ n) :
    (l.eraseIdx k).take n = (l.take (n + 1)).eraseIdx k := by
  induction l generalizing n k with
  | nil => simp
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ k =>
      cases n with
      | zero => omega
      | succ n => simp [ih n k (by omega)]

theorem MtfRel.move {h : Header} {mtf : ByteArray} {order : List UInt8}
    (hr : MtfRel h mtf order) (hu : h.usedBytes.size ≤ 256) (k : Nat) (hk : k < order.length) :
    h.usedBytes[(omoveToFront mtf k).1.toNat]! = order[k] ∧
      MtfRel h (omoveToFront mtf k).2 (order[k] :: order.eraseIdx k) := by
  have hlen := hr.length hu
  have hkm : k < mtf.size := by rw [hr.1]; omega
  have hok : order[k] = h.usedBytes[(mtf.data.toList[k]'(by simpa using hkm)).toNat]! := by
    rw [hr.getElem hu k hk, get!_eq mtf k hkm]
  refine ⟨by rw [moveToFront_fst mtf k hkm, hok], ?_, ?_⟩
  · have h2 := moveToFront_snd mtf k hkm
    have : (omoveToFront mtf k).2.data.toList.length = 256 := by
      rw [h2]; simp [List.length_eraseIdx, hr.1]; omega
    simpa using this
  · rw [moveToFront_snd mtf k hkm, hok]
    obtain ⟨n, hn⟩ : ∃ n, h.usedBytes.size = n + 1 := ⟨h.usedBytes.size - 1, by omega⟩
    have h2 := hr.2
    simp only [hn] at h2 ⊢
    rw [List.take_succ_cons, List.map_cons, ← h2, map_eraseIdx, take_eraseIdx _ _ _ (by omega)]

/-! ### The oracle's arrays -/

theorem pushRun_toList (tt : Array UInt32) (b : UInt32) (n : Nat) :
    (opushRun tt b n).toList = tt.toList ++ List.replicate n b := by
  induction n generalizing tt with
  | zero => rw [oraclePrivate% Bzip2.Oracle.Decompress.Symbols.pushRun.eq_1]; simp
  | succ n ih =>
    rw [oraclePrivate% Bzip2.Oracle.Decompress.Symbols.pushRun.eq_2, ih]
    simp [List.replicate_succ]

theorem unzOf_append (acc : List UInt8) (u : UInt8) (n : Nat) :
    (unzOf acc).modify u.toNat (· + n.toUInt32) = unzOf (acc ++ List.replicate n u) := by
  apply Array.ext
  · simp [unzOf]
  · intro i h1 h2
    have hi : i < 256 := by simpa [unzOf] using h2
    simp only [unzOf, Array.getElem_modify, Array.getElem_ofFn, List.count_append,
      List.count_replicate]
    by_cases hu : u.toNat = i
    · subst hu
      simp [Nat.toUInt32_eq, UInt32.ofNat_add]
    · have hu' : ¬ (u == UInt8.ofNat i) = true := by
        intro h
        apply hu
        rw [beq_iff_eq] at h
        rw [h, UInt8.toNat_ofNat_of_lt' (by change i < 256; omega)]
      simp [hu, hu']

theorem tt_append (acc xs : List UInt8) :
    (acc.map UInt8.toUInt32).toArray ++ (xs.map UInt8.toUInt32).toArray =
      ((acc ++ xs).map UInt8.toUInt32).toArray := by
  simp

/-! ### The specification's decoder, one symbol at a time -/

theorem decodeAux_run (L E : Nat) (order acc : List UInt8) (es N s : Nat) (ss : List Nat)
    (hs : s < 2) :
    decodeAux L E order acc es N (s :: ss) =
      if N ≥ runLimit then .error .dataError
      else decodeAux L E order acc (es + (s + 1) * N) (2 * N) ss := by
  have : s = RUNA ∨ s = RUNB := by simp only [RUNA, RUNB]; omega
  simp [decodeAux, this]

theorem decodeAux_eob (L E : Nat) (order acc : List UInt8) (N : Nat) (ss : List Nat)
    (hE : 2 ≤ E) : decodeAux L E order acc 0 N (E :: ss) = .ok acc := by
  have : ¬ (E = RUNA ∨ E = RUNB) := by simp only [RUNA, RUNB]; omega
  simp [decodeAux, this, flushRun, bind, Except.bind]

theorem decodeAux_mtf (L E : Nat) (order acc : List UInt8) (N s : Nat) (ss : List Nat)
    (hs2 : 2 ≤ s) (hsE : s ≠ E) (hs : s - 1 < order.length) :
    decodeAux L E order acc 0 N (s :: ss) =
      if L ≤ acc.length then .error .dataError
      else decodeAux L E (order[s - 1] :: order.eraseIdx (s - 1)) (acc ++ [order[s - 1]]) 0 1
        ss := by
  have : ¬ (s = RUNA ∨ s = RUNB) := by simp only [RUNA, RUNB]; omega
  simp [decodeAux, this, flushRun, hsE, hs, bind, Except.bind]

theorem decodeAux_flush (L E : Nat) (u : UInt8) (rest acc : List UInt8) (es N s : Nat)
    (ss : List Nat) (hs2 : 2 ≤ s) (hes : 0 < es) :
    decodeAux L E (u :: rest) acc es N (s :: ss) =
      if acc.length + es ≤ L then
        decodeAux L E (u :: rest) (acc ++ List.replicate es u) 0 1 (s :: ss)
      else .error .dataError := by
  have : ¬ (s = RUNA ∨ s = RUNB) := by simp only [RUNA, RUNB]; omega
  have hes' : es ≠ 0 := by omega
  by_cases hlim : acc.length + es ≤ L
  · simp [decodeAux, this, flushRun, hes', hlim, bind, Except.bind]
  · simp [decodeAux, this, flushRun, hes', hlim, bind, Except.bind]

theorem runLimit_le_iff (e : Nat) : runLimit ≤ 2 ^ e ↔ 21 ≤ e := by
  constructor
  · intro h
    by_contra hlt
    have : 2 ^ e < 2 ^ 21 := Nat.pow_lt_pow_right (by decide) (by omega)
    exact absurd h (by unfold runLimit; omega)
  · intro h
    exact Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) h)

/-! ### The RUNA/RUNB loop -/

/-- What the oracle's RUNA/RUNB loop `runLength`, from the run digit `sym` with place value
`2 ^ e` and the run `es` so far, does with the symbols `syms` that follow, `D` being the
specification's decoding of `sym :: syms`: it fails as `D` does, or reads past `syms`; or it ends
at a symbol `sym'` of `syms` that is not a digit, with the run `es'` that the specification has
there too (`∀ M, ...`), the cursor `c₁` being after `sym'`. -/
def RunOutcome (h : Header) (L E : Nat) (order acc : List UInt8) (c' : Cursor) (es e sym : Nat)
    (syms : List Nat) (r : Except Error (Nat × Nat × Cursor)) : Prop :=
  match r with
  | .error err =>
    (decodeAux L E order acc es (2 ^ e) (sym :: syms) = .error .dataError ∧
      ∃ msg, err = .data msg) ∨
    (decodeAux L E order acc es (2 ^ e) (sym :: syms) = .error .needMoreInput ∧
      ∀ e', nextSym h c' = .error e' → err = e')
  | .ok (es', sym', c₁) =>
    (∃ syms₁ syms' N, syms = syms₁ ++ sym' :: syms' ∧ Reads h c₁ syms' c' ∧ 2 ≤ sym' ∧
      0 < es' ∧ ∀ M, decodeAux L E order acc es (2 ^ e) (sym :: (syms₁ ++ M)) =
        decodeAux L E order acc es' N M) ∨
    (decodeAux L E order acc es (2 ^ e) (sym :: syms) = .error .needMoreInput ∧
      ∃ p, nextSym h c' = .ok p)

theorem runOutcome_of_needMore (h : Header) (L E : Nat) (order acc : List UInt8) (c' : Cursor)
    (es e sym : Nat) (syms : List Nat) (r : Except Error (Nat × Nat × Cursor))
    (hD : decodeAux L E order acc es (2 ^ e) (sym :: syms) = .error .needMoreInput)
    (hr : ∀ e', nextSym h c' = .error e' → r = .error e') :
    RunOutcome h L E order acc c' es e sym syms r := by
  unfold RunOutcome
  rcases r with err | ⟨es', sym', c₁⟩
  · exact Or.inr ⟨hD, fun e' he' => by simpa using hr e' he'⟩
  · refine Or.inr ⟨hD, ?_⟩
    rcases hn : nextSym h c' with err | p
    · exact absurd (hr err hn) (by simp)
    · exact ⟨p, rfl⟩

theorem runLength_outcome (h : Header) (L E : Nat) (order acc : List UInt8) (c' : Cursor) :
    ∀ (syms : List Nat) (c : Cursor) (sym es e : Nat), sym < 2 → Reads h c syms c' →
      RunOutcome h L E order acc c' es e sym syms (orunLength h c sym es e) := by
  intro syms
  induction syms with
  | nil =>
    intro c sym es e hsym hread
    simp only [Reads] at hread
    subst hread
    rw [oraclePrivate% Bzip2.Oracle.Decompress.Symbols.loop.runLength.eq_1]
    by_cases he : e ≥ 21
    · rw [ite_eq_left he]
      refine Or.inl ⟨?_, _, rfl⟩
      rw [decodeAux_run _ _ _ _ _ _ _ _ hsym, ite_eq_left ((runLimit_le_iff e).2 he)]
    · rw [ite_eq_right he]
      have hlt : ¬ 2 ^ e ≥ runLimit := by rw [ge_iff_le, runLimit_le_iff]; omega
      apply runOutcome_of_needMore
      · rw [decodeAux_run _ _ _ _ _ _ _ _ hsym, ite_eq_right hlt]
        rfl
      · intro e' he'
        simp [he']
  | cons s' syms' ih =>
    intro c sym es e hsym hread
    obtain ⟨c₁, hn, hread'⟩ := hread
    rw [oraclePrivate% Bzip2.Oracle.Decompress.Symbols.loop.runLength.eq_1]
    by_cases he : e ≥ 21
    · rw [ite_eq_left he]
      refine Or.inl ⟨?_, _, rfl⟩
      rw [decodeAux_run _ _ _ _ _ _ _ _ hsym, ite_eq_left ((runLimit_le_iff e).2 he)]
    rw [ite_eq_right he]
    have hlt : ¬ 2 ^ e ≥ runLimit := by rw [ge_iff_le, runLimit_le_iff]; omega
    have hstep : ∀ M, decodeAux L E order acc es (2 ^ e) (sym :: M) =
        decodeAux L E order acc (es + (sym + 1) * 2 ^ e) (2 ^ (e + 1)) M := by
      intro M
      rw [decodeAux_run _ _ _ _ _ _ _ _ hsym, ite_eq_right hlt, Nat.pow_succ, Nat.mul_comm _ 2]
    simp only [hn]
    by_cases hs' : s' < 2
    · rw [ite_eq_left hs']
      have ih' := ih c₁ s' (es + (sym + 1) * 2 ^ e) (e + 1) hs' hread'
      unfold RunOutcome at ih' ⊢
      split at ih'
      · rename_i err _
        rcases ih' with ⟨hD, hmsg⟩ | ⟨hD, herr⟩
        · exact Or.inl ⟨by rw [hstep]; exact hD, hmsg⟩
        · exact Or.inr ⟨by rw [hstep]; exact hD, herr⟩
      · rename_i es' sym' c₂ _
        rcases ih' with ⟨syms₁, syms'', N, hsyms, hread'', h2, hes, hM⟩ | ⟨hD, hp⟩
        · refine Or.inl ⟨s' :: syms₁, syms'', N, by rw [hsyms]; rfl, hread'', h2, hes, ?_⟩
          intro M
          rw [hstep, List.cons_append, hM]
        · exact Or.inr ⟨by rw [hstep]; exact hD, hp⟩
    · rw [ite_eq_right hs']
      refine Or.inl ⟨[], syms', 2 ^ (e + 1), rfl, hread', by omega, ?_, fun M => hstep M⟩
      have : 0 < (sym + 1) * 2 ^ e := Nat.mul_pos (by omega) (Nat.two_pow_pos e)
      omega

/-! ### The symbol loop -/

theorem tt_push (acc : List UInt8) (b : UInt8) :
    (acc.map UInt8.toUInt32).toArray.push b.toUInt32 =
      ((acc ++ [b]).map UInt8.toUInt32).toArray := by
  simp

theorem tt_pushRun (acc : List UInt8) (b : UInt8) (n : Nat) :
    opushRun (acc.map UInt8.toUInt32).toArray b.toUInt32 n =
      ((acc ++ List.replicate n b).map UInt8.toUInt32).toArray := by
  apply Array.ext'
  rw [pushRun_toList]
  simp [List.map_replicate]

theorem unzOf_push (acc : List UInt8) (b : UInt8) :
    (unzOf acc).modify b.toNat (· + 1) = unzOf (acc ++ [b]) := by
  have := unzOf_append acc b 1
  simpa using this

theorem dropLast_cons_append (a : Nat) (l : List Nat) (b : Nat) (m : List Nat) :
    (a :: (l ++ b :: m)).dropLast = a :: (l ++ (b :: m).dropLast) := by
  rw [List.dropLast_cons_of_ne_nil (by simp), List.dropLast_append_of_ne_nil (by simp)]

/-- `Symbols.loop` with the fuel it is given runs as the specification's `decodeAux` on the
symbols it reads, in the state where `tt`, `unzftab` and `mtf` stand for the block `acc` so far
and the list `order`. -/
theorem loop_agrees (h : Header) (halpha : h.alphaSize = h.usedBytes.size + 2)
    (hpos : 0 < h.usedBytes.size) (hu : h.usedBytes.size ≤ 256) (L : Nat) (fuel : Nat) :
    ∀ (c : Cursor) (sym : Nat) (acc : List UInt8) (mtf : ByteArray) (order : List UInt8)
      (syms : List Nat) (c' : Cursor),
      MtfRel h mtf order → acc.length ≤ L → L < acc.length + fuel →
      Reads h c syms c' → (∀ s ∈ sym :: syms, s < h.alphaSize) →
      decodeAux L (h.usedBytes.size + 1) order acc 0 1 (sym :: syms).dropLast =
        .error .needMoreInput →
      Agrees h (oloop h L c sym (acc.map UInt8.toUInt32).toArray (unzOf acc) mtf fuel)
        (decodeAux L (h.usedBytes.size + 1) order acc 0 1 (sym :: syms)) c' := by
  induction fuel with
  | zero => intro c sym acc mtf order syms c' _ h1 h2; omega
  | succ fuel ih =>
    intro c sym acc mtf order syms c' hrel hacc hfuel hread hlt hmin
    have hlen := hrel.length hu
    have hsym : sym < h.alphaSize := hlt sym (by simp)
    rw [oraclePrivate% Bzip2.Oracle.Decompress.Symbols.loop.eq_2]
    by_cases heob : sym + 1 = h.alphaSize
    · rw [ite_eq_left (by simpa using heob)]
      have hE : sym = h.usedBytes.size + 1 := by omega
      subst hE
      cases syms with
      | nil =>
        simp only [Reads] at hread
        subst hread
        rw [decodeAux_eob _ _ _ _ _ _ (by omega)]
        rfl
      | cons s' syms' =>
        rw [List.dropLast_cons_cons, decodeAux_eob _ _ _ _ _ _ (by omega)] at hmin
        exact absurd hmin (by simp)
    rw [ite_eq_right (by simpa using heob)]
    by_cases hrun : sym < 2
    · rw [ite_eq_left hrun]
      have hout := runLength_outcome h L (h.usedBytes.size + 1) order acc c' syms c sym 0 0 hrun
        hread
      revert hout
      rcases orunLength h c sym 0 0 with err | ⟨es', sym', c₁⟩
      · intro hout
        simp only [RunOutcome, Nat.pow_zero] at hout
        rcases hout with ⟨hD, msg, rfl⟩ | ⟨hD, herr⟩
        · unfold Agrees
          rw [hD]
          exact ⟨msg, rfl⟩
        · unfold Agrees
          rw [hD]
          intro e' he'
          rw [herr e' he']
      · intro hout
        simp only [RunOutcome, Nat.pow_zero] at hout
        rcases hout with ⟨syms₁, syms', N, rfl, hread', h2, hes, hM⟩ | ⟨hD, p, hp⟩
        · obtain ⟨rest, hord⟩ := hrel.head hu hpos
          have hlt' : ∀ s ∈ sym' :: syms', s < h.alphaSize :=
            fun s hs => hlt s (by simp_all)
          rw [hM, hord, decodeAux_flush _ _ _ _ _ _ _ _ _ h2 hes]
          simp only [List.size_toArray, List.length_map]
          by_cases hfit : acc.length + es' ≤ L
          · rw [ite_eq_right (by omega), ite_eq_left hfit, tt_pushRun, unzOf_append]
            refine ih c₁ sym' _ mtf (h.usedBytes[(mtf.get! 0).toNat]! :: rest) syms' c'
              (hord ▸ hrel) (by simp; omega) (by simp; omega) hread' hlt' ?_
            rw [dropLast_cons_append, hM] at hmin
            cases syms' with
            | nil => rfl
            | cons s'' syms'' =>
              rw [List.dropLast_cons_cons, hord, decodeAux_flush _ _ _ _ _ _ _ _ _ h2 hes,
                ite_eq_left hfit] at hmin
              rw [List.dropLast_cons_cons]
              exact hmin
          · rw [ite_eq_left (by omega), ite_eq_right hfit]
            exact ⟨_, rfl⟩
        · unfold Agrees
          rw [hD]
          intro e' he'
          rw [hp] at he'
          exact absurd he' (by simp)
    · rw [ite_eq_right hrun]
      have hk : sym - 1 < order.length := by omega
      rw [decodeAux_mtf _ _ _ _ _ _ _ (by omega) (by omega) hk]
      simp only [List.size_toArray, List.length_map, ge_iff_le]
      by_cases hfull : L ≤ acc.length
      · rw [ite_eq_left hfull, ite_eq_left hfull]
        exact ⟨_, rfl⟩
      rw [ite_eq_right hfull, ite_eq_right hfull]
      obtain ⟨hb, hrel'⟩ := hrel.move hu (sym - 1) hk
      revert hb hrel'
      rcases omoveToFront mtf (sym - 1) with ⟨i, mtf'⟩
      intro hb hrel'
      simp only at hb hrel' ⊢
      rw [hb]
      cases syms with
      | nil =>
        simp only [Reads] at hread
        subst hread
        intro e he
        simp [he]
      | cons s' syms' =>
        obtain ⟨c₁, hn, hread'⟩ := hread
        simp only [hn]
        rw [tt_push, unzOf_push]
        refine ih c₁ s' _ mtf' _ syms' c' hrel' (by simp; omega) (by simp; omega) hread'
          (fun s hs => hlt s (by simp_all)) ?_
        rw [List.dropLast_cons_cons, decodeAux_mtf _ _ _ _ _ _ _ (by omega) (by omega) hk,
          ite_eq_right hfull] at hmin
        exact hmin

theorem unzOf_nil : unzOf [] = Array.replicate 256 0 := by
  apply Array.ext
  · simp [unzOf]
  · intro i h1 h2
    simp [unzOf]

/-- The oracle's `Symbols.decode` agrees with the specification's `MtfRle2.decode` on the
symbols it reads: `syms` are the symbols read from the start, up to and including the first at
which the specification no longer needs more input, if there is one. -/
theorem decode_agrees (level : Nat) (h : Header) (reader : BitReader) (syms : List Nat)
    (c' : Cursor) (hlevel : 1 ≤ level ∧ level ≤ 9) (hpos : 0 < h.usedBytes.size)
    (hu : h.usedBytes.size ≤ 256) (halpha : h.alphaSize = h.usedBytes.size + 2)
    (hread : Reads h { reader, groupsUsed := 0, groupPos := 0 } syms c')
    (hlt : ∀ s ∈ syms, s < h.alphaSize)
    (hmin : Spec.MtfRle2.decode level h.usedBytes.toList syms.dropLast = .error .needMoreInput) :
    Agrees h (Oracle.Decompress.Symbols.decode level h reader)
      (Spec.MtfRle2.decode level h.usedBytes.toList syms) c' := by
  have hne : h.usedBytes.toList ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    simp only [Array.length_toList, List.length_nil] at this
    omega
  unfold Spec.MtfRle2.decode at hmin ⊢
  rw [ite_eq_right hne] at hmin ⊢
  unfold Oracle.Decompress.Symbols.decode
  rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
  simp only [Array.length_toList] at hmin ⊢
  cases syms with
  | nil =>
    simp only [Reads] at hread
    subst hread
    intro e he
    simp [he]
  | cons sym rest =>
    obtain ⟨c₁, hn, hread'⟩ := hread
    simp only [hn]
    have hloop := loop_agrees h halpha hpos hu (100000 * level) (100000 * level + 1) c₁ sym []
      ⟨(Array.range 256).map Nat.toUInt8⟩ h.usedBytes.toList rest c' (mtfRel_init h hu)
      (by simp) (by simp) hread' hlt hmin
    rw [unzOf_nil] at hloop
    exact hloop

end Bzip2.Proofs.Rle.Symbols
