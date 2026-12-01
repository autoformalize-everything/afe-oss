import Bzip2.Spec.Bwt
import Bzip2.Oracle.Decompress.Block
import Mathlib.Data.List.Rotate
import Mathlib.Data.Fintype.EquivFin

/-!
# The BWT inverse walk

The decoder checks `origPtr` against the block length (`decompress.c:497-498`), builds the
inverse links (`decompress.c:565-570`), then starts at the link of `origPtr`
(`decompress.c:572`). This module relates the non-randomised `BZ_GET_FAST` step to the spec's
walk, provided the table has the specified low bytes and links. The table is represented by
the decoder's `Array UInt32`; the spec uses a list of bytes.

The spec's slots are a stable byte sort, and its inverse links permute the rows. The link loop
is correct when started with true cumulative counts and clear upper bits. Connecting the
decoder's `cftab` computation to those counts and the forward prefix-doubling sort remain.
The single-byte
inverse table is handled directly. Every constant-byte block has the spec's round-trip property.
Independently, every nonempty block has at least one valid original row in the spec's sorted
rotations.
-/

namespace Bzip2.Proofs.Bwt

open Bzip2

/-- A decoder table whose low byte is the BWT last column and whose high bits are the
specified inverse links at every in-range row. -/
def TableMatches (L : List UInt8) (tt : Array UInt32) : Prop :=
  tt.size = L.length ∧ ∀ i, i < L.length →
    (tt[i]! &&& 0xff).toUInt8 = L.getD i 0 ∧
      (tt[i]! >>> 8).toNat = Spec.Bwt.next L i

/-- The low byte of a decoder table entry. -/
def lowByte (x : UInt32) : UInt8 := (x &&& 0xff).toUInt8

private theorem lowByte_toUInt32 (x : UInt8) : lowByte x.toUInt32 = x := by
  suffices hmask : x &&& 255 = x by
    simpa [lowByte, UInt32.toUInt8_and] using hmask
  apply UInt8.toBitVec_inj.mp
  change x.toBitVec &&& (255#8) = x.toBitVec
  exact BitVec.and_allOnes

/-- Two decoder tables have the same length and low bytes at every index. -/
private def LowBytesEqual (raw cur : Array UInt32) : Prop :=
  cur.size = raw.size ∧
    ∀ (j : Nat), (cur[j]?).map lowByte = (raw[j]?).map lowByte

private theorem lowByte_or_shift (x y : UInt32) :
    lowByte (x ||| (y <<< 8)) = lowByte x := by
  have hs : (y <<< 8).toUInt8 = 0 := by
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp [UInt32.toBitVec_toUInt8]
  simp [lowByte, UInt32.toUInt8_and, UInt32.toUInt8_or, hs]

private theorem lowBytesEqual_modify (raw cur : Array UInt32) (idx : Nat) (y : UInt32)
    (h : LowBytesEqual raw cur) :
    LowBytesEqual raw (cur.modify idx (· ||| (y <<< 8))) := by
  constructor
  · simpa only [Array.size_modify] using h.1
  intro j
  rw [Array.getElem?_modify]
  by_cases hij : idx = j
  · subst idx
    simp only [↓reduceIte, Option.map_map]
    simpa only [Function.comp_def, lowByte_or_shift, Option.map_id] using h.2 j
  · simp only [hij, ↓reduceIte]
    exact h.2 j

/-- One iteration of the decoder's link construction (`decompress.c:565-570`). -/
private def linkStep (i : Nat) (s : Array UInt32 × Array Nat) :
    Array UInt32 × Array Nat :=
  let uc := (s.1[i]! &&& 0xff).toNat
  (s.1.modify s.2[uc]! (· ||| (i.toUInt32 <<< 8)), s.2.modify uc (· + 1))

private theorem linkStep_lowBytesEqual (raw : Array UInt32) (i : Nat)
    (s : Array UInt32 × Array Nat) (h : LowBytesEqual raw s.1) :
    LowBytesEqual raw (linkStep i s).1 := by
  exact lowBytesEqual_modify raw s.1 _ _ h

private theorem linkLoop_lowBytesEqual (raw : Array UInt32) (l : List Nat)
    (s : Array UInt32 × Array Nat) (h : LowBytesEqual raw s.1) :
    LowBytesEqual raw ((forIn l s fun i s => pure (ForInStep.yield (linkStep i s)) :
      Id (Array UInt32 × Array Nat)).1) := by
  induction l generalizing s with
  | nil => simpa
  | cons i l ih =>
    simpa [List.forIn_cons] using ih (linkStep i s) (linkStep_lowBytesEqual raw i s h)

private theorem links_lowBytesEqual (raw : Array UInt32) (c : Array Nat) :
    LowBytesEqual raw (Oracle.Decompress.Block.links raw c) := by
  unfold Oracle.Decompress.Block.links
  simp only [Id.run_bind, Id.run_pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  apply linkLoop_lowBytesEqual raw _ (raw, c)
  exact ⟨rfl, by intro k; rfl⟩

/-- Building the decoder's inverse links preserves the table size. -/
theorem links_size (raw : Array UInt32) (c : Array Nat) :
    (Oracle.Decompress.Block.links raw c).size = raw.size :=
  (links_lowBytesEqual raw c).1

/-- Building the decoder's inverse links preserves every byte of the BWT last column.
The C update also writes only above the low byte (`decompress.c:565-570`). -/
theorem links_low_byte (raw : Array UInt32) (c : Array Nat) (j : Nat) :
    ((Oracle.Decompress.Block.links raw c)[j]?).map lowByte =
      (raw[j]?).map lowByte :=
  (links_lowBytesEqual raw c).2 j

/-- At an in-range row, link construction leaves the last-column byte unchanged. -/
theorem links_low_byte_get (raw : Array UInt32) (c : Array Nat) (j : Nat)
    (hj : j < raw.size) :
    lowByte ((Oracle.Decompress.Block.links raw c)[j]!) = lowByte (raw[j]!) := by
  have hl : j < (Oracle.Decompress.Block.links raw c).size := by
    simpa only [links_size] using hj
  have h := links_low_byte raw c j
  rw [Array.getElem?_eq_some_getElem! _ _ hl,
    Array.getElem?_eq_some_getElem! _ _ hj] at h
  exact Option.some.inj (by simpa only [Option.map_some] using h)

/-- The non-randomised BWT walk, using the oracle's `Walk.next` step without RLE1. -/
def inverseWalk (tt : Array UInt32) : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, t =>
    let (b, w) := Oracle.Decompress.Block.Walk.next tt false
      { tPos := t, used := 0, rand := Oracle.Decompress.Block.Rand.init }
    b :: inverseWalk tt k w.tPos

/-- The inverse walk emits one byte per step, even if the table is malformed. -/
theorem inverseWalk_length (tt : Array UInt32) (k t : Nat) :
    (inverseWalk tt k t).length = k := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => simp [inverseWalk, ih]

private theorem next_lt (L : List UInt8) (hL : 0 < L.length) (i : Nat) :
    Spec.Bwt.next L i < L.length := by
  unfold Spec.Bwt.next
  cases hf : (List.range L.length).find? (fun j => Spec.Bwt.slot L j == i) with
  | none => simpa [hf] using hL
  | some j =>
    have hm : j ∈ List.range L.length := List.mem_of_find?_eq_some hf
    simpa only [hf, Option.getD_some, List.mem_range] using hm

/-- A table with the spec's bytes and links gives the spec's walk at any valid start row. -/
theorem decode_eq_spec (L : List UInt8) (tt : Array UInt32) (k t : Nat)
    (hL : 0 < L.length) (hm : TableMatches L tt) (ht : t < L.length) :
    inverseWalk tt k t = Spec.Bwt.walk L k t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    obtain ⟨hb, hn⟩ := hm.2 t ht
    simp only [inverseWalk, Spec.Bwt.walk, Oracle.Decompress.Block.Walk.next,
      Bool.false_eq_true, ↓reduceIte]
    rw [hb, hn]
    exact congrArg (List.cons (L.getD t 0))
      (ih (Spec.Bwt.next L t) (next_lt L hL t))

/-- At a valid `origPtr`, the oracle's non-randomised inverse walk agrees with the spec's
decoder when `links` has the spec's bytes and links. -/
theorem decode_bwt (L : List UInt8) (p : Nat) (raw : Array UInt32) (c : Array Nat)
    (hp : Spec.Bwt.ValidInput L p)
    (hm : TableMatches L (Oracle.Decompress.Block.links raw c)) :
    inverseWalk (Oracle.Decompress.Block.links raw c) L.length
      (((Oracle.Decompress.Block.links raw c)[p]! >>> 8).toNat) =
        Spec.Bwt.decodeBwt L p := by
  have hL : 0 < L.length := Nat.lt_of_le_of_lt (Nat.zero_le p) hp
  have hn := (hm.2 p hp).2
  rw [hn]
  exact decode_eq_spec L (Oracle.Decompress.Block.links raw c) L.length
    (Spec.Bwt.next L p) hL hm
    (next_lt L hL p)

/-- The low-byte premise for decoding can be checked on the raw table, before links are built. -/
theorem decode_bwt_of_high_links (L : List UInt8) (p : Nat) (raw : Array UInt32)
    (c : Array Nat) (hp : Spec.Bwt.ValidInput L p)
    (hsize : raw.size = L.length)
    (hbytes : ∀ i, i < L.length → lowByte (raw[i]!) = L.getD i 0)
    (hnext : ∀ i, i < L.length →
      ((Oracle.Decompress.Block.links raw c)[i]! >>> 8).toNat = Spec.Bwt.next L i) :
    inverseWalk (Oracle.Decompress.Block.links raw c) L.length
      (((Oracle.Decompress.Block.links raw c)[p]! >>> 8).toNat) =
        Spec.Bwt.decodeBwt L p := by
  apply decode_bwt L p raw c hp
  constructor
  · simpa only [links_size] using hsize
  · intro i hi
    constructor
    · change lowByte ((Oracle.Decompress.Block.links raw c)[i]!) = L.getD i 0
      rw [links_low_byte_get raw c i (by rw [hsize]; exact hi)]
      exact hbytes i hi
    · exact hnext i hi

/-- The last-column bytes stored in an undecorated decoder table. -/
def rawLastColumn (raw : Array UInt32) : List UInt8 :=
  raw.toList.map lowByte

/-- Link construction preserves the entire last column, not just each individual byte. -/
theorem rawLastColumn_links (raw : Array UInt32) (c : Array Nat) :
    rawLastColumn (Oracle.Decompress.Block.links raw c) = rawLastColumn raw := by
  apply List.ext_getElem?
  intro i
  simp only [rawLastColumn, List.getElem?_map, Array.getElem?_toList]
  exact links_low_byte raw c i

/-- The BWT inverse before randomisation, RLE1 and CRC checking. A bad `origPtr` is rejected
at the same range check as the decoder (`decompress.c:497-498`); the table is then linked and
walked as in `decompress.c:565-572`. -/
def inverseChecked (raw : Array UInt32) (c : Array Nat) (p : Nat) :
    Except Unit (List UInt8) :=
  if p < raw.size then
    let tt := Oracle.Decompress.Block.links raw c
    .ok (inverseWalk tt raw.size ((tt[p]! >>> 8).toNat))
  else .error ()

/-- The pure inverse accepts exactly the in-range original pointers. -/
theorem inverseChecked_isOk_iff (raw : Array UInt32) (c : Array Nat) (p : Nat) :
    (inverseChecked raw c p).isOk = true ↔
      Spec.Bwt.ValidInput (rawLastColumn raw) p := by
  unfold inverseChecked
  split_ifs with hp <;>
    simp_all [Except.isOk, Except.toBool, Spec.Bwt.ValidInput, rawLastColumn]

/-- A rejected original pointer produces the range error. -/
theorem inverseChecked_invalid (raw : Array UInt32) (c : Array Nat) (p : Nat)
    (hp : ¬ Spec.Bwt.ValidInput (rawLastColumn raw) p) :
    inverseChecked raw c p = .error () := by
  have hp' : ¬ p < raw.size := by
    simpa [Spec.Bwt.ValidInput, rawLastColumn] using hp
  simp only [inverseChecked, hp', ↓reduceIte]

/-- For a linked table with the specified high bits, the pure inverse returns the spec's
inverse on every accepted original pointer. -/
theorem inverseChecked_eq_spec (raw : Array UInt32) (c : Array Nat) (p : Nat)
    (hp : Spec.Bwt.ValidInput (rawLastColumn raw) p)
    (hm : TableMatches (rawLastColumn raw) (Oracle.Decompress.Block.links raw c)) :
    inverseChecked raw c p = .ok (Spec.Bwt.decodeBwt (rawLastColumn raw) p) := by
  have hs : raw.size = (rawLastColumn raw).length := by
    simp [rawLastColumn]
  have hp' : p < raw.size := by simpa [Spec.Bwt.ValidInput, hs] using hp
  simp only [inverseChecked, hp', ↓reduceIte]
  rw [hs]
  exact congrArg Except.ok (decode_bwt (rawLastColumn raw) p raw c hp hm)

/-- The decoder's link construction supplies the table size and every low byte. The sole
remaining table condition is the high-bit inverse permutation. -/
theorem links_tableMatches_iff (raw : Array UInt32) (c : Array Nat) :
    TableMatches (rawLastColumn raw) (Oracle.Decompress.Block.links raw c) ↔
      ∀ i, i < raw.size →
        ((Oracle.Decompress.Block.links raw c)[i]! >>> 8).toNat =
          Spec.Bwt.next (rawLastColumn raw) i := by
  constructor
  · intro hm i hi
    exact (hm.2 i (by simpa [rawLastColumn] using hi)).2
  · intro hn
    constructor
    · simp [rawLastColumn, links_size]
    · intro i hi
      have hi' : i < raw.size := by simpa [rawLastColumn] using hi
      constructor
      · change lowByte ((Oracle.Decompress.Block.links raw c)[i]!) =
          (rawLastColumn raw).getD i 0
        rw [links_low_byte_get raw c i hi']
        simp [rawLastColumn, hi']
      · exact hn i hi'

/-- High-bit correctness alone suffices for the checked inverse to agree with the spec. -/
theorem inverseChecked_eq_spec_of_high_links (raw : Array UInt32) (c : Array Nat)
    (p : Nat) (hp : Spec.Bwt.ValidInput (rawLastColumn raw) p)
    (hn : ∀ i, i < raw.size →
      ((Oracle.Decompress.Block.links raw c)[i]! >>> 8).toNat =
        Spec.Bwt.next (rawLastColumn raw) i) :
    inverseChecked raw c p = .ok (Spec.Bwt.decodeBwt (rawLastColumn raw) p) := by
  exact inverseChecked_eq_spec raw c p hp ((links_tableMatches_iff raw c).2 hn)

/-- Every accepted pure inverse produces one byte for each entry of the raw table. -/
theorem inverseChecked_ok_length (raw : Array UInt32) (c : Array Nat) (p : Nat)
    (out : List UInt8) (h : inverseChecked raw c p = .ok out) :
    out.length = raw.size := by
  unfold inverseChecked at h
  split_ifs at h with hp
  · cases h
    exact inverseWalk_length _ _ _

private theorem array_modify_id {α : Type} (a : Array α) (i : Nat) :
    a.modify i (fun x => x) = a := by
  apply Array.ext
  · simp
  · intro j hj hj'
    rw [Array.getElem_modify]
    split_ifs <;> rfl

/-- The one-entry inverse table is unchanged by link construction: its index is zero, so
the high-bit update in `decompress.c:565-570` writes zero. -/
theorem links_singleton (x : UInt8) (c : Array Nat) :
    Oracle.Decompress.Block.links #[x.toUInt32] c = #[x.toUInt32] := by
  simp [Oracle.Decompress.Block.links, array_modify_id]

/-- The checked oracle inverse recovers a one-byte block for any initial count table. -/
theorem inverseChecked_singleton (x : UInt8) (c : Array Nat) :
    inverseChecked #[x.toUInt32] c 0 = .ok [x] := by
  have hx : x.toNat >>> 8 = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    have h := x.toNat_lt
    omega
  suffices hmask : x &&& 255 = x by
    simpa [inverseChecked, inverseWalk, Oracle.Decompress.Block.Walk.next,
      links_singleton, hx] using hmask
  apply UInt8.toBitVec_inj.mp
  change x.toBitVec &&& (255#8) = x.toBitVec
  exact BitVec.and_allOnes

/-- The oracle rejects an out-of-range `origPtr` before constructing the inverse table
(`decompress.c:497-498`). -/
theorem output_invalid_origPtr (h : Oracle.Decompress.Header.Header)
    (b : Oracle.Decompress.Symbols.Block) (hp : b.tt.size ≤ h.origPtr) :
    Oracle.Decompress.Block.output h b =
      .error (.data "Block: origPtr not below nblock") := by
  simp [Oracle.Decompress.Block.output, hp]
  rfl

/-- An empty last column is rejected by the oracle's `origPtr` check. -/
theorem output_empty (h : Oracle.Decompress.Header.Header)
    (b : Oracle.Decompress.Symbols.Block) (hb : b.tt.isEmpty) :
    Oracle.Decompress.Block.output h b =
      .error (.data "Block: origPtr not below nblock") := by
  apply output_invalid_origPtr
  have h0 : b.tt.size = 0 := Array.isEmpty_iff_size_eq_zero.mp hb
  omega

/-- The specification's inverse is correct for a one-byte block. -/
theorem inverse_singleton (x : UInt8) :
    Spec.Bwt.IsOrigPtr [x] 0 ∧
      Spec.Bwt.decodeBwt (Spec.Bwt.bwt [x]) 0 = [x] := by
  simp [Spec.Bwt.IsOrigPtr, Spec.Bwt.decodeBwt, Spec.Bwt.walk, Spec.Bwt.next,
    Spec.Bwt.slot, Spec.Bwt.cftab, Spec.Bwt.bwt, Spec.Bwt.sortedRotations,
    Spec.Bwt.rotation, List.rotate]

/-- On a one-byte block, the checked oracle inverse equals the spec's inverse without any
table-link premise. -/
theorem inverseChecked_singleton_eq_spec (x : UInt8) (c : Array Nat) :
    inverseChecked #[x.toUInt32] c 0 =
      .ok (Spec.Bwt.decodeBwt (rawLastColumn #[x.toUInt32]) 0) := by
  rw [inverseChecked_singleton]
  have hr : rawLastColumn #[x.toUInt32] = [x] := by
    simp [rawLastColumn, lowByte_toUInt32]
  rw [hr]
  have hb : Spec.Bwt.bwt [x] = [x] := by
    simp [Spec.Bwt.bwt, Spec.Bwt.sortedRotations, Spec.Bwt.rotation]
  have hs := (inverse_singleton x).2
  rw [hb] at hs
  exact congrArg Except.ok hs.symm

/-- The spec's last column has one byte for each rotation. -/
theorem bwt_length (b : List UInt8) : (Spec.Bwt.bwt b).length = b.length := by
  simp [Spec.Bwt.bwt, Spec.Bwt.sortedRotations]

/-- Every last-column index fills a row inside the table. This is the bound needed by the
link update (`decompress.c:565-570`). -/
theorem slot_lt (L : List UInt8) (i : Nat) (hi : i < L.length) :
    Spec.Bwt.slot L i < L.length := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero =>
      simp only [Spec.Bwt.slot, Spec.Bwt.cftab, List.getD_cons_zero,
        List.take_zero, List.filter_nil, List.length_nil, Nat.add_zero]
      have h : ((a :: l).filter (· < a)).length < (a :: l).length := by
        simpa using Nat.lt_succ_of_le
          (List.length_filter_le (fun x : UInt8 => decide (x < a)) l)
      exact h
    | succ i =>
      have hi' : i < l.length := by simpa using hi
      have h := ih i hi'
      simp only [Spec.Bwt.slot, Spec.Bwt.cftab] at h ⊢
      simp only [List.getD_cons_succ, List.take_succ_cons, List.filter_cons,
        List.length_cons] at *
      split_ifs with hlt heq
      · have heq' : a = l.getD i 0 := by simpa using heq
        subst a
        simp at hlt
      · simp only [List.length_cons]
        omega
      · simp only [List.length_cons]
        omega
      · omega

private theorem cftab_add_count_le (L : List UInt8) (a b : UInt8) (hab : a < b) :
    Spec.Bwt.cftab L a + L.count a ≤ Spec.Bwt.cftab L b := by
  induction L with
  | nil => simp [Spec.Bwt.cftab]
  | cons x xs ih =>
    have h := ih
    simp only [Spec.Bwt.cftab, List.filter_cons, List.count_cons] at *
    by_cases hxa : x < a
    · have hxb : x < b := UInt8.lt_iff_toNat_lt.mpr
        (Nat.lt_trans (UInt8.lt_iff_toNat_lt.mp hxa) (UInt8.lt_iff_toNat_lt.mp hab))
      have hne : x ≠ a := by
        intro he
        subst x
        simp at hxa
      simp [hxa, hxb, hne] at *
      omega
    · by_cases hxe : x = a
      · subst x
        simp [hab] at *
        omega
      · by_cases hxb : x < b
        · simp [hxa, hxe, hxb] at *
          omega
        · simp [hxa, hxe, hxb] at *
          omega

private theorem slot_lt_of_byte_lt (L : List UInt8) (i j : Nat) (hi : i < L.length)
    (hbyte : L.getD i 0 < L.getD j 0) :
    Spec.Bwt.slot L i < Spec.Bwt.slot L j := by
  have hp : (L.take i).count (L.getD i 0) < L.count (L.getD i 0) := by
    simpa [List.getD, hi] using
      (List.count_getElem_take_lt_count (xs := L) (i := i))
  have hc := cftab_add_count_le L (L.getD i 0) (L.getD j 0) hbyte
  simp only [Spec.Bwt.slot]
  rw [← List.count_eq_length_filter, ← List.count_eq_length_filter]
  omega

private theorem slot_strict_same_byte (L : List UInt8) (i j : Nat) (hi : i < L.length)
    (hij : i < j) (heq : L.getD i 0 = L.getD j 0) :
    Spec.Bwt.slot L i < Spec.Bwt.slot L j := by
  have hcount : (L.take i).count (L.getD i 0) <
      (L.take j).count (L.getD i 0) := by
    have hsucc : (L.take (i + 1)).count (L.getD i 0) =
        (L.take i).count (L.getD i 0) + 1 := by
      simpa [List.getD, hi] using (List.count_getElem_take_succ (xs := L) (i := i))
    have hmono : (L.take (i + 1)).count (L.getD i 0) ≤
        (L.take j).count (L.getD i 0) :=
      (List.take_sublist_take_left (Nat.succ_le_iff.mpr hij)).count_le _
    omega
  unfold Spec.Bwt.slot
  rw [← heq]
  rw [← List.count_eq_length_filter, ← List.count_eq_length_filter]
  omega

/-- Distinct positions in the last column occupy distinct slots in the linked table. -/
theorem slot_injective (L : List UInt8) (i j : Nat) (hi : i < L.length)
    (hj : j < L.length) (hslot : Spec.Bwt.slot L i = Spec.Bwt.slot L j) : i = j := by
  by_contra hne
  have horder : i < j ∨ j < i := by omega
  rcases lt_trichotomy (L.getD i 0).toNat (L.getD j 0).toNat with hlt | heq | hgt
  · have h := slot_lt_of_byte_lt L i j hi (UInt8.lt_iff_toNat_lt.mpr hlt)
    omega
  · have heq' : L.getD i 0 = L.getD j 0 := UInt8.toNat_inj.mp heq
    rcases horder with hij | hji
    · have h := slot_strict_same_byte L i j hi hij heq'
      omega
    · have h := slot_strict_same_byte L j i hj hji heq'.symm
      omega
  · have h := slot_lt_of_byte_lt L j i hj (UInt8.lt_iff_toNat_lt.mpr hgt)
    omega

/-- Looking up the row occupied by a last-column position gives that position back. -/
theorem next_slot (L : List UInt8) (i : Nat) (hi : i < L.length) :
    Spec.Bwt.next L (Spec.Bwt.slot L i) = i := by
  unfold Spec.Bwt.next
  have hf : (List.range L.length).find?
      (fun j => Spec.Bwt.slot L j == Spec.Bwt.slot L i) = some i := by
    apply List.find?_eq_some_iff_getElem.mpr
    constructor
    · simp
    · refine ⟨i, by simpa using hi, ?_, ?_⟩
      · simp
      · intro j hj
        have hj' : j < L.length := by omega
        have hne : Spec.Bwt.slot L j ≠ Spec.Bwt.slot L i := by
          intro heq
          have hji := slot_injective L j i hj' hi heq
          omega
        simp [hne]
  simp [hf]

/-- Every row in the linked table is filled by one last-column position. -/
theorem slot_surjective (L : List UInt8) (r : Nat) (hr : r < L.length) :
    ∃ i, i < L.length ∧ Spec.Bwt.slot L i = r := by
  let f : Fin L.length → Fin L.length := fun i =>
    ⟨Spec.Bwt.slot L i.val, slot_lt L i.val i.isLt⟩
  have hinj : Function.Injective f := by
    intro i j h
    apply Fin.ext
    exact slot_injective L i.val j.val i.isLt j.isLt (congrArg Fin.val h)
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hinj ⟨r, hr⟩
  exact ⟨i.val, i.isLt, congrArg Fin.val hi⟩

/-- The spec's `next` and `slot` maps are inverses on valid rows. -/
theorem slot_next (L : List UInt8) (r : Nat) (hr : r < L.length) :
    Spec.Bwt.slot L (Spec.Bwt.next L r) = r := by
  obtain ⟨i, hi, hs⟩ := slot_surjective L r hr
  rw [← hs, next_slot L i hi]

/-- The decoder's table places bytes in unsigned order and preserves the order of equal
bytes. This is the stable counting sort used in `decompress.c:565-570`. -/
theorem slot_lt_slot_iff (L : List UInt8) (i j : Nat)
    (hi : i < L.length) (hj : j < L.length) :
    Spec.Bwt.slot L i < Spec.Bwt.slot L j ↔
      L.getD i 0 < L.getD j 0 ∨
        (L.getD i 0 = L.getD j 0 ∧ i < j) := by
  constructor
  · intro h
    rcases lt_trichotomy (L.getD i 0).toNat (L.getD j 0).toNat with hlt | heq | hgt
    · exact Or.inl (UInt8.lt_iff_toNat_lt.mpr hlt)
    · right
      have hbyte : L.getD i 0 = L.getD j 0 := UInt8.toNat_inj.mp heq
      refine ⟨hbyte, ?_⟩
      by_contra hnot
      have hji : j ≤ i := by omega
      rcases eq_or_lt_of_le hji with heqij | hltji
      · subst i
        omega
      · have h' := slot_strict_same_byte L j i hj hltji hbyte.symm
        omega
    · have h' := slot_lt_of_byte_lt L j i hj (UInt8.lt_iff_toNat_lt.mpr hgt)
      omega
  · rintro (hbyte | ⟨hbyte, hij⟩)
    · exact slot_lt_of_byte_lt L i j hi hbyte
    · exact slot_strict_same_byte L i j hi hij hbyte

/-- The inverse-link map permutes all valid rows of the last column. -/
theorem next_injective (L : List UInt8) (r s : Nat)
    (hr : r < L.length) (hs : s < L.length)
    (h : Spec.Bwt.next L r = Spec.Bwt.next L s) : r = s := by
  calc
    r = Spec.Bwt.slot L (Spec.Bwt.next L r) := (slot_next L r hr).symm
    _ = Spec.Bwt.slot L (Spec.Bwt.next L s) := by rw [h]
    _ = s := slot_next L s hs

/-- Every valid last-column index is reached by an inverse link. -/
theorem next_surjective (L : List UInt8) (i : Nat) (hi : i < L.length) :
    ∃ r, r < L.length ∧ Spec.Bwt.next L r = i := by
  exact ⟨Spec.Bwt.slot L i, slot_lt L i hi, next_slot L i hi⟩

/-- The `next` array lists last-column indices in stable byte order, as the decoder's
counting sort does in `decompress.c:565-570`. -/
theorem next_lt_next_iff (L : List UInt8) (r s : Nat)
    (hr : r < L.length) (hs : s < L.length) :
    r < s ↔
      L.getD (Spec.Bwt.next L r) 0 < L.getD (Spec.Bwt.next L s) 0 ∨
        (L.getD (Spec.Bwt.next L r) 0 = L.getD (Spec.Bwt.next L s) 0 ∧
          Spec.Bwt.next L r < Spec.Bwt.next L s) := by
  have hir := next_lt L (by omega) r
  have his := next_lt L (by omega) s
  simpa only [slot_next L r hr, slot_next L s hs] using
    slot_lt_slot_iff L (Spec.Bwt.next L r) (Spec.Bwt.next L s) hir his

/-- The decoder's cursor for byte `b` after processing the first `i` last-column entries. -/
def countAt (L : List UInt8) (i : Nat) (b : UInt8) : Nat :=
  Spec.Bwt.cftab L b + (L.take i).count b

/-- The cursor for the current byte is exactly the row filled by that byte. -/
theorem countAt_current (L : List UInt8) (i : Nat) :
    countAt L i (L.getD i 0) = Spec.Bwt.slot L i := by
  simp only [countAt, Spec.Bwt.slot, List.count_eq_length_filter]

/-- Each processed byte advances its cursor once, and leaves every other cursor in place.
This is the count update in `decompress.c:565-570`. -/
theorem countAt_succ (L : List UInt8) (i : Nat) (hi : i < L.length) (b : UInt8) :
    countAt L (i + 1) b =
      countAt L i b + if L.getD i 0 == b then 1 else 0 := by
  simp only [countAt, List.take_add_one]
  have hget : L[i]?.toList = [L.getD i 0] := by
    simp [List.getD, hi]
  rw [hget, List.count_append]
  simp [List.count_cons, List.count_nil]
  omega

private theorem maskedByteNat (x : UInt32) :
    (x &&& 0xff).toNat = (lowByte x).toNat := by
  simp only [lowByte, UInt32.toNat_toUInt8, UInt32.toNat_and]
  have h : (255 : UInt32).toNat = 255 := by decide
  rw [h]
  have hm (y : Nat) : y &&& 255 = y % 256 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod y 8
  rw [hm]
  omega

private theorem lowBytesEqual_get (raw cur : Array UInt32) (i : Nat)
    (h : LowBytesEqual raw cur) (hi : i < raw.size) :
    lowByte (cur[i]!) = lowByte (raw[i]!) := by
  have hi' : i < cur.size := by simpa [h.1] using hi
  have heq := h.2 i
  rw [Array.getElem?_eq_some_getElem! _ _ hi',
    Array.getElem?_eq_some_getElem! _ _ hi] at heq
  exact Option.some.inj (by simpa only [Option.map_some] using heq)

/-- One oracle link iteration advances exactly the spec's byte cursor. -/
private theorem linkStep_countAt (raw cur : Array UInt32) (c : Array Nat) (i : Nat)
    (hi : i < raw.size) (hbytes : LowBytesEqual raw cur) (hcsize : c.size = 257)
    (hc : ∀ b : UInt8, c[b.toNat]! = countAt (rawLastColumn raw) i b)
    (b : UInt8) :
    (linkStep i (cur, c)).2[b.toNat]! =
      countAt (rawLastColumn raw) (i + 1) b := by
  have huc : (cur[i]! &&& 0xff).toNat =
      ((rawLastColumn raw).getD i 0).toNat := by
    rw [maskedByteNat, lowBytesEqual_get raw cur i hbytes hi]
    simp [rawLastColumn, hi]
  have hb : b.toNat < c.size := by have := b.toNat_lt; omega
  have hiL : i < (rawLastColumn raw).length := by simpa [rawLastColumn] using hi
  simp only [linkStep]
  have hm : (c.modify ((cur[i]! &&& 0xff).toNat) (· + 1))[b.toNat]! =
      if (cur[i]! &&& 0xff).toNat = b.toNat then c[b.toNat]! + 1
      else c[b.toNat]! := by
    simp [getElem!_pos, hb, Array.getElem_modify]
  rw [hm, hc b, countAt_succ (rawLastColumn raw) i hiL b, huc]
  by_cases heq : (rawLastColumn raw)[i]?.getD 0 = b
  · simp [heq]
  · have hne : ((rawLastColumn raw)[i]?.getD 0).toNat ≠ b.toNat := by
      intro h
      exact heq (UInt8.toNat_inj.mp h)
    simp [heq, hne]

/-- The low bytes and count cursors after `i` oracle link iterations. -/
private def CursorMatches (raw : Array UInt32) (i : Nat)
    (s : Array UInt32 × Array Nat) : Prop :=
  LowBytesEqual raw s.1 ∧ s.2.size = 257 ∧
    ∀ b : UInt8, s.2[b.toNat]! = countAt (rawLastColumn raw) i b

private theorem cursorMatches_step (raw : Array UInt32) (i : Nat)
    (s : Array UInt32 × Array Nat) (hi : i < raw.size)
    (h : CursorMatches raw i s) :
    CursorMatches raw (i + 1) (linkStep i s) := by
  refine ⟨linkStep_lowBytesEqual raw i s h.1, ?_, ?_⟩
  · simp [linkStep, h.2.1]
  · exact linkStep_countAt raw s.1 s.2 i hi h.1 h.2.1 h.2.2

/-- The cursor invariant holds throughout an oracle link loop over a consecutive range. -/
private theorem linkLoop_cursor (raw : Array UInt32) (i n : Nat)
    (s : Array UInt32 × Array Nat) (hbound : i + n ≤ raw.size)
    (h : CursorMatches raw i s) :
    CursorMatches raw (i + n)
      (forIn (List.range' i n) s fun j t => pure (ForInStep.yield (linkStep j t)) :
        Id (Array UInt32 × Array Nat)) := by
  induction n generalizing i s with
  | zero =>
    change CursorMatches raw i s
    exact h
  | succ n ih =>
    have hi : i < raw.size := by omega
    have hbound' : (i + 1) + n ≤ raw.size := by omega
    have h' := ih (i + 1) (linkStep i s) hbound'
      (cursorMatches_step raw i s hi h)
    have heq : (i + 1) + n = i + (n + 1) := by omega
    rw [heq] at h'
    simpa [List.range'_succ, List.forIn_cons] using h'

/-- The oracle's complete link loop ends with the spec's count cursors, provided its initial
count table holds the spec's cumulative counts. The high-bit table invariant is separate. -/
private theorem linkLoop_full_cursor (raw : Array UInt32) (c : Array Nat)
    (hcsize : c.size = 257)
    (hc : ∀ b : UInt8, c[b.toNat]! = Spec.Bwt.cftab (rawLastColumn raw) b) :
    CursorMatches raw raw.size
      (forIn (List.range raw.size) (raw, c)
        fun j t => pure (ForInStep.yield (linkStep j t)) :
          Id (Array UInt32 × Array Nat)) := by
  rw [List.range_eq_range']
  have hinit : CursorMatches raw 0 (raw, c) :=
    ⟨⟨rfl, by intro j; rfl⟩, hcsize, by simpa [countAt] using hc⟩
  simpa only [Nat.zero_add] using
    linkLoop_cursor raw 0 raw.size (raw, c) (by omega) hinit

/-- A link update writes an index below `2 ^ 24` into an entry's initially zero upper bits. -/
private theorem highByte_or_shift (x : UInt32) (i : Nat)
    (hx : (x >>> 8).toNat = 0) (hi : i < 2 ^ 24) :
    ((x ||| (i.toUInt32 <<< 8)) >>> 8).toNat = i := by
  have hs : (i.toUInt32 <<< 8).toNat = i * 256 := by
    simp only [UInt32.toNat_shiftLeft, Nat.toUInt32_eq]
    have h8 : (8 : UInt32).toNat % 32 = 8 := by decide
    rw [h8, Nat.shiftLeft_eq, UInt32.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (show i < 2 ^ 32 by omega)]
    have hm : i * 2 ^ 8 < 2 ^ 32 := by omega
    simp [Nat.mod_eq_of_lt hm]
  simp only [UInt32.toNat_shiftRight, UInt32.toNat_or]
  have h8 : (8 : UInt32).toNat % 32 = 8 := by decide
  rw [h8, Nat.shiftRight_or_distrib, hs]
  have hx' : x.toNat >>> 8 = 0 := by
    simpa [UInt32.toNat_shiftRight, h8] using hx
  rw [hx']
  simp [Nat.shiftRight_eq_div_pow]

/-- The upper bits already written at processed slots, and still zero at later slots. -/
private def HighState (raw cur : Array UInt32) (i : Nat) : Prop :=
  (∀ k, k < i → (cur[Spec.Bwt.slot (rawLastColumn raw) k]! >>> 8).toNat = k) ∧
  (∀ k, i ≤ k → k < raw.size →
    (cur[Spec.Bwt.slot (rawLastColumn raw) k]! >>> 8).toNat = 0)

private theorem high_modify_at (cur : Array UInt32) (r i : Nat) (hr : r < cur.size) :
    ((cur.modify r (· ||| (i.toUInt32 <<< 8)))[r]! >>> 8).toNat =
      ((cur[r]! ||| (i.toUInt32 <<< 8)) >>> 8).toNat := by
  simp [getElem!_pos, hr, Array.getElem_modify]

private theorem high_modify_ne (cur : Array UInt32) (r s i : Nat)
    (hne : r ≠ s) :
    ((cur.modify r (· ||| (i.toUInt32 <<< 8)))[s]! >>> 8).toNat =
      (cur[s]! >>> 8).toNat := by
  by_cases hs : s < cur.size
  · simp [getElem!_pos, hs, Array.getElem_modify, hne]
  · simp [getElem!_neg, hs, Array.size_modify]

private theorem highState_step (raw : Array UInt32) (i : Nat)
    (s : Array UInt32 × Array Nat) (hi : i < raw.size)
    (hc : CursorMatches raw i s) (hh : HighState raw s.1 i)
    (hbound : raw.size < 2 ^ 24) :
    HighState raw (linkStep i s).1 (i + 1) := by
  let L := rawLastColumn raw
  have hiL : i < L.length := by simpa [L, rawLastColumn] using hi
  have huc : (s.1[i]! &&& 0xff).toNat = (L.getD i 0).toNat := by
    rw [maskedByteNat, lowBytesEqual_get raw s.1 i hc.1 hi]
    simp [L, rawLastColumn, hi]
  have hidx : s.2[(s.1[i]! &&& 0xff).toNat]! = Spec.Bwt.slot L i := by
    rw [huc, hc.2.2 (L.getD i 0), countAt_current]
  have hslot : Spec.Bwt.slot L i < s.1.size := by
    rw [hc.1.1]
    simpa [L, rawLastColumn] using slot_lt L i hiL
  have hzero : (s.1[Spec.Bwt.slot L i]! >>> 8).toNat = 0 :=
    hh.2 i (by omega) hi
  constructor
  · intro k hk
    by_cases hki : k = i
    · subst k
      change ((s.1.modify s.2[(s.1[i]! &&& 0xff).toNat]!
        (· ||| (i.toUInt32 <<< 8)))[Spec.Bwt.slot L i]! >>> 8).toNat = i
      rw [hidx, high_modify_at s.1 (Spec.Bwt.slot L i) i hslot]
      exact highByte_or_shift _ i hzero (by omega)
    · have hk' : k < i := by omega
      have hki' : k < L.length := by omega
      have hne : Spec.Bwt.slot L i ≠ Spec.Bwt.slot L k := by
        intro heq
        exact hki (slot_injective L k i hki' hiL heq.symm)
      change ((s.1.modify s.2[(s.1[i]! &&& 0xff).toNat]!
        (· ||| (i.toUInt32 <<< 8)))[Spec.Bwt.slot L k]! >>> 8).toNat = k
      rw [hidx, high_modify_ne s.1 (Spec.Bwt.slot L i) (Spec.Bwt.slot L k) i hne]
      exact hh.1 k hk'
  · intro k hk hkraw
    have hkL : k < L.length := by simpa [L, rawLastColumn] using hkraw
    have hne : Spec.Bwt.slot L i ≠ Spec.Bwt.slot L k := by
      intro heq
      have h := slot_injective L i k hiL hkL heq
      omega
    change ((s.1.modify s.2[(s.1[i]! &&& 0xff).toNat]!
      (· ||| (i.toUInt32 <<< 8)))[Spec.Bwt.slot L k]! >>> 8).toNat = 0
    rw [hidx, high_modify_ne s.1 (Spec.Bwt.slot L i) (Spec.Bwt.slot L k) i hne]
    exact hh.2 k (by omega) hkraw

/-- Both the count cursor and the upper-link invariant after consecutive link iterations. -/
private def LinkState (raw : Array UInt32) (i : Nat)
    (s : Array UInt32 × Array Nat) : Prop :=
  CursorMatches raw i s ∧ HighState raw s.1 i

private theorem linkLoop_state (raw : Array UInt32) (i n : Nat)
    (s : Array UInt32 × Array Nat) (hbound : i + n ≤ raw.size)
    (hsize : raw.size < 2 ^ 24) (h : LinkState raw i s) :
    LinkState raw (i + n)
      (forIn (List.range' i n) s fun j t => pure (ForInStep.yield (linkStep j t)) :
        Id (Array UInt32 × Array Nat)) := by
  induction n generalizing i s with
  | zero =>
    change LinkState raw i s
    exact h
  | succ n ih =>
    have hi : i < raw.size := by omega
    have hbound' : (i + 1) + n ≤ raw.size := by omega
    have hstep : LinkState raw (i + 1) (linkStep i s) :=
      ⟨cursorMatches_step raw i s hi h.1,
        highState_step raw i s hi h.1 h.2 hsize⟩
    have h' := ih (i + 1) (linkStep i s) hbound' hstep
    have heq : (i + 1) + n = i + (n + 1) := by omega
    rw [heq] at h'
    simpa [List.range'_succ, List.forIn_cons] using h'

/-- With true cumulative counts and clear upper bits, the C link loop produces every
inverse link of the spec. The decoder's block cap is at most 900000
(`decompress.c:206-209`, `decompress.c:358`, `decompress.c:410-427`). -/
theorem links_high_bits (raw : Array UInt32) (c : Array Nat)
    (hsize : raw.size < 2 ^ 24)
    (hraw : ∀ j, j < raw.size → (raw[j]! >>> 8).toNat = 0)
    (hcsize : c.size = 257)
    (hc : ∀ b : UInt8, c[b.toNat]! = Spec.Bwt.cftab (rawLastColumn raw) b)
    (r : Nat) (hr : r < raw.size) :
    ((Oracle.Decompress.Block.links raw c)[r]! >>> 8).toNat =
      Spec.Bwt.next (rawLastColumn raw) r := by
  have hinit : LinkState raw 0 (raw, c) := by
    constructor
    · exact ⟨⟨rfl, by intro j; rfl⟩, hcsize, by simpa [countAt] using hc⟩
    · constructor
      · intro k hk
        omega
      · intro k _ hk
        apply hraw
        simpa [rawLastColumn] using
          slot_lt (rawLastColumn raw) k (by simpa [rawLastColumn] using hk)
  have hfull := linkLoop_state raw 0 raw.size (raw, c) (by omega) hsize hinit
  simp only [Nat.zero_add] at hfull
  have hslot := slot_next (rawLastColumn raw) r
    (by simpa [rawLastColumn] using hr)
  have hnext : Spec.Bwt.next (rawLastColumn raw) r < raw.size := by
    simpa [rawLastColumn] using next_lt (rawLastColumn raw) (by
      simp [rawLastColumn]; omega) r
  have h := hfull.2.1 (Spec.Bwt.next (rawLastColumn raw) r) hnext
  rw [hslot] at h
  have heq : Oracle.Decompress.Block.links raw c =
      (forIn (List.range' 0 raw.size) (raw, c)
        fun j t => pure (ForInStep.yield (linkStep j t)) :
          Id (Array UInt32 × Array Nat)).1 := by
    unfold Oracle.Decompress.Block.links
    simp only [Id.run_bind, Id.run_pure]
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    dsimp only [Id.run]
    simp [linkStep]
  rw [heq]
  exact h

/-- Valid decoder inputs give a table with the spec's bytes and inverse links. -/
theorem links_tableMatches (raw : Array UInt32) (c : Array Nat)
    (hsize : raw.size < 2 ^ 24)
    (hraw : ∀ j, j < raw.size → (raw[j]! >>> 8).toNat = 0)
    (hcsize : c.size = 257)
    (hc : ∀ b : UInt8, c[b.toNat]! = Spec.Bwt.cftab (rawLastColumn raw) b) :
    TableMatches (rawLastColumn raw) (Oracle.Decompress.Block.links raw c) := by
  apply (links_tableMatches_iff raw c).2
  exact links_high_bits raw c hsize hraw hcsize hc

/-- The checked inverse agrees with the spec on valid raw bytes and cumulative counts. -/
theorem inverseChecked_eq_spec_counts (raw : Array UInt32) (c : Array Nat) (p : Nat)
    (hsize : raw.size < 2 ^ 24)
    (hraw : ∀ j, j < raw.size → (raw[j]! >>> 8).toNat = 0)
    (hcsize : c.size = 257)
    (hc : ∀ b : UInt8, c[b.toNat]! = Spec.Bwt.cftab (rawLastColumn raw) b)
    (hp : Spec.Bwt.ValidInput (rawLastColumn raw) p) :
    inverseChecked raw c p = .ok (Spec.Bwt.decodeBwt (rawLastColumn raw) p) := by
  exact inverseChecked_eq_spec raw c p hp
    (links_tableMatches raw c hsize hraw hcsize hc)

/-- A pointer to the original rotation passes the decoder's range check. -/
theorem origPtr_valid (b : List UInt8) (p : Nat) (hp : Spec.Bwt.IsOrigPtr b p) :
    Spec.Bwt.ValidInput (Spec.Bwt.bwt b) p := by
  simpa only [Spec.Bwt.ValidInput, bwt_length] using hp.1

/-- Every nonempty block occurs among its sorted rotations, at a valid original row. -/
theorem exists_origPtr (b : List UInt8) (hb : 0 < b.length) :
    ∃ p, Spec.Bwt.IsOrigPtr b p := by
  have hm : b ∈ Spec.Bwt.sortedRotations b := by
    unfold Spec.Bwt.sortedRotations
    rw [List.mem_insertionSort, List.mem_map]
    exact ⟨0, List.mem_range.mpr hb, by simp [Spec.Bwt.rotation]⟩
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hm
  obtain ⟨hbound, _⟩ := List.getElem?_eq_some_iff.mp hp
  refine ⟨p, ?_, hp⟩
  simpa [Spec.Bwt.sortedRotations] using hbound

/-- The spec's forward transform of a nonempty block forms a valid BWT pair. -/
theorem bwt_isBwtPair (b : List UInt8) (hb : 0 < b.length) :
    ∃ p, Spec.Bwt.IsBwtPair (Spec.Bwt.bwt b) p := by
  obtain ⟨p, hp⟩ := exists_origPtr b hb
  exact ⟨p, b, rfl, hp⟩

/-- Correctness of the spec's inverse also makes that inverse unique. -/
theorem inverse_unique_of_correct (hc : Spec.Bwt.InverseCorrect) :
    Spec.Bwt.InverseUnique := by
  intro L p b b' hb hb'
  obtain ⟨hL, hp⟩ := hb
  obtain ⟨hL', hp'⟩ := hb'
  have h₁ := (hc b p hp).2
  have h₂ := (hc b' p hp').2
  rw [hL] at h₁
  rw [hL'] at h₂
  exact h₁.symm.trans h₂

private theorem sorted_rotations_replicate (x : UInt8) (n : Nat) :
    Spec.Bwt.sortedRotations (List.replicate n x) =
      List.replicate n (List.replicate n x) := by
  unfold Spec.Bwt.sortedRotations
  simp only [List.length_replicate]
  have hr : (List.range n).map (Spec.Bwt.rotation (List.replicate n x)) =
      List.replicate n (List.replicate n x) := by
    apply List.eq_replicate_iff.mpr
    constructor
    · simp
    · intro y hy
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
      exact List.rotate_replicate x n i
  rw [hr]
  apply List.eq_replicate_iff.mpr
  constructor
  · simp
  · intro y hy
    exact List.eq_of_mem_replicate
      ((List.perm_insertionSort (r := Spec.Bwt.le)
        (List.replicate n (List.replicate n x))).mem_iff.mp hy)

/-- The forward specification transforms a nonempty constant-byte block to itself. -/
theorem bwt_replicate (x : UInt8) (n : Nat) (hn : 0 < n) :
    Spec.Bwt.bwt (List.replicate n x) = List.replicate n x := by
  have h : (List.replicate n x).getLastD 0 = x := by
    rw [List.getLastD_eq_getLast?, List.getLast?_replicate]
    simp [Nat.ne_of_gt hn]
  rw [Spec.Bwt.bwt, sorted_rotations_replicate, List.map_replicate, h]

/-- Every row is a valid original pointer for a constant-byte block. -/
theorem origPtr_replicate (x : UInt8) (n p : Nat) (hp : p < n) :
    Spec.Bwt.IsOrigPtr (List.replicate n x) p := by
  simp [Spec.Bwt.IsOrigPtr, sorted_rotations_replicate, hp]

private theorem walk_replicate (x : UInt8) (n k t : Nat) (hn : 0 < n) (ht : t < n) :
    Spec.Bwt.walk (List.replicate n x) k t = List.replicate k x := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    have hb : (List.replicate n x).getD t 0 = x := by
      simp [List.getD, ht]
    have ht' : Spec.Bwt.next (List.replicate n x) t < n := by
      simpa using next_lt (List.replicate n x) (by simpa using hn) t
    simp only [Spec.Bwt.walk, List.replicate_succ, hb]
    exact congrArg (List.cons x) (ih _ ht')

/-- The spec's inverse recovers a nonempty constant-byte block from any pointer. -/
theorem inverse_replicate (x : UInt8) (n p : Nat) (hn : 0 < n) :
    Spec.Bwt.decodeBwt (Spec.Bwt.bwt (List.replicate n x)) p =
      List.replicate n x := by
  rw [bwt_replicate x n hn]
  unfold Spec.Bwt.decodeBwt
  simpa using walk_replicate x n n
    (Spec.Bwt.next (List.replicate n x) p) hn
    (by simpa using next_lt (List.replicate n x) (by simpa using hn) p)

/-- Every nonempty constant-byte block satisfies the spec's forward/inverse identity. -/
theorem inverse_correct_replicate (x : UInt8) (n p : Nat)
    (hp : Spec.Bwt.IsOrigPtr (List.replicate n x) p) :
    Spec.Bwt.ValidInput (Spec.Bwt.bwt (List.replicate n x)) p ∧
      Spec.Bwt.decodeBwt (Spec.Bwt.bwt (List.replicate n x)) p =
        List.replicate n x := by
  exact ⟨origPtr_valid _ _ hp, inverse_replicate x n p
    (by simpa using Nat.lt_of_le_of_lt (Nat.zero_le p) hp.1)⟩

end Bzip2.Proofs.Bwt
