import Bzip2.Proofs.Compress.Writer
import Bzip2.Proofs.Compress.Parse
import Bzip2.Proofs.Huffman.Loops
import Bzip2.Proofs.Rle.MtfEncode

/-!
# The symbol map: written by the oracle, read by the specification

`Stream.writeMap` writes the 16 group flags and then the 16 flags of each flagged group
(`compress.c:494-515`: the flags of a group are computed at `compress.c:497-501`, the group flags
written at `compress.c:504-505` and the flags of the flagged groups at `compress.c:507-511`).
`Spec.Format.readMap` reads them back (`decompress.c:266-283`) as the list of used bytes in
increasing order (`makeMaps_d`, `decompress.c:27-36`), `MtfEncode.usedOf inUse`. `mapBits` is
the list of bits written, `writes_writeMap` says that the oracle writes exactly those, and
`reads_readMap` that the specification reads them back and leaves the bits after them.

Edge cases. The reader rejects a map without a used byte (`nInUse = 0`,
`decompress.c:283`), so `reads_readMap` asks for `usedOf inUse ≠ []`: the compressor writes only
nonempty blocks (`compress.c:630`), and the bytes of a block are in use (`bzlib.c:223`,
`bzlib.c:238`, `bzlib.c:268`). A flagged group whose flags are all zero, which the reader accepts
(it reads the flags of a flagged group and checks only the whole map, `decompress.c:276-283`),
never occurs here: a group is flagged exactly when one of its bytes is in use
(`compress.c:497-501`).
`inUse` is an array of any size: reading `inUse[k]!` past its end gives `false`, in `mapBits` as in
the writer, so the statements need no hypothesis on the size (the compressor's has 256,
`bzlib_private.h:237`).
-/

namespace Bzip2.Proofs.Compress.Map

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Spec.Format Bzip2.Proofs.Compress.Writer
  Bzip2.Proofs.Compress.Parse Bzip2.Proofs.Huffman.Loops Bzip2.Proofs.Rle

/-- Whether group `i` (bytes `16 * i .. 16 * i + 15`) has a byte in use. -/
def groupUsed (inUse : Array Bool) (i : Nat) : Bool :=
  (List.range 16).any fun j => inUse[i * 16 + j]!

/-- The bits of the map: the 16 group flags, then for each flagged group its 16 flags. -/
def mapBits (inUse : Array Bool) : List Bool :=
  (List.range 16).map (groupUsed inUse) ++
    (List.range 16).flatMap fun i =>
      if groupUsed inUse i then (List.range 16).map fun j => inUse[i * 16 + j]! else []

/-! ### The oracle writes `mapBits` -/

private theorem foldl_or_eq_any {α : Type} (p : α → Bool) (l : List α) (b : Bool) :
    l.foldl (fun b a => b || p a) b = (b || l.any p) := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih => simp [ih, Bool.or_assoc]

/-- `writeMap` as two folds over the 16 groups: the group flags, then the flags of the flagged
groups. -/
private theorem writeMap_eq (w : BitWriter) (inUse : Array Bool) :
    Compress.Stream.writeMap w inUse =
      (List.range 16).foldl (fun w i => if groupUsed inUse i then
          (List.range 16).foldl (fun w j => w.writeBit inUse[i * 16 + j]!) w else w)
        ((List.range 16).foldl (fun w i => w.writeBit (groupUsed inUse i)) w) := by
  unfold Compress.Stream.writeMap
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one, List.forIn_pure_yield_eq_foldl, pure_bind,
    ite_pure_yield, ← List.range_eq_range', foldl_or_eq_any, Bool.false_or, groupUsed]
  rfl

/-- The oracle's `writeMap` appends the bits of the map (`compress.c:494-515`). -/
theorem writes_writeMap (inUse : Array Bool) :
    Writes (fun w => Compress.Stream.writeMap w inUse) (mapBits inUse) := by
  have h1 : Writes (fun w => (List.range 16).foldl (fun w i => w.writeBit (groupUsed inUse i)) w)
      ((List.range 16).flatMap fun i => [groupUsed inUse i]) :=
    writes_foldl (List.range 16) (fun i w => w.writeBit (groupUsed inUse i))
      (fun i => [groupUsed inUse i]) (fun i _ => writes_writeBit _)
  have h2 : Writes (fun w => (List.range 16).foldl (fun w i => if groupUsed inUse i then
          (List.range 16).foldl (fun w j => w.writeBit inUse[i * 16 + j]!) w else w) w)
      ((List.range 16).flatMap fun i =>
        if groupUsed inUse i then (List.range 16).map fun j => inUse[i * 16 + j]! else []) := by
    refine writes_foldl (List.range 16) (fun i w => if groupUsed inUse i then
          (List.range 16).foldl (fun w j => w.writeBit inUse[i * 16 + j]!) w else w) _ ?_
    intro i _
    by_cases hi : groupUsed inUse i = true
    · simp only [hi]
      have e : (List.range 16).map (fun j => inUse[i * 16 + j]!) =
          (List.range 16).flatMap fun j => [inUse[i * 16 + j]!] := List.map_eq_flatMap
      rw [e]
      exact writes_foldl (List.range 16) (fun j w => w.writeBit inUse[i * 16 + j]!)
        (fun j => [inUse[i * 16 + j]!]) (fun j _ => writes_writeBit _)
    · simp only [hi, Bool.false_eq_true, ite_false]
      exact Writes.nil
  have h := h1.comp h2
  have e : (List.range 16).map (groupUsed inUse) =
      (List.range 16).flatMap fun i => [groupUsed inUse i] := List.map_eq_flatMap
  rw [funext (writeMap_eq · inUse)]
  unfold mapBits
  rw [e]
  exact h

/-! ### The specification reads `mapBits` -/

/-- The bits that follow the group flags for group `i`: its 16 flags if it is flagged, else
none (`compress.c:507-511`). -/
private def groupBits (inUse : Array Bool) (i : Nat) : List Bool :=
  if groupUsed inUse i then (List.range 16).map fun j => inUse[i * 16 + j]! else []

/-- The bytes `readMap` takes from group `i` (`decompress.c:276-281`). -/
private def groupBytes (inUse : Array Bool) (i : Nat) : List UInt8 :=
  if groupUsed inUse i then
    ((List.range 16).map fun j =>
      if inUse[i * 16 + j]! then [UInt8.ofNat (16 * i + j)] else []).flatten
  else []

/-- The bytes `0 .. 16 * n - 1` are the bytes of the groups `0 .. n - 1`, in order. -/
private theorem range_mul_16 (n : Nat) : List.range (16 * n) =
    (List.range n).flatMap fun i => (List.range 16).map fun j => 16 * i + j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : List.range (n + 1) = List.range n ++ [n] := List.range_succ
    rw [Nat.mul_succ, List.range_add, ih, hs, List.flatMap_append]
    simp

private theorem flatten_map_ite {α β : Type} (l : List α) (c : α → Bool) (x : α → β) :
    (l.map fun a => if c a = true then [x a] else []).flatten = (l.filter c).map x := by
  induction l with
  | nil => rfl
  | cons a l ih => cases hc : c a <;> simp [hc, ih]

/-- The used bytes of group `i`, whether or not the group is flagged: a group without a flag has
no byte in use. -/
private theorem group_eq (inUse : Array Bool) (i : Nat) :
    (((List.range 16).map fun j => 16 * i + j).filter fun k => inUse[k]!).map UInt8.ofNat =
      groupBytes inUse i := by
  unfold groupBytes
  by_cases hg : groupUsed inUse i = true
  · simp only [hg, ↓reduceIte]
    rw [flatten_map_ite, List.filter_map, List.map_map, Nat.mul_comm 16 i]
    rfl
  · simp only [hg, Bool.false_eq_true, ↓reduceIte]
    have hg' : groupUsed inUse i = false := by simpa using hg
    unfold groupUsed at hg'
    rw [List.any_eq_false] at hg'
    simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff, List.mem_map, List.mem_range]
    rintro k ⟨j, hj, rfl⟩
    have := hg' j (List.mem_range.2 hj)
    rw [Nat.mul_comm 16 i]
    simpa using this

/-- The bytes `readMap` collects, group by group, are the used bytes in increasing order. -/
private theorem usedOf_eq (inUse : Array Bool) :
    MtfEncode.usedOf inUse = ((List.range 16).map (groupBytes inUse)).flatten := by
  unfold MtfEncode.usedOf
  rw [show List.range 256 = List.range (16 * 16) from rfl, range_mul_16, List.filter_flatMap,
    List.map_flatMap, ← List.flatMap_def]
  refine List.flatMap_congr ?_
  intro i _
  exact group_eq inUse i

private theorem getElem!_map_range (f : Nat → Bool) (i : Nat) (hi : i < 16) :
    ((List.range 16).map f)[i]! = f i := by
  rw [getElem!_pos _ i (by simpa using hi)]
  simp

/-- The specification's `readMap` reads the bits of the map and gives the used bytes, leaving
the bits after them, when some byte is in use. -/
theorem reads_readMap (inUse : Array Bool) (hne : MtfEncode.usedOf inUse ≠ [])
    (rest : List Bool) :
    Reads readMap (mapBits inUse ++ rest) (MtfEncode.usedOf inUse) rest := by
  have hmapBits : mapBits inUse ++ rest =
      ((List.range 16).flatMap fun i => [groupUsed inUse i]) ++
        (((List.range 16).flatMap (groupBits inUse)) ++ rest) := by
    unfold mapBits
    rw [← List.map_eq_flatMap, List.append_assoc]
    rfl
  have hflags : Reads ((List.range 16).mapM fun _ => readBit)
      (((List.range 16).flatMap fun i => [groupUsed inUse i]) ++
        (((List.range 16).flatMap (groupBits inUse)) ++ rest))
      ((List.range 16).map (groupUsed inUse))
      (((List.range 16).flatMap (groupBits inUse)) ++ rest) :=
    reads_mapM (fun _ => readBit) (fun i => [groupUsed inUse i]) (groupUsed inUse) (List.range 16)
      (fun x _ r => reads_readBit (groupUsed inUse x) r) _
  rw [hmapBits]
  unfold readMap
  refine Reads.bind hflags ?_
  refine Reads.bind (a := (List.range 16).map (groupBytes inUse)) (s' := rest) ?_ ?_
  · refine reads_mapM _ (groupBits inUse) (groupBytes inUse) (List.range 16) ?_ rest
    intro i hi r
    have hi' : i < 16 := List.mem_range.1 hi
    rw [getElem!_map_range _ i hi']
    by_cases hg : groupUsed inUse i = true
    · have hbits : groupBits inUse i = (List.range 16).flatMap fun j => [inUse[i * 16 + j]!] := by
        rw [← List.map_eq_flatMap]
        exact ite_eq_left hg
      rw [ite_eq_left hg, hbits]
      have hbs := reads_mapM (fun j => (do
          let present ← readBit
          pure (if present = true then [UInt8.ofNat (16 * i + j)] else []) : Parser (List UInt8)))
        (fun j => [inUse[i * 16 + j]!])
        (fun j => if inUse[i * 16 + j]! = true then [UInt8.ofNat (16 * i + j)] else [])
        (List.range 16) (fun j _ r' => Reads.bind (reads_readBit _ r') (Reads.pure _ _)) r
      exact Reads.bind hbs (by
        unfold groupBytes
        rw [ite_eq_left hg]
        exact Reads.pure _ _)
    · have hbits : groupBits inUse i = [] := ite_eq_right hg
      have hbytes : groupBytes inUse i = [] := ite_eq_right hg
      rw [ite_eq_right hg, hbits, hbytes]
      exact Reads.pure _ _
  · rw [usedOf_eq] at hne ⊢
    refine Reads.bind (a := ()) (s' := rest) (reads_require _ ?_ _ _) (Reads.pure _ _)
    cases h : ((List.range 16).map (groupBytes inUse)).flatten with
    | nil => exact absurd h hne
    | cons x xs => rfl

end Bzip2.Proofs.Compress.Map
