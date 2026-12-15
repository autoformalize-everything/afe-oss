module

public import ProofLib
public import ProofLib.ABI.V2
public import fn.BZ2_hbCreateDecodeTables.Bytes

/-!
# The Oracle's loops as folds

`Bzip2.Oracle.Decompress.Huffman.createDecodeTables` is written with `for` loops over ranges
(`Id.run do`). Here each loop is a `List.foldl` over `List.range'`, started from any state, so that
the machine-code proof (`Proof.lean`) can follow the loops one iteration at a time and stop in the
middle of one. `Oracle.lean` proves that the Oracle is these folds started from its initial values.

* `permStep`/`permInner`/`permOuter`: `huffman.c:181-183` (`perm`, `pp`);
* `countStep`/`countFold`: `huffman.c:186` (`base[length[i] + 1]++`);
* `prefixFold`: `huffman.c:188`;
* `limitStep`/`limitFold`: `huffman.c:193-197` (`limit`, `vec`);
* `baseStep`/`baseFold`: `huffman.c:198-199`.
-/

public section

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.BZ2_hbCreateDecodeTables

/-- `huffman.c:183` for length `i` and symbol `j`. -/
@[expose] def permStep (L : Array UInt8) (i : Nat) (s : Array Nat × Nat) (j : Nat) : Array Nat × Nat :=
  if (L[j]!.toNat == i) = true then (s.1.setIfInBounds s.2 j, s.2 + 1) else s

/-- `huffman.c:182-183`: the symbols `j ..< j + r` for length `i`. -/
@[expose] def permInner (L : Array UInt8) (i j r : Nat) (s : Array Nat × Nat) : Array Nat × Nat :=
  (List.range' j r).foldl (permStep L i) s

/-- `huffman.c:181-183`: the lengths `i ..< i + r`, all `L.size` symbols each. -/
@[expose] def permOuter (L : Array UInt8) (i r : Nat) (s : Array Nat × Nat) : Array Nat × Nat :=
  (List.range' i r).foldl (fun s i => permInner L i 0 L.size s) s

/-- `huffman.c:186` for symbol `i`. -/
@[expose] def countStep (L : Array UInt8) (b : Array Int) (i : Nat) : Array Int :=
  b.modify (L[i]!.toNat + 1) (· + 1)

/-- `huffman.c:186`: the symbols `j ..< j + r`. -/
@[expose] def countFold (L : Array UInt8) (j r : Nat) (b : Array Int) : Array Int :=
  (List.range' j r).foldl (countStep L) b

/-- `huffman.c:188`: `base[i] += base[i-1]` for `i = 1 .. 22`. -/
@[expose] def prefixFold (b : Array Int) : Array Int :=
  (List.range' 1 22).foldl (fun b i => b.setIfInBounds i (b[i]! + b[i - 1]!)) b

/-- `huffman.c:194-196` for length `i`, with `base` = `B`. -/
@[expose] def limitStep (B : Array Int) (s : Array Int × Int) (i : Nat) : Array Int × Int :=
  (s.1.setIfInBounds i (s.2 + (B[i + 1]! - B[i]!) - 1), (s.2 + (B[i + 1]! - B[i]!)) * 2)

/-- `huffman.c:193-197`: the lengths `i ..< i + r`. -/
@[expose] def limitFold (B : Array Int) (i r : Nat) (s : Array Int × Int) : Array Int × Int :=
  (List.range' i r).foldl (limitStep B) s

/-- `huffman.c:199` for length `i`, with `limit` = `Lim`. -/
@[expose] def baseStep (Lim : Array Int) (b : Array Int) (i : Nat) : Array Int :=
  b.setIfInBounds i ((Lim[i - 1]! + 1) * 2 - b[i]!)

/-- `huffman.c:198-199`: the lengths `i ..< i + r`. -/
@[expose] def baseFold (Lim : Array Int) (i r : Nat) (b : Array Int) : Array Int :=
  (List.range' i r).foldl (baseStep Lim) b

theorem permInner_succ (L : Array UInt8) (i j r : Nat) (s : Array Nat × Nat) :
    permInner L i j (r + 1) s = permInner L i (j + 1) r (permStep L i s j) := by
  simp only [permInner, List.range'_succ, List.foldl_cons]

theorem permOuter_succ (L : Array UInt8) (i r : Nat) (s : Array Nat × Nat) :
    permOuter L i (r + 1) s = permOuter L (i + 1) r (permInner L i 0 L.size s) := by
  simp only [permOuter, List.range'_succ, List.foldl_cons]

theorem countFold_succ (L : Array UInt8) (j r : Nat) (b : Array Int) :
    countFold L j (r + 1) b = countFold L (j + 1) r (countStep L b j) := by
  simp only [countFold, List.range'_succ, List.foldl_cons]

theorem limitFold_succ (B : Array Int) (i r : Nat) (s : Array Int × Int) :
    limitFold B i (r + 1) s = limitFold B (i + 1) r (limitStep B s i) := by
  simp only [limitFold, List.range'_succ, List.foldl_cons]

theorem baseFold_succ (Lim : Array Int) (i r : Nat) (b : Array Int) :
    baseFold Lim i (r + 1) b = baseFold Lim (i + 1) r (baseStep Lim b i) := by
  simp only [baseFold, List.range'_succ, List.foldl_cons]

theorem permStep_size (L : Array UInt8) (i : Nat) (s : Array Nat × Nat) (j : Nat) :
    (permStep L i s j).1.size = s.1.size := by
  unfold permStep; split <;> simp

theorem permInner_size (L : Array UInt8) (i : Nat) :
    ∀ r j (s : Array Nat × Nat), (permInner L i j r s).1.size = s.1.size := by
  intro r
  induction r with
  | zero => intro j s; rfl
  | succ r ih => intro j s; rw [permInner_succ, ih, permStep_size]

theorem permOuter_size (L : Array UInt8) :
    ∀ r i (s : Array Nat × Nat), (permOuter L i r s).1.size = s.1.size := by
  intro r
  induction r with
  | zero => intro i s; rfl
  | succ r ih => intro i s; rw [permOuter_succ, ih, permInner_size]

theorem countStep_size (L : Array UInt8) (b : Array Int) (i : Nat) :
    (countStep L b i).size = b.size := by
  simp [countStep]

theorem countFold_size (L : Array UInt8) :
    ∀ r j (b : Array Int), (countFold L j r b).size = b.size := by
  intro r
  induction r with
  | zero => intro j b; rfl
  | succ r ih => intro j b; rw [countFold_succ, ih, countStep_size]

theorem limitStep_size (B : Array Int) (s : Array Int × Int) (i : Nat) :
    (limitStep B s i).1.size = s.1.size := by
  simp [limitStep]

theorem limitFold_size (B : Array Int) :
    ∀ r i (s : Array Int × Int), (limitFold B i r s).1.size = s.1.size := by
  intro r
  induction r with
  | zero => intro i s; rfl
  | succ r ih => intro i s; rw [limitFold_succ, ih, limitStep_size]

theorem baseStep_size (Lim : Array Int) (b : Array Int) (i : Nat) :
    (baseStep Lim b i).size = b.size := by
  simp [baseStep]

theorem baseFold_size (Lim : Array Int) :
    ∀ r i (b : Array Int), (baseFold Lim i r b).size = b.size := by
  intro r
  induction r with
  | zero => intro i b; rfl
  | succ r ih => intro i b; rw [baseFold_succ, ih, baseStep_size]

end Bzip2ProofLib.Fn.BZ2_hbCreateDecodeTables
