module

public import ProofLib
public import ProofLib.ABI.V2

/-!
# What `mainGtU` (`blocksort.c:345-469`) computes, and its machine-level contract

```c
static __inline__ Bool mainGtU ( UInt32 i1, UInt32 i2, UChar* block, UInt16* quadrant,
                                 UInt32 nblock, Int32* budget )
```

`mainGtU` compares the rotations of the block that start at `i1` and `i2`: twelve bytes
(`blocksort.c:359-406`), then rounds of eight places, each its byte and then its quadrant value
(`blocksort.c:410-458`). After a round the places that went past `nblock` are brought back
(`blocksort.c:460-461`), `k` falls by 8 and `*budget` by 1 (`blocksort.c:463-464`), and the rounds
go on while `k >= 0` (`blocksort.c:466`), `k` starting at `nblock + 8` (`blocksort.c:408`). The
first byte or quadrant value that differs gives the answer (`return (c1 > c2)`,
`return (s1 > s2)`); if none does, the answer is `False` (`blocksort.c:468`).

* `cmpRun`, `cmpRound`, `wrap`, `roundsRun`, `gtRun`: that computation over two read functions,
  `X` (the bytes) and `Y` (the quadrant values). `Oracle.lean` proves that the Oracle's `gt` is
  `gtRun` of its arrays' reads, for every input; `Machine.lean` that the machine code returns
  `gtRun` of the memory's reads.
* `bAt`, `qAt`: the reads of the memory, `block[i]` and `quadrant[i]` as numbers (0 past the end,
  as the Oracle's `get!` and `[i]!` read).
* `qBytes`: `UInt16 quadrant[]` in memory (16-bit little-endian entries).
* `modelSpec`: the AAPCS64 contract with `gtRun` in the postcondition. This is a Lean `module`
  (its IPM tactics need one, `fn/BZ2_hbAssignCodes/Spec.lean:22-24`), and a module cannot import
  the Oracle, whose files are not modules, so the Oracle enters only in `Spec.lean`.
-/

public section

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.mainGtU

open Arm64 AtomSep AtomSep.ABI.V2

/-- `m` comparisons of bytes from the places `i` and `j` on (`blocksort.c:359-406`, `m = 12`):
the first pair that differs gives the answer, whether the byte at the first place is the greater;
`none` if all `m` pairs are equal. -/
@[expose] def cmpRun (X : Nat → Nat) : Nat → Nat → Nat → Option Bool
  | 0, _, _ => none
  | m + 1, i, j => if X i = X j then cmpRun X m (i + 1) (j + 1) else some (decide (X j < X i))

/-- `m` comparisons of a round from the places `i` and `j` on (`blocksort.c:412-458`, `m = 8`):
at each place first the bytes, then the quadrant values; the first pair that differs gives the
answer; `none` if all are equal. -/
@[expose] def cmpRound (X Y : Nat → Nat) : Nat → Nat → Nat → Option Bool
  | 0, _, _ => none
  | m + 1, i, j =>
    if X i = X j then
      if Y i = Y j then cmpRound X Y m (i + 1) (j + 1) else some (decide (Y j < Y i))
    else some (decide (X j < X i))

/-- A place past the end of a block of `n` bytes brought back by `n` (`blocksort.c:460-461`). -/
@[expose] def wrap (n i : Nat) : Nat := if n ≤ i then i - n else i

/-- `r` more rounds from the places `i` and `j` with budget `bud` (`blocksort.c:410-466`): a round
that finds a difference answers with the budget as it is; else the places are brought back, the
budget falls by one, and the next round starts. After the last round the answer is `false`
(`blocksort.c:468`). -/
@[expose] def roundsRun (X Y : Nat → Nat) (n : Nat) : Nat → Nat → Nat → Int → Bool × Int
  | 0, _, _, bud => (false, bud)
  | r + 1, i, j, bud =>
    match cmpRound X Y 8 i j with
    | some v => (v, bud)
    | none => roundsRun X Y n r (wrap n (i + 8)) (wrap n (j + 8)) (bud - 1)

/-- `mainGtU` on a block of `n` bytes read by `X`, quadrant values read by `Y`, from the places `a`
and `b` with budget `bud`: the answer and the budget after. `k` starts at `n + 8` and falls by 8 per
round, and the rounds stop once it is negative, so there are `n / 8 + 2` of them. -/
@[expose] def gtRun (X Y : Nat → Nat) (n a b : Nat) (bud : Int) : Bool × Int :=
  match cmpRun X 12 a b with
  | some v => (v, bud)
  | none => roundsRun X Y n (n / 8 + 2) (a + 12) (b + 12) bud

/-- `block[i]` (`UChar`) as a number: byte `i` of `B`, `0` past the end. -/
@[expose] def bAt (B : List (BitVec 8)) (i : Nat) : Nat := (B.getD i 0).toNat

/-- `quadrant[i]` (`UInt16`) as a number: entry `i` of `Q`, `0` past the end. -/
@[expose] def qAt (Q : List (BitVec 16)) (i : Nat) : Nat := (Q.getD i 0).toNat

/-- `UInt16 quadrant[]` in memory: each entry two bytes, little-endian. -/
@[expose] def qBytes (Q : List (BitVec 16)) : List (BitVec 8) := Q.flatMap leBytes16

/-- The C `Bool` result in `x0`: `1` or `0` (`cset w0, hi` and `mov w0, wzr` write `w0`, which
clears the upper half of `x0`). -/
@[expose] def boolRet (r : Bool) : BitVec 64 := if r then 1#64 else 0#64

/-- `Bool mainGtU(UInt32 i1, UInt32 i2, UChar* block, UInt16* quadrant, UInt32 nblock,
Int32* budget)` in AAPCS64: `i1`, `i2` and `nblock` in the low 32 bits of `x0`, `x1` and `x4` (the
upper halves are unspecified), `block`, `quadrant` and `budget` in `x2`, `x3` and `x5`.

Before the call `block` points to the bytes `B` and `quadrant` to the entries `Q` (each under any
fraction: read only), and `*budget` holds `bud` mod `2 ^ 32`. After it `x0` is the answer of
`gtRun` on the reads of `B` and `Q`, `B` and `Q` are unchanged, and `*budget` holds the budget
`gtRun` returns, mod `2 ^ 32`. No stack is used. -/
@[expose] def modelSpec (B : List (BitVec 8)) (Q : List (BitVec 16)) (a b n : Nat) (bud : Int)
    (dqB dqQ : Dfrac) : CallSpec :=
  .fn6 (stackNeed := 0)
    (pre := fun i1 i2 block quadrant nblock budget =>
      ⌜i1.setWidth 32 = BitVec.ofNat 32 a ∧ i2.setWidth 32 = BitVec.ofNat 32 b ∧
        nblock.setWidth 32 = BitVec.ofNat 32 n⌝ ∗
      ptsTo block dqB B ∗ ptsTo quadrant dqQ (qBytes Q) ∗
      ptsTo budget .full (leBytes32 (BitVec.ofInt 32 bud)))
    (post := fun _ _ block quadrant _ budget ret =>
      ⌜ret = boolRet (gtRun (bAt B) (qAt Q) n a b bud).1⌝ ∗
      ptsTo block dqB B ∗ ptsTo quadrant dqQ (qBytes Q) ∗
      ptsTo budget .full (leBytes32 (BitVec.ofInt 32 (gtRun (bAt B) (qAt Q) n a b bud).2)))

/-! ## Unfolding the model -/

theorem cmpRun_zero (X : Nat → Nat) (i j : Nat) : cmpRun X 0 i j = none := rfl

theorem cmpRun_succ_eq (X : Nat → Nat) (m i j : Nat) (h : X i = X j) :
    cmpRun X (m + 1) i j = cmpRun X m (i + 1) (j + 1) := by
  simp [cmpRun, h]

theorem cmpRun_succ_ne (X : Nat → Nat) (m i j : Nat) (h : X i ≠ X j) :
    cmpRun X (m + 1) i j = some (decide (X j < X i)) := by
  simp [cmpRun, h]

theorem cmpRound_zero (X Y : Nat → Nat) (i j : Nat) : cmpRound X Y 0 i j = none := rfl

theorem cmpRound_succ_eq (X Y : Nat → Nat) (m i j : Nat) (hx : X i = X j) (hy : Y i = Y j) :
    cmpRound X Y (m + 1) i j = cmpRound X Y m (i + 1) (j + 1) := by
  simp [cmpRound, hx, hy]

theorem cmpRound_succ_ne_x (X Y : Nat → Nat) (m i j : Nat) (hx : X i ≠ X j) :
    cmpRound X Y (m + 1) i j = some (decide (X j < X i)) := by
  simp [cmpRound, hx]

theorem cmpRound_succ_ne_y (X Y : Nat → Nat) (m i j : Nat) (hx : X i = X j) (hy : Y i ≠ Y j) :
    cmpRound X Y (m + 1) i j = some (decide (Y j < Y i)) := by
  simp [cmpRound, hx, hy]

theorem roundsRun_zero (X Y : Nat → Nat) (n i j : Nat) (bud : Int) :
    roundsRun X Y n 0 i j bud = (false, bud) := rfl

theorem roundsRun_some (X Y : Nat → Nat) (n r i j : Nat) (bud : Int) (v : Bool)
    (h : cmpRound X Y 8 i j = some v) : roundsRun X Y n (r + 1) i j bud = (v, bud) := by
  simp [roundsRun, h]

theorem roundsRun_none (X Y : Nat → Nat) (n r i j : Nat) (bud : Int)
    (h : cmpRound X Y 8 i j = none) :
    roundsRun X Y n (r + 1) i j bud =
      roundsRun X Y n r (wrap n (i + 8)) (wrap n (j + 8)) (bud - 1) := by
  simp [roundsRun, h]

theorem gtRun_some (X Y : Nat → Nat) (n a b : Nat) (bud : Int) (v : Bool)
    (h : cmpRun X 12 a b = some v) : gtRun X Y n a b bud = (v, bud) := by
  simp [gtRun, h]

theorem gtRun_none (X Y : Nat → Nat) (n a b : Nat) (bud : Int) (h : cmpRun X 12 a b = none) :
    gtRun X Y n a b bud = roundsRun X Y n (n / 8 + 2) (a + 12) (b + 12) bud := by
  simp [gtRun, h]

/-! ## The memory's reads -/

theorem bAt_eq (B : List (BitVec 8)) (i : Nat) (h : i < B.length) : bAt B i = B[i].toNat := by
  simp [bAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem qAt_eq (Q : List (BitVec 16)) (i : Nat) (h : i < Q.length) : qAt Q i = Q[i].toNat := by
  simp [qAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem qBytes_length (Q : List (BitVec 16)) : (qBytes Q).length = 2 * Q.length := by
  induction Q with
  | nil => rfl
  | cons q Q ih =>
    simp only [qBytes, List.flatMap_cons, List.length_append, length_leBytes16,
      List.length_cons] at ih ⊢
    rw [ih]
    omega

theorem qBytes_drop (Q : List (BitVec 16)) :
    ∀ k, (qBytes Q).drop (2 * k) = qBytes (Q.drop k) := by
  induction Q with
  | nil => intro k; simp [qBytes]
  | cons q Q ih =>
    intro k
    cases k with
    | zero => simp
    | succ k =>
      simp only [qBytes, List.flatMap_cons, List.drop_succ_cons] at ih ⊢
      rw [show 2 * (k + 1) = (leBytes16 q).length + 2 * k by rw [length_leBytes16]; omega]
      rw [List.drop_length_add_append, ih]

/-- Entry `k` of `quadrant` is bytes `[2 k, 2 k + 2)`. -/
theorem qBytes_get (Q : List (BitVec 16)) (k : Nat) (hk : k < Q.length) :
    ((qBytes Q).drop (2 * k)).take 2 = leBytes16 Q[k] := by
  rw [qBytes_drop, List.drop_eq_getElem_cons hk]
  simp only [qBytes, List.flatMap_cons]
  exact List.take_left' (length_leBytes16 _)

/-- Byte `i` of the block is `[B[i]]`. -/
theorem take1_drop (B : List (BitVec 8)) (i : Nat) (h : i < B.length) :
    (B.drop i).take 1 = [B[i]] := by
  rw [List.drop_eq_getElem_cons h]
  rfl

end Bzip2ProofLib.Fn.mainGtU

end
