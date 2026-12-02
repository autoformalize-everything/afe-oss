import Bzip2.Spec.Format
import Bzip2.Proofs.Huffman.Tables

/-!
# Running the specification's parser on bit lists

`Bzip2.Spec.Format` reads a stream with parsers over the bit list (`Parser`, a state monad over
`Except`, with the bits left as the state). `Reads p s a s'` says that the parser `p`, run on the
bits `s`, returns `a` and leaves the bits `s'`: the statement that a reader takes exactly the bits
that were written for it. This module proves the lemmas that such statements are put together
from: those of a monad (`Reads.pure`, `Reads.bind`, `Reads.map`, `Reads.get`), and those of the
readers that every field of the stream is made of: `readBit`, `readNat`, `readByte`,
`require`, and `mapM` over a list (`reads_mapM`).

`readNat n` reads `n` bits as a big-endian number (`GET_BITS`, `decompress.c:43-65`, and
`GET_UCHAR` for a byte, `decompress.c:67-68`); `Tables.written n v` is the bit list of the
low `n` bits of `v`, most significant first, so `reads_readNat` is the round trip of a number
below `2 ^ n` through `written` (`bsW`, `compress.c:73-78`).
-/

namespace Bzip2.Proofs.Compress.Parse

open Bzip2.Spec.Format Bzip2.Proofs.Huffman.Tables

/-- Running the parser `p` on the bits `s` returns `a` and leaves the bits `s'`. -/
def Reads {α : Type} (p : Parser α) (s : List Bool) (a : α) (s' : List Bool) : Prop :=
  p.run s = .ok (a, s')

theorem Reads.pure {α : Type} (a : α) (s : List Bool) : Reads (pure a : Parser α) s a s := rfl

theorem Reads.bind {α β : Type} {p : Parser α} {f : α → Parser β} {s s' s'' : List Bool}
    {a : α} {b : β} (hp : Reads p s a s') (hf : Reads (f a) s' b s'') :
    Reads (p >>= f) s b s'' := by
  unfold Reads at *
  rw [StateT.run_bind, hp]
  exact hf

theorem Reads.map {α β : Type} {p : Parser α} {s s' : List Bool} {a : α} (g : α → β)
    (hp : Reads p s a s') : Reads (g <$> p) s (g a) s' := by
  unfold Reads at *
  rw [StateT.run_map, hp]
  rfl

/-- A parser that starts by reading the state: it sees the bits left. -/
theorem Reads.get {α : Type} {f : List Bool → Parser α} {s s' : List Bool} {a : α}
    (h : Reads (f s) s a s') : Reads (get >>= f) s a s' := by
  unfold Reads at *
  simpa [StateT.run_bind] using h

theorem reads_readBit (b : Bool) (rest : List Bool) : Reads readBit (b :: rest) b rest := rfl

theorem reads_require (p : Bool) (hp : p = true) (e : Error) (s : List Bool) :
    Reads (require p e) s () s := by
  subst hp
  rfl

/-- A check that holds reads nothing: the checks that a leniency of `Quirks.upstream` turns
off, `require (rule || true)`, drop out with it. -/
theorem require_true (e : Error) : require true e = pure () := rfl

private theorem written_succ (n v : Nat) : written (n + 1) v = v.testBit n :: written n v := by
  simp [written, List.range_succ]

/-- `readNat` is a fold over the `n` bits it reads. -/
private theorem readNat_eq (n : Nat) :
    readNat n = List.foldlM (fun b _ => (fun c => 2 * b + if c = true then 1 else 0) <$> readBit)
      0 (List.range' 0 n) := by
  unfold readNat
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  simp

/-- Only the low `n` bits of a number are written. -/
private theorem written_mod (n v : Nat) : written n (v % 2 ^ n) = written n v := by
  unfold written
  apply List.map_congr_left
  intro k hk
  have hk' : k < n := List.mem_range.1 (List.mem_reverse.1 hk)
  simp [Nat.testBit_mod_two_pow, hk']

/-- The top bit of a number below `2 ^ (n + 1)` is its quotient by `2 ^ n`. -/
private theorem testBit_div (n v : Nat) (hv : v < 2 ^ (n + 1)) :
    (if v.testBit n = true then 1 else 0) = v / 2 ^ n := by
  have h1 : v / 2 ^ n < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    rw [pow_succ] at hv
    omega
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h2 : v / 2 ^ n % 2 = v / 2 ^ n := Nat.mod_eq_of_lt h1
  rcases Nat.lt_or_ge (v / 2 ^ n) 1 with h | h
  · have : v / 2 ^ n = 0 := by omega
    simp [this]
  · have : v / 2 ^ n = 1 := by omega
    simp [this]

/-- The loop of `readNat`, from any accumulator: `n` bits of `v` shift in below it. -/
private theorem loop_reads (n : Nat) : ∀ (s acc v : Nat), v < 2 ^ n → ∀ rest : List Bool,
    Reads (List.foldlM (fun b _ => (fun c => 2 * b + if c = true then 1 else 0) <$> readBit)
      acc (List.range' s n)) (written n v ++ rest) (acc * 2 ^ n + v) rest := by
  induction n with
  | zero =>
    intro s acc v hv rest
    have : v = 0 := by simpa using hv
    subst this
    simpa [written] using Reads.pure acc rest
  | succ n ih =>
    intro s acc v hv rest
    rw [List.range'_succ, List.foldlM_cons, written_succ, List.cons_append]
    have hbit : (2 * acc + if v.testBit n = true then 1 else 0) * 2 ^ n + v % 2 ^ n =
        acc * 2 ^ (n + 1) + v := by
      rw [testBit_div n v hv, pow_succ]
      have hd := Nat.div_add_mod v (2 ^ n)
      generalize v / 2 ^ n = d at hd ⊢
      generalize v % 2 ^ n = m at hd ⊢
      generalize 2 ^ n = p at hd ⊢
      rw [← hd]
      ring
    have h := ih (s + 1) (2 * acc + if v.testBit n = true then 1 else 0) (v % 2 ^ n)
      (Nat.mod_lt _ (by positivity)) rest
    rw [written_mod, hbit] at h
    exact Reads.bind (Reads.map _ (reads_readBit (v.testBit n) _)) h

theorem reads_readNat (n v : Nat) (hv : v < 2 ^ n) (rest : List Bool) :
    Reads (readNat n) (written n v ++ rest) v rest := by
  rw [readNat_eq]
  simpa using loop_reads n 0 0 v hv rest

theorem reads_readByte (b : UInt8) (rest : List Bool) :
    Reads readByte (written 8 b.toNat ++ rest) b.toNat rest :=
  reads_readNat 8 b.toNat b.toNat_lt rest

/-- `mapM` over a list, each element reading its own bits. -/
theorem reads_mapM {α β : Type} (f : α → Parser β) (g : α → List Bool) (h : α → β) :
    ∀ (l : List α), (∀ x ∈ l, ∀ rest, Reads (f x) (g x ++ rest) (h x) rest) →
      ∀ rest, Reads (l.mapM f) (l.flatMap g ++ rest) (l.map h) rest := by
  intro l
  induction l with
  | nil =>
    intro _ rest
    simpa using Reads.pure ([] : List β) rest
  | cons x xs ih =>
    intro hx rest
    rw [List.mapM_cons, List.flatMap_cons, List.append_assoc, List.map_cons]
    refine Reads.bind (hx x (List.mem_cons_self ..) _) ?_
    refine Reads.bind (ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)) rest) ?_
    exact Reads.pure _ rest

end Bzip2.Proofs.Compress.Parse
