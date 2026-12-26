import Bzip2.Bridge.Stdio

/-!
# A `File` as bytes

`Stdio/Model.lean` keeps the state of its C library in memory, as plain bytes. This module writes
a list of open files, and the file that will be opened next, as a list of bytes, and reads it
back: a `Codec` is a writer and a reader with the proof that the reader gives back what was
written, whatever follows it. Numbers are in unary, as the oracle's are unbounded.
-/

namespace Bzip2.Bridge.Stdio

open Bzip2.Oracle.Stdio (File Outcome)

/-- A way to write a value as bytes and read it back. -/
structure Codec (α : Type) where
  /-- The bytes of a value. -/
  put : α → List (BitVec 8)
  /-- The value at the front of some bytes, and the bytes after it. -/
  get : List (BitVec 8) → Option (α × List (BitVec 8))
  get_put : ∀ a t, get (put a ++ t) = some (a, t)

namespace Codec

/-- The number at the front of some bytes: how many are not 0 before the first 0. -/
def getNat : List (BitVec 8) → Option (Nat × List (BitVec 8))
  | [] => none
  | v :: t => if v = 0 then some (0, t) else (getNat t).map fun (n, t) => (n + 1, t)

/-- A number: as many 1s, and a 0. -/
def nat : Codec Nat where
  put n := List.replicate n 1 ++ [0]
  get := getNat
  get_put n t := by
    induction n with
    | zero => simp [getNat]
    | succ n ih =>
      rw [List.replicate_succ, List.cons_append, List.cons_append, getNat, ih]
      rfl

/-- One byte. -/
def byte : Codec UInt8 where
  put c := [c.toBitVec]
  get
    | [] => none
    | v :: t => some (⟨v⟩, t)
  get_put _ _ := rfl

/-- One value and then another. -/
def pair {α β : Type} (A : Codec α) (B : Codec β) : Codec (α × β) where
  put p := A.put p.1 ++ B.put p.2
  get t := (A.get t).bind fun (a, t) => (B.get t).map fun (b, t) => ((a, b), t)
  get_put p t := by simp [A.get_put, B.get_put]

/-- The values of another type, written as those of `A`. -/
def via {α β : Type} (A : Codec α) (f : α → β) (g : β → α) (h : ∀ b, f (g b) = b) : Codec β where
  put b := A.put (g b)
  get t := (A.get t).map fun (a, t) => (f a, t)
  get_put b t := by simp [A.get_put, h]

/-- `n` values, one after the other. -/
def getMany {α : Type} (A : Codec α) : Nat → List (BitVec 8) → Option (List α × List (BitVec 8))
  | 0, t => some ([], t)
  | n + 1, t => (A.get t).bind fun (a, t) => (getMany A n t).map fun (l, t) => (a :: l, t)

/-- A list: its length and its values. -/
def list {α : Type} (A : Codec α) : Codec (List α) where
  put l := nat.put l.length ++ l.flatMap A.put
  get t := (nat.get t).bind fun (n, t) => getMany A n t
  get_put l t := by
    rw [List.append_assoc, nat.get_put]
    show getMany A l.length _ = _
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons, List.append_assoc, List.length_cons, getMany, A.get_put]
      simp [ih]

/-- A flag. -/
def bool : Codec Bool := via nat (· != 0) Bool.toNat (by decide)

/-- A value or none. -/
def option {α : Type} (A : Codec α) : Codec (Option α) :=
  via (list A) List.head? Option.toList (by rintro (_ | _) <;> rfl)

/-- A `ByteArray`. -/
def bytes : Codec ByteArray := via (list byte) (⟨·.toArray⟩) (·.data.toList) fun _ => rfl

/-- What an output call does. -/
def outcome : Codec Outcome :=
  via (option nat) (fun | none => .ok | some k => .fail k) (fun | .ok => none | .fail k => some k)
    (by rintro (_ | _) <;> rfl)

/-- A direction. -/
def dir : Codec Dir :=
  via bool (fun b => if b then .write else .read) (· == .write) (by rintro (_ | _) <;> rfl)

/-- A `File`, field by field. -/
def file : Codec File :=
  via (pair bytes (pair nat (pair (option nat) (pair bytes (pair (list outcome)
      (pair bool (pair bool bool)))))))
    (fun (data, pos, failAt, written, script, error, std, closed) =>
      { data, pos, failAt, written, script, error, std, closed })
    (fun F => (F.data, F.pos, F.failAt, F.written, F.script, F.error, F.std, F.closed))
    fun _ => rfl

/-- The state of the C library of `Stdio/Model.lean`. -/
structure State where
  /-- What the next `fopen` or `fdopen` returns. -/
  next : Option File
  /-- The streams, open and closed. -/
  streams : List (Dir × File)

/-- A `State`. -/
def state : Codec State :=
  via (pair (option file) (list (pair dir file))) (fun (next, streams) => { next, streams })
    (fun S => (S.next, S.streams)) fun _ => rfl

end Codec

end Bzip2.Bridge.Stdio
