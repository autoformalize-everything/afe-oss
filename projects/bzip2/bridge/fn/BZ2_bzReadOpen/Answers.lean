import fn.BZ2_bzReadOpen.Init

/-!
# `BZ2_bzReadOpen`: what the Oracle's `Stdio.readOpen` answers

One lemma for each return of the C (`bzlib.c:1103-1141`), and `bad_eq`: the C's test of the
arguments is the Oracle's.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzReadOpen

open Bzip2.Bridge
open Bzip2.Oracle.Stdio (File Code maxUnused readOpen)
open Bzip2.Oracle.Stream (Alloc)
open Bzip2.Bridge.Fn.BZ2_bzDecompressInit (initialState modeBits badVerbosity)

/-- The Oracle's test of the arguments, for a file. -/
def Rejects (v s : Int) (bytes : Option ByteArray) (n : Int) : Bool :=
  (s != 0 && s != 1) || v < 0 || 4 < v || (bytes.isNone && n != 0) ||
    (bytes.isSome && (n < 0 || (maxUnused : Int) < n))

theorem readOpen_null (v s : Int) (bytes : Option ByteArray) (n : Int) (a : Alloc) :
    readOpen none v s bytes n a =
      { code := some .paramError, value := (), handle := none, file := none, alloc := a } := rfl

theorem readOpen_rejects {F : File} {v s : Int} {bytes : Option ByteArray} {n : Int} {a : Alloc}
    (h : Rejects v s bytes n = true) : readOpen (some F) v s bytes n a =
      { code := some .paramError, value := (), handle := none, file := some F, alloc := a } := by
  unfold Rejects at h
  unfold readOpen
  dsimp only
  rw [ite_eq_left h]
  rfl

theorem readOpen_error {F : File} {v s : Int} {bytes : Option ByteArray} {n : Int} {a : Alloc}
    (h : Rejects v s bytes n = false) (e : F.ferror = true) : readOpen (some F) v s bytes n a =
      { code := some .ioError, value := (), handle := none, file := some F, alloc := a } := by
  unfold Rejects at h
  unfold readOpen
  dsimp only
  rw [h, ite_eq_right Bool.false_ne_true, ite_eq_left e]
  rfl

theorem readOpen_file {F : File} {v s : Int} {bytes : Option ByteArray} {n : Int} {a : Alloc}
    (h : Rejects v s bytes n = false) (e : F.ferror = false) (t : a.take = none) :
    readOpen (some F) v s bytes n a =
      { code := some .memError, value := (), handle := none, file := some F,
        alloc := a.afterFailure } := by
  unfold Rejects at h
  unfold readOpen
  dsimp only
  rw [h, ite_eq_right Bool.false_ne_true, e, ite_eq_right Bool.false_ne_true, t]
  rfl

theorem readOpen_state {F : File} {v s : Int} {bytes : Option ByteArray} {n : Int} {a a1 : Alloc}
    (h : Rejects v s bytes n = false) (e : F.ferror = false) (t : a.take = some a1)
    (t1 : a1.take = none) : readOpen (some F) v s bytes n a =
      { code := some .memError, value := (), handle := none, file := some F,
        alloc := a1.afterFailure.give } := by
  unfold Rejects at h
  unfold readOpen
  dsimp only
  rw [h, ite_eq_right Bool.false_ne_true, e, ite_eq_right Bool.false_ne_true, t]
  dsimp only
  unfold Bzip2.Oracle.Stream.Decompress.init
  rw [t1]
  rfl

theorem readOpen_ok {F : File} {v s : Int} {bytes : Option ByteArray} {n : Int} {a a1 a2 : Alloc}
    (h : Rejects v s bytes n = false) (e : F.ferror = false) (t : a.take = some a1)
    (t1 : a1.take = some a2) : readOpen (some F) v s bytes n a =
      { code := some .ok, value := (),
        handle := some { file := F, strm := .decompress (initialState (s == 1)),
                         unused := (bytes.getD .empty).extract 0 n.toNat, lastErr := .ok },
        file := some F, alloc := a2 } := by
  unfold Rejects at h
  unfold readOpen
  dsimp only
  rw [h, ite_eq_right Bool.false_ne_true, e, ite_eq_right Bool.false_ne_true, t]
  dsimp only
  unfold Bzip2.Oracle.Stream.Decompress.init
  rw [t1]
  rfl

/-- One allocation adds one. -/
theorem take_live {a a' : Alloc} (h : a.take = some a') : a'.live = a.live + 1 := by
  unfold Alloc.take at h
  split at h <;> cases h <;> rfl

theorem bne_toInt (x y : BitVec 32) : (x != y) = (x.toInt != y.toInt) := by
  by_cases h : x = y
  · subst h
    simp
  · have : x.toInt ≠ y.toInt := fun c => h (BitVec.toInt_inj.mp c)
    rw [bne_iff_ne.mpr h, bne_iff_ne.mpr this]

/-- **The C's test is the Oracle's**, for a file and with `unused` null when there are no bytes. -/
theorem bad_eq {file unused : Ptr} {bytes : Option ByteArray} (v s n : BitVec 32)
    (hf : file ≠ .null) (h0 : bytes = none → unused = .null)
    (h1 : ∀ u, bytes = some u → unused ≠ .null) :
    bad file v s unused n = Rejects v.toInt s.toInt bytes n.toInt := by
  have f : (file == .null) = false := by simpa using hf
  have e0 : (0 : BitVec 32).toInt = 0 := by decide
  have e1 : (1 : BitVec 32).toInt = 1 := by decide
  have e4 : (4 : BitVec 32).toInt = 4 := by decide
  have e5 : (5000 : BitVec 32).toInt = 5000 := by decide
  have m5 : ((maxUnused : Nat) : Int) = 5000 := rfl
  unfold bad Rejects
  rw [f, bne_toInt s 0, bne_toInt s 1, bne_toInt n 0, e0, e1, m5]
  unfold BitVec.slt
  rw [e0, e4, e5]
  cases bytes with
  | none =>
    rw [h0 rfl]
    simp [Bool.or_assoc]
  | some u =>
    have n1 : (unused == .null) = false := by simpa using h1 u rfl
    have n2 : (unused != .null) = true := by simp [bne, n1]
    rw [n1, n2]
    simp [Bool.or_assoc]

/-- What the test says of arguments that pass. -/
theorem accepted {v s n : BitVec 32} {bytes : Option ByteArray}
    (h : Rejects v.toInt s.toInt bytes n.toInt = false) :
    badVerbosity v = false ∧ s = modeBits 32 (s.toInt == 1) ∧ 0 ≤ n.toInt ∧ n.toInt ≤ 5000 ∧
      (bytes = none → n.toInt = 0) := by
  have m5 : ((maxUnused : Nat) : Int) = 5000 := rfl
  unfold Rejects at h
  rw [m5] at h
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_eq_false_iff_eq,
    decide_eq_false_iff_not, Int.not_lt] at h
  obtain ⟨⟨⟨⟨hs, h1⟩, h2⟩, h3⟩, h4⟩ := h
  have e0 : (0 : BitVec 32).toInt = 0 := by decide
  have e1 : (1 : BitVec 32).toInt = 1 := by decide
  have e4 : (4 : BitVec 32).toInt = 4 := by decide
  refine ⟨?_, ?_, ?_⟩
  · unfold badVerbosity BitVec.slt
    rw [e0, e4, Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
    omega
  · rcases hs with hs | hs
    · rw [show s = 0 from BitVec.toInt_inj.mp (hs.trans e0.symm)]
      decide
    · rw [show s = 1 from BitVec.toInt_inj.mp (hs.trans e1.symm)]
      decide
  · cases bytes with
    | none =>
      have : n.toInt = 0 := by simpa using h3
      exact ⟨by omega, by omega, fun _ => this⟩
    | some u =>
      have : 0 ≤ n.toInt ∧ n.toInt ≤ 5000 := by simpa using h4
      exact ⟨this.1, this.2, fun c => by cases c⟩

/-- The bytes that the Oracle keeps are the first `n`. -/
theorem extract_bytes (u : ByteArray) {n : Nat} (h : n ≤ u.size) :
    (u.extract 0 n).size = n ∧ ∀ k < n, (u.extract 0 n).get! k = u.get! k := by
  have sz : (u.extract 0 n).size = n := by rw [ByteArray.size_extract]; omega
  refine ⟨sz, fun k hk => ?_⟩
  have h1 : k < (u.extract 0 n).size := by omega
  have h2 : k < u.size := by omega
  have e := ByteArray.getElem_extract (h := h1)
  have g : ∀ (x : ByteArray) (i : Nat) (hi : i < x.size), x.get! i = x[i] := fun x i hi =>
    getElem!_pos x.data i hi
  rw [g _ _ h1, g _ _ h2, e]
  simp only [Nat.zero_add]

end Bzip2.Bridge.Fn.BZ2_bzReadOpen
