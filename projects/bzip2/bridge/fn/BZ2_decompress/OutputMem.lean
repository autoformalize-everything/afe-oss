import fn.BZ2_decompress.OutputLabels
import fn.BZ2_decompress.StateEnv
import fn.BZ2_decompress.StateEntry

/-!
# `BZ2_decompress`, the end of a block: runs of blocks, and the arrays in memory

* `Goes E n l m l' m'`: at most `n` blocks take the run from `l` on `m` to `l'` on `m'`.
  `Goes.loop` adds up a loop.
* `Arr32`: `n` words from byte `o` of an object hold the values `f`; a store updates `f`.
* The `getelementptr`s into the `DState` and into an `Int32` or `UInt16` array of it.

The first two belong in the shared library (a follow-up).
-/

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables
  (putBytes toInt_ofNat32 toInt_signExtend_ofNat32 slt_ofNat32 sle_ofNat32 ofNat_add_one32
   saddOverflow_one ssubOverflow_one ofNat_sub_one32)

/-! ## `Int32` counters -/

theorem bits_sle (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    Bits.sle (Bits.ofBitVec (BitVec.ofNat 32 a)) (Bits.ofBitVec (BitVec.ofNat 32 b)) =
      Bits.ofBool (decide (a ≤ b)) := by
  rw [Bits.sle_ofBitVec, sle_ofNat32 a b ha hb]

theorem bits_slt (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    Bits.slt (Bits.ofBitVec (BitVec.ofNat 32 a)) (Bits.ofBitVec (BitVec.ofNat 32 b)) =
      Bits.ofBool (decide (a < b)) := by
  rw [Bits.slt_ofBitVec, slt_ofNat32 a b ha hb]

theorem run_inc (i : Nat) (h : i + 1 < 2 ^ 31) (m : Mem) :
    (add true false (Bits.ofBitVec (BitVec.ofNat 32 i)) (Bits.ofBitVec (1 : BitVec 32))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (i + 1)), m) := by
  rw [run_add (fun _ => by rw [saddOverflow_one i h]; simp) (by simp), ofNat_add_one32]

theorem run_dec (i : Nat) (h1 : 1 ≤ i) (h : i < 2 ^ 31) (m : Mem) :
    (sub true false (Bits.ofBitVec (BitVec.ofNat 32 i)) (Bits.ofBitVec (1 : BitVec 32))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (i - 1)), m) := by
  rw [run_sub (fun _ => by rw [ssubOverflow_one i h1 h]; simp) (by simp), ofNat_sub_one32 _ h1]

/-! ## Runs of blocks -/

/-- At most `n` blocks take the run from the label `l` on `m` to `l'` on `m'`. -/
def Goes (E : Env) (n : Nat) (l : Label) (m : Mem) (l' : Label) (m' : Mem) : Prop :=
  ∃ k ≤ n, ∀ fuel, (Step.run (step E) (fuel + k) l).run m = (Step.run (step E) fuel l').run m'

theorem Goes.refl (E : Env) (l : Label) (m : Mem) : Goes E 0 l m l m :=
  ⟨0, le_rfl, fun _ => rfl⟩

theorem Goes.step {E l m l' m'} (h : (BZ2_decompress.step E l).run m = .ok (.jump l', m')) :
    Goes E 1 l m l' m' :=
  ⟨1, le_rfl, fun fuel => by rw [run_step_succ, h]⟩

theorem Goes.trans {E a b l m l' m' l'' m''} (h : Goes E a l m l' m')
    (h' : Goes E b l' m' l'' m'') : Goes E (a + b) l m l'' m'' := by
  obtain ⟨k, hk, h⟩ := h
  obtain ⟨j, hj, h'⟩ := h'
  refine ⟨j + k, by omega, fun fuel => ?_⟩
  rw [← Nat.add_assoc, h, h']

theorem Goes.mono {E a b l m l' m'} (h : Goes E a l m l' m') (hab : a ≤ b) : Goes E b l m l' m' := by
  obtain ⟨k, hk, h⟩ := h
  exact ⟨k, by omega, h⟩

/-- One block, then the rest. -/
theorem Goes.head {E n l m l' m' l'' m''}
    (h : (BZ2_decompress.step E l).run m = .ok (.jump l', m'))
    (t : Goes E n l' m' l'' m'') : Goes E (n + 1) l m l'' m'' := by
  rw [Nat.add_comm]
  exact (Goes.step h).trans t

/-- A loop: each pass takes at most `c` blocks from `lbl i` to `lbl (i + 1)` and keeps `P`. -/
theorem Goes.loop {E : Env} {c n : Nat} (lbl : Nat → Label) (P : Nat → Mem → Prop)
    (body : ∀ i m, i < n → P i m → ∃ m', Goes E c (lbl i) m (lbl (i + 1)) m' ∧ P (i + 1) m')
    (m : Mem) (h : P 0 m) : ∃ m', Goes E (c * n) (lbl 0) m (lbl n) m' ∧ P n m' := by
  have gen : ∀ k ≤ n, ∃ m', Goes E (c * k) (lbl 0) m (lbl k) m' ∧ P k m' := by
    intro k
    induction k with
    | zero => intro _; exact ⟨m, Goes.refl _ _ _, h⟩
    | succ k ih =>
      intro hk
      obtain ⟨m₁, g₁, p₁⟩ := ih (by omega)
      obtain ⟨m₂, g₂, p₂⟩ := body k m₁ (by omega) p₁
      exact ⟨m₂, g₁.trans g₂, p₂⟩
  exact gen n le_rfl

/-! ## Arrays of words -/

/-- The `n` words from byte `o` of object `b` hold the values `f 0, ..., f (n - 1)`. -/
def Arr32 (m : Mem) (b o n : Nat) (f : Nat → BitVec 32) : Prop :=
  ∀ k < n, At m b (o + 4 * k) (encode 32 (f k))

theorem Arr32.frame {m b o n f m' W} (h : Arr32 m b o n f) (F : Frame W m m')
    (apart : ∀ k, o ≤ k → k < o + 4 * n → ¬ W b k) : Arr32 m' b o n f := by
  intro k hk
  refine F.at_ (h k hk) fun j h1 h2 => apart j (by omega) ?_
  rw [enc32_length] at h2
  omega

theorem Arr32.congr {m b o n f g} (h : Arr32 m b o n f) (e : ∀ k < n, f k = g k) :
    Arr32 m b o n g := fun k hk => e k hk ▸ h k hk

/-- A store of word `i`. -/
theorem Arr32.put {m b o n f r rn i} {v : BitVec 32} (h : Arr32 m b o n f)
    (hr : Reg m b r rn) (h1 : r ≤ o + 4 * i) (h2 : o + 4 * i + 4 ≤ r + rn) :
    Arr32 (putBytes m b (o + 4 * i) (encode 32 v)) b o n (fun k => if k = i then v else f k) := by
  intro k hk
  by_cases e : k = i
  · subst e
    simp only [↓reduceIte]
    refine at_put (o := o + 4 * k) (n := 4) ?_ (by rw [enc32_length])
    exact hr.sub h1 h2
  · simp only [e, ↓reduceIte]
    refine (h k hk).put ?_
    rw [enc32_length, enc32_length]
    exact Or.inr (by omega)

/-! ## Addresses -/

section
variable {m : Mem} {L : Layout}

/-- `&s->field`. -/
theorem gep_field (h : Reg m L.db L.d 64144) (off : Nat) (ho : off ≤ 64144) :
    (gep L.dp [(off : Int)]).run m = .ok (.mem L.db ((L.d + off : Nat) : Int), m) := by
  have := run_gep1 (z := (L.d : Int)) h (off : Int) (by omega) (by omega) (by omega) (by omega)
  simpa [Layout.dp] using this

/-- `&a[i]`, for an array of elements of `w` bytes at byte `o` inside a region. -/
theorem gep_elem {b r n o i w : Nat} (h : Reg m b r n) (h0 : r ≤ o) (h1 : o ≤ r + n)
    (h2 : o + w * i ≤ r + n) :
    (gep (.mem b (o : Int)) [(i : Int) * (w : Int)]).run m =
      .ok (.mem b ((o + w * i : Nat) : Int), m) := by
  have e : (o : Int) + (i : Int) * (w : Int) = ((o + w * i : Nat) : Int) := by
    push_cast
    rw [mul_comm]
  have := run_gep1 (z := (o : Int)) h ((i : Int) * (w : Int)) (by omega) (by omega)
    (by rw [e]; omega) (by rw [e]; omega)
  rwa [e] at this

/-- The index that `sext` of a small `i32` gives. -/
theorem index_sext (i : Nat) (hi : i < 2 ^ 31) :
    ((Bits.ofBitVec (BitVec.ofNat 32 i)).signExtend 64).index.run m = .ok ((i : Int), m) := by
  rw [Bits.signExtend_ofBitVec, Bits.run_index, toInt_signExtend_ofNat32 i hi]

/-- The index that `zext` of a small `i32` gives. -/
theorem index_zext (i : Nat) (hi : i < 2 ^ 31) :
    ((Bits.ofBitVec (BitVec.ofNat 32 i)).setWidth 64).index.run m = .ok ((i : Int), m) := by
  rw [Bits.setWidth_ofBitVec, Bits.run_index]
  congr 2
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show i < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
  split <;> omega

end

end Bzip2.Bridge.Fn.BZ2_decompress
