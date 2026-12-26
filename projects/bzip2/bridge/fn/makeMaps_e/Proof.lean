import fn.makeMaps_e.Lifted
import fn.makeMaps_e.Mem
import fn.makeMaps_e.Spec
import Bzip2.Proofs.Rle.Split

/-!
# `makeMaps_e` refines the Oracle's `makeMaps` (`compress.c:105-115`)

`Bzip2.Bridge.Fn.makeMaps_e.lifted` is `makeMaps_e` as `bridge/tools/lift_llvm.py` lifts it from
Clang's LLVM IR: six blocks, one loop over `i < 256` (`compress.c:110`). It writes `s->nInUse`
(byte 124 of `EState`, `bzlib_private.h:236`) to 0 (`compress.c:109`), reads `s->inUse[i]` (byte
128 on, `bzlib_private.h:237`, `compress.c:111`) and, for an `i` in use, writes
`s->unseqToSeq[i]` (byte 384 on, `bzlib_private.h:238`) with the low byte of `s->nInUse`
(`compress.c:112`), then increments `s->nInUse` (`compress.c:113`).

`makeMaps_e_refines` (L2): for `s` pointing at byte `so` (a multiple of 4) of a live, writable
object with room for the fields up to `unseqToSeq`, whose 256 `inUse` bytes are defined, given
enough fuel the run returns with no undefined behaviour and leaves `after` (`Spec.lean`): the
Oracle function `Bzip2.Oracle.Compress.Mtf.makeMaps` of the flags, its count in `nInUse` and its
map in the used entries of `unseqToSeq`, every other byte as it was.

The proof names the loop in the Oracle's terms: `ofold inUse j` is the Oracle's loop after the
indices `i < j`, a fold of its own body (`ostep`) over `List.range' 0 j`, and `makeMaps inUse` is
`ofold inUse 256` (`makeMaps_eq_ofold`). The memory after `j` iterations is `bytesOf` of that
state, and the loop head `bb1` is taken to the return by induction on the indices left (`loop`).
-/

namespace Bzip2.Bridge.Fn.makeMaps_e

open Bzip2.Bridge
open Bzip2.Oracle.Compress.Mtf (makeMaps)

/-! ## The Oracle's loop, as a fold -/

/-- One iteration of the Oracle's loop (`makeMaps`'s body), on the map and the count. -/
def ostep (inUse : Array Bool) (mn : Array UInt8 × Nat) (i : Nat) : Array UInt8 × Nat :=
  if inUse[i]! = true then (mn.1.set! i mn.2.toUInt8, mn.2 + 1) else (mn.1, mn.2)

/-- The Oracle's state after the indices `i < j`. -/
def ofold (inUse : Array Bool) (j : Nat) : Array UInt8 × Nat :=
  (List.range' 0 j).foldl (ostep inUse) (Array.replicate 256 0, 0)

theorem ofold_zero (inUse : Array Bool) : ofold inUse 0 = (Array.replicate 256 0, 0) := rfl

theorem ofold_succ (inUse : Array Bool) (j : Nat) :
    ofold inUse (j + 1) = ostep inUse (ofold inUse j) j := by
  simp only [ofold, List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Nat.zero_add, Nat.one_mul]

theorem ofold_size (inUse : Array Bool) (j : Nat) : (ofold inUse j).1.size = 256 := by
  induction j with
  | zero => simp [ofold_zero]
  | succ j ih =>
    rw [ofold_succ, ostep]
    split <;> simp [ih]

theorem ofold_count (inUse : Array Bool) (j : Nat) : (ofold inUse j).2 ≤ j := by
  induction j with
  | zero => simp [ofold_zero]
  | succ j ih =>
    rw [ofold_succ, ostep]
    split <;> simp <;> omega

/-- The Oracle function is its loop, run over all 256 indices. -/
theorem makeMaps_eq_ofold (inUse : Array Bool) : makeMaps inUse = ofold inUse 256 := by
  unfold makeMaps ofold
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
  rw [Bzip2.Proofs.Rle.Split.forIn_eq_foldl _ _ _ (ostep inUse)]
  · simp only [pure_bind, Prod.mk.eta]
    rfl
  · intro a b
    unfold ostep
    split <;> rfl

theorem inUseOf_get (u : Nat → BitVec 8) (i : Nat) (hi : i < 256) :
    (inUseOf u)[i]! = (u i != 0) := by
  simp [inUseOf, getElem!_pos, hi]

/-! ## The memory -/

/-- `m` with object `sb` holding the bytes `X`. -/
def mem (m : Mem) (sb : Nat) (o : Obj) (X : Array Byte) : Mem := m.set! sb { o with bytes := X }

section
variable {m : Mem} {sb so : Nat} {o : Obj} {u : Nat → BitVec 8}

theorem lt_size_of_get? {α : Type} {a : Array α} {i : Nat} {x : α} (h : a[i]? = some x) :
    i < a.size := by
  rcases Nat.lt_or_ge i a.size with h' | h'
  · exact h'
  · simp [Array.getElem?_eq_none h'] at h

theorem mem_get (h : Hyps m sb so o u) (X : Array Byte) :
    (mem m sb o X)[sb]? = some { o with bytes := X } := by
  simp [mem, Array.set!, lt_size_of_get? h.obj]

theorem mem_set (X Y : Array Byte) :
    (mem m sb o X).set! sb { { o with bytes := X } with bytes := Y } = mem m sb o Y := by
  simp [mem, Array.set!]

theorem mem_self (h : Hyps m sb so o u) : mem m sb o o.bytes = m := by
  have hlt := lt_size_of_get? h.obj
  have : m[sb] = o := by simpa [hlt] using h.obj
  apply Array.ext
  · simp [mem]
  · intro i h1 h2
    simp only [mem, Array.set!]
    by_cases hi : sb = i
    · subst hi; simp [this]
    · exact Array.getElem_setIfInBounds_ne _ hi

/-! ### The operations, specialised -/

theorem gep_s (h : Hyps m sb so o u) (X : Array Byte) (hX : X.size = o.bytes.size)
    (n d' : Nat) (d : Int) (hd : d = d') (hn : n + d' ≤ X.size) :
    (gep (.mem sb (n : Int)) [d]).run (mem m sb o X) =
      .ok (.mem sb ((n + d' : Nat) : Int), mem m sb o X) := by
  rw [run_gep (mem_get h X) h.live (by simp [inbounds, hd]; omega)]
  simp [hd]

theorem load8_s (h : Hyps m sb so o u) (X : Array Byte) (q : Nat) (hq : q < X.size)
    (v : BitVec 8) (hv : X[q]! = .val v) :
    (load 8 (.mem sb (q : Int)) 1).run (mem m sb o X) = .ok (Bits.ofBitVec v, mem m sb o X) := by
  apply run_load (mem_get h X) h.live (by omega) (by simp; omega) (by simp)
  rw [show ((q : Nat) : Int).toNat = q by omega, readBytes_one _ _ hq, hv]
  simp [decode, decodeNat]

theorem load32_s (h : Hyps m sb so o u) (X : Array Byte) (q : Nat) (hq : q + 4 ≤ X.size)
    (ha : q % 4 = 0) (v : BitVec 32)
    (hv : ∀ k < 4, X[q + k]! = .val (v.extractLsb' (8 * k) 8)) :
    (load 32 (.mem sb (q : Int)) 4).run (mem m sb o X) = .ok (Bits.ofBitVec v, mem m sb o X) := by
  apply run_load (mem_get h X) h.live (by omega) (by simp; omega) (by omega)
  rw [show ((q : Nat) : Int).toNat = q by omega, readBytes_four _ _ hq]
  have e0 := hv 0 (by omega)
  rw [Nat.add_zero] at e0
  rw [e0, hv 1 (by omega), hv 2 (by omega), hv 3 (by omega)]
  exact decode_encode32 v

theorem store_s (h : Hyps m sb so o u) (X : Array Byte) {w : Nat} (v : BitVec w) (q a : Nat)
    (hq : q + w / 8 ≤ X.size) (ha : q % a = 0) :
    (store (Bits.ofBitVec v) (.mem sb (q : Int)) a).run (mem m sb o X) =
      .ok ((), mem m sb o (writeBytes X q (encode w v))) := by
  have ha' : ((q : Nat) : Int) % (a : Nat) = 0 := by
    rw [← Int.natCast_mod, ha]; rfl
  rw [run_store (mem_get h X) h.live h.writable (by omega) (by simp; omega) ha']
  rw [show ((q : Nat) : Int).toNat = q by omega, mem_set]

end

/-! ## `BitVec` facts, as `Nat` facts (as in `fn/makeMaps_d/Proof.lean`) -/

theorem toInt_ofNat32 (j : Nat) (h : j < 2 ^ 31) : (BitVec.ofNat 32 j).toInt = j := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  split <;> omega

theorem slt_ofNat32 (j a : Nat) (hj : j < 2 ^ 31) (ha : a < 2 ^ 31) :
    BitVec.slt (BitVec.ofNat 32 j) (BitVec.ofNat 32 a) = decide (j < a) := by
  rw [BitVec.slt, toInt_ofNat32 j hj, toInt_ofNat32 a ha]
  simp

theorem toInt_signExtend_ofNat32 (j : Nat) (h : j < 2 ^ 31) :
    ((BitVec.ofNat 32 j).signExtend 64).toInt = j := by
  rw [BitVec.toInt_signExtend_of_le (by omega), toInt_ofNat32 j h]

theorem saddOverflow_one (v : Nat) (h : v + 1 < 2 ^ 31) :
    BitVec.saddOverflow (BitVec.ofNat 32 v) 1 = false := by
  have h1 : (1 : BitVec 32) = BitVec.ofNat 32 1 := rfl
  rw [BitVec.saddOverflow, h1, toInt_ofNat32 v (by omega), toInt_ofNat32 1 (by omega)]
  simp
  omega

theorem ofNat_add_one32 (v : Nat) : BitVec.ofNat 32 v + 1 = BitVec.ofNat 32 (v + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

theorem zero32 : (0 : BitVec 32) = BitVec.ofNat 32 0 := rfl

theorem c256 : (256 : BitVec 32) = BitVec.ofNat 32 256 := rfl

theorem setWidth_ofNat32 (j : Nat) : (BitVec.ofNat 32 j).setWidth 8 = BitVec.ofNat 8 j := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd j (by decide)

/-! ## The loop's memory -/

theorem encode32_length (v : BitVec 32) : (encode 32 v).length = 4 := by simp [encode]

theorem bytesOf_size (B : Array Byte) (so : Nat) (inUse : Array Bool) (r : Array UInt8 × Nat)
    (j : Nat) : (bytesOf B so inUse r j).size = B.size := by
  simp [bytesOf]

theorem bytesOf_get (B : Array Byte) (so : Nat) (inUse : Array Bool) (r : Array UInt8 × Nat)
    (j p : Nat) (hp : p < B.size) :
    (bytesOf B so inUse r j)[p]! =
      if so + 124 ≤ p ∧ p < so + 128 then
        .val ((BitVec.ofNat 32 r.2).extractLsb' (8 * (p - (so + 124))) 8)
      else if so + 384 ≤ p ∧ p < so + 384 + j ∧ inUse[p - (so + 384)]! = true then
        .val (r.1[p - (so + 384)]!).toBitVec
      else B[p]! := by
  rw [getElem!_pos _ p (by rw [bytesOf_size]; exact hp)]
  simp [bytesOf, getElem!_pos B p hp]

/-- `inUse` is not written. -/
theorem bytesOf_inUse (B : Array Byte) (so : Nat) (inUse : Array Bool) (r : Array UInt8 × Nat)
    (j : Nat) (hB : so + 640 ≤ B.size) (i : Nat) (hi : i < 256) :
    (bytesOf B so inUse r j)[so + 128 + i]! = B[so + 128 + i]! := by
  rw [bytesOf_get _ _ _ _ _ _ (by omega), ite_neg (by omega), ite_neg (by omega)]

/-- `nInUse` holds the count. -/
theorem bytesOf_nInUse (B : Array Byte) (so : Nat) (inUse : Array Bool) (r : Array UInt8 × Nat)
    (j : Nat) (hB : so + 640 ≤ B.size) (k : Nat) (hk : k < 4) :
    (bytesOf B so inUse r j)[so + 124 + k]! =
      .val ((BitVec.ofNat 32 r.2).extractLsb' (8 * k) 8) := by
  rw [bytesOf_get _ _ _ _ _ _ (by omega), ite_pos (by omega),
    show so + 124 + k - (so + 124) = k by omega]

/-- The first store (`compress.c:109`, `nInUse = 0`) gives the memory of no index done. -/
theorem bytesOf_init (B : Array Byte) (so : Nat) (inUse : Array Bool) :
    writeBytes B (so + 124) (encode 32 (BitVec.ofNat 32 0)) =
      bytesOf B so inUse (ofold inUse 0) 0 := by
  apply ext!
  · rw [writeBytes_size, bytesOf_size]
  · intro p hp
    have hp' : p < B.size := by rwa [writeBytes_size] at hp
    rw [writeBytes_get _ _ _ _ hp', bytesOf_get _ _ _ _ _ _ hp', encode32_length]
    by_cases hA : so + 124 ≤ p ∧ p < so + 124 + 4
    · rw [ite_pos hA, ite_pos (by omega), encode32]
      obtain ⟨k, hk, rfl⟩ : ∃ k, k < 4 ∧ p = so + 124 + k := ⟨p - (so + 124), by omega, by omega⟩
      rw [show so + 124 + k - (so + 124) = k by omega]
      interval_cases k <;> rfl
    · rw [ite_neg hA, ite_neg (by omega), ite_neg (by omega)]

/-- An iteration with `inUse[j] = 0` writes nothing, and the Oracle's state does not change. -/
theorem bytesOf_skip (B : Array Byte) (so : Nat) (inUse : Array Bool) (r : Array UInt8 × Nat)
    (j : Nat) (hj : inUse[j]! = false) :
    bytesOf B so inUse r j = bytesOf B so inUse r (j + 1) := by
  apply ext!
  · rw [bytesOf_size, bytesOf_size]
  · intro p hp
    have hp' : p < B.size := by rwa [bytesOf_size] at hp
    rw [bytesOf_get _ _ _ _ _ _ hp', bytesOf_get _ _ _ _ _ _ hp']
    have hc : (so + 384 ≤ p ∧ p < so + 384 + j ∧ inUse[p - (so + 384)]! = true) ↔
        (so + 384 ≤ p ∧ p < so + 384 + (j + 1) ∧ inUse[p - (so + 384)]! = true) := by
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, ?_, h3⟩
        rcases Nat.lt_or_ge p (so + 384 + j) with h | h
        · exact h
        · rw [show p - (so + 384) = j by omega, hj] at h3
          exact absurd h3 (by simp)
    simp only [hc]

/-- An iteration with `inUse[j] ≠ 0`: the two stores of `compress.c:112-113`, from the memory of
the Oracle's state `r` for the indices before `j`, give the memory of its next state. -/
theorem bytesOf_step (B : Array Byte) (so : Nat) (inUse : Array Bool) (r : Array UInt8 × Nat)
    (j : Nat) (hj : j < 256) (hr : r.1.size = 256) (hu : inUse[j]! = true) :
    writeBytes (writeBytes (bytesOf B so inUse r j) (so + 384 + j)
        (encode 8 ((BitVec.ofNat 32 r.2).setWidth 8))) (so + 124)
        (encode 32 (BitVec.ofNat 32 (r.2 + 1))) =
      bytesOf B so inUse (r.1.set! j r.2.toUInt8, r.2 + 1) (j + 1) := by
  rw [setWidth_ofNat32]
  have he8 : encode 8 (BitVec.ofNat 8 r.2) = [.val (BitVec.ofNat 8 r.2)] := by
    simp [encode]
  rw [he8]
  have hsz : ∀ X : Array Byte, X.size = B.size →
      (writeBytes (writeBytes X (so + 384 + j) [.val (BitVec.ofNat 8 r.2)]) (so + 124)
        (encode 32 (BitVec.ofNat 32 (r.2 + 1)))).size = B.size := by
    intro X hX; simp only [writeBytes_size, hX]
  apply ext!
  · rw [hsz _ (bytesOf_size ..), bytesOf_size]
  · intro p hp
    rw [hsz _ (bytesOf_size ..)] at hp
    rw [writeBytes_get _ _ _ _ (by simp only [writeBytes_size, bytesOf_size]; omega),
      writeBytes_get _ _ _ _ (by simp only [bytesOf_size]; omega),
      bytesOf_get _ _ _ _ _ _ hp, bytesOf_get _ _ _ _ _ _ hp, encode32_length,
      List.length_singleton]
    by_cases hA : so + 124 ≤ p ∧ p < so + 124 + 4
    · simp only [hA, encode32]
      obtain ⟨k, hk, rfl⟩ : ∃ k, k < 4 ∧ p = so + 124 + k := ⟨p - (so + 124), by omega, by omega⟩
      rw [show so + 124 + k - (so + 124) = k by omega]
      interval_cases k <;> rfl
    · simp only [hA, ↓reduceIte]
      by_cases hP : p = so + 384 + j
      · subst hP
        have h1 : so + 384 + j ≤ so + 384 + j ∧ so + 384 + j < so + 384 + j + 1 := by omega
        have h2 : so + 384 ≤ so + 384 + j ∧ so + 384 + j < so + 384 + (j + 1) ∧
            inUse[so + 384 + j - (so + 384)]! = true := by
          rw [show so + 384 + j - (so + 384) = j by omega]
          exact ⟨by omega, by omega, hu⟩
        simp only [h1, h2, Nat.sub_self, List.getD_cons_zero,
          show so + 384 + j - (so + 384) = j by omega]
        rw [get!_set! _ _ _ _ (by omega), ite_pos rfl, UInt8.toBitVec_ofNat']
        simp [hu]
      · have h1 : ¬(so + 384 + j ≤ p ∧ p < so + 384 + j + 1) := by omega
        have hc : (so + 384 ≤ p ∧ p < so + 384 + j ∧ inUse[p - (so + 384)]! = true) ↔
            (so + 384 ≤ p ∧ p < so + 384 + (j + 1) ∧ inUse[p - (so + 384)]! = true) := by
          constructor
          · rintro ⟨a, b, c⟩
            exact ⟨a, by omega, c⟩
          · rintro ⟨a, b, c⟩
            exact ⟨a, by omega, c⟩
        simp only [h1, hc, ↓reduceIte]
        split_ifs with h
        · rw [get!_set! _ _ _ _ (by omega), ite_neg (by omega)]
        · rfl

/-! ## The loop -/

section
variable {m : Mem} {sb so : Nat} {o : Obj} {u : Nat → BitVec 8}

/-- The memory after the first `j` iterations: `nInUse` and the used entries of `unseqToSeq`
before `j` as the Oracle's loop has them after the indices before `j`. -/
abbrev at_ (m : Mem) (sb so : Nat) (o : Obj) (u : Nat → BitVec 8) (j : Nat) : Mem :=
  mem m sb o (bytesOf o.bytes so (inUseOf u) (ofold (inUseOf u) j) j)

variable (E : Env)

/-- The loop, from its head `bb1` with `i = j`, to the return: `256 - j` iterations of at most
four blocks, then the head and the return block. -/
theorem loop (h : Hyps m sb so o u) :
    ∀ r j, j + r = 256 → ∃ k, k ≤ 4 * r + 2 ∧ ∀ fuel,
      (Step.run (step E) (fuel + k) (.bb1 (BitVec.ofNat 32 j) (.mem sb (so : Int)))).run
          (at_ m sb so o u j) = .ok ((), at_ m sb so o u 256) := by
  have hB := h.size
  intro r
  induction r with
  | zero =>
    intro j hj
    have hj' : j = 256 := by omega
    subst hj'
    refine ⟨2, le_refl _, fun fuel => ?_⟩
    rw [show fuel + 2 = fuel + 1 + 1 by omega]
    simp only [run_step_succ, step, bb1, bb22, c256, bits_simp, Bits.run_branch, run_bind, run_pure,
      slt_ofNat32 256 256 (by omega) (by omega), lt_irrefl, decide_false, Bool.false_eq_true,
      ↓reduceIte]
  | succ r ih =>
    intro j hj
    have hj256 : j < 256 := by omega
    obtain ⟨k, hk, hkf⟩ := ih (j + 1) (by omega)
    obtain ⟨R, hR⟩ : ∃ R, ofold (inUseOf u) j = R := ⟨_, rfl⟩
    have hRs : R.1.size = 256 := by rw [← hR]; exact ofold_size _ _
    have hRc : R.2 ≤ j := by rw [← hR]; exact ofold_count _ _
    have hXs : (bytesOf o.bytes so (inUseOf u) R j).size = o.bytes.size := bytesOf_size ..
    have g128 := gep_s h (bytesOf o.bytes so (inUseOf u) R j) hXs so 128 128 rfl (by omega)
    have gj := gep_s h (bytesOf o.bytes so (inUseOf u) R j) hXs (so + 128) j
      ((BitVec.ofNat 32 j).signExtend 64).toInt (toInt_signExtend_ofNat32 j (by omega))
      (by omega)
    have ld := load8_s h (bytesOf o.bytes so (inUseOf u) R j) (so + 128 + j) (by omega) (u j)
      (by rw [bytesOf_inUse _ _ _ _ _ hB j hj256, h.inUse j hj256])
    have a1 : ¬ BitVec.saddOverflow (BitVec.ofNat 32 j) 1 := by
      rw [saddOverflow_one j (by omega)]; simp
    by_cases hu : u j = 0
    · -- `inUse[j] = 0`: `bb1`, `bb3`, `bb20`, nothing written.
      have hiu : (inUseOf u)[j]! = false := by rw [inUseOf_get u j hj256, hu]; rfl
      have hnext : ofold (inUseOf u) (j + 1) = R := by
        rw [ofold_succ, hR, ostep, ite_neg (by rw [hiu]; simp)]
      refine ⟨k + 3, by omega, fun fuel => ?_⟩
      rw [show fuel + (k + 3) = fuel + k + 1 + 1 + 1 by omega, at_, hR]
      simp only [run_step_succ, step, bb1, bb3, bb20, c256, bits_simp, Bits.run_branch,
        Bits.run_index, run_bind, run_pure, slt_ofNat32 j 256 (by omega) (by omega), hj256,
        decide_true, ↓reduceIte, g128, gj, ld, hu, bne_self_eq_false, Bool.false_eq_true,
        run_add_nsw a1, ofNat_add_one32]
      rw [← hkf fuel, at_, hnext, bytesOf_skip _ _ _ _ _ hiu]
    · -- `inUse[j] ≠ 0`: `bb1`, `bb3`, `bb9`, `bb20`, the two stores.
      have hu' : (u j != 0) = true := by simpa using hu
      have hiu : (inUseOf u)[j]! = true := by rw [inUseOf_get u j hj256, hu']
      have hnext : ofold (inUseOf u) (j + 1) = (R.1.set! j R.2.toUInt8, R.2 + 1) := by
        rw [ofold_succ, hR, ostep, ite_pos hiu]
      obtain ⟨Y, hY⟩ : ∃ Y, writeBytes (bytesOf o.bytes so (inUseOf u) R j) (so + 384 + j)
          (encode 8 ((BitVec.ofNat 32 R.2).setWidth 8)) = Y := ⟨_, rfl⟩
      have hYs : Y.size = o.bytes.size := by rw [← hY, writeBytes_size, hXs]
      have g124 := gep_s h (bytesOf o.bytes so (inUseOf u) R j) hXs so 124 124 rfl (by omega)
      have g384 := gep_s h (bytesOf o.bytes so (inUseOf u) R j) hXs so 384 384 rfl (by omega)
      have l1 := load32_s h (bytesOf o.bytes so (inUseOf u) R j) (so + 124) (by omega)
        (by have := h.align; omega) (BitVec.ofNat 32 R.2)
        (fun k hk => bytesOf_nInUse _ _ _ _ _ hB k hk)
      have gj' := gep_s h (bytesOf o.bytes so (inUseOf u) R j) hXs (so + 384) j
        ((BitVec.ofNat 32 j).signExtend 64).toInt (toInt_signExtend_ofNat32 j (by omega))
        (by omega)
      have s1 := store_s h (bytesOf o.bytes so (inUseOf u) R j)
        ((BitVec.ofNat 32 R.2).setWidth 8) (so + 384 + j) 1 (by omega) (by omega)
      rw [hY] at s1
      have g124' := gep_s h Y hYs so 124 124 rfl (by omega)
      have l2 := load32_s h Y (so + 124) (by omega) (by have := h.align; omega)
        (BitVec.ofNat 32 R.2) (fun k hk => by
          rw [← hY, writeBytes_get _ _ _ _ (by rw [hXs]; omega), ite_neg (by simp [encode]; omega),
            bytesOf_nInUse _ _ _ _ _ hB k hk])
      have a2 : ¬ BitVec.saddOverflow (BitVec.ofNat 32 R.2) 1 := by
        rw [saddOverflow_one R.2 (by omega)]; simp
      have s2 := store_s h Y (BitVec.ofNat 32 (R.2 + 1)) (so + 124) 4 (by omega)
        (by have := h.align; omega)
      refine ⟨k + 4, by omega, fun fuel => ?_⟩
      rw [show fuel + (k + 4) = fuel + k + 1 + 1 + 1 + 1 by omega, at_, hR]
      simp only [run_step_succ, step, bb1, bb3, bb9, bb20, c256, bits_simp, Bits.run_branch,
        Bits.run_index, run_bind, run_pure, slt_ofNat32 j 256 (by omega) (by omega), hj256,
        decide_true, ↓reduceIte, g128, gj, ld, hu', g124, l1, g384, gj', s1, g124', l2,
        run_add_nsw a2, s2, run_add_nsw a1, ofNat_add_one32]
      rw [← hkf fuel, at_, hnext, ← bytesOf_step _ _ _ _ _ hj256 hRs hiu, hY]

/-- The fuel the run needs: the entry block, 256 iterations of at most four blocks, the loop
head and the return block. -/
def fuelBound : Nat := 1027

/-- **L2: `makeMaps_e` refines the Oracle's `makeMaps`.** Under `Hyps`, the run returns, with no
undefined behaviour, within `fuelBound` blocks, and leaves the `EState`'s object with `nInUse`
holding `(makeMaps (inUseOf u)).2` and `unseqToSeq[i]` holding `(makeMaps (inUseOf u)).1[i]` for
each `i < 256` in use (`bytesOf`), every other byte of every object as it was. The memory is
`after m sb so o u` (`Spec.lean`), written out. -/
theorem makeMaps_e_refines (E : Env) (m : Mem) (sb so : Nat) (o : Obj) (u : Nat → BitVec 8)
    (_hs : StackRoom E m 0) (h : Hyps m sb so o u) :
    ∃ k, k ≤ fuelBound ∧ ∀ fuel,
      (lifted E (fuel + k) (.mem sb (so : Int))).run m =
        .ok ((), m.set! sb
          { o with bytes := bytesOf o.bytes so (inUseOf u) (makeMaps (inUseOf u)) 256 }) := by
  have hB := h.size
  obtain ⟨k, hk, hkf⟩ := loop E h 256 0 rfl
  refine ⟨k + 1, by unfold fuelBound; omega, fun fuel => ?_⟩
  have g := gep_s h o.bytes rfl so 124 124 rfl (by omega)
  have st := store_s h o.bytes (0 : BitVec 32) (so + 124) 4 (by omega)
    (by have := h.align; omega)
  rw [mem_self h] at g st
  have h0 : mem m sb o (writeBytes o.bytes (so + 124) (encode 32 (0 : BitVec 32))) =
      at_ m sb so o u 0 := by
    rw [at_, zero32, bytesOf_init]
  have hafter : after m sb so o u = at_ m sb so o u 256 := by
    rw [after, makeMaps_eq_ofold]; rfl
  rw [← Nat.add_assoc, lifted, run_step_succ]
  simp only [step, bb, run_bind, g, st, run_pure, h0]
  rw [zero32, hkf fuel, ← hafter]
  rfl

/-- **L1: `makeMaps_e` is safe and returns.** Under `Hyps` (`Spec.lean`), given enough fuel the
lifted C returns normally: no undefined behaviour, no running out of fuel. -/
theorem makeMaps_e_safe (E : Env) (m : Mem) (sb so : Nat) (o : Obj) (u : Nat → BitVec 8)
    (hs : StackRoom E m 0) (h : Hyps m sb so o u) :
    ∃ k, ∀ fuel, ∃ r m', (lifted E (fuel + k) (.mem sb (so : Int))).run m = .ok (r, m') := by
  obtain ⟨k, _, hk⟩ := makeMaps_e_refines E m sb so o u hs h
  exact ⟨k, fun fuel => ⟨(), after m sb so o u, hk fuel⟩⟩

/-- `entry`, as `Env.call` runs it, meets `Spec` (`Spec.lean`) with at least `fuelBound` fuel,
in any `Env`. -/
theorem entry_spec (E : Env) (fuel : Nat) (hfuel : fuelBound ≤ fuel) : Spec E (entry E fuel) := by
  intro m sb so o u hs h
  obtain ⟨k, hk, hkf⟩ := makeMaps_e_refines E m sb so o u hs h
  have e := hkf (fuel - k)
  rw [show fuel - k + k = fuel by omega] at e
  simp only [entry, Val.asPtr, pure_bind, run_bind, e, run_pure]
  rfl

end

end Bzip2.Bridge.Fn.makeMaps_e
