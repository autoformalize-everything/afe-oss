import fn.makeMaps_d.Lifted
import fn.makeMaps_d.Mem
import fn.makeMaps_d.Spec

/-!
# `makeMaps_d` is safe and returns (`decompress.c:26-36`)

`Bzip2.Bridge.Fn.makeMaps_d.lifted` is `makeMaps_d` as `bridge/tools/lift_llvm.py` lifts it from
Clang's LLVM IR: six blocks, one loop over `i < 256` (`decompress.c:31`). It writes
`s->nInUse` (byte 3192 of `DState`, `bzlib_private.h:394`), reads `s->inUse[i]` (byte 3196 on,
`bzlib_private.h:395`) and writes `s->seqToUnseq[s->nInUse]` (byte 3468 on,
`bzlib_private.h:397`).

`makeMaps_d_safe` (L1): for `s` pointing at byte `so` (a multiple of 8) of a live, writable
object with room for the fields up to `seqToUnseq`, whose 256 `inUse` bytes are defined, given
enough fuel the run returns with no undefined behaviour. `makeMaps_d_returns` gives the memory it
returns: only the `DState` object changed, `nInUse` holds the number `n` of `i < 256` with
`inUse[i] ≠ 0`, `seqToUnseq[0 ..< n]` holds those `i` in increasing order, and every other byte is
as it was. There is no Oracle function of `makeMaps_d` (`trial/oracle-map.tsv`), so L1 is its
highest level.

The proof keeps the memory as the object's old bytes with the two fields written for the indices
seen so far (`bytesAt`), and takes the loop head `bb1` to the return by induction on the indices
left (`loop`).
-/

namespace Bzip2.Bridge.Fn.makeMaps_d

open Bzip2.Bridge

theorem usedUpTo_succ (u : Nat → BitVec 8) (j : Nat) :
    usedUpTo u (j + 1) = usedUpTo u j ++ (if u j != 0 then [j] else []) := by
  simp only [usedUpTo, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]

theorem usedUpTo_length (u : Nat → BitVec 8) (j : Nat) : (usedUpTo u j).length ≤ j :=
  (List.length_filter_le _ _).trans (by simp)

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
    (ha : q % 8 = 0) (v : BitVec 32)
    (hv : ∀ k < 4, X[q + k]! = .val (v.extractLsb' (8 * k) 8)) :
    (load 32 (.mem sb (q : Int)) 8).run (mem m sb o X) = .ok (Bits.ofBitVec v, mem m sb o X) := by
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

/-! ## `BitVec` facts, as `Nat` facts (as in `fn/BZ2_hbAssignCodes/Proof.lean`) -/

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

theorem seqBytes_length (l : List Nat) : (seqBytes l).length = l.length := by simp [seqBytes]

theorem bytesAt_size (B : Array Byte) (so : Nat) (l : List Nat) :
    (bytesAt B so l).size = B.size := by
  simp only [bytesAt, writeBytes_size]

/-- `inUse` is not written. -/
theorem bytesAt_inUse (B : Array Byte) (so : Nat) (l : List Nat) (hB : so + 3724 ≤ B.size)
    (i : Nat) (hi : i < 256) : (bytesAt B so l)[so + 3196 + i]! = B[so + 3196 + i]! := by
  unfold bytesAt
  rw [writeBytes_get _ _ _ _ (by rw [writeBytes_size]; omega), encode32_length,
    ite_neg (by omega), writeBytes_get _ _ _ _ (by omega), ite_neg (by omega)]

/-- `nInUse` holds `l.length`. -/
theorem bytesAt_nInUse (B : Array Byte) (so : Nat) (l : List Nat) (hB : so + 3724 ≤ B.size)
    (k : Nat) (hk : k < 4) :
    (bytesAt B so l)[so + 3192 + k]! =
      .val ((BitVec.ofNat 32 l.length).extractLsb' (8 * k) 8) := by
  unfold bytesAt
  rw [writeBytes_get _ _ _ _ (by rw [writeBytes_size]; omega), encode32_length,
    ite_pos (by omega), show so + 3192 + k - (so + 3192) = k by omega, encode32]
  interval_cases k <;> rfl

theorem seqBytes_getD_append (l : List Nat) (j i : Nat) :
    (seqBytes (l ++ [j])).getD i default =
      if i < l.length then (seqBytes l).getD i default
      else if i = l.length then .val (BitVec.ofNat 8 j) else default := by
  simp only [seqBytes, List.map_append, List.map_cons, List.map_nil]
  by_cases h1 : i < l.length
  · rw [ite_pos h1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simpa using h1)]
  · rw [ite_neg h1, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simpa using h1)]
    by_cases h2 : i = l.length
    · subst h2; simp
    · rw [ite_neg h2]
      simp only [List.length_map]
      rw [List.getElem?_eq_none (by simp; omega)]
      rfl

/-- One iteration with `inUse[j] ≠ 0`: the two stores of `decompress.c:33-34`, from the memory of
the indices before `j`, give the memory of the indices up to `j`. -/
theorem bytesAt_step (B : Array Byte) (so : Nat) (l : List Nat) (j : Nat) :
    writeBytes (writeBytes (bytesAt B so l) (so + 3468 + l.length)
        (encode 8 ((BitVec.ofNat 32 j).setWidth 8))) (so + 3192)
        (encode 32 (BitVec.ofNat 32 (l.length + 1))) = bytesAt B so (l ++ [j]) := by
  rw [show l.length + 1 = (l ++ [j]).length by simp, setWidth_ofNat32]
  have he8 : encode 8 (BitVec.ofNat 8 j) = [.val (BitVec.ofNat 8 j)] := by
    simp [encode]
  rw [he8]
  apply ext!
  · simp only [writeBytes_size, bytesAt]
  · intro p hp
    have hp' : p < B.size := by simpa only [writeBytes_size, bytesAt_size] using hp
    unfold bytesAt
    rw [writeBytes_get _ _ _ _ (by simp only [writeBytes_size]; omega),
      writeBytes_get _ _ _ _ (by simp only [writeBytes_size]; omega),
      writeBytes_get _ _ _ _ (by simp only [writeBytes_size]; omega),
      writeBytes_get _ _ _ _ (by omega),
      writeBytes_get _ _ _ _ (by simp only [writeBytes_size]; omega),
      writeBytes_get _ _ _ _ (by omega)]
    simp only [encode32_length, seqBytes_length, List.length_cons, List.length_nil,
      List.length_append]
    by_cases hA : so + 3192 ≤ p ∧ p < so + 3192 + 4
    · rw [ite_pos hA, ite_pos hA]
    · rw [ite_neg hA, ite_neg hA, ite_neg hA, seqBytes_getD_append]
      by_cases hB' : p = so + 3468 + l.length
      · subst hB'
        rw [ite_pos (by omega), ite_pos (by omega), ite_neg (by omega), ite_pos (by omega)]
        simp
      · rw [ite_neg (by omega)]
        by_cases hC : so + 3468 ≤ p ∧ p < so + 3468 + l.length
        · rw [ite_pos hC, ite_pos (by omega), ite_pos (by omega)]
        · rw [ite_neg hC, ite_neg (by omega)]


/-! ## The loop -/

section
variable {m : Mem} {sb so : Nat} {o : Obj} {u : Nat → BitVec 8}

/-- The memory after the first `j` iterations: `nInUse` and `seqToUnseq` written for the indices
before `j`. -/
abbrev at_ (m : Mem) (sb so : Nat) (o : Obj) (u : Nat → BitVec 8) (j : Nat) : Mem :=
  mem m sb o (bytesAt o.bytes so (usedUpTo u j))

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
    obtain ⟨l, hl⟩ : ∃ l, usedUpTo u j = l := ⟨_, rfl⟩
    have hlen : l.length < 256 := by rw [← hl]; have := usedUpTo_length u j; omega
    have hXs : (bytesAt o.bytes so l).size = o.bytes.size := bytesAt_size _ _ _
    have g3196 := gep_s h (bytesAt o.bytes so l) hXs so 3196 3196 rfl (by omega)
    have gj := gep_s h (bytesAt o.bytes so l) hXs (so + 3196) j
      ((BitVec.ofNat 32 j).signExtend 64).toInt (toInt_signExtend_ofNat32 j (by omega))
      (by omega)
    have ld := load8_s h (bytesAt o.bytes so l) (so + 3196 + j) (by omega) (u j)
      (by rw [bytesAt_inUse _ _ _ hB j hj256, h.inUse j hj256])
    have a1 : ¬ BitVec.saddOverflow (BitVec.ofNat 32 j) 1 := by
      rw [saddOverflow_one j (by omega)]; simp
    by_cases hu : u j = 0
    · -- `inUse[j] = 0`: `bb1`, `bb3`, `bb20`, nothing written.
      have hnext : usedUpTo u (j + 1) = l := by
        rw [usedUpTo_succ, hl]; simp [hu]
      refine ⟨k + 3, by omega, fun fuel => ?_⟩
      rw [show fuel + (k + 3) = fuel + k + 1 + 1 + 1 by omega, at_, hl]
      simp only [run_step_succ, step, bb1, bb3, bb20, c256, bits_simp, Bits.run_branch,
        Bits.run_index, run_bind, run_pure, slt_ofNat32 j 256 (by omega) (by omega), hj256,
        decide_true, ↓reduceIte, at_, g3196, gj, ld, hu, bne_self_eq_false, Bool.false_eq_true,
        run_add_nsw a1, ofNat_add_one32]
      rw [← hkf fuel, at_, hnext]
    · -- `inUse[j] ≠ 0`: `bb1`, `bb3`, `bb9`, `bb20`, the two stores.
      have hu' : (u j != 0) = true := by simpa using hu
      have hnext : usedUpTo u (j + 1) = l ++ [j] := by
        rw [usedUpTo_succ, hl, hu']; rfl
      obtain ⟨Y, hY⟩ : ∃ Y, writeBytes (bytesAt o.bytes so l) (so + 3468 + l.length)
          (encode 8 ((BitVec.ofNat 32 j).setWidth 8)) = Y := ⟨_, rfl⟩
      have hYs : Y.size = o.bytes.size := by rw [← hY, writeBytes_size, hXs]
      have g3468 := gep_s h (bytesAt o.bytes so l) hXs so 3468 3468 rfl (by omega)
      have g3192 := gep_s h (bytesAt o.bytes so l) hXs so 3192 3192 rfl (by omega)
      have l1 := load32_s h (bytesAt o.bytes so l) (so + 3192) (by omega)
        (by have := h.align; omega) (BitVec.ofNat 32 l.length)
        (fun k hk => bytesAt_nInUse _ _ _ hB k hk)
      have gl := gep_s h (bytesAt o.bytes so l) hXs (so + 3468) l.length
        ((BitVec.ofNat 32 l.length).signExtend 64).toInt
        (toInt_signExtend_ofNat32 l.length (by omega)) (by omega)
      have s1 := store_s h (bytesAt o.bytes so l) ((BitVec.ofNat 32 j).setWidth 8)
        (so + 3468 + l.length) 1 (by omega) (by omega)
      rw [hY] at s1
      have g3192' := gep_s h Y hYs so 3192 3192 rfl (by omega)
      have l2 := load32_s h Y (so + 3192) (by omega) (by have := h.align; omega)
        (BitVec.ofNat 32 l.length) (fun k hk => by
          rw [← hY, writeBytes_get _ _ _ _ (by rw [hXs]; omega), ite_neg (by simp [encode]; omega),
            bytesAt_nInUse _ _ _ hB k hk])
      have a2 : ¬ BitVec.saddOverflow (BitVec.ofNat 32 l.length) 1 := by
        rw [saddOverflow_one l.length (by omega)]; simp
      have s2 := store_s h Y (BitVec.ofNat 32 (l.length + 1)) (so + 3192) 8 (by omega)
        (by have := h.align; omega)
      refine ⟨k + 4, by omega, fun fuel => ?_⟩
      rw [show fuel + (k + 4) = fuel + k + 1 + 1 + 1 + 1 by omega, at_, hl]
      simp only [run_step_succ, step, bb1, bb3, bb9, bb20, c256, bits_simp, Bits.run_branch,
        Bits.run_index, run_bind, run_pure, slt_ofNat32 j 256 (by omega) (by omega), hj256,
        decide_true, ↓reduceIte, at_, g3196, gj, ld, hu', g3468, g3192, l1, gl, s1, g3192', l2,
        run_add_nsw a2, s2, run_add_nsw a1, ofNat_add_one32]
      rw [← hkf fuel, at_, hnext, ← bytesAt_step _ _ _ j, hY]

/-- The fuel the run needs: the entry block, 256 iterations of at most four blocks, the loop
head and the return block. -/
def fuelBound : Nat := 1027

/-- **What `makeMaps_d` does**: under `Hyps`, the run returns, with no undefined behaviour,
within `fuelBound` blocks, and leaves `after`: the `DState` object with `nInUse` holding the
number of `i < 256` with `inUse[i] ≠ 0` and `seqToUnseq` those `i` in increasing order, every
other byte of every object as it was. -/
theorem makeMaps_d_returns (h : Hyps m sb so o u) (_hroom : StackRoom E m 0) :
    ∃ k, k ≤ fuelBound ∧ ∀ fuel,
      (lifted E (fuel + k) (.mem sb (so : Int))).run m = .ok ((), after m sb so o u) := by
  have hB := h.size
  obtain ⟨k, hk, hkf⟩ := loop E h 256 0 rfl
  refine ⟨k + 1, by unfold fuelBound; omega, fun fuel => ?_⟩
  have g := gep_s h o.bytes rfl so 3192 3192 rfl (by omega)
  have st := store_s h o.bytes (0 : BitVec 32) (so + 3192) 8 (by omega)
    (by have := h.align; omega)
  rw [mem_self h] at g st
  have h0 : mem m sb o (writeBytes o.bytes (so + 3192) (encode 32 (0 : BitVec 32))) =
      at_ m sb so o u 0 := rfl
  rw [← Nat.add_assoc, lifted, run_step_succ]
  simp only [step, bb, run_bind, g, st, run_pure, h0]
  rw [zero32, hkf fuel]
  rfl

/-- **L1: `makeMaps_d` is safe and returns.** Under `Hyps` (`Spec.lean`), given enough fuel the
lifted C returns normally: no undefined behaviour, no running out of fuel. -/
theorem makeMaps_d_safe (E : Env) (m : Mem) (sb so : Nat) (o : Obj) (u : Nat → BitVec 8)
    (hs : StackRoom E m 0) (h : Hyps m sb so o u) :
    ∃ k, ∀ fuel, ∃ r m', (lifted E (fuel + k) (.mem sb (so : Int))).run m = .ok (r, m') := by
  obtain ⟨k, _, hk⟩ := makeMaps_d_returns E h hs
  exact ⟨k, fun fuel => ⟨(), after m sb so o u, hk fuel⟩⟩

/-- `entry`, as `Env.call` runs it, meets `Spec` (`Spec.lean`) with at least `fuelBound` fuel,
in any `Env`. -/
theorem entry_spec (E : Env) (fuel : Nat) (hfuel : fuelBound ≤ fuel) : Spec E (entry E fuel) := by
  intro m sb so o u hs h
  obtain ⟨k, hk, hkf⟩ := makeMaps_d_returns E h hs
  have e := hkf (fuel - k)
  rw [show fuel - k + k = fuel by omega] at e
  simp only [entry, Val.asPtr, pure_bind, run_bind, e, run_pure]

end

end Bzip2.Bridge.Fn.makeMaps_d
