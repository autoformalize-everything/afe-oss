import fn.bsW.Lifted
import fn.bsW.Layout
import Bzip2.Proofs.Compress.Parse

/-!
# `bsW` refines the Oracle's `BitWriter.writeBits` (L2), and meets the Spec's bit order (L4)

`bsW (EState* s, Int32 n, UInt32 v)` (`compress.c:71-78`):

```c
   bsNEEDW ( n );                                  // compress.c:75, the loop of compress.c:60-66
   s->bsBuff |= (v << (32 - s->bsLive - n));       // compress.c:76
   s->bsLive += n;                                 // compress.c:77
```

The lifted code (`fn/bsW/Lifted.lean`) has four blocks: `bb` (entry), `bb3` (the loop's test
`s->bsLive >= 8`, `compress.c:60`), `bb6` (the loop's body, `compress.c:61-65`) and `bb26`
(`compress.c:76-77`). `loop` runs the loop for any number of iterations, `run_eq` the whole
function, from the memory shape `cur` (`Layout.lean`). Then:

* `bsW_refines` (L2): with the preconditions `Hyps`, the run returns without undefined behaviour,
  the memory it leaves is given exactly (`numZ`, `bsBuff`, `bsLive` and the bytes
  `zbits[numZ .. numZ + bsLive / 8)` change, nothing else), and the Oracle's writer of the state
  it leaves is `BitWriter.writeBits n v` of the Oracle's writer of the state it started from
  (`writer`, `Writer.lean`: the abstraction `trial/oracle-map.tsv` gives).
* `bsW_spec` (L4): chained with the project's `Oracle ⊑ Spec` theorem for the writer,
  `Bzip2.Proofs.Compress.Writer.writeBits_spec`: the bits the state holds (`zbits[0..numZ)` in
  the Spec's bit order, `Bzip2.Spec.Format.bits`, then the top `bsLive` bits of `bsBuff`) become
  those it held followed by the low `n` bits of `v`, most significant first, which the Spec's
  reader of an `n`-bit field, `Bzip2.Spec.Format.readNat n`, reads back as `v`
  (`Bzip2.Proofs.Compress.Parse.reads_readNat`).
-/

namespace Bzip2.Bridge.Fn.bsW

open Bzip2.Bridge
open Bzip2.Oracle.BitIO Bzip2.Proofs.Compress.Writer Bzip2.Proofs.Huffman.Tables

theorem set!_self {m : Mem} {b : Nat} {o : Obj} (h : m[b]? = some o) : m.set! b o = m := by
  have hlt := lt_size_of_get? h
  have : m[b] = o := by simpa [hlt] using h
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.set!]
    by_cases hi : b = i
    · subst hi; simp [this]
    · exact Array.getElem_setIfInBounds_ne _ hi

/-- `topBytes`, one byte at the end. -/
theorem topBytes_succ (b : BitVec 32) (r : Nat) (D : List UInt8) :
    D ++ [topByte b] ++ topBytes (b <<< (8 : Nat)) r = D ++ topBytes b (r + 1) := by
  simp [topBytes]

theorem shiftLeft_eight (b : BitVec 32) (r : Nat) :
    b <<< (8 : Nat) <<< (8 * r) = b <<< (8 * (r + 1)) := by
  rw [← BitVec.shiftLeft_add, show 8 + 8 * r = 8 * (r + 1) by ring]

section
variable {m : Mem} {sb so zb zo : Nat} {os oz : Obj} {Z : List UInt8} {buff : BitVec 32}
  {live n : Nat} {v : UInt32}
variable (E : Env)

/-- The loop `while (s->bsLive >= 8) { ... }` (`compress.c:60-66`): from its head `bb3` with
`numZ = D.length`, `bsBuff = b` and `bsLive = l`, where `zbits` holds `D` from `Z.length` on, the
run reaches the block after it, `bb26`, having moved the `r = l / 8` top bytes of `b` to
`zbits[D.length ..]` (`topBytes b r`), shifted `b` left by `8 r` and left `l % 8` in `bsLive`,
in `2 * r + 1` blocks. -/
theorem loop (h : Hyps m sb so zb zo os oz Z buff live n v) :
    ∀ r (D : List UInt8) (b : BitVec 32) (l : Nat), l / 8 = r → l ≤ 32 →
      Z.length ≤ D.length → D.length + r = Z.length + live / 8 → ∀ fuel,
      (Step.run (step E) (fuel + (2 * r + 1))
          (.bb3 (.mem sb so) (BitVec.ofNat 32 n) v.toBitVec)).run
          (cur m sb so os zb oz (BitVec.ofNat 32 D.length) b (BitVec.ofNat 32 l)
            (zbk oz.bytes zo Z.length D)) =
        (Step.run (step E) fuel (.bb26 (.mem sb so) (BitVec.ofNat 32 n) v.toBitVec)).run
          (cur m sb so os zb oz (BitVec.ofNat 32 (D.length + r)) (b <<< (8 * r))
            (BitVec.ofNat 32 (l % 8)) (zbk oz.bytes zo Z.length (D ++ topBytes b r))) := by
  have hz := h.numZ_lt
  intro r
  induction r with
  | zero =>
    intro D b l hl hl32 hD hDr fuel
    have hl8 : ¬ (8 ≤ l) := by omega
    rw [show D.length + 0 = D.length from rfl, Nat.mul_zero, BitVec.shiftLeft_zero,
      Nat.mod_eq_of_lt (by omega), topBytes, List.append_nil,
      show fuel + (2 * 0 + 1) = fuel + 1 by rfl, run_step_succ]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, step, bb3, run_bind, gep_s h 644 (by norm_num) (by norm_num), load_live h,
      sle_eight l (by omega), hl8, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]
  | succ r ih =>
    intro D b l hl hl32 hD hDr fuel
    have hl8 : 8 ≤ l := by omega
    have e := ih (D ++ [topByte b]) (b <<< (8 : Nat)) (l - 8) (by omega) (by omega)
      (by simp; omega) (by simp; omega) fuel
    rw [List.length_append, List.length_singleton, topBytes_succ, shiftLeft_eight,
      show D.length + 1 + r = D.length + (r + 1) by omega,
      show (l - 8) % 8 = l % 8 by omega] at e
    rw [show fuel + (2 * (r + 1) + 1) = fuel + (2 * r + 1) + 1 + 1 by ring]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, run_step_succ, step, bb3, run_bind, gep_s h 644 (by norm_num) (by norm_num),
      load_live h, sle_eight l (by omega), hl8, decide_true, ↓reduceIte, run_pure,
      bb6, gep_s h 640 (by norm_num) (by norm_num), load_buff h,
      run_lshr (show (24 : BitVec 32).toNat < 32 by decide),
      show (24 : BitVec 32).toNat = 24 from rfl,
      gep_s h 80 (by norm_num) (by norm_num), loadPtr_zbits h,
      gep_s h 116 (by norm_num) (by norm_num), load_numZ h,
      gep_z h D.length (by omega), store_z h D hD (by omega),
      run_add_nsw (a := BitVec.ofNat 32 D.length) (b := 1)
        (by rw [saddOverflow_one D.length (by omega)]; simp),
      ofNat_add_one32, store_numZ h,
      run_shl (a := b) (b := (8 : BitVec 32)) (by decide),
      show (8 : BitVec 32).toNat = 8 from rfl, store_buff h,
      run_sub_nsw (a := BitVec.ofNat 32 l) (b := 8)
        (by rw [ssubOverflow_eight l hl8 (by omega)]; simp),
      ofNat_sub_eight32 l hl8 (by omega), store_live h]
    exact e

/-- `m` itself, as `cur`: the fields hold `Z.length`, `buff` and `live`. -/
theorem cur_start (h : Hyps m sb so zb zo os oz Z buff live n v) :
    cur m sb so os zb oz (BitVec.ofNat 32 Z.length) buff (BitVec.ofNat 32 live)
      (zbk oz.bytes zo Z.length Z) = m := by
  unfold cur
  rw [est_self h.s_size h.numZ_bytes h.buff_bytes h.live_bytes, zbk_self le_rfl,
    show ({ os with bytes := os.bytes } : Obj) = os from rfl, set!_self h.s_obj,
    show ({ oz with bytes := oz.bytes } : Obj) = oz from rfl, set!_self h.z_obj]

/-- The run, block by block: the entry block, the loop (`loop`, `2 * (live / 8) + 1` blocks)
and `bb26` (`compress.c:76-77`): `2 * (live / 8) + 3` blocks. -/
theorem run_eq (h : Hyps m sb so zb zo os oz Z buff live n v) (fuel : Nat) :
    (lifted E (fuel + (2 * (live / 8) + 3)) (.mem sb so) (BitVec.ofNat 32 n) v.toBitVec).run m =
      .ok ((), cur m sb so os zb oz (BitVec.ofNat 32 (Z.length + live / 8))
        (buff <<< (8 * (live / 8)) ||| v.toBitVec <<< (32 - live % 8 - n))
        (BitVec.ofNat 32 (live % 8 + n))
        (zbk oz.bytes zo Z.length (Z ++ topBytes buff (live / 8)))) := by
  have hl := h.live_le
  have hn1 := h.n_pos
  have hn2 := h.n_le
  have hloop := loop E h (live / 8) Z buff live rfl hl le_rfl rfl (fuel + 1)
  unfold lifted
  rw [show fuel + (2 * (live / 8) + 3) = fuel + 1 + (2 * (live / 8) + 1) + 1 by ring]
  conv_lhs => rw [← cur_start h]
  -- the entry block
  rw [run_step_succ]
  simp only [bits_simp, Bits.run_branch, Bits.run_index, step, bb, run_pure]
  -- `compress.c:60-66`
  rw [hloop]
  -- `compress.c:76-77`
  rw [run_step_succ]
  simp only [bits_simp, Bits.run_branch, Bits.run_index, step, bb26, run_bind, gep_s h 644 (by norm_num) (by norm_num), load_live h,
    run_sub_nsw (a := (32 : BitVec 32)) (b := BitVec.ofNat 32 (live % 8))
      (by rw [ssubOverflow_thirtytwo (live % 8) (by omega)]; simp),
    thirtytwo_sub32 (live % 8) (by omega),
    run_sub_nsw (a := BitVec.ofNat 32 (32 - live % 8)) (b := BitVec.ofNat 32 n)
      (by rw [ssubOverflow_ofNat32 (32 - live % 8) n (by omega) (by omega)]; simp),
    ofNat_sub32 (32 - live % 8) n (by omega) (by omega),
    run_shl (a := v.toBitVec) (b := BitVec.ofNat 32 (32 - live % 8 - n))
      (by rw [toNat_ofNat32 _ (by omega)]; omega),
    toNat_ofNat32 (32 - live % 8 - n) (by omega),
    gep_s h 640 (by norm_num) (by norm_num), load_buff h, store_buff h,
    run_add_nsw (a := BitVec.ofNat 32 (live % 8)) (b := BitVec.ofNat 32 n)
      (by rw [saddOverflow_ofNat32 (live % 8) n (by omega)]; simp),
    ofNat_add32, store_live h, run_pure]

/-- After the call, `zbits[0..numZ)` holds `Z ++ T`: the bytes `Z` were there (`Hyps.z_bytes`),
and `zbk` put `T` after them. -/
theorem zbk_append (h : Hyps m sb so zb zo os oz Z buff live n v) (T : List UInt8)
    (hT : zo + Z.length + T.length ≤ oz.bytes.size) :
    ∀ i < (Z ++ T).length,
      (zbk oz.bytes zo Z.length (Z ++ T))[zo + i]! = .val (Z ++ T)[i]!.toBitVec := by
  intro i hi
  rw [List.length_append] at hi
  rw [zbk_get! (by omega), zbkByte]
  by_cases hiz : i < Z.length
  · rw [ite_neg (by omega), h.z_bytes i hiz, List.getElem!_eq_getElem?_getD,
      List.getElem!_eq_getElem?_getD, List.getElem?_append_left hiz]
  · rw [ite_pos (by simp only [List.length_append]; omega), Nat.add_sub_cancel_left]

/-- The memory `run_eq` leaves holds the writer `(Z ++ T, bb, l)`, when `numZ` holds
`(Z ++ T).length`. -/
theorem holds_cur (h : Hyps m sb so zb zo os oz Z buff live n v) (T : List UInt8)
    (hT : zo + Z.length + T.length ≤ oz.bytes.size) (bb : BitVec 32) (l : Nat) :
    Holds (cur m sb so os zb oz (BitVec.ofNat 32 (Z.length + T.length)) bb (BitVec.ofNat 32 l)
      (zbk oz.bytes zo Z.length (Z ++ T))) sb so zb zo (Z ++ T) bb l := by
  have hs := h.s_size
  refine ⟨⟨_, cur_sb h _ _ _ _, by simp only [est_size]; omega, ?_, ?_, ?_, ?_⟩,
    ⟨_, cur_zb h _ _ _ _, by simp only [zbk_size, List.length_append]; omega,
      zbk_append h T hT⟩⟩
  · rw [readBytes_est_low (by omega) hs, h.zbits_ptr]
  · rw [readBytes_est_nz hs, List.length_append]
  · rw [readBytes_est_bb hs]
  · rw [readBytes_est_bl hs]

/-- Enough fuel for every call that meets `Hyps`: `2 * (32 / 8) + 3` blocks (`live ≤ 32`). -/
def fuelBound : Nat := 11

/-- **`bsW` refines the Oracle (L2).** In any `Env`, for every call `bsW (s, n, v)` that meets
`Hyps` (`s` at byte `so` of the `EState`'s object `sb`, `s->zbits` at byte `zo` of another object
`zb`, the `EState` holding the C's bit writer: the bytes `Z` in `zbits[0..numZ)`, `buff` in
`bsBuff` and `live ≤ 32` in `bsLive`; `1 ≤ live % 8 + n ≤ 32` and `v < 2 ^ n`): with
`k ≤ 11` blocks of fuel, or more, the lifted C returns without undefined behaviour and leaves
the memory `m'`, given exactly: in the `EState`, `numZ`, `bsBuff` and `bsLive` hold
`Z'.length = numZ + live / 8`, `buff'` and `live'`; in `zbits`'s object, the bytes
`zbits[numZ .. numZ + live / 8)` hold the `live / 8` top bytes of `buff` (`topBytes`); every
other byte of these two objects, and every other object, is unchanged. The memory `m'` holds the
writer `(Z', buff', live')` (`Holds`), and the Oracle's writer of that state is
`Oracle.BitIO.BitWriter.writeBits n v` of the Oracle's writer of the state `m` holds
(`writer`, the abstraction of `trial/oracle-map.tsv`). -/
theorem bsW_refines (h : Hyps m sb so zb zo os oz Z buff live n v) :
    ∃ k, k ≤ fuelBound ∧ ∃ (m' : Mem) (Z' : List UInt8) (buff' : BitVec 32) (live' : Nat),
      (∀ fuel, (lifted E (fuel + k) (.mem sb so) (BitVec.ofNat 32 n) v.toBitVec).run m =
        .ok ((), m')) ∧
      Z' = Z ++ topBytes buff (live / 8) ∧
      buff' = (buff <<< (8 * (live / 8)) ||| v.toBitVec <<< (32 - live % 8 - n)) ∧
      live' = live % 8 + n ∧
      m' = (m.set! sb { os with bytes := (est os.bytes so (BitVec.ofNat 32 Z'.length) buff'
          (BitVec.ofNat 32 live')) }).set! zb { oz with bytes := zbk oz.bytes zo Z.length Z' } ∧
      Holds m' sb so zb zo Z' buff' live' ∧
      writer Z' buff' live' = (writer Z buff live).writeBits n v := by
  have hroom := h.z_room
  refine ⟨2 * (live / 8) + 3, by have := h.live_le; unfold fuelBound; omega, _,
    Z ++ topBytes buff (live / 8), _, live % 8 + n, run_eq E h, rfl, rfl, rfl, ?_, ?_,
    writer_bsW Z buff live n v h.live_le h.buff_low h.n_le h.v_lt⟩
  · rw [List.length_append, length_topBytes]
    rfl
  · have e := holds_cur h (topBytes buff (live / 8)) (by rw [length_topBytes]; omega)
      (buff <<< (8 * (live / 8)) ||| v.toBitVec <<< (32 - live % 8 - n)) (live % 8 + n)
    rwa [length_topBytes] at e

/-- **`bsW` meets the Spec's bit order (L4).** With the hypotheses of `bsW_refines`, the lifted C
returns without undefined behaviour and leaves the memory `m'` of `bsW_refines`, given exactly,
which holds the writer `(Z', buff', live')`; and the bits that state holds, the bytes
`zbits[0..numZ)` in the Spec's bit order (`Bzip2.Spec.Format.bits`: each byte most significant
bit first) followed by the top `bsLive` bits of `bsBuff`, are the bits the state held before
the call followed by the low `n` bits of `v`, most significant first (`written n v`), which the
Spec's own reader of an `n`-bit field, `Bzip2.Spec.Format.readNat n`, reads back as `v`. It
chains `bsW_refines` with the project's `Oracle ⊑ Spec` theorem for the writer,
`Bzip2.Proofs.Compress.Writer.writeBits_spec`, and with
`Bzip2.Proofs.Compress.Parse.reads_readNat`. -/
theorem bsW_spec (h : Hyps m sb so zb zo os oz Z buff live n v) :
    ∃ k, k ≤ fuelBound ∧ ∃ (m' : Mem) (Z' : List UInt8) (buff' : BitVec 32) (live' : Nat),
      (∀ fuel, (lifted E (fuel + k) (.mem sb so) (BitVec.ofNat 32 n) v.toBitVec).run m =
        .ok ((), m')) ∧
      Z' = Z ++ topBytes buff (live / 8) ∧
      buff' = (buff <<< (8 * (live / 8)) ||| v.toBitVec <<< (32 - live % 8 - n)) ∧
      live' = live % 8 + n ∧
      m' = (m.set! sb { os with bytes := (est os.bytes so (BitVec.ofNat 32 Z'.length) buff'
          (BitVec.ofNat 32 live')) }).set! zb { oz with bytes := zbk oz.bytes zo Z.length Z' } ∧
      Holds m' sb so zb zo Z' buff' live' ∧
      Bzip2.Spec.Format.bits Z' ++ written live' (buff'.toNat / 2 ^ (32 - live')) =
        Bzip2.Spec.Format.bits Z ++ written live (buff.toNat / 2 ^ (32 - live)) ++
          written n v.toNat ∧
      ∀ rest, (Bzip2.Spec.Format.readNat n).run (written n v.toNat ++ rest) =
        .ok (v.toNat, rest) := by
  obtain ⟨k, hk, m', Z', buff', live', hrun, hZ', hbuff', hlive', hm', hholds, hw⟩ :=
    bsW_refines E h
  refine ⟨k, hk, m', Z', buff', live', hrun, hZ', hbuff', hlive', hm', hholds, ?_,
    fun rest => Bzip2.Proofs.Compress.Parse.reads_readNat n v.toNat h.v_lt rest⟩
  have hspec := (writeBits_spec (writer Z buff live) (wf_writer Z buff live) n
    (by have := h.n_le; omega) v).2
  rw [← hw, view_writer _ _ _ (by have := h.n_le; omega),
    view_writer _ _ _ h.live_le] at hspec
  exact hspec

end

end Bzip2.Bridge.Fn.bsW
