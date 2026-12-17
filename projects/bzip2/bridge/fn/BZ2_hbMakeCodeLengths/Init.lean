import fn.BZ2_hbMakeCodeLengths.Lifted
import fn.BZ2_hbMakeCodeLengths.Mem

/-!
# `BZ2_hbMakeCodeLengths`: the entry, the weights loop and the memory it leaves

* `blk_entry`: the entry block's three `alloca`s (`heap`, `weight`, `parent`, `huffman.c:75-77`;
  `Lifted.lean`, block `bb`) push three stack objects of `E.junk` bytes; read as 32-bit words
  (`jw`, `junk_arr`) the memory is then `St m lb ol ol.bytes H W P`, `H`, `W`, `P` the junk words.
* `init_loop`: `for (i = 0; i < alphaSize; i++) weight[i+1] = (freq[i] == 0 ? 1 : freq[i]) << 8;`
  (`huffman.c:79-80`), `bb19` to `bb40`, sets word `j` of `weight` to `leafW F j` for
  `1 ≤ j ≤ alphaSize`, `F` the counts at `freq` (`FreqAt`). `freq` may be anywhere, even inside
  `len`'s object: it is read only here, before the first write to `len`.
* `killStack_St`: when the function returns (`frame`), the three arrays die; `after` is the memory
  then.
-/

namespace Bzip2.Bridge.Fn.BZ2_hbMakeCodeLengths

open Bzip2.Bridge

/-- The `alphaSize = F.size` 32-bit words at byte `fo` of object `o` are the counts `F`. -/
def FreqAt (o : Obj) (fo : Nat) (F : Array Nat) : Prop :=
  ∀ k < F.size, decode 32 (readBytes o.bytes (fo + 4 * k) 4) = some (BitVec.ofNat 32 F[k]!)

/-- Leaf `j`'s weight, `(freq[j-1] == 0 ? 1 : freq[j-1]) << 8` (`huffman.c:80`). -/
def leafW (F : Array Nat) (j : Nat) : Nat := (if F[j - 1]! == 0 then 1 else F[j - 1]!) <<< 8

section
variable {m : Mem} {lb : Nat} {ol : Obj} {H W P : Nat → Nat}

/-- Writing an object's own bytes back changes nothing. -/
theorem St_self (hl : m[lb]? = some ol) :
    (m.set! lb { ol with bytes := ol.bytes }) = m := by
  have hlt : lb < m.size := by
    rcases Nat.lt_or_ge lb m.size with h | h
    · exact h
    · simp [Array.getElem?_eq_none h] at hl
  have hm : m[lb] = ol := by simpa [hlt] using hl
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.set!]
    rw [Array.getElem_setIfInBounds (by simpa using h1)]
    split
    · rename_i hi; subst hi; exact hm.symm
    · rfl

/-- `&freq[k]` (`huffman.c:80`), before `len` is written. -/
theorem gepF_St {fb fo : Nat} {ofr : Obj} (hl : m[lb]? = some ol) (hf : m[fb]? = some ofr)
    (hfl : ofr.live = true) (k : Nat) (hk : fo + 4 * k ≤ ofr.bytes.size) :
    (gep (.mem fb (fo : Int)) [(k : Int) * 4]).run (St m lb ol ol.bytes H W P) =
      .ok (.mem fb ((fo : Int) + (k : Int) * 4), St m lb ol ol.bytes H W P) := by
  have hfb : fb < m.size := by
    rcases Nat.lt_or_ge fb m.size with h | h
    · exact h
    · simp [Array.getElem?_eq_none h] at hf
  have e : (St m lb ol ol.bytes H W P)[fb]? = some ofr := by
    rw [St_lt hfb, St_self hl, hf]
  rw [run_gep e hfl (by simp [inbounds]; omega)]
  simp

/-- Reading `freq[k]` (`huffman.c:80`), before `len` is written: `F[k]`. -/
theorem loadF_St {fb fo : Nat} {ofr : Obj} {F : Array Nat} (hl : m[lb]? = some ol)
    (hf : m[fb]? = some ofr) (hfl : ofr.live = true) (hfa : fo % 4 = 0) (hfv : FreqAt ofr fo F)
    (k : Nat) (hk : k < F.size) (hks : fo + 4 * F.size ≤ ofr.bytes.size) :
    (load 32 (.mem fb ((fo : Int) + (k : Int) * 4)) 4).run (St m lb ol ol.bytes H W P) =
      .ok (BitVec.ofNat 32 F[k]!, St m lb ol ol.bytes H W P) := by
  have hfb : fb < m.size := by
    rcases Nat.lt_or_ge fb m.size with h | h
    · exact h
    · simp [Array.getElem?_eq_none h] at hf
  have e : (St m lb ol ol.bytes H W P)[fb]? = some ofr := by
    rw [St_lt hfb, St_self hl, hf]
  rw [run_load e hfl (by omega) (by omega) (by omega)]
  have : ((fo : Int) + (k : Int) * 4).toNat = fo + 4 * k := by omega
  rw [this, hfv k hk]
end

/-- **The weights loop** (`huffman.c:79-80`), from `bb19` with `i = k` to `bb40`: words
`k + 1 ..= alphaSize` of `weight` get the leaves' weights `leafW F j`. -/
theorem init_loop (E : Env) (m : Mem) (lb lo fb fo : Nat) (ol ofr : Obj) (F : Array Nat)
    (mx : Nat) (H P : Nat → Nat)
    (hl : m[lb]? = some ol) (hf : m[fb]? = some ofr) (hfl : ofr.live = true)
    (hfa : fo % 4 = 0) (hfs : fo + 4 * F.size ≤ ofr.bytes.size) (hfv : FreqAt ofr fo F)
    (hF : ∀ k < F.size, F[k]! < 2 ^ 23) (hα : F.size ≤ 258) :
    ∀ r k (W : Nat → Nat), k + r = F.size → ∃ n ≤ 4 * r + 1, ∀ fuel,
      (Step.run (step E) (fuel + n) (.bb19 (BitVec.ofNat 32 k) (.mem lb lo) (.mem fb fo)
          (BitVec.ofNat 32 F.size) (BitVec.ofNat 32 mx) (.mem m.size 0) (.mem (m.size + 1) 0)
          (.mem (m.size + 2) 0))).run (St m lb ol ol.bytes H W P) =
      (Step.run (step E) fuel (.bb40 (.mem lb lo) (BitVec.ofNat 32 F.size) (BitVec.ofNat 32 mx)
          (.mem m.size 0) (.mem (m.size + 1) 0) (.mem (m.size + 2) 0))).run
        (St m lb ol ol.bytes H
          (fun j => if k + 1 ≤ j ∧ j ≤ F.size then leafW F j else W j) P) := by
  intro r
  induction r with
  | zero =>
    intro k W hk
    refine ⟨1, le_refl _, fun fuel => ?_⟩
    have hW : (fun j => if k + 1 ≤ j ∧ j ≤ F.size then leafW F j else W j) = W := by
      funext j; rw [ite_neg (by omega)]
    rw [hW]
    simp only [run_step_succ, step, bb19, slt_ofNat32 k F.size (by omega) (by omega),
      show ¬ (k < F.size) by omega, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]
  | succ r ih =>
    intro k W hk
    have hkF : k < F.size := by omega
    obtain ⟨n, hn, hnf⟩ := ih (k + 1) (upd W (k + 1) (leafW F (k + 1))) (by omega)
    have hlw : leafW F (k + 1) < 2 ^ 31 := by
      have := hF k hkF
      unfold leafW
      simp only [Nat.add_sub_cancel, Nat.shiftLeft_eq]
      split <;> omega
    have hW : (fun j => if k + 1 + 1 ≤ j ∧ j ≤ F.size then leafW F j else
        upd W (k + 1) (leafW F (k + 1)) j) =
        (fun j => if k + 1 ≤ j ∧ j ≤ F.size then leafW F j else W j) := by
      funext j
      unfold upd
      by_cases h1 : j = k + 1
      · subst h1; simp only [show ¬ (k + 1 + 1 ≤ k + 1) by omega, false_and, ↓reduceIte]
        rw [ite_pos (by omega)]
      · rw [ite_neg h1]
        by_cases h2 : k + 1 + 1 ≤ j ∧ j ≤ F.size
        · rw [ite_pos h2, ite_pos (by omega)]
        · rw [ite_neg h2, ite_neg (by omega)]
    have hk4 : fo + 4 * k ≤ ofr.bytes.size := by omega
    have hFk : F[k]! < 2 ^ 32 := by have := hF k hkF; omega
    by_cases hz : F[k]! = 0
    · -- `freq[k] == 0`: `bb19`, `bb21`, `bb31` with `1`
      refine ⟨n + 3, by omega, fun fuel => ?_⟩
      rw [show fuel + (n + 3) = fuel + n + 1 + 1 + 1 by omega]
      have hv : BitVec.ofNat 32 (1 * 2 ^ 8) = BitVec.ofNat 32 (leafW F (k + 1)) := by
        unfold leafW; simp [hz, Nat.shiftLeft_eq]
      have hz' : (F[k]! == 0) = true := by simp [hz]
      simp only [run_step_succ, step, bb19, slt_ofNat32 k F.size (by omega) (by omega),
        hkF, decide_true, ↓reduceIte, run_pure, bb21, run_bind,
        toInt_signExtend_ofNat32 k (by omega),
        gepF_St (fo := fo) hl hf hfl k hk4, loadF_St hl hf hfl hfa hfv k hkF hfs,
        beq_zero32 F[k]! hFk, hz', bb31,
        one32, eight32, run_shl_ofNat32 1 8 _ (by omega),
        run_add_ofNat32 k 1 _ (by omega), toInt_signExtend_ofNat32 (k + 1) (by omega),
        gepW_St (k + 1) (by omega), storeW_St (k + 1) (by omega), hv,
        toNat_ofNat32 (leafW F (k + 1)) (by omega)]
      rw [hnf fuel, hW]
    · -- `freq[k] != 0`: `bb19`, `bb21`, `bb27` (which reads `freq[k]` again), `bb31`
      refine ⟨n + 4, by omega, fun fuel => ?_⟩
      rw [show fuel + (n + 4) = fuel + n + 1 + 1 + 1 + 1 by omega]
      have hv : BitVec.ofNat 32 (F[k]! * 2 ^ 8) = BitVec.ofNat 32 (leafW F (k + 1)) := by
        unfold leafW; simp [hz, Nat.shiftLeft_eq]
      have hz' : (F[k]! == 0) = false := by simp [hz]
      simp only [run_step_succ, step, bb19, slt_ofNat32 k F.size (by omega) (by omega),
        hkF, decide_true, ↓reduceIte, run_pure, bb21, bb27, run_bind,
        toInt_signExtend_ofNat32 k (by omega),
        gepF_St (fo := fo) hl hf hfl k hk4, loadF_St hl hf hfl hfa hfv k hkF hfs,
        beq_zero32 F[k]! hFk, hz', Bool.false_eq_true, bb31,
        eight32, run_shl_ofNat32 F[k]! 8 _ (by omega), one32,
        run_add_ofNat32 k 1 _ (by omega), toInt_signExtend_ofNat32 (k + 1) (by omega),
        gepW_St (k + 1) (by omega), storeW_St (k + 1) (by omega), hv,
        toNat_ofNat32 (leafW F (k + 1)) (by omega)]
      rw [hnf fuel, hW]

/-! ## The entry block -/

/-- Word `j` of an `alloca`'s junk bytes `J` (`J i` is byte `i`), little-endian. -/
def jw (J : Nat → BitVec 8) (j : Nat) : Nat :=
  (J (4 * j)).toNat + 256 * (J (4 * j + 1)).toNat + 65536 * (J (4 * j + 2)).toNat +
    16777216 * (J (4 * j + 3)).toNat

/-- A fresh `alloca` of `4 * n` junk bytes is an array of `n` words, the junk words `jw J`. -/
theorem junk_arr (J : Nat → BitVec 8) (n N : Nat) (hN : N = 4 * n) :
    ({ bytes := Array.ofFn (n := N) fun i => .val (J i.1), kind := .stack } : Obj) =
      arr n (jw J) := by
  subst hN
  unfold arr
  congr 1
  apply ext!
  · simp
  · intro i hi
    simp only [Array.size_ofFn] at hi
    rw [enc32_get! _ _ (by simpa using hi), ofFn_get! n (jw J) (i / 4) (by omega),
      getElem!_pos _ i (by simpa using hi), Array.getElem_ofFn]
    congr 1
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ i = 4 * q + r :=
      ⟨i / 4, i % 4, by omega, by omega⟩
    rw [show (4 * q + r) / 4 = q by omega, show (4 * q + r) % 4 = r by omega]
    apply BitVec.eq_of_toNat_eq
    have h0 := (J (4 * q)).isLt
    have h1 := (J (4 * q + 1)).isLt
    have h2 := (J (4 * q + 2)).isLt
    have h3 := (J (4 * q + 3)).isLt
    simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
      jw] at *
    interval_cases r <;>
      (try simp only [Nat.add_zero, Nat.mul_zero, Nat.pow_zero, Nat.div_one]) <;> omega

theorem run_alloca (E : Env) (n : Nat) (m : Mem) :
    (alloca E n).run m = .ok (.mem m.size 0,
      m.push { bytes := Array.ofFn (n := n) fun i => .val (E.junk m.size i.1), kind := .stack }) :=
  rfl

/-- **The entry block** `bb`: the three `alloca`s (1040, 2064 and 2064 bytes: `heap[260]`,
`weight[516]`, `parent[516]`, `huffman.c:75-77`), then `bb19` with `i = 0`. -/
theorem blk_entry (E : Env) (m : Mem) (lb : Nat) (ol : Obj) (hl : m[lb]? = some ol)
    (a a14 : Ptr) (a15 a16 : BitVec 32) (fuel : Nat) :
    (Step.run (step E) (fuel + 1) (.bb a a14 a15 a16)).run m =
      (Step.run (step E) fuel (.bb19 (BitVec.ofNat 32 0) a a14 a15 a16 (.mem m.size 0)
          (.mem (m.size + 1) 0) (.mem (m.size + 2) 0))).run
        (St m lb ol ol.bytes (jw (E.junk m.size)) (jw (E.junk (m.size + 1)))
          (jw (E.junk (m.size + 2)))) := by
  simp only [run_step_succ, step, bb, run_bind, run_alloca, Array.size_push, run_pure]
  rw [St, St_self hl, ← junk_arr _ 260 1040 rfl, ← junk_arr _ 516 2064 rfl,
    ← junk_arr _ 516 2064 rfl]
  rfl

/-! ## The return -/

/-- The memory `BZ2_hbMakeCodeLengths` leaves: `len`'s object `lb` with the bytes `LB`, and the
three local arrays (words `H`, `W`, `P`) pushed after the caller's objects, dead. -/
def after (m : Mem) (lb : Nat) (ol : Obj) (LB : Array Byte) (H W P : Nat → Nat) : Mem :=
  (((m.set! lb { ol with bytes := LB }).push { arr 260 H with live := false }).push
    { arr 516 W with live := false }).push { arr 516 P with live := false }

/-- `frame`'s `killStack` at the return: the three local arrays die, nothing else changes. -/
theorem killStack_St (m : Mem) (lb : Nat) (ol : Obj) (LB : Array Byte) (H W P : Nat → Nat) :
    killStack m.size (St m lb ol LB H W P) = after m lb ol LB H W P := by
  unfold killStack St after
  rw [Array.mapIdx_push, Array.mapIdx_push, Array.mapIdx_push]
  have e : (m.set! lb { ol with bytes := LB }).mapIdx
      (fun i o => if m.size ≤ i ∧ o.kind = .stack then { o with live := false } else o) =
      m.set! lb { ol with bytes := LB } := by
    apply Array.ext
    · simp
    · intro i h1 h2
      simp only [Array.getElem_mapIdx]
      rw [ite_eq_right_iff.mpr (by intro h; simp at h2; omega)]
  rw [e]
  simp [arr, show m.size ≤ m.size + 1 + 1 by omega]

end Bzip2.Bridge.Fn.BZ2_hbMakeCodeLengths
