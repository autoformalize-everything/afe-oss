import fn.BZ2_hbMakeCodeLengths.Lifted
import fn.BZ2_hbMakeCodeLengths.Mem
import Bzip2.Bridge.Proofs.Stack

/-!
# `BZ2_hbMakeCodeLengths`: the entry, the weights loop and the memory it leaves

* `blk_entry`: the entry block's three `alloca`s (`heap`, `weight`, `parent`, `huffman.c:75-77`;
  `Lifted.lean`, block `bb`) push three stack objects with no defined bit; read as 32-bit words
  (`alloca_arr`) the memory is then `St E m lb ol ol.bytes H W P` with `H`, `W` and `P` all
  `fun _ => none`.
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
variable {E : Env} {m : Mem} {lb : Nat} {ol : Obj} {H W P : Nat → Option Nat}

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
    (gep (.mem fb (fo : Int)) [(k : Int) * 4]).run (St E m lb ol ol.bytes H W P) =
      .ok (.mem fb ((fo : Int) + (k : Int) * 4), St E m lb ol ol.bytes H W P) := by
  have hfb : fb < m.size := by
    rcases Nat.lt_or_ge fb m.size with h | h
    · exact h
    · simp [Array.getElem?_eq_none h] at hf
  have e : (St E m lb ol ol.bytes H W P)[fb]? = some ofr := by
    rw [St_lt hfb, St_self hl, hf]
  rw [run_gep e hfl (by simp [inbounds]; omega)]
  simp

/-- Reading `freq[k]` (`huffman.c:80`), before `len` is written: `F[k]`. -/
theorem loadF_St {fb fo : Nat} {ofr : Obj} {F : Array Nat} (hl : m[lb]? = some ol)
    (hf : m[fb]? = some ofr) (hfl : ofr.live = true) (hfa : fo % 4 = 0) (hfv : FreqAt ofr fo F)
    (k : Nat) (hk : k < F.size) (hks : fo + 4 * F.size ≤ ofr.bytes.size) :
    (load 32 (.mem fb ((fo : Int) + (k : Int) * 4)) 4).run (St E m lb ol ol.bytes H W P) =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 F[k]!), St E m lb ol ol.bytes H W P) := by
  have hfb : fb < m.size := by
    rcases Nat.lt_or_ge fb m.size with h | h
    · exact h
    · simp [Array.getElem?_eq_none h] at hf
  have e : (St E m lb ol ol.bytes H W P)[fb]? = some ofr := by
    rw [St_lt hfb, St_self hl, hf]
  rw [run_load e hfl (by omega) (by omega) (by omega)]
  have : ((fo : Int) + (k : Int) * 4).toNat = fo + 4 * k := by omega
  rw [this, hfv k hk]
end

/-- **The weights loop** (`huffman.c:79-80`), from `bb19` with `i = k` to `bb40`: words
`k + 1 ..= alphaSize` of `weight` get the leaves' weights `leafW F j`. -/
theorem init_loop (E : Env) (m : Mem) (lb lo fb fo : Nat) (ol ofr : Obj) (F : Array Nat)
    (mx : Nat) (H P : Nat → Option Nat)
    (hl : m[lb]? = some ol) (hf : m[fb]? = some ofr) (hfl : ofr.live = true)
    (hfa : fo % 4 = 0) (hfs : fo + 4 * F.size ≤ ofr.bytes.size) (hfv : FreqAt ofr fo F)
    (hF : ∀ k < F.size, F[k]! < 2 ^ 23) (hα : F.size ≤ 258) :
    ∀ r k (W : Nat → Option Nat), k + r = F.size → ∃ n ≤ 4 * r + 1, ∀ fuel,
      (Step.run (step E) (fuel + n) (.bb19 (BitVec.ofNat 32 k) (.mem lb lo) (.mem fb fo)
          (BitVec.ofNat 32 F.size) (BitVec.ofNat 32 mx) (.mem m.size 0) (.mem (m.size + 1) 0)
          (.mem (m.size + 2) 0))).run (St E m lb ol ol.bytes H W P) =
      (Step.run (step E) fuel (.bb40 (.mem lb lo) (BitVec.ofNat 32 F.size) (BitVec.ofNat 32 mx)
          (.mem m.size 0) (.mem (m.size + 1) 0) (.mem (m.size + 2) 0))).run
        (St E m lb ol ol.bytes H
          (fun j => if k + 1 ≤ j ∧ j ≤ F.size then some (leafW F j) else W j) P) := by
  intro r
  induction r with
  | zero =>
    intro k W hk
    refine ⟨1, le_refl _, fun fuel => ?_⟩
    have hW : (fun j => if k + 1 ≤ j ∧ j ≤ F.size then some (leafW F j) else W j) = W := by
      funext j; rw [ite_neg (by omega)]
    rw [hW]
    simp only [bits_simp, Bits.run_branch, run_bind, run_step_succ, step, bb19,
      slt_ofNat32 k F.size (by omega) (by omega),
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
    have hW : (fun j => if k + 1 + 1 ≤ j ∧ j ≤ F.size then some (leafW F j) else
        upd W (k + 1) (leafW F (k + 1)) j) =
        (fun j => if k + 1 ≤ j ∧ j ≤ F.size then some (leafW F j) else W j) := by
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
      simp only [bits_simp, Bits.run_branch, Bits.run_index, run_bind, run_step_succ, step, bb19,
        slt_ofNat32 k F.size (by omega) (by omega),
        hkF, decide_true, ↓reduceIte, run_pure, bb21,toInt_signExtend_ofNat32 k (by omega),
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
      simp only [bits_simp, Bits.run_branch, Bits.run_index, run_bind, run_step_succ, step, bb19,
        slt_ofNat32 k F.size (by omega) (by omega),
        hkF, decide_true, ↓reduceIte, run_pure, bb21, bb27,toInt_signExtend_ofNat32 k (by omega),
        gepF_St (fo := fo) hl hf hfl k hk4, loadF_St hl hf hfl hfa hfv k hkF hfs,
        beq_zero32 F[k]! hFk, hz', Bool.false_eq_true, bb31,
        eight32, run_shl_ofNat32 F[k]! 8 _ (by omega), one32,
        run_add_ofNat32 k 1 _ (by omega), toInt_signExtend_ofNat32 (k + 1) (by omega),
        gepW_St (k + 1) (by omega), storeW_St (k + 1) (by omega), hv,
        toNat_ofNat32 (leafW F (k + 1)) (by omega)]
      rw [hnf fuel, hW]

/-! ## The entry block -/

/-- **The entry block** `bb`: the three `alloca`s (1040, 2064 and 2064 bytes: `heap[260]`,
`weight[516]`, `parent[516]`, `huffman.c:75-77`), then `bb19` with `i = 0`. The arrays have no
defined word, and the addresses the placement gave them (`aH`, `aW`, `aP`). There is room for the
three (`StackRoom E m 5216`): 1056 + 2080 + 2080 bytes, as the layout reserves them. -/
theorem blk_entry (E : Env) (m : Mem) (lb : Nat) (ol : Obj) (hl : m[lb]? = some ol)
    (hs : StackRoom E m 5216) (a a14 : Ptr) (a15 a16 : Bits 32) (fuel : Nat) :
    (Step.run (step E) (fuel + 1) (.bb a a14 a15 a16)).run m =
      (Step.run (step E) fuel (.bb19 (BitVec.ofNat 32 0) a a14 a15 a16 (.mem m.size 0)
          (.mem (m.size + 1) 0) (.mem (m.size + 2) 0))).run
        (St E m lb ol ol.bytes (fun _ => none) (fun _ => none) (fun _ => none)) := by
  have e1 := alloca_arr (E.stackPlace m 1040) 260
  have e2 := alloca_arr (E.stackPlace (m.push (arr (aH E m) 260 fun _ => none)) 2064) 516
  have e3 := alloca_arr (E.stackPlace ((m.push (arr (aH E m) 260 fun _ => none)).push
    (arr (aW E m) 516 fun _ => none)) 2064) 516
  simp only [Nat.reduceMul] at e1 e2 e3
  have u1 : Mem.stackUse (m.push (arr (aH E m) 260 fun _ => none)) = Mem.stackUse m + 1056 := by
    rw [Mem.stackUse_push_stack _ _ rfl rfl]
    simp [arr, Mem.reserve]
  have u2 : Mem.stackUse ((m.push (arr (aH E m) 260 fun _ => none)).push
      (arr (aW E m) 516 fun _ => none)) = Mem.stackUse m + 1056 + 2080 := by
    rw [Mem.stackUse_push_stack _ _ rfl rfl, u1]
    simp [arr, Mem.reserve]
  unfold StackRoom at hs
  have h1 : Mem.stackUse m + Mem.reserve 1040 ≤ E.stack := by simp [Mem.reserve]; omega
  have h2 : Mem.stackUse (m.push (arr (aH E m) 260 fun _ => none)) + Mem.reserve 2064 ≤
      E.stack := by rw [u1]; simp [Mem.reserve]; omega
  have h3 : Mem.stackUse ((m.push (arr (aH E m) 260 fun _ => none)).push
      (arr (aW E m) 516 fun _ => none)) + Mem.reserve 2064 ≤ E.stack := by
    rw [u2]; simp [Mem.reserve]; omega
  simp only [bits_simp, run_bind, run_step_succ, step, bb]
  rw [run_alloca E 1040 m h1]
  simp only [e1]
  rw [run_alloca E 2064 _ h2]
  simp only [e2]
  rw [run_alloca E 2064 _ h3]
  simp only [e3, run_pure]
  rw [St, St_self hl]
  simp only [Array.size_push]
  rfl

/-! ## The return -/

/-- The memory `BZ2_hbMakeCodeLengths` leaves: `len`'s object `lb` with the bytes `LB`, and the
three local arrays (words `H`, `W`, `P`) pushed after the caller's objects, dead, at the addresses
the placement gave them (`aH`, `aW`, `aP`; a dead object keeps its address). -/
def after (E : Env) (m : Mem) (lb : Nat) (ol : Obj) (LB : Array Byte) (H W P : Nat → Option Nat) :
    Mem :=
  (((m.set! lb { ol with bytes := LB }).push { arr (aH E m) 260 H with live := false }).push
    { arr (aW E m) 516 W with live := false }).push { arr (aP E m) 516 P with live := false }

/-- `frame`'s `killStack` at the return: the three local arrays die, nothing else changes. -/
theorem killStack_St (E : Env) (m : Mem) (lb : Nat) (ol : Obj) (LB : Array Byte)
    (H W P : Nat → Option Nat) :
    killStack m.size (St E m lb ol LB H W P) = after E m lb ol LB H W P := by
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
