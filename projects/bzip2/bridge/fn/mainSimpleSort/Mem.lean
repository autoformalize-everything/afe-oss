import fn.mainSimpleSort.Lifted
import fn.mainSimpleSort.Oracle
import fn.mainSimpleSort.Spec
import fn.mainGtU.Mem
import Bzip2.Bridge.Proofs.Stack

/-!
# `mainSimpleSort`: values, memory and the comparison, as the proof rewrites them

The memory during a run is `mm m L q B` (`after`, `Spec.lean`): the caller's memory `m` with the
rotation map `q` in `ptr`'s words and `B` in the budget. `ptr`'s object, the budget's and the
others are different objects (`Hyps`), so `block`, `quadrant` and `incs` read as in `m`, a word of
`ptr` reads the entry of `q` (`load_p`), a store into `ptr[j]` gives `q.set! j v` (`store_p`), and
the call of `mainGtU` gives the Oracle's answer and budget, by the callee's `Spec` (`call_gt`).
Places, gaps and entries are natural numbers `x`, as `BitVec.ofNat 32 x`; the index `hp` of the
gap, which ends at -1, is an integer.

Of the lemmas here, `Mem.same_set!` is general and
belongs in the shared library (`Bzip2/Bridge/Proofs/`), as do the ones of `fn/mainGtU/Mem.lean`
that are used here.
-/

namespace Bzip2.Bridge.Fn.mainSimpleSort

open Bzip2.Bridge
open Bzip2.Bridge.Fn.mainGtU (withBudget ret8 toInt_ofNat32 toInt_ofInt32 ofNat_sub32
  writeBytes_size writeBytes_get! writeBytes_writeBytes readBytes_writeBytes
  writeBytes_of_readBytes decode_encode32 encode32_length set!_set!_same lt_size_of_get?)
open private simpleSort gaps gt from Bzip2.Oracle.Compress.MainSort

/-! ## `Int32` facts -/

/-- A place, sign-extended to 64 bits, as the offset `getelementptr` adds. -/
theorem toInt_sext (j : Nat) (h : j < 2 ^ 31) : ((BitVec.ofNat 32 j).signExtend 64).toInt = j := by
  rw [BitVec.toInt_signExtend_of_le (by omega), toInt_ofNat32 j h]

theorem toInt_sext_int (x : Int) (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) :
    ((BitVec.ofInt 32 x).signExtend 64).toInt = x := by
  rw [BitVec.toInt_signExtend_of_le (by omega), toInt_ofInt32 x h0 h1]

theorem slt_nat (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    BitVec.slt (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (a < b) := by
  rw [BitVec.slt, toInt_ofNat32 a ha, toInt_ofNat32 b hb]
  simp

theorem sle_nat (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    BitVec.sle (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (a ≤ b) := by
  rw [BitVec.sle, toInt_ofNat32 a ha, toInt_ofNat32 b hb]
  simp

theorem slt_zero_int (x : Int) (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) :
    BitVec.slt (BitVec.ofInt 32 x) (0 : BitVec 32) = decide (x < 0) := by
  have h : (0 : BitVec 32).toInt = 0 := rfl
  rw [BitVec.slt, h, toInt_ofInt32 x h0 h1]

/-- `a + b`, an `add nsw` that does not overflow. -/
theorem run_add_nat (a b : Nat) (M : Mem) (h : a + b < 2 ^ 31) :
    (add true false (Bits.ofBitVec (BitVec.ofNat 32 a)) (Bits.ofBitVec (BitVec.ofNat 32 b))).run M =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (a + b)), M) := by
  have ho : BitVec.saddOverflow (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = false := by
    rw [BitVec.saddOverflow, toInt_ofNat32 a (by omega), toInt_ofNat32 b (by omega)]
    simp only [decide_eq_false_iff_not, Bool.or_eq_false_iff]
    omega
  rw [run_add_nsw (by rw [ho]; simp), ← BitVec.ofNat_add]

/-- `a - b`, a `sub nsw`, for `b ≤ a`. -/
theorem run_sub_nat (a b : Nat) (M : Mem) (ha : a < 2 ^ 31) (h : b ≤ a) :
    (sub true false (Bits.ofBitVec (BitVec.ofNat 32 a)) (Bits.ofBitVec (BitVec.ofNat 32 b))).run M =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (a - b)), M) := by
  have ho : BitVec.ssubOverflow (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = false := by
    rw [BitVec.ssubOverflow, toInt_ofNat32 a ha, toInt_ofNat32 b (by omega)]
    simp only [decide_eq_false_iff_not, Bool.or_eq_false_iff]
    omega
  rw [run_sub_nsw (by rw [ho]; simp), ofNat_sub32 a b h (by omega)]

/-- `x + c`, an `add nsw` of integers that does not overflow. -/
theorem run_add_int (x c : Int) (M : Mem) (hx0 : -2 ^ 31 ≤ x) (hx1 : x < 2 ^ 31)
    (hc0 : -2 ^ 31 ≤ c) (hc1 : c < 2 ^ 31) (h0 : -2 ^ 31 ≤ x + c) (h1 : x + c < 2 ^ 31) :
    (add true false (Bits.ofBitVec (BitVec.ofInt 32 x)) (Bits.ofBitVec (BitVec.ofInt 32 c))).run
        M = .ok (Bits.ofBitVec (BitVec.ofInt 32 (x + c)), M) := by
  have ho : BitVec.saddOverflow (BitVec.ofInt 32 x) (BitVec.ofInt 32 c) = false := by
    rw [BitVec.saddOverflow, toInt_ofInt32 x hx0 hx1, toInt_ofInt32 c hc0 hc1]
    simp only [decide_eq_false_iff_not, Bool.or_eq_false_iff]
    omega
  rw [run_add_nsw (by rw [ho]; simp), ← BitVec.ofInt_add]

/-- `x - c`, a `sub nsw` of integers that does not overflow. -/
theorem run_sub_int (x c : Int) (M : Mem) (hx0 : -2 ^ 31 ≤ x) (hx1 : x < 2 ^ 31)
    (hc0 : -2 ^ 31 ≤ c) (hc1 : c < 2 ^ 31) (h0 : -2 ^ 31 ≤ x - c) (h1 : x - c < 2 ^ 31) :
    (sub true false (Bits.ofBitVec (BitVec.ofInt 32 x)) (Bits.ofBitVec (BitVec.ofInt 32 c))).run
        M = .ok (Bits.ofBitVec (BitVec.ofInt 32 (x - c)), M) := by
  have ho : BitVec.ssubOverflow (BitVec.ofInt 32 x) (BitVec.ofInt 32 c) = false := by
    rw [BitVec.ssubOverflow, toInt_ofInt32 x hx0 hx1, toInt_ofInt32 c hc0 hc1]
    simp only [decide_eq_false_iff_not, Bool.or_eq_false_iff]
    omega
  rw [run_sub_nsw (by rw [ho]; simp)]
  congr 3
  apply BitVec.eq_of_toInt_eq
  simp [BitVec.toInt_sub, BitVec.toInt_ofInt]

theorem one32 : (1 : BitVec 32) = BitVec.ofNat 32 1 := rfl

theorem ret8_ne (b : Bool) : (ret8 b != (0 : BitVec 8)) = b := by cases b <;> rfl

/-! ## Bytes -/

theorem putWords_size (bs : Array Byte) (op : Nat) (q : Array Nat) :
    (putWords bs op q).size = bs.size := by
  simp [putWords]

theorem putWords_get! (bs : Array Byte) (op : Nat) (q : Array Nat) (k : Nat) (hk : k < bs.size) :
    (putWords bs op q)[k]! =
      if op ≤ k ∧ k < op + 4 * q.size then
        (encode 32 (BitVec.ofNat 32 q[(k - op) / 4]!))[(k - op) % 4]!
      else bs[k]! := by
  rw [getElem!_pos (putWords bs op q) k (by rw [putWords_size]; exact hk), getElem!_pos bs k hk]
  simp [putWords]

/-- Word `j` reads `q[j]!`. -/
theorem readBytes_putWords (bs : Array Byte) (op : Nat) (q : Array Nat)
    (hs : op + 4 * q.size ≤ bs.size) (j : Nat) (hj : j < q.size) :
    readBytes (putWords bs op q) (op + 4 * j) 4 = encode 32 (BitVec.ofNat 32 q[j]!) := by
  rw [readBytes_four _ _ (by rw [putWords_size]; omega)]
  have g : ∀ i < 4, (putWords bs op q)[op + 4 * j + i]! =
      (encode 32 (BitVec.ofNat 32 q[j]!))[i]! := by
    intro i hi
    rw [putWords_get! _ _ _ _ (by omega), ite_pos (by omega),
      show (op + 4 * j + i - op) / 4 = j by omega, show (op + 4 * j + i - op) % 4 = i by omega]
  have g0 := g 0 (by omega)
  simp only [Nat.add_zero] at g0
  rw [g0, g 1 (by omega), g 2 (by omega), g 3 (by omega)]
  simp [encode32]

/-- A store into word `j` sets `q[j]`. -/
theorem writeBytes_putWords (bs : Array Byte) (op : Nat) (q : Array Nat)
    (j v : Nat) (hj : j < q.size) :
    writeBytes (putWords bs op q) (op + 4 * j) (encode 32 (BitVec.ofNat 32 v)) =
      putWords bs op (q.set! j v) := by
  apply ext!
  · simp [writeBytes_size, putWords_size]
  · intro k hk
    have hk' : k < bs.size := by simpa [writeBytes_size, putWords_size] using hk
    rw [writeBytes_get! _ _ _ _ (by rw [putWords_size]; exact hk'), putWords_get! _ _ _ _ hk',
      putWords_get! _ _ _ _ hk', encode32_length,
      Bzip2.Proofs.Compress.Fallback.Arrays.getElem!_set!]
    have hsz : (q.set! j v).size = q.size := by simp
    rw [hsz]
    by_cases h1 : op + 4 * j ≤ k ∧ k < op + 4 * j + 4
    · rw [ite_pos h1, ite_pos (by omega), ite_pos ⟨by omega, hj⟩,
        show (k - op) % 4 = k - (op + 4 * j) by omega]
    · rw [ite_neg h1]
      by_cases h2 : op ≤ k ∧ k < op + 4 * q.size
      · rw [ite_pos h2, ite_pos h2, ite_neg (by omega)]
      · rw [ite_neg h2, ite_neg h2]

/-- Writing the words an object already holds changes nothing. -/
theorem putWords_self (bs : Array Byte) (op : Nat) (q : Array Nat)
    (hs : op + 4 * q.size ≤ bs.size)
    (h : ∀ i < q.size, readBytes bs (op + 4 * i) 4 = encode 32 (BitVec.ofNat 32 q[i]!)) :
    putWords bs op q = bs := by
  apply ext!
  · exact putWords_size _ _ _
  · intro k hk
    have hk' : k < bs.size := by simpa [putWords_size] using hk
    rw [putWords_get! _ _ _ _ hk']
    split_ifs with h1
    · rw [← h ((k - op) / 4) (by omega), readBytes_four _ _ (by omega)]
      have : k = op + 4 * ((k - op) / 4) + (k - op) % 4 := by omega
      have h4 : (k - op) % 4 < 4 := Nat.mod_lt _ (by omega)
      generalize (k - op) / 4 = a at *
      generalize (k - op) % 4 = r at *
      subst this
      interval_cases r <;> rfl
    · rfl

/-- Replacing the bytes of an object by as many keeps the live stack objects. -/
theorem Mem.same_set! {m : Mem} {b : Nat} {o : Obj} (h : m[b]? = some o) (bs : Array Byte)
    (hs : bs.size = o.bytes.size) : Mem.Same m (m.set! b { o with bytes := bs }) := by
  refine ⟨by simp, fun c => ?_⟩
  unfold Mem.stackSize
  by_cases hc : b = c
  · subst hc
    have hlt := lt_size_of_get? h
    have hm : m[b] = o := by simpa [hlt] using h
    simp [hs, Array.set!, hlt, hm]
  · simp [Array.set!, hc]

/-! ## The memory during a run -/

/-- The memory with the rotation map `q` and the budget `B`. -/
abbrev mm (m : Mem) (L : Lay) (q : Array Nat) (B : Int) : Mem :=
  after m L.kp L.op L.kd L.od L.obp L.obd (q, B)

section
variable {E : Env} {m : Mem} {L : Lay} {p : Array Nat} {block : ByteArray} {quadrant : Array Nat}
  {n : Nat} {lo hi : Int} {d : Nat} {budget : Int}

theorem mm_other {b : Nat} (hp : L.kp ≠ b) (hd : L.kd ≠ b) (q : Array Nat) (B : Int) :
    (mm m L q B)[b]? = m[b]? := by
  simp [mm, after, withBudget, Array.set!, hp, hd]

theorem mm_kp (h : Hyps E.glob m L p block quadrant n lo hi d budget) (q : Array Nat) (B : Int) :
    (mm m L q B)[L.kp]? = some { L.obp with bytes := putWords L.obp.bytes L.op q } := by
  simp [mm, after, withBudget, Array.set!, Ne.symm h.ptr_ne_bud, lt_size_of_get? h.ptr_obj]

theorem mm_kd (h : Hyps E.glob m L p block quadrant n lo hi d budget) (q : Array Nat) (B : Int) :
    (mm m L q B)[L.kd]? = some { L.obd with
      bytes := writeBytes L.obd.bytes L.od (encode 32 (BitVec.ofInt 32 B)) } := by
  simp [mm, after, withBudget, Array.set!, lt_size_of_get? h.bud_obj]

/-- The memory before the call. -/
theorem mm_self (h : Hyps E.glob m L p block quadrant n lo hi d budget) :
    mm m L p budget = m := by
  have hp : putWords L.obp.bytes L.op p = L.obp.bytes := putWords_self _ _ _ h.ptr_size h.ptr_words
  have hd : writeBytes L.obd.bytes L.od (encode 32 (BitVec.ofInt 32 budget)) = L.obd.bytes :=
    writeBytes_of_readBytes _ _ _ (by rw [encode32_length]; exact h.bud_bytes)
  have hs : ∀ (m : Mem) (b : Nat) (o : Obj), m[b]? = some o → m.set! b o = m := by
    intro m b o hb
    apply Array.ext_getElem?
    intro i
    by_cases hi : b = i
    · subst hi
      have hlt := lt_size_of_get? hb
      have hm : m[b] = o := by simpa [hlt] using hb
      simp [Array.set!, hlt, hm]
    · simp [Array.set!, hi]
  simp only [mm, after, withBudget, hp, hd]
  rw [hs m L.kp L.obp h.ptr_obj, hs m L.kd L.obd h.bud_obj]

/-- The live stack objects are the caller's. -/
theorem mm_same (h : Hyps E.glob m L p block quadrant n lo hi d budget) (q : Array Nat) (B : Int) :
    Mem.Same m (mm m L q B) := by
  refine Mem.Same.trans (Mem.same_set! h.ptr_obj (putWords L.obp.bytes L.op q)
    (putWords_size _ _ _)) (Mem.same_set! ?_ _ (writeBytes_size _ _ _))
  simp [Array.set!, h.ptr_ne_bud, h.bud_obj]

/-! ## The operations, specialised -/

variable {q : Array Nat} {B : Int}

/-- `&ptr[j]`. -/
theorem gep_p (h : Hyps E.glob m L p block quadrant n lo hi d budget) (hq : q.size = p.size)
    (j : Nat) (hj : j < p.size) :
    (gep (.mem L.kp L.op) [(j : Int) * 4]).run (mm m L q B) =
      .ok (.mem L.kp ((L.op + 4 * j : Nat) : Int), mm m L q B) := by
  have hs := h.ptr_size
  rw [run_gep (mm_kp h q B) h.ptr_live (by simp [inbounds, putWords_size]; omega)]
  simp
  omega

/-- `ptr[j]`. -/
theorem load_p (h : Hyps E.glob m L p block quadrant n lo hi d budget) (hq : q.size = p.size)
    (j : Nat) (hj : j < p.size) :
    (load 32 (.mem L.kp ((L.op + 4 * j : Nat) : Int)) 4).run (mm m L q B) =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 q[j]!), mm m L q B) := by
  have hs := h.ptr_size
  have ha := h.ptr_align
  apply run_load (mm_kp h q B) h.ptr_live (by omega) (by simp [putWords_size]; omega) (by omega)
  rw [show ((L.op + 4 * j : Nat) : Int).toNat = L.op + 4 * j by omega, show 32 / 8 = 4 by rfl,
    readBytes_putWords _ _ _ (by omega) j (by omega), decode_encode32]

/-- `ptr[j] = v`. -/
theorem store_p (h : Hyps E.glob m L p block quadrant n lo hi d budget) (hq : q.size = p.size)
    (j : Nat) (hj : j < p.size) (v : Nat) :
    (store (Bits.ofBitVec (BitVec.ofNat 32 v)) (.mem L.kp ((L.op + 4 * j : Nat) : Int)) 4).run
      (mm m L q B) = .ok ((), mm m L (q.set! j v) B) := by
  have hs := h.ptr_size
  have ha := h.ptr_align
  rw [run_store (mm_kp h q B) h.ptr_live h.ptr_writable (by omega)
    (by simp [putWords_size]; omega) (by omega)]
  rw [show ((L.op + 4 * j : Nat) : Int).toNat = L.op + 4 * j by omega]
  dsimp only
  rw [writeBytes_putWords _ _ _ _ _ (by omega)]
  simp only [mm, after, withBudget]
  congr 2
  apply Array.ext_getElem?
  intro i
  have h1 := h.ptr_ne_bud
  have h2 := lt_size_of_get? h.ptr_obj
  by_cases e1 : L.kp = i
  · subst e1; simp [Array.set!, h2, Ne.symm h1]
  · by_cases e2 : L.kd = i
    · subst e2; simp [Array.set!, h1, lt_size_of_get? h.bud_obj]
    · simp [Array.set!, e1, e2]

/-- `*budget`. -/
theorem load_d (h : Hyps E.glob m L p block quadrant n lo hi d budget) :
    (load 32 (.mem L.kd L.od) 4).run (mm m L q B) =
      .ok (Bits.ofBitVec (BitVec.ofInt 32 B), mm m L q B) := by
  have hs := h.bud_size
  have hal := h.bud_align
  apply run_load (mm_kd h q B) h.bud_live (by omega) (by simp [writeBytes_size]; omega) (by omega)
  rw [show ((L.od : Nat) : Int).toNat = L.od by omega,
    show 32 / 8 = (encode 32 (BitVec.ofInt 32 B)).length by rw [encode32_length],
    readBytes_writeBytes _ _ _ (by rw [encode32_length]; omega), decode_encode32]

/-- `&incs[k]`. -/
theorem gep_g (h : Hyps E.glob m L p block quadrant n lo hi d budget) (k : Nat) (hk : k < 14) :
    (gep (E.glob "blocksort.c:incs") [(k : Int) * 4]).run (mm m L q B) =
      .ok (.mem L.kg ((4 * k : Nat) : Int), mm m L q B) := by
  have hs := h.incs_size
  rw [h.incs_glob, run_gep (obj := L.obg)
    (by rw [mm_other h.ptr_ne_incs h.bud_ne_incs]; exact h.incs_obj) h.incs_live
    (by simp [inbounds]; omega)]
  simp
  omega

/-- `incs[k]`. -/
theorem load_g (h : Hyps E.glob m L p block quadrant n lo hi d budget) (k : Nat) (hk : k < 14) :
    (load 32 (.mem L.kg ((4 * k : Nat) : Int)) 4).run (mm m L q B) =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 gaps[k]!), mm m L q B) := by
  have hs := h.incs_size
  apply run_load (obj := L.obg)
    (by rw [mm_other h.ptr_ne_incs h.bud_ne_incs]; exact h.incs_obj) h.incs_live (by omega)
    (by omega) (by omega)
  rw [show ((4 * k : Nat) : Int).toNat = 4 * k by omega, show 32 / 8 = 4 by rfl, h.incs_words k hk,
    decode_encode32]

/-- **The comparison.** The call `mainGtU (x + d, y + d, block, quadrant, nblock, budget)`, for
two places `x` and `y` of the block, by the callee's `Spec`: the Oracle's answer, and the Oracle's
budget in the memory. Its precondition `Hyps` is met here, for every call of the sort. -/
theorem call_gt (hc : Bzip2.Bridge.Fn.mainGtU.Spec E (E.call "mainGtU"))
    (hs : StackRoom E m 0) (h : Hyps E.glob m L p block quadrant n lo hi d budget) (x y : Nat)
    (hx : x < n) (hy : y < n) (hB : B < 2 ^ 31)
    (hB' : -2 ^ 31 ≤ (gt block quadrant n (x + d) (y + d) B).2) :
    (E.call "mainGtU" [.int 32 (Bits.ofBitVec (BitVec.ofNat 32 (x + d))),
        .int 32 (Bits.ofBitVec (BitVec.ofNat 32 (y + d))), .ptr (.mem L.kb L.ob),
        .ptr (.mem L.kq L.oq), .int 32 (Bits.ofBitVec (BitVec.ofNat 32 n)),
        .ptr (.mem L.kd L.od)]).run (mm m L q B) =
      .ok (.int 8 (Bits.ofBitVec (ret8 (gt block quadrant n (x + d) (y + d) B).1)),
        mm m L q (gt block quadrant n (x + d) (y + d) B).2) := by
  have hd := h.d_le
  have hds := h.bud_size
  have hH : Bzip2.Bridge.Fn.mainGtU.Hyps (mm m L q B) L.kb L.ob L.kq L.oq L.kd L.od L.obk L.obq
      { L.obd with bytes := writeBytes L.obd.bytes L.od (encode 32 (BitVec.ofInt 32 B)) }
      block quadrant n (x + d) (y + d) B :=
    { blk_obj := by rw [mm_other h.ptr_ne_blk h.bud_ne_blk]; exact h.blk_obj
      blk_live := h.blk_live
      blk_size := h.blk_size
      blk_bytes := h.blk_bytes
      quad_obj := by rw [mm_other h.ptr_ne_quad h.bud_ne_quad]; exact h.quad_obj
      quad_live := h.quad_live
      quad_align := h.quad_align
      quad_size := h.quad_size
      quad_bytes := h.quad_bytes
      quad_lt := h.quad_lt
      bud_obj := mm_kd h q B
      bud_live := h.bud_live
      bud_writable := h.bud_writable
      bud_align := h.bud_align
      bud_size := by simpa [writeBytes_size] using h.bud_size
      bud_bytes := by
        have := readBytes_writeBytes L.obd.bytes L.od (encode 32 (BitVec.ofInt 32 B))
          (by rw [encode32_length]; exact hds)
        rwa [encode32_length] at this
      bud_ne_blk := h.bud_ne_blk
      bud_ne_quad := h.bud_ne_quad
      n_ge := h.n_ge
      n_lt := h.n_lt
      i1_lt := by omega
      i2_lt := by omega
      budget_lt := hB
      budget_ge := hB' }
  obtain ⟨r, m', hrun, hpost⟩ := hc _ _ (hs.of_same (mm_same h q B))
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, hH⟩
  obtain ⟨hr, hm⟩ := hpost _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl hH
  have hmm : withBudget (mm m L q B) L.kd L.od
      { L.obd with bytes := writeBytes L.obd.bytes L.od (encode 32 (BitVec.ofInt 32 B)) }
      (gt block quadrant n (x + d) (y + d) B).2 =
        mm m L q (gt block quadrant n (x + d) (y + d) B).2 := by
    simp only [mm, after, withBudget, set!_set!_same]
    rw [writeBytes_writeBytes _ _ _ _ (by rw [encode32_length, encode32_length])]
  rw [hr, hm, hmm] at hrun
  exact hrun

end

end Bzip2.Bridge.Fn.mainSimpleSort
