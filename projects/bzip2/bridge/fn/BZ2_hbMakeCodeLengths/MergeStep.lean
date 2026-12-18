import fn.BZ2_hbMakeCodeLengths.Heap

/-!
# `BZ2_hbMakeCodeLengths`: one pass of the merge loop

One pass of the `while (nHeap > 1)` loop (`huffman.c:100-110`) in the lifted code: `bb84`, `bb86`
(take the root, `huffman.c:101`), the first `DOWNHEAP`, `bb138` (take the next root,
`huffman.c:102`), the second `DOWNHEAP`, `bb192`, `bb218`/`bb223` and `bb228` (the new node,
`huffman.c:103-108`), the `UPHEAP` (`huffman.c:109`) and `bb262`, back to `bb84`. The block
lemmas (`blk86`, `blk138`, `blk192`, `blk262`) step through the straight-line code; `merge_step`
puts them together with the heap loops and relates the result to the Oracle's `mergeStep`.
-/

namespace Bzip2.Bridge.Fn.BZ2_hbMakeCodeLengths

open Bzip2.Bridge
open Bzip2.Proofs.Huffman.Loops (getElem!_set! ite_of_true ite_of_false)
open Bzip2.Proofs.Huffman.Merge (MState mergeStep parent_get)

theorem upd_same (f : Nat → Option Nat) (j v : Nat) : upd f j v j = some v := by simp [upd]

theorem toNat_minus_one32 : (BitVec.ofInt 32 (-1)).toNat = 4294967295 := by
  rw [minus_one32]; rfl

theorem toInt_signExtend_one32 : ((1 : BitVec 32).signExtend 64).toInt = ((1 : Nat) : Int) :=
  toInt_signExtend_ofNat32 1 (by omega)

theorem slt_one32 (n : Nat) (h : n < 2 ^ 31) :
    BitVec.slt (1 : BitVec 32) (BitVec.ofNat 32 n) = decide (1 < n) :=
  slt_ofNat32 1 n (by omega) h

theorem run_add_one_left32 (a : Nat) (m : Mem) (h : 1 + a < 2 ^ 31) :
    (add true false (Bits.ofBitVec (1 : BitVec 32)) (Bits.ofBitVec (BitVec.ofNat 32 a))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (1 + a)), m) :=
  run_add_ofNat32 1 a m h

theorem and_hi32 (a : Nat) (h : a < 2 ^ 32) :
    BitVec.ofNat 32 a &&& BitVec.ofInt 32 (-256) = BitVec.ofNat 32 (a &&& 0xffffff00) := by
  rw [mask_hi32, and_ofNat32 a _ h (by omega)]

theorem and_lo32 (a : Nat) (h : a < 2 ^ 32) :
    BitVec.ofNat 32 a &&& (255 : BitVec 32) = BitVec.ofNat 32 (a &&& 0xff) := by
  rw [mask_lo32, and_ofNat32 a _ h (by omega)]

section
variable {E : Env} {m : Mem} {lb : Nat} {ol : Obj} {LB : Array Byte}

theorem gepH4_St {H W P : Nat → Option Nat} :
    (gep (.mem m.size 0) [4]).run (St m lb ol LB H W P) =
      .ok (.mem m.size (((1 : Nat) : Int) * 4), St m lb ol LB H W P) := by
  have h : ([4] : List Int) = [((1 : Nat) : Int) * 4] := by norm_num
  rw [h]
  exact gepH_St 1 (by omega)

/-- `bb84` and `bb86` (`huffman.c:100-101`): `n1 = heap[1]; heap[1] = heap[nHeap]; nHeap--`,
up to the first `DOWNHEAP`'s loop. -/
theorem blk86 (a : Ptr) (a15 a16 : BitVec 32) (H W P : Nat → Option Nat) (n N h1 hn : Nat)
    (hn1 : 1 < n) (hn2 : n < 260) (eH1 : H 1 = some h1) (eHn : H n = some hn) (hhn : hn < 2 ^ 32)
    (fuel : Nat) :
    (Step.run (step E) (fuel + 2) (.bb84 (BitVec.ofNat 32 n) (BitVec.ofNat 32 N) a a15 a16
        (.mem m.size 0) (.mem (m.size + 1) 0) (.mem (m.size + 2) 0))).run
        (St m lb ol LB H W P) =
      (Step.run (step E) fuel (.bb97 (BitVec.ofNat 32 1) a a15 a16 (.mem m.size 0)
        (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) (BitVec.ofNat 32 N) (BitVec.ofNat 32 h1)
        (BitVec.ofNat 32 (n - 1)) (BitVec.ofNat 32 hn))).run (St m lb ol LB (upd H 1 hn) W P) := by
  rw [show fuel + 2 = fuel + 1 + 1 by omega]
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb84, bb86, run_bind, run_pure, slt_one32 n (by omega), hn1,
    decide_true, ↓reduceIte, gepH4_St, loadH_St 1 (by omega) _ eH1,
    toInt_signExtend_ofNat32 n (by omega), gepH_St n (by omega), loadH_St n (by omega) _ eHn,
    storeH_St 1 (by omega), toNat_ofNat32 hn hhn, run_add_minus_one32 n _ (by omega) (by omega),
    toInt_signExtend_one32, gepH_St 1 (by omega), loadH_St 1 (by omega) hn (upd_same H 1 hn)]
  rfl

/-- `bb138` (`huffman.c:101-102`): the first `DOWNHEAP`'s last write, then
`n2 = heap[1]; heap[1] = heap[nHeap]; nHeap--`, up to the second `DOWNHEAP`'s loop. -/
theorem blk138 (a : Ptr) (a15 a16 : BitVec 32) (H W P : Nat → Option Nat) (n N n1 t1 zz a1 a2 : Nat)
    (hn1 : 2 ≤ n) (hn2 : n < 260) (hz : zz < 260) (ht1 : t1 < 2 ^ 32) (ha2 : a2 < 2 ^ 32)
    (e1 : upd H zz t1 1 = some a1) (e2 : upd H zz t1 (n - 1) = some a2) (fuel : Nat) :
    (Step.run (step E) (fuel + 1) (.bb138 a a15 a16 (.mem m.size 0) (.mem (m.size + 1) 0)
        (.mem (m.size + 2) 0) (BitVec.ofNat 32 N) (BitVec.ofNat 32 n1) (BitVec.ofNat 32 (n - 1))
        (BitVec.ofNat 32 t1) (BitVec.ofNat 32 zz))).run (St m lb ol LB H W P) =
      (Step.run (step E) fuel (.bb151 (BitVec.ofNat 32 1) a a15 a16 (.mem m.size 0)
        (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) (BitVec.ofNat 32 N) (BitVec.ofNat 32 n1)
        (BitVec.ofNat 32 a1) (BitVec.ofNat 32 (n - 1 - 1)) (BitVec.ofNat 32 a2))).run
        (St m lb ol LB (upd (upd H zz t1) 1 a2) W P) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb138, run_bind, run_pure,
    toInt_signExtend_ofNat32 zz (by omega), gepH_St zz (by omega), storeH_St zz (by omega),
    toNat_ofNat32 t1 ht1, gepH4_St, loadH_St 1 (by omega) _ e1,
    toInt_signExtend_ofNat32 (n - 1) (by omega), gepH_St (n - 1) (by omega),
    loadH_St (n - 1) (by omega) _ e2, storeH_St 1 (by omega), toNat_ofNat32 a2 ha2,
    run_add_minus_one32 (n - 1) _ (by omega) (by omega), toInt_signExtend_one32,
    gepH_St 1 (by omega), loadH_St 1 (by omega) a2 (upd_same (upd H zz t1) 1 a2)]
  rfl

/-- `bb192`, `bb218`/`bb223` and `bb228` (`huffman.c:102-109`): the second `DOWNHEAP`'s last
write, the new node `nNodes + 1` as the parent of `n1` and `n2`, its weight `ADDWEIGHTS`, its
parent `-1`, and its entry at the end of the heap, up to the `UPHEAP`'s loop. -/
theorem blk192 (a : Ptr) (a15 a16 : BitVec 32) (H W P : Nat → Option Nat)
    (n' N n1 n2 t2 zz w1 w2 : Nat) (hn : n' + 1 < 260) (hN : N + 1 < 516) (h1 : n1 < 516)
    (h2 : n2 < 516) (hz : zz < 260) (ht2 : t2 < 2 ^ 32) (ew1 : W n1 = some w1) (ew2 : W n2 = some w2)
    (hw1 : w1 < 2 ^ 31) (hw2 : w2 < 2 ^ 31) (fuel : Nat) :
    (Step.run (step E) (fuel + 3) (.bb192 a a15 a16 (.mem m.size 0) (.mem (m.size + 1) 0)
        (.mem (m.size + 2) 0) (BitVec.ofNat 32 N) (BitVec.ofNat 32 n1) (BitVec.ofNat 32 n2)
        (BitVec.ofNat 32 n') (BitVec.ofNat 32 t2) (BitVec.ofNat 32 zz))).run
        (St m lb ol LB H W P) =
      (Step.run (step E) fuel (.bb242 (BitVec.ofNat 32 (n' + 1)) a a15 a16 (.mem m.size 0)
        (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) (BitVec.ofNat 32 (N + 1))
        (BitVec.ofNat 32 (n' + 1)) (BitVec.ofNat 32 (N + 1)))).run
        (St m lb ol LB (upd (upd H zz t2) (n' + 1) (N + 1))
          (upd W (N + 1) (((w1 &&& 0xffffff00) + (w2 &&& 0xffffff00)) |||
            (1 + max (w1 &&& 0xff) (w2 &&& 0xff))))
          (upd (upd (upd P n2 (N + 1)) n1 (N + 1)) (N + 1) 4294967295)) := by
  have hh1 : w1 &&& 0xffffff00 ≤ w1 := Nat.and_le_left
  have hh2 : w2 &&& 0xffffff00 ≤ w2 := Nat.and_le_left
  have hl1 : w1 &&& 0xff ≤ 0xff := Nat.and_le_right
  have hl2 : w2 &&& 0xff ≤ 0xff := Nat.and_le_right
  have hm1 := Bzip2.Proofs.Huffman.Weights.and_mask_hi w1 (by omega)
  have hm2 := Bzip2.Proofs.Huffman.Weights.and_mask_hi w2 (by omega)
  have hsum : (w1 &&& 0xffffff00) + (w2 &&& 0xffffff00) < 2 ^ 32 := by omega
  rw [show fuel + 3 = fuel + 1 + 1 + 1 by omega]
  by_cases hlo : w2 &&& 0xff < w1 &&& 0xff
  · have hmax : max (w1 &&& 0xff) (w2 &&& 0xff) = w1 &&& 0xff := by omega
    have hor := Nat.or_le_add (a := (w1 &&& 0xffffff00) + (w2 &&& 0xffffff00))
      (b := 1 + (w1 &&& 0xff))
    rw [hmax]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb192, bb218, bb228, run_bind, run_pure,
      toInt_signExtend_ofNat32 zz (by omega), gepH_St zz (by omega), storeH_St zz (by omega),
      toNat_ofNat32 t2 ht2, run_add_one32 N _ (by omega),
      toInt_signExtend_ofNat32 n2 (by omega), gepP_St n2 (by omega), storeP_St n2 (by omega),
      toNat_ofNat32 (N + 1) (by omega), toInt_signExtend_ofNat32 n1 (by omega),
      gepP_St n1 (by omega), storeP_St n1 (by omega), gepW_St n1 (by omega),
      loadW_St n1 (by omega) _ ew1, and_hi32 w1 (by omega), gepW_St n2 (by omega),
      loadW_St n2 (by omega) _ ew2, and_hi32 w2 (by omega), run_add_plain, ofNat_add32,
      and_lo32 w1 (by omega), and_lo32 w2 (by omega),
      slt_ofNat32 (w2 &&& 0xff) (w1 &&& 0xff) (by omega) (by omega), hlo, decide_true,
      ↓reduceIte, run_add_one_left32 (w1 &&& 0xff) _ (by omega),
      or_ofNat32 _ (1 + (w1 &&& 0xff)) hsum (by omega), toInt_signExtend_ofNat32 (N + 1) (by omega),
      gepW_St (N + 1) (by omega), storeW_St (N + 1) (by omega),
      toNat_ofNat32 _ (show ((w1 &&& 0xffffff00) + (w2 &&& 0xffffff00)) |||
        (1 + (w1 &&& 0xff)) < 2 ^ 32 by omega),
      gepP_St (N + 1) (by omega), storeP_St (N + 1) (by omega), toNat_minus_one32,
      run_add_one32 n' _ (by omega), toInt_signExtend_ofNat32 (n' + 1) (by omega),
      gepH_St (n' + 1) (by omega), storeH_St (n' + 1) (by omega), loadH_St (n' + 1) (by omega) (N + 1) (upd_same (upd H zz t2) (n' + 1) (N + 1))]
  · have hmax : max (w1 &&& 0xff) (w2 &&& 0xff) = w2 &&& 0xff := by omega
    have hor := Nat.or_le_add (a := (w1 &&& 0xffffff00) + (w2 &&& 0xffffff00))
      (b := 1 + (w2 &&& 0xff))
    rw [hmax]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb192, bb223, bb228, run_bind, run_pure,
      toInt_signExtend_ofNat32 zz (by omega), gepH_St zz (by omega), storeH_St zz (by omega),
      toNat_ofNat32 t2 ht2, run_add_one32 N _ (by omega),
      toInt_signExtend_ofNat32 n2 (by omega), gepP_St n2 (by omega), storeP_St n2 (by omega),
      toNat_ofNat32 (N + 1) (by omega), toInt_signExtend_ofNat32 n1 (by omega),
      gepP_St n1 (by omega), storeP_St n1 (by omega), gepW_St n1 (by omega),
      loadW_St n1 (by omega) _ ew1, and_hi32 w1 (by omega), gepW_St n2 (by omega),
      loadW_St n2 (by omega) _ ew2, and_hi32 w2 (by omega), run_add_plain, ofNat_add32,
      and_lo32 w1 (by omega), and_lo32 w2 (by omega),
      slt_ofNat32 (w2 &&& 0xff) (w1 &&& 0xff) (by omega) (by omega), hlo, decide_false,
      Bool.false_eq_true, ↓reduceIte, run_add_one_left32 (w2 &&& 0xff) _ (by omega),
      or_ofNat32 _ (1 + (w2 &&& 0xff)) hsum (by omega), toInt_signExtend_ofNat32 (N + 1) (by omega),
      gepW_St (N + 1) (by omega), storeW_St (N + 1) (by omega),
      toNat_ofNat32 _ (show ((w1 &&& 0xffffff00) + (w2 &&& 0xffffff00)) |||
        (1 + (w2 &&& 0xff)) < 2 ^ 32 by omega),
      gepP_St (N + 1) (by omega), storeP_St (N + 1) (by omega), toNat_minus_one32,
      run_add_one32 n' _ (by omega), toInt_signExtend_ofNat32 (n' + 1) (by omega),
      gepH_St (n' + 1) (by omega), storeH_St (n' + 1) (by omega), loadH_St (n' + 1) (by omega) (N + 1) (upd_same (upd H zz t2) (n' + 1) (N + 1))]

/-- `bb262` (`huffman.c:41`): the `UPHEAP`'s last write, back to the loop's head. -/
theorem blk262 (a : Ptr) (a15 a16 : BitVec 32) (H W P : Nat → Option Nat) (n N zz : Nat)
    (hz : zz < 260) (hN : N < 2 ^ 32) (fuel : Nat) :
    (Step.run (step E) (fuel + 1) (.bb262 a a15 a16 (.mem m.size 0) (.mem (m.size + 1) 0)
        (.mem (m.size + 2) 0) (BitVec.ofNat 32 N) (BitVec.ofNat 32 n) (BitVec.ofNat 32 N)
        (BitVec.ofNat 32 zz))).run (St m lb ol LB H W P) =
      (Step.run (step E) fuel (.bb84 (BitVec.ofNat 32 n) (BitVec.ofNat 32 N) a a15 a16
        (.mem m.size 0) (.mem (m.size + 1) 0) (.mem (m.size + 2) 0))).run
        (St m lb ol LB (upd H zz N) W P) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb262, run_bind, run_pure,
    toInt_signExtend_ofNat32 zz (by omega), gepH_St zz (by omega), storeH_St zz (by omega),
    toNat_ofNat32 N hN]

end

/-- The C's `parent` word for the Oracle's parent `x`: `-1` (the word `2 ^ 32 - 1`) for none,
which the Oracle writes `0`. -/
def encP (x : Nat) : Nat := if x = 0 then 4294967295 else x

/-- The C's heap `H`, weights `W` and parents `P` agree with the Oracle's merge state `b`: the
heap on the positions `0 .. nHeap`, the weights on the nodes `0 .. nNodes`, the parents on the
nodes `1 .. nNodes`. -/
structure Rel (H W P : Nat → Option Nat) (b : MState) : Prop where
  h : ∀ j, j ≤ b.2.2.1 → H j = some b.2.2.2.1[j]!
  w : ∀ j, j ≤ b.2.1 → W j = some b.1[j]!
  p : ∀ j, 1 ≤ j → j ≤ b.2.1 → P j = some (encP b.2.2.2.2[j]!)

theorem agree_set {H : Nat → Option Nat} {hh : Array Nat} {n z : Nat} (v : Nat)
    (h : ∀ j, j ≤ n → H j = some hh[j]!) (hz : z < hh.size) :
    ∀ j, j ≤ n → upd H z v j = some (hh.set! z v)[j]! := by
  intro j hj
  rw [getElem!_set!]
  unfold upd
  by_cases e : j = z
  · rw [ite_pos e, ite_of_true ⟨e.symm, hz⟩]
  · rw [ite_neg e, ite_of_false (fun h' => e h'.1.symm), h j hj]

/-- Writing one past the end extends the agreement by one. -/
theorem agree_push {H : Nat → Option Nat} {hh : Array Nat} {n : Nat} (v : Nat)
    (h : ∀ j, j ≤ n → H j = some hh[j]!) (hz : n + 1 < hh.size) :
    ∀ j, j ≤ n + 1 → upd H (n + 1) v j = some (hh.set! (n + 1) v)[j]! := by
  intro j hj
  rw [getElem!_set!]
  unfold upd
  by_cases e : j = n + 1
  · rw [ite_pos e, ite_of_true ⟨e.symm, hz⟩]
  · rw [ite_neg e, ite_of_false (fun h' => e h'.1.symm), h j (by omega)]

section
variable {E : Env} {m : Mem} {lb : Nat} {ol : Obj} {LB : Array Byte}

/-- **One pass of the merge loop** (`huffman.c:100-110`), from the loop's head `bb84` back to it,
is the Oracle's `mergeStep`. -/
theorem merge_step (a : Ptr) (a15 a16 : BitVec 32) (H W P : Nat → Option Nat) {α T : Nat}
    {w0 : Array Nat} (w : Array Nat) (N n : Nat) (hh p : Array Nat)
    (hmi : MI α T w0 (w, N, n, hh, p)) (hn : 1 < n) (hrel : Rel H W P (w, N, n, hh, p)) :
    ∃ k ≤ 4000, ∃ H' W' P' : Nat → Option Nat, Rel H' W' P' (mergeStep w N n hh p) ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (.bb84 (BitVec.ofNat 32 n) (BitVec.ofNat 32 N) a
          a15 a16 (.mem m.size 0) (.mem (m.size + 1) 0) (.mem (m.size + 2) 0))).run
          (St m lb ol LB H W P) =
        (Step.run (step E) fuel (.bb84 (BitVec.ofNat 32 (mergeStep w N n hh p).2.2.1)
          (BitVec.ofNat 32 (mergeStep w N n hh p).2.1) a a15 a16 (.mem m.size 0)
          (.mem (m.size + 1) 0) (.mem (m.size + 2) 0))).run (St m lb ol LB H' W' P') := by
  have hwlt' := mi_wlt hmi hn
  have hinv := hmi.inv
  have hwlt := hmi.wlt
  have h258 := hmi.α258
  simp only at hinv hwlt hwlt'
  obtain ⟨hH, hW, hP⟩ := hrel
  simp only at hH hW hP
  have hcount := hinv.count
  have hle := hinv.hle
  have hhs := hinv.hsize
  have hps := hinv.psize
  have hws := hinv.wsize
  have hs := minv_small hinv
  have hpc : p[N + 1]! = 0 := by
    by_contra hc
    have := hinv.valid (N + 1) hc
    omega
  rw [mergeStep_eq] at hwlt' ⊢
  simp only at hwlt' ⊢
  -- the first root, `huffman.c:101`
  have hq1 := hs 1 (by omega)
  have hqn := hs n le_rfl
  have hs1 : Small (hh.set! 1 hh[n]!) (n - 1) N := (hs.set 1 _ hqn).mono (by omega) le_rfl
  obtain ⟨k1, hk1, H2, hH2, hrun1⟩ := down1_loop (E := E) (m := m) (lb := lb) (ol := ol)
    (LB := LB) a a15 a16 (BitVec.ofNat 32 N) (BitVec.ofNat 32 hh[1]!) W P w hh[n]! (n - 1) N
    (by omega) (by omega) hqn hW hwlt (n - 1 + 1 - 1) 1 (upd H 1 hh[n]!) (hh.set! 1 hh[n]!) rfl
    le_rfl (by omega) (by rw [Array.size_set!]; omega) hs1
    (agree_set hh[n]! (fun j hj => hH j (by omega)) (by omega))
  have hD1 := dres_inv w (n - 1) hh[n]! N _ 1 (hh.set! 1 hh[n]!) rfl le_rfl
    (by rw [Array.size_set!]; omega) hs1
  rw [downHeap_dres hh w (n - 1) (by omega) hh[n]!] at hwlt' ⊢
  generalize hd1 : dres w (n - 1) hh[n]! (hh.set! 1 hh[n]!) 1 = D1 at hH2 hrun1 hD1 hwlt' ⊢
  obtain ⟨hz1a, hz1b, hz1s, hz10, hz1sm⟩ := hD1
  rw [Array.size_set!] at hz1s
  have hA_agree : ∀ j, j ≤ n - 1 → upd H2 D1.2 hh[n]! j = (D1.1.set! D1.2 hh[n]!)[j]! :=
    agree_set hh[n]! hH2 (by omega)
  have hsA : Small (D1.1.set! D1.2 hh[n]!) (n - 1) N := hz1sm.set _ _ hqn
  have hAs : (D1.1.set! D1.2 hh[n]!).size = α + 2 := by rw [Array.size_set!]; omega
  have hA0 : (D1.1.set! D1.2 hh[n]!)[0]! = 0 := by
    rw [getElem!_set!, ite_of_false (by omega), hz10, getElem!_set!, ite_of_false (by omega)]
    exact hinv.heap0
  generalize hA : D1.1.set! D1.2 hh[n]! = A at hA_agree hsA hAs hA0 hwlt' ⊢
  -- the second root, `huffman.c:102`
  have hqa1 := hsA 1 (by omega)
  have hqan := hsA (n - 1) le_rfl
  have e1 := hA_agree 1 (by omega)
  have e2 := hA_agree (n - 1) le_rfl
  have hs2 : Small (A.set! 1 A[n - 1]!) (n - 1 - 1) N := (hsA.set 1 _ hqan).mono (by omega) le_rfl
  obtain ⟨k2, hk2, H5, hH5, hrun2⟩ := down2_loop (E := E) (m := m) (lb := lb) (ol := ol)
    (LB := LB) a a15 a16 (BitVec.ofNat 32 N) (BitVec.ofNat 32 hh[1]!) (BitVec.ofNat 32 A[1]!) W P
    w A[n - 1]! (n - 1 - 1) N (by omega) (by omega) hqan hW hwlt (n - 1 - 1 + 1 - 1) 1
    (upd (upd H2 D1.2 hh[n]!) 1 A[n - 1]!) (A.set! 1 A[n - 1]!) rfl le_rfl (by omega)
    (by rw [Array.size_set!]; omega) hs2
    (agree_set A[n - 1]! (fun j hj => hA_agree j (by omega)) (by omega))
  have hD2 := dres_inv w (n - 1 - 1) A[n - 1]! N _ 1 (A.set! 1 A[n - 1]!) rfl le_rfl
    (by rw [Array.size_set!]; omega) hs2
  rw [downHeap_dres A w (n - 1 - 1) (by omega) A[n - 1]!]
  generalize hd2 : dres w (n - 1 - 1) A[n - 1]! (A.set! 1 A[n - 1]!) 1 = D2 at hH5 hrun2 hD2 ⊢
  obtain ⟨hz2a, hz2b, hz2s, hz20, hz2sm⟩ := hD2
  rw [Array.size_set!] at hz2s
  have hC_agree : ∀ j, j ≤ n - 1 - 1 →
      upd H5 D2.2 A[n - 1]! j = (D2.1.set! D2.2 A[n - 1]!)[j]! :=
    agree_set A[n - 1]! hH5 (by omega)
  have hsC : Small (D2.1.set! D2.2 A[n - 1]!) (n - 1 - 1) N := hz2sm.set _ _ hqan
  have hCs : (D2.1.set! D2.2 A[n - 1]!).size = α + 2 := by rw [Array.size_set!]; omega
  have hC0 : (D2.1.set! D2.2 A[n - 1]!)[0]! = 0 := by
    rw [getElem!_set!, ite_of_false (by omega), hz20, getElem!_set!, ite_of_false (by omega)]
    exact hA0
  generalize hC : D2.1.set! D2.2 A[n - 1]! = C at hC_agree hsC hCs hC0 ⊢
  -- the new node, `huffman.c:103-109`
  have hw1 := hW hh[1]! hq1
  have hw2 := hW A[1]! hqa1
  have hwl1 := hwlt hh[1]!
  have hwl2 := hwlt A[1]!
  generalize hwc : ((w[hh[1]!]! &&& 0xffffff00) + (w[A[1]!]! &&& 0xffffff00)) |||
    (1 + max (w[hh[1]!]! &&& 0xff) (w[A[1]!]! &&& 0xff)) = wc at hwlt' ⊢
  have hW' : ∀ j, j ≤ N + 1 → upd W (N + 1) wc j = (w.set! (N + 1) wc)[j]! :=
    agree_push wc hW (by omega)
  have hw0' : (w.set! (N + 1) wc)[0]! = 0 := by
    rw [getElem!_set!, ite_of_false (by omega)]
    exact hinv.weight0
  have hsH : Small (C.set! (n - 1 - 1 + 1) (N + 1)) (n - 1 - 1 + 1) (N + 1) := by
    intro j hj
    rw [getElem!_set!]
    split
    · exact le_rfl
    · rename_i hne
      have : j ≤ n - 1 - 1 := by
        by_contra hc
        exact hne ⟨by omega, by omega⟩
      exact le_trans (hsC j this) (by omega)
  have hH0' : (C.set! (n - 1 - 1 + 1) (N + 1))[0]! = 0 := by
    rw [getElem!_set!, ite_of_false (by omega)]
    exact hC0
  obtain ⟨k3, hk3, H8, hH8, hrun3⟩ := up2_loop (E := E) (m := m) (lb := lb) (ol := ol)
    (LB := LB) a a15 a16 (BitVec.ofNat 32 (N + 1)) (BitVec.ofNat 32 (n - 1 - 1 + 1))
    (upd W (N + 1) wc) (upd (upd (upd P A[1]! (N + 1)) hh[1]! (N + 1)) (N + 1) 4294967295)
    (w.set! (N + 1) wc) (N + 1) (n - 1 - 1 + 1) (N + 1) (by omega) (by omega) le_rfl hW' hwlt'
    hw0' (n - 1 - 1 + 1) (upd (upd H5 D2.2 A[n - 1]!) (n - 1 - 1 + 1) (N + 1))
    (C.set! (n - 1 - 1 + 1) (N + 1)) (by omega) le_rfl (by rw [Array.size_set!]; omega) hH0' hsH
    (agree_push (N + 1) hC_agree (by omega))
  have hU := ures_inv (w.set! (N + 1) wc) (N + 1) (n - 1 - 1 + 1) (N + 1) hw0' (n - 1 - 1 + 1)
    (C.set! (n - 1 - 1 + 1) (N + 1)) (by omega) le_rfl (by rw [Array.size_set!]; omega) hH0' hsH
  rw [upHeap_ures C (w.set! (N + 1) wc) (n - 1 - 1 + 1) (N + 1) (by omega)]
  generalize hu : ures (w.set! (N + 1) wc) (N + 1) (C.set! (n - 1 - 1 + 1) (N + 1))
    (n - 1 - 1 + 1) = U at hH8 hrun3 hU ⊢
  obtain ⟨hu1, hu2, hus, hu0, husm⟩ := hU
  rw [Array.size_set!] at hus
  refine ⟨2 + k1 + 1 + k2 + 3 + k3 + 1, by omega, upd H8 U.2 (N + 1), upd W (N + 1) wc,
    upd (upd (upd P A[1]! (N + 1)) hh[1]! (N + 1)) (N + 1) 4294967295, ⟨?_, ?_, ?_⟩,
    fun fuel => ?_⟩
  · exact agree_set (N + 1) hH8 (by omega)
  · exact hW'
  · intro j hj1 hj
    simp only at hj ⊢
    rw [parent_get p hh[1]! A[1]! (N + 1) j (by omega) (by omega)]
    unfold upd
    by_cases e : j = N + 1
    · subst e
      rw [ite_pos rfl, ite_of_false (by omega), hpc]
      rfl
    · rw [ite_neg e]
      by_cases e1' : j = hh[1]!
      · rw [ite_pos e1', ite_of_true (Or.inl e1')]
        unfold encP
        rw [ite_of_false (by omega)]
      · rw [ite_neg e1']
        by_cases e2' : j = A[1]!
        · rw [ite_pos e2', ite_of_true (Or.inr e2')]
          unfold encP
          rw [ite_of_false (by omega)]
        · rw [ite_neg e2', ite_of_false (by tauto), hP j hj1 (by omega)]
  · rw [show fuel + (2 + k1 + 1 + k2 + 3 + k3 + 1) = fuel + 1 + k3 + 3 + k2 + 1 + k1 + 2 by omega,
      blk86 a a15 a16 H W P n N hh[1]! hh[n]! hn (by omega) (hH 1 (by omega)) (hH n le_rfl)
        (by omega),
      hrun1, blk138 a a15 a16 H2 W P n N hh[1]! hh[n]! D1.2 A[1]! A[n - 1]! (by omega) (by omega)
        (by omega) (by omega) (by omega) e1 e2,
      hrun2, blk192 a a15 a16 H5 W P (n - 1 - 1) N hh[1]! A[1]! A[n - 1]! D2.2 w[hh[1]!]! w[A[1]!]!
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hw1 hw2 hwl1 hwl2,
      hwc, hrun3, blk262 a a15 a16 H8 _ _ (n - 1 - 1 + 1) (N + 1) U.2 (by omega) (by omega)]

end

end Bzip2.Bridge.Fn.BZ2_hbMakeCodeLengths
