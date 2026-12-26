import fn.generateMTFValues.Flush

/-!
# Move-to-front in `yy` (`compress.c:190-207`)

`yy[0 .. nInUse)` holds a list `L`, a permutation of `0 .. nInUse - 1`. For a symbol
`ll = L[kk]` with `kk ≥ 1`:
* `bb100` saves `yy[1]` and copies `yy[0]` there (`compress.c:193-195`);
* the loop `bb107`/`bb111` walks `ryy_j` up, shifting each entry one place, until it finds `ll`
  (`compress.c:197-203`): `search_loop`, by induction on the places left, `kk - t`;
* `bb114` puts `ll` in front, writes `mtfv[wr] = kk + 1` and counts it
  (`compress.c:204-206`); `bb133` goes on with the next `i`.

While the pointer is at `yy[t]`, `yy` holds `shifted L t`: `L[0]`, then `L[0 .. t)`, then
`L[t+1 ..)`. At the exit `t = kk`, and with `ll` in front it holds `ll :: L.eraseIdx kk`
(`mtf_list`), again a permutation (`mtf_perm`).
-/

namespace Bzip2.Bridge.Fn.generateMTFValues

open Bzip2.Bridge

set_option hygiene false in
local notation "sP" => Ptr.mem c.sb (c.so : Int)
set_option hygiene false in
local notation "pP" => Ptr.mem c.pb (c.po : Int)
set_option hygiene false in
local notation "bP" => Ptr.mem c.bb (c.bo : Int)
set_option hygiene false in
local notation "yP" => Ptr.mem (yb c) 0
set_option hygiene false in
local notation "eob" => Bits.ofBitVec (BitVec.ofNat 32 (N c + 1))

/-- `yy` while the search is at `yy[t]`: entries `1 .. t` shifted up by one. -/
def shifted (L : List Nat) (t q : Nat) : Nat :=
  if q = 0 then L[0]! else if q ≤ t then L[q - 1]! else L[q]!

theorem mtf_list (L : List Nat) (kk : Nat) (hk : kk < L.length) (q : Nat) (hq : q < L.length) :
    (L[kk]! :: L.eraseIdx kk)[q]! = if q = 0 then L[kk]! else shifted L kk q := by
  rcases q with _ | q
  · simp
  · have hl : (L.eraseIdx kk).length = L.length - 1 := List.length_eraseIdx_of_lt hk
    have hq' : q < (L.eraseIdx kk).length := by omega
    simp only [List.getElem!_cons_succ, shifted, Nat.add_one_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel]
    rw [getElem!_pos _ q hq', List.getElem_eraseIdx]
    by_cases hqk : q < kk
    · rw [dite_eq_left_of_eq_true (eq_true hqk), ite_pos (by omega), getElem!_pos L q (by omega)]
    · rw [dite_eq_right_of_eq_false (eq_false hqk), ite_neg (by omega),
        getElem!_pos L (q + 1) (by omega)]

theorem mtf_perm (L : List Nat) (n kk : Nat) (hL : L.Perm (List.range n)) (hk : kk < L.length) :
    (L[kk]! :: L.eraseIdx kk).Perm (List.range n) := by
  have hnd : L.Nodup := hL.nodup_iff.2 List.nodup_range
  rw [getElem!_pos L kk hk, ← hnd.erase_getElem kk hk]
  exact (List.perm_cons_erase (List.getElem_mem hk)).symm.trans hL

section
variable (E : Env) {c : Ctx}

theorem addr_y (h : Hyps E c) (Y P B : Array Byte) : E.addr (memA c Y P B) (yb c) = c.a := by
  simp [Env.addr, Mem.addrOf, memA_y h Y P B, yobj]

theorem getY (h : Hyps E c) (Y P B : Array Byte) : (memA c Y P B)[yb c]! = yobj c Y := by
  have := memA_y h Y P B
  have hlt := lt_size_of_get? this
  rw [getElem!_pos (memA c Y P B) (yb c) hlt]
  rw [Array.getElem?_eq_getElem hlt] at this
  exact Option.some.inj this

theorem ptoi_y (h : Hyps E c) (Y P B : Array Byte) (hY : Y.size = 256) (t : Nat) (ht : t ≤ 256) :
    (ptrtoint E 64 (.mem (yb c) (t : Int))).run (memA c Y P B) =
      .ok (⟨BitVec.ofNat 64 (c.a + t), BitVec.allOnes 64, .addr (yb c)⟩, memA c Y P B) := by
  have hf := h.fits
  rw [run_ptrtoint E 64 ⟨_, memA_y h Y P B, rfl⟩ (by omega)
    (by rw [getY E h]; simp [yobj, hY]; omega)
    (by rw [getY E h, addr_y E h]; simp [yobj, hY]; omega), addr_y E h]
  simp

theorem ptoi_y0 (h : Hyps E c) (Y P B : Array Byte) (hY : Y.size = 256) :
    (ptrtoint E 64 (.mem (yb c) 0)).run (memA c Y P B) =
      .ok (⟨BitVec.ofNat 64 (c.a + 0), BitVec.allOnes 64, .addr (yb c)⟩, memA c Y P B) := by
  simpa using ptoi_y E h Y P B hY 0 (by omega)

/-- The difference of two addresses in `yy` (`compress.c:205`; C11 6.5.6p9: one object). -/
theorem sub_addr (M : Mem) (b x y : Nat) :
    (sub false false (⟨BitVec.ofNat 64 x, BitVec.allOnes 64, .addr b⟩ : Bits 64)
      ⟨BitVec.ofNat 64 y, BitVec.allOnes 64, .addr b⟩).run M =
      .ok (Bits.ofBitVec (BitVec.ofNat 64 x - BitVec.ofNat 64 y), M) := by
  simp [sub, Bits.ofBitVec]
  rfl

theorem gepy0 (h : Hyps E c) (Y P B : Array Byte) :
    (gep (.mem (yb c) 0) []).run (memA c Y P B) = .ok (.mem (yb c) 0, memA c Y P B) := by
  simpa using gep0 (memA_y h Y P B) rfl 0 (by omega)

theorem gepy1 (h : Hyps E c) (Y P B : Array Byte) (hY : Y.size = 256) (t : Nat) (ht : t < 256) :
    (gep (.mem (yb c) (t : Int)) [1]).run (memA c Y P B) =
      .ok (.mem (yb c) ((t + 1 : Nat) : Int), memA c Y P B) :=
  gep1 (memA_y h Y P B) rfl t 1 (t + 1) (by push_cast; ring) (by simp [yobj, hY]; omega)
    (by simp [yobj, hY]; omega)

theorem gepy01 (h : Hyps E c) (Y P B : Array Byte) (hY : Y.size = 256) :
    (gep (.mem (yb c) 0) [1]).run (memA c Y P B) =
      .ok (.mem (yb c) ((1 : Nat) : Int), memA c Y P B) := by
  simpa using gepy1 E h Y P B hY 0 (by omega)

theorem loady (h : Hyps E c) (Y P B : Array Byte) (hY : Y.size = 256) (t : Nat) (ht : t < 256)
    (v : BitVec 8) (hv : Y[t]! = .val v) :
    (load 8 (.mem (yb c) (t : Int)) 1).run (memA c Y P B) = .ok (Bits.ofBitVec v, memA c Y P B) :=
  load8 (memA_y h Y P B) rfl t 1 (by simp [yobj, hY]; omega) (by omega) v (by simpa [yobj] using hv)

theorem storey0 (h : Hyps E c) (Y P B : Array Byte) (hY : Y.size = 256) (v : BitVec 8) :
    (store (Bits.ofBitVec v) (.mem (yb c) 0) 16).run (memA c Y P B) =
      .ok ((), memA c (writeBytes Y 0 (encode 8 v)) P B) := by
  simpa using store_y h Y P B v 0 16 (by simp; omega) (by omega)

theorem loady0 (h : Hyps E c) (Y P B : Array Byte) (hY : Y.size = 256)
    (v : BitVec 8) (hv : Y[0]! = .val v) :
    (load 8 (.mem (yb c) 0) 16).run (memA c Y P B) = .ok (Bits.ofBitVec v, memA c Y P B) := by
  simpa using load8 (memA_y h Y P B) rfl 0 16 (by simp [yobj, hY]) (by omega) v
    (by simpa [yobj] using hv)

/-- The search loop, from `yy[t]` to `yy[kk]` where `ll` is (`compress.c:197-203`). -/
theorem search_loop (h : Hyps E c) (P B : Array Byte) (x2 x39 x25 : Bits 32) (L : List Nat)
    (ll kk : Nat) (hL : L.length = N c) (hlt : ∀ q < N c, L[q]! < N c) (hkk : kk < N c)
    (hk : L[kk]! = ll) (hne : ∀ q, 1 ≤ q → q < kk → L[q]! ≠ ll) :
    ∀ d t Y, t + d = kk → 1 ≤ t → YR Y (N c) (shifted L t) → ∃ k Y', k ≤ 2 * d + 1 ∧
      YR Y' (N c) (shifted L kk) ∧ ∀ fuel,
        (Step.run (step E) (fuel + k) (.bb107 (BitVec.ofNat 8 L[t]!) (.mem (yb c) (t : Int))
          sP yP pP bP pP eob x2 (BitVec.ofNat 8 ll) x39 x25)).run (memA c Y P B) =
        (Step.run (step E) fuel (.bb114 sP yP pP bP pP eob x2 x39 x25 (BitVec.ofNat 8 ll)
          (.mem (yb c) (kk : Int)))).run (memA c Y' P B) := by
  have hN := N_le c
  have hll : ll < N c := hk ▸ hlt kk hkk
  intro d
  induction d with
  | zero =>
    intro t Y ht h1 hY
    have htk : t = kk := by omega
    subst htk
    refine ⟨1, Y, le_rfl, hY, fun fuel => ?_⟩
    rw [run_step_succ]
    simp only [step, bb107, bits_simp, Bits.run_branch, run_bind, run_pure,
      hk, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  | succ d ih =>
    intro t Y ht h1 hY
    have hYs := hY.1
    have htN : t + 1 < N c := by omega
    have hY' := YR_write hY (by omega) (t + 1) L[t]!
    obtain ⟨k, Y', hkb, hY'', hk'⟩ := ih (t + 1) _ (by omega) (by omega) (YR_congr hY' _ (by
      intro q hq
      unfold shifted
      by_cases hq0 : q = t + 1
      · subst hq0; simp
      · by_cases hq1 : q = 0
        · simp [hq1]
        · simp only [hq0, hq1, ↓reduceIte]
          by_cases hq2 : q ≤ t
          · rw [ite_pos hq2, ite_pos (by omega)]
          · rw [ite_neg hq2, ite_neg (by omega)]))
    refine ⟨k + 2, Y', by omega, hY'', fun fuel => ?_⟩
    have g := gepy1 E h Y P B hYs t (by omega)
    have ld := loady E h Y P B hYs (t + 1) (by omega) (BitVec.ofNat 8 L[t + 1]!) (by
      rw [hY.2 (t + 1) htN]; simp [shifted])
    have st := store_y h Y P B (BitVec.ofNat 8 L[t]!) (t + 1) 1 (by simp; omega) (by omega)
    rw [show fuel + (k + 2) = fuel + k + 1 + 1 by omega, run_step_succ]
    simp only [step, bb107, bits_simp, Bits.run_branch, run_bind, run_pure,
      ne8 ll L[t]! (by omega) (by have := hlt t (by omega); omega),
      show ¬ ll = L[t]! from fun e => hne t h1 (by omega) e.symm, decide_false, Bool.not_false,
      ↓reduceIte]
    rw [run_step_succ]
    simp only [step, bb111, bits_simp, run_bind, run_pure, g, ld, st]
    exact hk' fuel

/-- `bb100`: `rtmp = yy[1]; yy[1] = yy[0]` (`compress.c:193-195`), from `yy` holding `L`. -/
theorem front_block (h : Hyps E c) (P B : Array Byte) (x2 x39 x25 : Bits 32) (i62 : Bits 8)
    (L : List Nat) (h2 : 2 ≤ N c) (Y : Array Byte) (hY : YR Y (N c) (fun q => L[q]!)) :
    ∃ Y', YR Y' (N c) (shifted L 1) ∧ ∀ fuel,
      (Step.run (step E) (fuel + 1) (.bb100 x39 x25 sP yP pP bP pP eob x2 i62)).run
          (memA c Y P B) =
        (Step.run (step E) fuel (.bb107 (BitVec.ofNat 8 L[1]!) (.mem (yb c) ((1 : Nat) : Int))
          sP yP pP bP pP eob x2 i62 x39 x25)).run (memA c Y' P B) := by
  have hN := N_le c
  have hYs := hY.1
  have hY' := YR_write hY (by omega) 1 L[0]!
  refine ⟨_, YR_congr hY' _ (by
    intro q hq
    unfold shifted
    by_cases hq1 : q = 1
    · subst hq1; simp
    · by_cases hq0 : q = 0
      · simp [hq0]
      · simp only [hq1, hq0, ↓reduceIte]
        rw [ite_neg (by omega)]), fun fuel => ?_⟩
  have g1 := gepy01 E h Y P B hYs
  have ld := loady E h Y P B hYs 1 (by omega) (BitVec.ofNat 8 L[1]!) (by rw [hY.2 1 (by omega)])
  have lb := loadByte1 (memA_y h Y P B) rfl 0 16 (by simp [yobj]; omega) (by omega)
  simp only [Nat.cast_zero] at lb
  have st := store_y h Y P B (BitVec.ofNat 8 L[0]!) 1 1 (by simp; omega) (by omega)
  rw [run_step_succ]
  simp only [step, bb100, bits_simp, run_bind, run_pure, g1, ld, gepy0 E h, lb, yobj,
    hY.2 0 (by omega), storeByte_val, st,
    gepy01 E h (writeBytes Y 1 (encode 8 (BitVec.ofNat 8 L[0]!))) P B
      (by rw [makeMaps_e.writeBytes_size]; exact hYs)]

end

end Bzip2.Bridge.Fn.generateMTFValues
