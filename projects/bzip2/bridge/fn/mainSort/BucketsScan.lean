import fn.mainSort.BucketsRel

/-!
# The main bucket loop: step 2, the two placement scans

From the assertion 1006 to the assertion 1007 (`blocksort.c:909-944`). `copy_loop` is the loop that
fills `copyStart` and `copyEnd`, `fwd_sim` and `bwd_sim` the two scans, and `step2_run` all of it:
the rotation map is then the Oracle's `Model.step2`, and the assertion 1007 holds. `copyEnd` and
the counter of the backward scan are signed: both can be -1.
-/

namespace Bzip2.Bridge.Fn.mainSort

open Bzip2.Bridge
open Bzip2.Proofs.Compress.MainSort
open Bzip2.Proofs.Compress.MainSort.Basic
open Bzip2.Proofs.Compress.MainSort.Buckets
open Bzip2.Proofs.Compress.MainSort.Step2Scan (copyInit_get Within Layout)
open Bzip2.Proofs.Compress.MainSort.Step2Sim (FwdRel BwdRel)
open Bzip2.Proofs.Compress.MainSort.Step2
open Bzip2.Proofs.Compress.MainSort.Sort (idx_lt)
open Bzip2.Proofs.Huffman.Loops (forIn_loop_rel)

/-- `copyEnd` as words. -/
abbrev words32 (a : Array Int) : Array Nat := a.map u32

theorem words32_get {a : Array Int} {k : Nat} (hk : k < a.size) :
    (words32 a)[k]! = u32 a[k]! := by
  rw [getElem!_pos (words32 a) k (by simpa using hk), getElem!_pos a k hk, Array.getElem_map]

theorem modify_eq_set! {α : Type} [Inhabited α] (a : Array α) {k : Nat} (hk : k < a.size)
    (f : α → α) : a.modify k f = a.set! k (f a[k]!) := by
  apply Array.ext
  · simp
  · intro i h1 h2
    have hi : i < a.size := by simpa using h1
    simp only [Array.set!]
    rw [Array.getElem_modify, Array.getElem_setIfInBounds hi, getElem!_pos a k hk]
    split_ifs with h
    · subst h; rfl
    · rfl

theorem words32_modify {a : Array Int} {k : Nat} (hk : k < a.size) (f : Int → Int) :
    words32 (a.modify k f) = (words32 a).set! k (u32 (f a[k]!)) := by
  rw [modify_eq_set! a hk]
  apply Array.ext
  · simp
  · intro i h1 h2
    have hi : i < a.size := by simpa using h1
    simp only [Array.set!, Array.getElem_map]
    rw [Array.getElem_setIfInBounds hi, Array.getElem_setIfInBounds (by simpa using hi)]
    split_ifs <;> simp

/-! ## The rotation before (`blocksort.c:924`, `blocksort.c:930`) -/

theorem run_ptr_pred (a : Nat) (ha : a < 2 ^ 31) (mm : Mem) :
    (sub false false (Bits.ofBitVec (BitVec.ofNat 32 a)) (Bits.ofBitVec (1 : BitVec 32))).run mm =
      .ok (Bits.ofBitVec (BitVec.ofInt 32 ((a : Int) - 1)), mm) := by
  have := run_subI a 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) false mm
  rwa [BitVec.ofInt_natCast] at this

theorem run_add_n (a n : Nat) (ha : a < n) (hn : n < 2 ^ 30) (mm : Mem) :
    (add true false (Bits.ofBitVec (BitVec.ofInt 32 ((a : Int) - 1)))
      (Bits.ofBitVec (BitVec.ofNat 32 n))).run mm =
      .ok (Bits.ofBitVec (BitVec.ofInt 32 ((a : Int) - 1 + n)), mm) := by
  have := run_addI ((a : Int) - 1) n (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) true mm
  rwa [BitVec.ofInt_natCast] at this

/-- `if (k < 0) k += nblock`. -/
theorem pred_select (a n : Nat) (ha : a < n) (hn : n < 2 ^ 30) :
    (if BitVec.slt (BitVec.ofInt 32 ((a : Int) - 1)) (0 : BitVec 32) = true then
        BitVec.ofInt 32 ((a : Int) - 1 + n) else BitVec.ofInt 32 ((a : Int) - 1)) =
      BitVec.ofNat 32 ((a + n - 1) % n) := by
  rw [show (0 : BitVec 32) = BitVec.ofInt 32 0 from rfl,
    slt_ofInt32 _ _ (by omega) (by omega) (by omega) (by omega)]
  by_cases h0 : a = 0
  · subst h0
    rw [ite_eq_left (by simp), Nat.zero_add, Nat.mod_eq_of_lt (by omega), ← BitVec.ofInt_natCast]
    congr 1
    omega
  · rw [ite_eq_right (by simp; omega), show a + n - 1 = (a - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), ← BitVec.ofInt_natCast]
    congr 1
    omega

/-- A signed counter that is not negative, as an index. -/
theorem run_index_int {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ 31) (mm : Mem) :
    (Bits.index ((Bits.ofBitVec (BitVec.ofInt 32 x)).signExtend 64)).run mm =
      .ok (((x.toNat : Nat) : Int), mm) := by
  rw [ofInt_toNat h0]
  exact run_index_sext _ (by omega) mm

section

variable {mm : Mem} {b : Nat} {B : Array Byte}

theorem load4I (h : Has mm b B) {j : Nat} {x : Int} (hc : Cell 32 B 0 j (u32 x))
    (hj : 4 * j + 4 ≤ B.size) :
    (load 32 (.mem b ((4 * j : Nat) : Int)) 4).run mm =
      .ok (Bits.ofBitVec (BitVec.ofInt 32 x), mm) := by
  rw [← ofNat_u32]
  exact load4 h hc hj

theorem store4I (h : Has mm b B) (j : Nat) (x : Int) (hj : 4 * j + 4 ≤ B.size) :
    (store (Bits.ofBitVec (BitVec.ofInt 32 x)) (.mem b ((4 * j : Nat) : Int)) 4).run mm =
      .ok ((), upd mm b (wr 32 B 0 j (u32 x))) := by
  rw [← ofNat_u32]
  exact store4 h j _ hj

end

section

variable {E : Env} {m : Mem} {A : Args} {O : Objs} {w : ByteArray} {wf : Nat}
  {q : Array Nat} {bd sd : Array Bool} {bu : Int}

/-! ## `copyStart` and `copyEnd` -/

set_option maxRecDepth 4096 in
/-- One trip of the loop that fills `copyStart` and `copyEnd` (`blocksort.c:919-922`). -/
theorem copy_step (h : Hyps E m A O w wf) (hc : Counts w (Model.counts w)) (verb : BitVec 32)
    {p : Array Nat} {X : Bytes} {dead : Mem} (H : Holds O w A (none, q, p, bd, sd, bu) X)
    (i ns ss j : Nat) (hss : ss < 256) (hj : j < 256) :
    Reach E (lab (Label.bb418 (BitVec.ofNat 32 j)) m A w verb (BitVec.ofNat 32 i)
        (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns)) (MM E m A X dead)
      (lab (Label.bb418 (BitVec.ofNat 32 (j + 1))) m A w verb (BitVec.ofNat 32 i)
        (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns))
      (MM E m A { X with
        C := wr 32 X.C 0 j (Model.counts w)[j * 256 + ss]!
        D := wr 32 X.D 0 j (u32 (((Model.counts w)[j * 256 + ss + 1]! : Int) - 1)) } dead) := by
  have hidx := idx_lt hj hss
  have hC := H.copyStart_size
  have hD := H.copyEnd_size
  have hsz := H.sizeF
  have l0 := count_lt_mark h hc (k := j * 256 + ss) (Nat.le_of_lt hidx)
  have l1 := count_lt_mark h hc (k := j * 256 + ss + 1) hidx
  have c0 := H.cellF (k := j * 256 + ss) (Nat.lt_succ_of_lt hidx)
  have c1 := H.cellF (k := j * 256 + ss + 1) (Nat.succ_lt_succ hidx)
  have hF := (hasMM h X dead).2.2.1
  have hC' := (hasMM h X dead).2.2.2.2.2.1
  have hF2 := (hasMM h { X with C := wr 32 X.C 0 j (Model.counts w)[j * 256 + ss]! } dead).2.2.1
  have hD2 := (hasMM h { X with C := wr 32 X.C 0 j (Model.counts w)[j * 256 + ss]! }
    dead).2.2.2.2.2.2
  generalize (Model.counts w)[j * 256 + ss]! = v0 at *
  generalize (Model.counts w)[j * 256 + ss + 1]! = v1 at *
  have hadd : ∀ mm : Mem, (add true false (Bits.ofBitVec (BitVec.ofNat 32 (j * 256)))
      (Bits.ofBitVec (BitVec.ofNat 32 ss))).run mm =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (j * 256 + ss)), mm) :=
    run_addN (j * 256) ss (by omega) true
  generalize j * 256 + ss = k at *
  refine Reach.head (l' := lab Label.bb420 m A w verb (BitVec.ofNat 32 i)
    (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns) (BitVec.ofNat 32 j)) (m2 := MM E m A X dead) ?_
    (Reach.one ?_)
  · change (bb418 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
    simp only [bb418, Bits.sle_ofBitVec, show (255 : BitVec 32) = BitVec.ofNat 32 255 from rfl,
      sle_ofNat32 j 255 (by omega) (by omega), show decide (j ≤ 255) = true by simp; omega,
      run_bind, Bits.run_branch, ↓reduceIte, run_pure]
  · change (bb420 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
    simp only [bb420, run_bind, run_shl (a := BitVec.ofNat 32 j) (b := (8 : BitVec 32)) (by decide),
      bucket_shift j, hadd, run_index_sext k (by omega), gep4 hF k (by omega),
      load4 hF c0 (by omega), Bits.and_ofBitVec, clear_mark _ l0, run_index_sext j (by omega),
      gep4 hC' j (by omega), store4 hC' j _ (by omega), MM_C h,
      show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, run_addN k 1 (by omega),
      run_index_sext (k + 1) (by omega), gep4 hF2 (k + 1) (by show _ ≤ X.F.size; omega),
      load4 hF2 c1 (by show _ ≤ X.F.size; omega),
      clear_mark _ l1]
    simp only [show BitVec.ofNat 32 1 = (1 : BitVec 32) from rfl, run_ptr_pred v1 (by omega),
      gep4 hD2 j (by show _ ≤ X.D.size; omega), store4I hD2 j _ (by show _ ≤ X.D.size; omega),
      MM_D h]
    simp only [show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, run_addN j 1 (by omega),
      Bits.phi_ofBitVec, run_pure]

/-- The loop that fills `copyStart` and `copyEnd`, from the trip `j` on. -/
theorem copy_loop (h : Hyps E m A O w wf) (hc : Counts w (Model.counts w)) (verb : BitVec 32)
    {p : Array Nat} {dead : Mem} (i ns ss : Nat) (hss : ss < 256) :
    ∀ (r j : Nat) (X : Bytes), j + r = 256 → Holds O w A (none, q, p, bd, sd, bu) X →
      (∀ c < j, Cell 32 X.C 0 c (Model.counts w)[c * 256 + ss]! ∧
        Cell 32 X.D 0 c (u32 (((Model.counts w)[c * 256 + ss + 1]! : Int) - 1))) →
      ∃ X', Holds O w A (none, q, p, bd, sd, bu) X' ∧
        (∀ c < 256, Cell 32 X'.C 0 c (Model.counts w)[c * 256 + ss]! ∧
          Cell 32 X'.D 0 c (u32 (((Model.counts w)[c * 256 + ss + 1]! : Int) - 1))) ∧
        Reach E (lab (Label.bb418 (BitVec.ofNat 32 j)) m A w verb (BitVec.ofNat 32 i)
            (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns)) (MM E m A X dead)
          (lab Label.bb441 m A w verb (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss)
            (BitVec.ofNat 32 ns)) (MM E m A X' dead) := by
  intro r
  induction r with
  | zero =>
    intro j X hj H hcells
    obtain rfl : j = 256 := by omega
    refine ⟨X, H, hcells, Reach.one ?_⟩
    change (bb418 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
    simp only [bb418, Bits.sle_ofBitVec, show (255 : BitVec 32) = BitVec.ofNat 32 255 from rfl,
      sle_ofNat32 256 255 (by omega) (by omega), show decide (256 ≤ 255) = false by decide,
      run_bind, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]
  | succ r ih =>
    intro j X hj H hcells
    have hC := H.copyStart_size
    have hD := H.copyEnd_size
    obtain ⟨X', H', hc', R⟩ := ih (j + 1) _ (by omega)
      ((H.setC (C := wr 32 X.C 0 j (Model.counts w)[j * 256 + ss]!) (by simpa using hC)).setD
        (D := wr 32 X.D 0 j (u32 (((Model.counts w)[j * 256 + ss + 1]! : Int) - 1)))
        (by simpa using hD)) (fun c hcj => by
          by_cases hce : c = j
          · subst hce
            exact ⟨cell_wr_same (by omega), cell_wr_same (by omega)⟩
          · have := hcells c (by omega)
            exact ⟨(cell_wr_ne hce).2 this.1, (cell_wr_ne hce).2 this.2⟩)
    exact ⟨X', H', hc', (copy_step h hc verb H i ns ss j hss (by omega)).trans R⟩

/-! ## The forward scan -/

/-- A byte of the block is below 256. -/
theorem get_lt (w : ByteArray) (k : Nat) : (w.get! k).toNat < 256 := (w.get! k).toNat_lt

/-- What `block[k]` and `bigDone[block[k]]` give the scans (`blocksort.c:925-926`). -/
theorem scan_loads (h : Hyps E m A O w wf) (hbd : bd.size = 256) {p : Array Nat} {X : Bytes}
    {dead : Mem} (H : Holds O w A (none, q, p, bd, sd, bu) X) {k : Nat} (hk : k < w.size) :
    (gep (.mem A.bb 0) [(k : Int)]).run (MM E m A X dead) =
        .ok (.mem A.bb (k : Int), MM E m A X dead) ∧
      (load 8 (.mem A.bb (k : Int)) 1).run (MM E m A X dead) =
        .ok (Bits.ofBitVec (BitVec.ofNat 8 (w.get! k).toNat), MM E m A X dead) ∧
      (gep (.mem (m.size + 1) 0) [((w.get! k).toNat : Int)]).run (MM E m A X dead) =
        .ok (.mem (m.size + 1) ((w.get! k).toNat : Int), MM E m A X dead) ∧
      (load 8 (.mem (m.size + 1) ((w.get! k).toNat : Int)) 1).run (MM E m A X dead) =
        .ok (Bits.ofBitVec (BitVec.ofNat 8 (if bd[(w.get! k).toNat]! then 1 else 0)),
          MM E m A X dead) := by
  have hK := (hasMM h X dead).2.1
  have hJ := (hasMM h X dead).2.2.2.2.1
  have hKs : X.K.size = O.block.bytes.size := H.block_outside.1
  have hJs := H.bigDone_size
  have hqs := h.quad_size
  have hqa := h.quad_after
  have hc := get_lt w k
  have hck := H.cellK (k := k) (by omega)
  rw [Nat.mod_eq_of_lt hk] at hck
  exact ⟨gep1 hK k (by omega), load1 hK hck (by omega), gep1 hJ _ (by omega),
    load1 hJ (H.cellJ hbd hc) (by omega)⟩

theorem done_ne (b : Bool) :
    ((BitVec.ofNat 8 (if b then 1 else 0)) != (0 : BitVec 8)) = b := by
  cases b <;> decide

/-- The words of the rotation map. -/
theorem ptr_loads (h : Hyps E m A O w wf) {p : Array Nat} (hp : p.size = w.size) {X : Bytes}
    {dead : Mem} (H : Holds O w A (none, q, p, bd, sd, bu) X) {j : Nat} (hj : j < w.size) :
    (gep (.mem A.pb 0) [(j : Int) * 4]).run (MM E m A X dead) =
        .ok (.mem A.pb ((4 * j : Nat) : Int), MM E m A X dead) ∧
      (load 32 (.mem A.pb ((4 * j : Nat) : Int)) 4).run (MM E m A X dead) =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 p[j]!), MM E m A X dead) := by
  have hP := (hasMM h X dead).1
  have hPs : X.P.size = O.ptr.bytes.size := H.p_outside.1
  have hps := h.ptr_size
  exact ⟨gep4 hP j (by omega), load4 hP (H.p.2 j (by show j < p.size; omega)) (by omega)⟩

/-- One iteration of the forward scan in the lifted code (`blocksort.c:923-928`). -/
theorem fwd_iter (h : Hyps E m A O w wf) (hbd : bd.size = 256) (verb : BitVec 32)
    {p cs : Array Nat} (hp : p.size = w.size) (hcs : cs.size = 256) {X : Bytes} {dead : Mem}
    (H : Holds O w A (none, q, p, bd, sd, bu) X) (WC : Words 32 X.C 0 cs) (i ns ss j : Nat)
    (hss : ss < 256) (hj : j < cs[ss]!) (hcss : cs[ss]! < 2 ^ 31) (hjn : j < w.size)
    (ha : p[j]! < w.size) {k c : Nat} (hkd : (p[j]! + w.size - 1) % w.size = k)
    (hcd : (w.get! k).toNat = c) :
    (bd[c]! = true →
      Reach E (lab (Label.bb447 (BitVec.ofNat 32 j)) m A w verb (BitVec.ofNat 32 i)
          (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns)) (MM E m A X dead)
        (lab (Label.bb447 (BitVec.ofNat 32 (j + 1))) m A w verb (BitVec.ofNat 32 i)
          (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns)) (MM E m A X dead)) ∧
    (bd[c]! = false → cs[c]! < w.size →
      Reach E (lab (Label.bb447 (BitVec.ofNat 32 j)) m A w verb (BitVec.ofNat 32 i)
          (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns)) (MM E m A X dead)
        (lab (Label.bb447 (BitVec.ofNat 32 (j + 1))) m A w verb (BitVec.ofNat 32 i)
          (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns))
        (MM E m A { X with C := wr 32 X.C 0 c (cs[c]! + 1), P := wr 32 X.P 0 cs[c]! k } dead)) := by
  have hn := h.n_ge
  have hn' := h.n_le
  have hk : k < w.size := hkd ▸ Nat.mod_lt _ (by omega)
  have hc : c < 256 := hcd ▸ get_lt w k
  have hC := H.copyStart_size
  have hC' := (hasMM h X dead).2.2.2.2.2.1
  obtain ⟨g1, l1⟩ := ptr_loads (dead := dead) h hp H hjn
  obtain ⟨g2, l2, g3, l3⟩ := scan_loads (dead := dead) h hbd H hk
  rw [hcd] at l2 g3 l3
  have w1 := WC.2 ss (by omega)
  have w2 := WC.2 c (by omega)
  have R1 : Reach E (lab (Label.bb447 (BitVec.ofNat 32 j)) m A w verb (BitVec.ofNat 32 i)
      (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns)) (MM E m A X dead)
      (lab Label.bb452 m A w verb (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns)
        (BitVec.ofNat 32 j)) (MM E m A X dead) := by
    refine Reach.one ?_
    change (bb447 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
    simp only [bb447, run_bind, run_index_sext ss (by omega), gep4 hC' ss (by omega),
      load4 hC' w1 (by omega), Bits.slt_ofBitVec, slt_ofNat32 j _ (by omega) hcss,
      show decide (j < cs[ss]!) = true by simpa using hj, Bits.run_branch, ↓reduceIte, run_pure]
  have R3 : ∀ mm, Reach E (lab Label.bb476 m A w verb (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss)
      (BitVec.ofNat 32 ns) (BitVec.ofNat 32 j)) mm
      (lab (Label.bb447 (BitVec.ofNat 32 (j + 1))) m A w verb (BitVec.ofNat 32 i)
        (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns)) mm := by
    intro mm
    refine Reach.one ?_
    change (bb476 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
    simp only [bb476, run_bind, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
      run_addN j 1 (by omega), Bits.phi_ofBitVec, run_pure]
  have R2 : Reach E (lab Label.bb452 m A w verb (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss)
      (BitVec.ofNat 32 ns) (BitVec.ofNat 32 j)) (MM E m A X dead)
      (if bd[c]! = true then lab Label.bb476 m A w verb (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss)
        (BitVec.ofNat 32 ns) (BitVec.ofNat 32 j)
      else lab Label.bb468 m A w verb (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss)
        (BitVec.ofNat 32 ns) (BitVec.ofNat 32 j) (BitVec.ofNat 32 k) (BitVec.ofNat 8 c))
      (MM E m A X dead) := by
    refine Reach.one ?_ (by split_ifs <;> rank_lt)
    change (bb452 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
    simp only [bb452, run_bind, run_index_sext j (by omega), g1, l1, run_ptr_pred _
      (show p[j]! < 2 ^ 31 by omega), run_add_n _ _ ha (by omega), Bits.slt_ofBitVec,
      Bits.run_select, pred_select _ _ ha (show w.size < 2 ^ 30 by omega), hkd,
      run_index_sext k (by omega), g2, l2, run_index_byte _ hc, g3, l3, Bits.ne_ofBitVec, done_ne,
      Bits.run_branch]
    cases bd[c]! <;> rfl
  refine ⟨fun hd => ?_, fun hd hcn => ?_⟩
  · rw [ite_eq_left hd] at R2
    exact R1.trans (R2.trans (R3 _))
  · rw [ite_eq_right (by simp [hd])] at R2
    refine R1.trans (R2.trans (Reach.trans (Reach.one ?_) (R3 _)))
    have hP2 := (hasMM h { X with C := wr 32 X.C 0 c (cs[c]! + 1) } dead).1
    have hPs : X.P.size = O.ptr.bytes.size := H.p_outside.1
    have hps := h.ptr_size
    change (bb468 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
    simp only [bb468, run_bind, run_index_byte _ hc, gep4 hC' c (by omega),
      load4 hC' w2 (by omega), show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
      run_addN _ 1 (show cs[c]! + 1 < 2 ^ 31 by omega), store4 hC' c _ (by omega), MM_C h,
      run_index_sext cs[c]! (by omega), gep4 hP2 cs[c]! (by dsimp only; omega),
      store4 hP2 cs[c]! _ (by dsimp only; omega), MM_P h, run_pure]

/-- **The forward scan** (`blocksort.c:923-928`) in the lifted code is the Oracle's. -/
theorem fwd_sim (h : Hyps E m A O w wf) (hbd : bd.size = 256) (verb : BitVec 32) {ss capS : Nat}
    {capC : Nat → Nat} {B0 : Nat} {cs0 : Array Nat} {L0 : List Nat} {ly : Layout ss capS capC}
    {p0 : Array Nat} (hr : ∀ i, ly.rpos i = B0 + i)
    (hwp : ∀ c i, c < 256 → c ≠ ss → ly.wpos c i = cs0[c]! + i)
    (hcap : ∀ st, Step2Scan.Reach w bd ss L0 st → Within ss capS capC st)
    (hbnd : ly.bound = w.size) (hB0 : B0 + capS ≤ w.size)
    (hel : ∀ st, Step2Scan.Reach w bd ss L0 st → ∀ a ∈ st.stream, a < w.size)
    {p cs dw : Array Nat} {j : Nat} {st : ScanState}
    (h0 : FwdRel w bd ss B0 cs0 L0 ly p0 (p, cs, j) st) {X : Bytes} {dead : Mem}
    (H : Holds O w A (none, q, p, bd, sd, bu) X) (WC : Words 32 X.C 0 cs)
    (WD : Words 32 X.D 0 dw) (i ns : Nat) (hss : ss < 256) :
    ∃ st' X', FwdRel w bd ss B0 cs0 L0 ly p0 (Model.fwdScan w w.size bd ss p cs j) st' ∧
      st'.t = st'.stream.length ∧
      Holds O w A (none, q, (Model.fwdScan w w.size bd ss p cs j).1, bd, sd, bu) X' ∧
      Words 32 X'.C 0 (Model.fwdScan w w.size bd ss p cs j).2.1 ∧ Words 32 X'.D 0 dw ∧
      Reach E (lab (Label.bb447 (BitVec.ofNat 32 j)) m A w verb (BitVec.ofNat 32 i)
          (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns)) (MM E m A X dead)
        (lab Label.bb478 m A w verb (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss)
          (BitVec.ofNat 32 ns)) (MM E m A X' dead) := by
  have hn := h.n_ge
  have hn' := h.n_le
  unfold Model.fwdScan
  have hcsb : ∀ {b : Array Nat × Array Nat × Nat} {st : ScanState},
      FwdRel w bd ss B0 cs0 L0 ly p0 b st → b.2.1[ss]! < 2 ^ 31 := fun hF => by
    have := (hcap _ hF.reach).1
    rw [hF.csSelf]
    omega
  refine forIn_loop_rel
    (fun b => ∃ st' X', FwdRel w bd ss B0 cs0 L0 ly p0 b st' ∧
      Holds O w A (none, q, b.1, bd, sd, bu) X' ∧ Words 32 X'.C 0 b.2.1 ∧ Words 32 X'.D 0 dw ∧
      Reach E (lab (Label.bb447 (BitVec.ofNat 32 j)) m A w verb (BitVec.ofNat 32 i)
          (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns)) (MM E m A X dead)
        (lab (Label.bb447 (BitVec.ofNat 32 b.2.2)) m A w verb (BitVec.ofNat 32 i)
          (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns)) (MM E m A X' dead))
    (fun _ r => ∃ st' X', FwdRel w bd ss B0 cs0 L0 ly p0 r st' ∧ st'.t = st'.stream.length ∧
      Holds O w A (none, q, r.1, bd, sd, bu) X' ∧ Words 32 X'.C 0 r.2.1 ∧ Words 32 X'.D 0 dw ∧
      Reach E (lab (Label.bb447 (BitVec.ofNat 32 j)) m A w verb (BitVec.ofNat 32 i)
          (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns)) (MM E m A X dead)
        (lab Label.bb478 m A w verb (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss)
          (BitVec.ofNat 32 ns)) (MM E m A X' dead))
    (fun b => w.size - b.2.2) _ ?_ ?_ (p, cs, j) ⟨st, X, h0, H, WC, WD, Reach.refl _ _ _⟩
  · rintro b v ⟨st', X', hF, H', WC', WD', R⟩ hf
    by_cases hlt : b.2.2 < b.2.1[ss]!
    · rw [ite_eq_left hlt] at hf
      split at hf <;> cases hf
    · rw [ite_eq_right hlt] at hf
      cases hf
      refine ⟨st', X', hF, ?_, H', WC', WD', R.trans (Reach.one ?_)⟩
      · have := hF.tle
        rw [hF.pos, hF.csSelf] at hlt
        omega
      · have hC := H'.copyStart_size
        have hC' := (hasMM h X' dead).2.2.2.2.2.1
        have hcs := hcsb hF
        change (bb447 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
        simp only [bb447, run_bind, run_index_sext ss (by omega), gep4 hC' ss (by omega),
          load4 hC' (WC'.2 ss (by rw [hF.csSize]; exact hss)) (by omega), Bits.slt_ofBitVec,
          slt_ofNat32 b.2.2 _ (by have := hF.tle; have := hF.pos; have := hF.csSelf; omega) hcs,
          show decide (b.2.2 < b.2.1[ss]!) = false by simpa using hlt, Bits.run_branch,
          Bool.false_eq_true, ↓reduceIte, run_pure]
  · rintro b v ⟨st', X', hF, H', WC', WD', R⟩ hf
    by_cases hlt : b.2.2 < b.2.1[ss]!
    · rw [ite_eq_left hlt] at hf
      obtain ⟨hj, hmem, hskip, hput⟩ := fwdRel_step (by omega) hr hwp hcap hF hlt
      rw [hbnd] at hj hput
      have hps : b.1.size = w.size := hF.size.trans hbnd
      have ha := hel _ hF.reach _ hmem
      obtain ⟨r1, r2⟩ := fwd_iter (dead := dead) h hbd verb hps hF.csSize H' WC' i ns ss b.2.2 hss
        hlt (hcsb hF) hj ha rfl rfl
      cases hd : bd[(w.get! ((b.1[b.2.2]! + w.size - 1) % w.size)).toNat]! with
      | true =>
        rw [ite_eq_right (by rw [hd]; decide)] at hf
        cases hf
        obtain ⟨st'', hF'⟩ := hskip hd
        exact ⟨⟨st'', X', hF', H', WC', WD', R.trans (r1 hd)⟩, by dsimp only; omega,
          fun _ hr => hr⟩
      | false =>
        rw [ite_eq_left (by rw [hd]; decide)] at hf
        cases hf
        obtain ⟨hcn, st'', hF'⟩ := hput hd
        have hc := get_lt w ((b.1[b.2.2]! + w.size - 1) % w.size)
        have hC := H'.copyStart_size
        refine ⟨⟨st'', _, hF', (H'.setC (C := wr 32 X'.C 0 _ _) (by simpa using hC)).setP hps hcn _,
          ?_, WD', R.trans (r2 hd hcn)⟩, by dsimp only; omega, fun _ hr => hr⟩
        dsimp only
        rw [modify_eq_set! _ (by rw [hF.csSize]; exact hc)]
        exact words_wr WC' (by rw [hF.csSize]; exact hc)
    · rw [ite_eq_right hlt] at hf
      cases hf

/-! ## The backward scan -/

/-- `x--` for an `Int32`. -/
theorem run_decI (x : Int) (h0 : -2 ^ 31 ≤ x - 1) (h1 : x < 2 ^ 31) (mm : Mem) :
    (add true false (Bits.ofBitVec (BitVec.ofInt 32 x))
      (Bits.ofBitVec (BitVec.ofInt 32 (-1)))).run mm =
      .ok (Bits.ofBitVec (BitVec.ofInt 32 (x - 1)), mm) := by
  have := run_addI x (-1) (by omega) h1 (by omega) (by omega) (by omega) (by omega) true mm
  rwa [show x + -1 = x - 1 by omega] at this

/-- One iteration of the backward scan in the lifted code (`blocksort.c:929-934`). -/
theorem bwd_iter (h : Hyps E m A O w wf) (hbd : bd.size = 256) (verb : BitVec 32)
    {p : Array Nat} {ce : Array Int} (hp : p.size = w.size) (hce : ce.size = 256) {X : Bytes}
    {dead : Mem} (H : Holds O w A (none, q, p, bd, sd, bu) X) (WD : Words 32 X.D 0 (words32 ce))
    (i ns ss : Nat) {j : Int} (hss : ss < 256) (hj : ce[ss]! < j) (hcss : -2 ^ 31 ≤ ce[ss]!)
    (hj0 : 0 ≤ j) (hjn : j.toNat < w.size) (ha : p[j.toNat]! < w.size) {k c : Nat}
    (hkd : (p[j.toNat]! + w.size - 1) % w.size = k) (hcd : (w.get! k).toNat = c) :
    (bd[c]! = true →
      Reach E (lab (Label.bb486 (BitVec.ofInt 32 j)) m A w verb (BitVec.ofNat 32 i)
          (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns)) (MM E m A X dead)
        (lab (Label.bb486 (BitVec.ofInt 32 (j - 1))) m A w verb (BitVec.ofNat 32 i)
          (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns)) (MM E m A X dead)) ∧
    (bd[c]! = false → 0 ≤ ce[c]! → ce[c]!.toNat < w.size →
      Reach E (lab (Label.bb486 (BitVec.ofInt 32 j)) m A w verb (BitVec.ofNat 32 i)
          (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns)) (MM E m A X dead)
        (lab (Label.bb486 (BitVec.ofInt 32 (j - 1))) m A w verb (BitVec.ofNat 32 i)
          (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns))
        (MM E m A { X with D := wr 32 X.D 0 c (u32 (ce[c]! - 1)),
                           P := wr 32 X.P 0 ce[c]!.toNat k } dead)) := by
  have hn := h.n_ge
  have hn' := h.n_le
  have hk : k < w.size := hkd ▸ Nat.mod_lt _ (by omega)
  have hc : c < 256 := hcd ▸ get_lt w k
  have hD := H.copyEnd_size
  have hD' := (hasMM h X dead).2.2.2.2.2.2
  obtain ⟨g1, l1⟩ := ptr_loads (dead := dead) h hp H hjn
  obtain ⟨g2, l2, g3, l3⟩ := scan_loads (dead := dead) h hbd H hk
  rw [hcd] at l2 g3 l3
  have w1 := WD.2 ss (by simpa [hce] using hss)
  have w2 := WD.2 c (by simpa [hce] using hc)
  rw [words32_get (by omega)] at w1 w2
  have R1 : Reach E (lab (Label.bb486 (BitVec.ofInt 32 j)) m A w verb (BitVec.ofNat 32 i)
      (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns)) (MM E m A X dead)
      (lab Label.bb491 m A w verb (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns)
        (BitVec.ofInt 32 j)) (MM E m A X dead) := by
    refine Reach.one ?_
    change (bb486 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
    simp only [bb486, run_bind, run_index_sext ss (by omega), gep4 hD' ss (by omega),
      load4I hD' w1 (by omega), Bits.slt_ofBitVec,
      slt_ofInt32 ce[ss]! j hcss (by omega) (by omega) (by omega),
      show decide (ce[ss]! < j) = true by simpa using hj, Bits.run_branch, ↓reduceIte, run_pure]
  have R3 : ∀ mm, Reach E (lab Label.bb515 m A w verb (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss)
      (BitVec.ofNat 32 ns) (BitVec.ofInt 32 j)) mm
      (lab (Label.bb486 (BitVec.ofInt 32 (j - 1))) m A w verb (BitVec.ofNat 32 i)
        (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns)) mm := by
    intro mm
    refine Reach.one ?_
    change (bb515 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
    simp only [bb515, run_bind, run_decI j (by omega) (by omega), Bits.phi_ofBitVec, run_pure]
  have R2 : Reach E (lab Label.bb491 m A w verb (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss)
      (BitVec.ofNat 32 ns) (BitVec.ofInt 32 j)) (MM E m A X dead)
      (if bd[c]! = true then lab Label.bb515 m A w verb (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss)
        (BitVec.ofNat 32 ns) (BitVec.ofInt 32 j)
      else lab Label.bb507 m A w verb (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss)
        (BitVec.ofNat 32 ns) (BitVec.ofInt 32 j) (BitVec.ofNat 32 k) (BitVec.ofNat 8 c))
      (MM E m A X dead) := by
    refine Reach.one ?_ (by split_ifs <;> rank_lt)
    change (bb491 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
    simp only [bb491, run_bind, run_index_int hj0 (show j < 2 ^ 31 by omega), g1, l1,
      run_ptr_pred _ (show p[j.toNat]! < 2 ^ 31 by omega), run_add_n _ _ ha (by omega),
      Bits.slt_ofBitVec, Bits.run_select, pred_select _ _ ha (show w.size < 2 ^ 30 by omega), hkd,
      run_index_sext k (by omega), g2, l2, run_index_byte _ hc, g3, l3, Bits.ne_ofBitVec, done_ne,
      Bits.run_branch]
    cases bd[c]! <;> rfl
  refine ⟨fun hd => ?_, fun hd hc0 hcn => ?_⟩
  · rw [ite_eq_left hd] at R2
    exact R1.trans (R2.trans (R3 _))
  · rw [ite_eq_right (by simp [hd])] at R2
    refine R1.trans (R2.trans (Reach.trans (Reach.one ?_) (R3 _)))
    have hP2 := (hasMM h { X with D := wr 32 X.D 0 c (u32 (ce[c]! - 1)) } dead).1
    have hPs : X.P.size = O.ptr.bytes.size := H.p_outside.1
    have hps := h.ptr_size
    change (bb507 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
    simp only [bb507, run_bind, run_index_byte _ hc, gep4 hD' c (by omega),
      load4I hD' w2 (by omega), run_decI ce[c]! (by omega) (by omega),
      store4I hD' c _ (by omega), MM_D h, run_index_int hc0 (show ce[c]! < 2 ^ 31 by omega),
      gep4 hP2 ce[c]!.toNat (by dsimp only; omega),
      store4 hP2 ce[c]!.toNat _ (by dsimp only; omega), MM_P h, run_pure]

/-- **The backward scan** (`blocksort.c:929-934`) in the lifted code is the Oracle's. -/
theorem bwd_sim (h : Hyps E m A O w wf) (hbd : bd.size = 256) (verb : BitVec 32) {ss capS : Nat}
    {capC : Nat → Nat} {B1 : Nat} {End : Nat → Nat} {L0 : List Nat} {ly : Layout ss capS capC}
    {p0 : Array Nat} (hB : capS ≤ B1) (hE : ∀ c, c < 256 → c ≠ ss → capC c ≤ End c)
    (hr : ∀ i, i < capS → ly.rpos i = B1 - 1 - i)
    (hwp : ∀ c i, c < 256 → c ≠ ss → i < capC c → ly.wpos c i = End c - 1 - i)
    (hcap : ∀ st, Step2Scan.Reach w bd ss L0 st → Within ss capS capC st)
    (hbnd : ly.bound = w.size) (hB1 : B1 ≤ w.size)
    (hel : ∀ st, Step2Scan.Reach w bd ss L0 st → ∀ a ∈ st.stream, a < w.size)
    {p cw : Array Nat} {ce : Array Int} {j : Int} {st : ScanState}
    (h0 : BwdRel w bd ss B1 End L0 ly p0 (p, ce, j) st) {X : Bytes} {dead : Mem}
    (H : Holds O w A (none, q, p, bd, sd, bu) X) (WC : Words 32 X.C 0 cw)
    (WD : Words 32 X.D 0 (words32 ce)) (i ns : Nat) (hss : ss < 256) :
    ∃ st' X', BwdRel w bd ss B1 End L0 ly p0 (Model.bwdScan w w.size bd ss p ce j) st' ∧
      st'.t = st'.stream.length ∧
      Holds O w A (none, q, (Model.bwdScan w w.size bd ss p ce j).1, bd, sd, bu) X' ∧
      Words 32 X'.C 0 cw ∧ Words 32 X'.D 0 (words32 (Model.bwdScan w w.size bd ss p ce j).2.1) ∧
      Reach E (lab (Label.bb486 (BitVec.ofInt 32 j)) m A w verb (BitVec.ofNat 32 i)
          (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns)) (MM E m A X dead)
        (lab Label.bb517 m A w verb (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss)
          (BitVec.ofNat 32 ns)) (MM E m A X' dead) := by
  have hn := h.n_ge
  have hn' := h.n_le
  unfold Model.bwdScan
  have hceb : ∀ {b : Array Nat × Array Int × Int} {st : ScanState},
      BwdRel w bd ss B1 End L0 ly p0 b st →
        -1 ≤ b.2.1[ss]! ∧ b.2.1[ss]! < 2 ^ 30 ∧ -1 ≤ b.2.2 ∧ b.2.2 < 2 ^ 30 := fun hF => by
    have := (hcap _ hF.reach).1
    have := hF.tle
    rw [hF.ceSelf, hF.pos]
    omega
  refine forIn_loop_rel
    (fun b => ∃ st' X', BwdRel w bd ss B1 End L0 ly p0 b st' ∧
      Holds O w A (none, q, b.1, bd, sd, bu) X' ∧ Words 32 X'.C 0 cw ∧
      Words 32 X'.D 0 (words32 b.2.1) ∧
      Reach E (lab (Label.bb486 (BitVec.ofInt 32 j)) m A w verb (BitVec.ofNat 32 i)
          (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns)) (MM E m A X dead)
        (lab (Label.bb486 (BitVec.ofInt 32 b.2.2)) m A w verb (BitVec.ofNat 32 i)
          (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns)) (MM E m A X' dead))
    (fun _ r => ∃ st' X', BwdRel w bd ss B1 End L0 ly p0 r st' ∧ st'.t = st'.stream.length ∧
      Holds O w A (none, q, r.1, bd, sd, bu) X' ∧ Words 32 X'.C 0 cw ∧
      Words 32 X'.D 0 (words32 r.2.1) ∧
      Reach E (lab (Label.bb486 (BitVec.ofInt 32 j)) m A w verb (BitVec.ofNat 32 i)
          (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns)) (MM E m A X dead)
        (lab Label.bb517 m A w verb (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss)
          (BitVec.ofNat 32 ns)) (MM E m A X' dead))
    (fun b => (b.2.2 + 1).toNat) _ ?_ ?_ (p, ce, j) ⟨st, X, h0, H, WC, WD, Reach.refl _ _ _⟩
  · rintro b v ⟨st', X', hF, H', WC', WD', R⟩ hf
    by_cases hlt : b.2.2 > b.2.1[ss]!
    · rw [ite_eq_left hlt] at hf
      split at hf <;> cases hf
    · rw [ite_eq_right hlt] at hf
      cases hf
      refine ⟨st', X', hF, ?_, H', WC', WD', R.trans (Reach.one ?_)⟩
      · have := hF.tle
        rw [hF.pos, hF.ceSelf] at hlt
        omega
      · have hD := H'.copyEnd_size
        have hD' := (hasMM h X' dead).2.2.2.2.2.2
        obtain ⟨a1, a2, a3, a4⟩ := hceb hF
        have w1 := WD'.2 ss (by simpa [hF.ceSize] using hss)
        rw [words32_get (by rw [hF.ceSize]; exact hss)] at w1
        change (bb486 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
        simp only [bb486, run_bind, run_index_sext ss (by omega), gep4 hD' ss (by omega),
          load4I hD' w1 (by omega), Bits.slt_ofBitVec,
          slt_ofInt32 b.2.1[ss]! b.2.2 (by omega) (by omega) (by omega) (by omega),
          show decide (b.2.1[ss]! < b.2.2) = false by simpa using hlt, Bits.run_branch,
          Bool.false_eq_true, ↓reduceIte, run_pure]
  · rintro b v ⟨st', X', hF, H', WC', WD', R⟩ hf
    by_cases hlt : b.2.2 > b.2.1[ss]!
    · rw [ite_eq_left hlt] at hf
      obtain ⟨⟨hj0, hj⟩, hmem, hskip, hput⟩ := bwdRel_step (by omega) hB hE hr hwp hcap hF hlt
      rw [hbnd] at hj hput
      have hps : b.1.size = w.size := hF.size.trans hbnd
      have ha := hel _ hF.reach _ hmem
      obtain ⟨r1, r2⟩ := bwd_iter (dead := dead) h hbd verb hps hF.ceSize H' WD' i ns ss hss
        hlt (by have := (hceb hF).1; omega) hj0 hj ha rfl rfl
      cases hd : bd[(w.get! ((b.1[b.2.2.toNat]! + w.size - 1) % w.size)).toNat]! with
      | true =>
        rw [ite_eq_right (by rw [hd]; decide)] at hf
        cases hf
        obtain ⟨st'', hF'⟩ := hskip hd
        exact ⟨⟨st'', X', hF', H', WC', WD', R.trans (r1 hd)⟩, by dsimp only; omega,
          fun _ hr => hr⟩
      | false =>
        rw [ite_eq_left (by rw [hd]; decide)] at hf
        cases hf
        obtain ⟨⟨hc0, hcn⟩, st'', hF'⟩ := hput hd
        have hc := get_lt w ((b.1[b.2.2.toNat]! + w.size - 1) % w.size)
        have hD := H'.copyEnd_size
        refine ⟨⟨st'', _, hF', (H'.setD (D := wr 32 X'.D 0 _ _) (by simpa using hD)).setP hps hcn _,
          WC', ?_, R.trans (r2 hd hc0 hcn)⟩, by dsimp only; omega, fun _ hr => hr⟩
        dsimp only
        rw [words32_modify (by rw [hF.ceSize]; exact hc)]
        exact words_wr WD' (by simpa [hF.ceSize] using hc)
    · rw [ite_eq_right hlt] at hf
      cases hf

/-! ## The assertion 1007 -/

/-- The assertion 1007 (`blocksort.c:937-944`) in the lifted code passes. -/
theorem assert_1007 (h : Hyps E m A O w wf) (verb : BitVec 32) {p cs : Array Nat}
    {ce : Array Int} (hcs : cs.size = 256) (hce : ce.size = 256) {X : Bytes} {dead : Mem}
    (H : Holds O w A (none, q, p, bd, sd, bu) X) (WC : Words 32 X.C 0 cs)
    (WD : Words 32 X.D 0 (words32 ce)) (i ns ss : Nat) (hss : ss < 256)
    (h1 : cs[ss]! < 2 ^ 30)
    (hA : (cs[ss]! : Int) - 1 = ce[ss]! ∨ (cs[ss]! = 0 ∧ ce[ss]! = (w.size : Int) - 1)) :
    Reach E (lab Label.bb517 m A w verb (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss)
        (BitVec.ofNat 32 ns)) (MM E m A X dead)
      (lab Label.bb538 m A w verb (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss)
        (BitVec.ofNat 32 ns)) (MM E m A X dead) := by
  have hn' := h.n_le
  have hC := H.copyStart_size
  have hC' := (hasMM h X dead).2.2.2.2.2.1
  have hD := H.copyEnd_size
  have hD' := (hasMM h X dead).2.2.2.2.2.2
  have w1 := WC.2 ss (by omega)
  have w2 := WD.2 ss (by simpa [hce] using hss)
  rw [words32_get (by omega)] at w2
  have hsub : (sub true false (Bits.ofBitVec (BitVec.ofNat 32 cs[ss]!))
      (Bits.ofBitVec (1 : BitVec 32))).run (MM E m A X dead) =
      .ok (Bits.ofBitVec (BitVec.ofInt 32 ((cs[ss]! : Int) - 1)), MM E m A X dead) := by
    have := run_subI cs[ss]! 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      true (MM E m A X dead)
    rwa [BitVec.ofInt_natCast] at this
  by_cases he : (cs[ss]! : Int) - 1 = ce[ss]!
  · refine Reach.one ?_
    change (bb517 E _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
    simp only [bb517, run_bind, run_index_sext ss (by omega), gep4 hC' ss (by omega),
      load4 hC' w1 (by omega), hsub, gep4 hD' ss (by omega), load4I hD' w2 (by omega), he,
      Bits.eq_ofBitVec, beq_self_eq_true, Bits.run_branch, ↓reduceIte, run_pure]
  · obtain ⟨e1, e2⟩ := hA.resolve_left he
    have hne : (BitVec.ofInt 32 ((cs[ss]! : Int) - 1) == BitVec.ofInt 32 ce[ss]!) = false :=
      beq_eq_false_iff_ne.mpr fun hh => he (ofInt32_inj (by omega) (by omega) (by omega)
        (by omega) hh)
    refine Reach.head (l' := lab Label.bb526 m A w verb (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss)
        (BitVec.ofNat 32 ns)) (m2 := MM E m A X dead) ?_
      (Reach.head (l' := lab Label.bb531 m A w verb (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss)
        (BitVec.ofNat 32 ns)) (m2 := MM E m A X dead) ?_ (Reach.one ?_))
    · change (bb517 E _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
      simp only [bb517, run_bind, run_index_sext ss (by omega), gep4 hC' ss (by omega),
        load4 hC' w1 (by omega), hsub, gep4 hD' ss (by omega), load4I hD' w2 (by omega),
        Bits.eq_ofBitVec, hne, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]
    · rw [e1] at w1
      change (bb526 E _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
      simp only [bb526, run_bind, run_index_sext ss (by omega), gep4 hC' ss (by omega),
        load4 hC' w1 (by omega), Bits.eq_ofBitVec,
        show (BitVec.ofNat 32 0 == (0 : BitVec 32)) = true from rfl, Bits.run_branch, ↓reduceIte,
        run_pure]
    · rw [e2] at w2
      have hsub' : (sub true false (Bits.ofBitVec (BitVec.ofNat 32 w.size))
          (Bits.ofBitVec (1 : BitVec 32))).run (MM E m A X dead) =
          .ok (Bits.ofBitVec (BitVec.ofInt 32 ((w.size : Int) - 1)), MM E m A X dead) := by
        have := run_subI w.size 1 (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) true (MM E m A X dead)
        rwa [BitVec.ofInt_natCast] at this
      change (bb531 E _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
      simp only [bb531, run_bind, run_index_sext ss (by omega), gep4 hD' ss (by omega),
        load4I hD' w2 (by omega), hsub', Bits.eq_ofBitVec, beq_self_eq_true, Bits.run_branch,
        ↓reduceIte, run_pure]

/-! ## Step 2 -/

theorem back_place {i S1 B1 : Nat} (h : i < B1 - S1) : S1 ≤ B1 - 1 - i ∧ B1 - 1 - i < B1 := by
  omega

theorem back_end {S1 B1 : Nat} (h : S1 ≤ B1) :
    (S1 : Int) - 1 = (B1 : Int) - 1 - ((B1 - S1 : Nat) : Int) := by omega

theorem fwd_end_lt {B0 l0 h0 B1 n k : Nat} (h1 : B0 ≤ l0) (h2 : l0 ≤ h0) (h3 : h0 ≤ B1)
    (h4 : B1 ≤ n) (hn : n ≤ 900000) (hk : k ≤ h0 - B0) : B0 + k < 2 ^ 30 := by omega

set_option maxRecDepth 4096 in
/-- A bound of a big bucket, read from `ftab` (`blocksort.c:923`, `blocksort.c:929`). -/
theorem big_load (h : Hyps E m A O w wf) (hc : Counts w (Model.counts w)) {p : Array Nat}
    {X : Bytes} {dead : Mem} (H : Holds O w A (none, q, p, bd, sd, bu) X) {c : Nat}
    (hc256 : c ≤ 256) :
    (Bits.index ((Bits.ofBitVec (BitVec.ofNat 32 (c * 256))).signExtend 64)).run (MM E m A X dead) =
        .ok (((c * 256 : Nat) : Int), MM E m A X dead) ∧
      (gep (.mem A.fb 0) [((c * 256 : Nat) : Int) * 4]).run (MM E m A X dead) =
        .ok (.mem A.fb ((4 * (c * 256) : Nat) : Int), MM E m A X dead) ∧
      ∃ v, (load 32 (.mem A.fb ((4 * (c * 256) : Nat) : Int)) 4).run (MM E m A X dead) =
          .ok (Bits.ofBitVec (BitVec.ofNat 32 v), MM E m A X dead) ∧
        BitVec.ofNat 32 v &&& BitVec.ofInt 32 (-2097153) =
          BitVec.ofNat 32 (Model.counts w)[c * 256]! := by
  have hsz := H.sizeF
  have hF := (hasMM h X dead).2.2.1
  have hk : c * 256 ≤ 65536 := by omega
  generalize c * 256 = k at *
  exact ⟨run_index_sext k (by omega) _, gep4 hF k (by omega), _,
    load4 hF (H.cellF (k := k) (by omega)) (by omega),
    clear_mark _ (count_lt_mark h hc hk) _⟩

set_option maxRecDepth 4096 in
/-- **Step 2 of a trip** (`blocksort.c:909-944`): from the end of step 1 to past the assertion
1007, the function scans as the Oracle's `Model.step2`. -/
theorem step2_run (h : Hyps E m A O w wf) (hc : Counts w (Model.counts w)) (verb : BitVec 32)
    (hbd : bd.size = 256) {p : Array Nat} {X : Bytes} {dead : Mem}
    (H : Holds O w A (none, q, p, bd, sd, bu) X) (hp : KeySorted w p) (i ns ss : Nat)
    (hss : ss < 256) (hnd : bd[ss]! = false)
    (hsm : ∀ j, j < 256 → j ≠ ss →
      SortedIn w p (Model.counts w)[ss * 256 + j]! (Model.counts w)[ss * 256 + j + 1]!) :
    ∃ X', Holds O w A (none, q, Model.step2 w w.size (Model.counts w) bd ss p, bd, sd, bu) X' ∧
      Reach E (smallBucketAt m A w verb i ns ss 256) (MM E m A X dead)
        (lab Label.bb538 m A w verb (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss)
          (BitVec.ofNat 32 ns)) (MM E m A X' dead) := by
  have hn := h.n_ge
  have hn' := h.n_le
  have hw : 0 < w.size := by omega
  -- the bounds, as in `Step2.step2_spec`
  have hB := bounds_of_counts hw hc hp hss
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := bounds_arith hss
  have hlow : SortedIn w p (Model.counts w)[ss * 256]! (Model.counts w)[ss * 256 + ss]! :=
    sortedIn_of_buckets hc hp a5 a2 fun ce h1 h2 => by
      clear a1 a2 a3 a4 a5 a6 a7 a8 a9
      obtain ⟨j, rfl⟩ : ∃ j, ce = ss * 256 + j := ⟨ce - ss * 256, by omega⟩
      exact hsm j (by omega) (by omega)
  have hhigh : SortedIn w p (Model.counts w)[ss * 256 + ss + 1]!
      (Model.counts w)[(ss + 1) * 256]! :=
    sortedIn_of_buckets hc hp a7 a4 fun ce h1 h2 => by
      clear a1 a2 a3 a4 a5 a6 a7 a8 a9
      obtain ⟨j, rfl⟩ : ∃ j, ce = ss * 256 + j := ⟨ce - ss * 256, by omega⟩
      exact hsm j (by omega) (by omega)
  obtain ⟨hcs1, hcs2, hcs3⟩ := copyInit_get (Model.counts w) ss
  -- the assertion 1006, and `copyStart` and `copyEnd`
  have hJ := (hasMM h X dead).2.2.2.2.1
  have R1 := (small_bucket_loop_exits E m (MM E m A X dead) A w verb i ns ss).trans
    (bucket_assert_1006_passes E m _ A w verb i ns ss hss X.J hJ H.bigDone_size (by
      have := H.cellJ hbd hss
      rwa [hnd] at this))
  obtain ⟨X1, H1, hcells, R2⟩ := copy_loop h hc verb (dead := dead) i ns ss hss 256 0 X rfl H
    (fun c hc0 => absurd hc0 (Nat.not_lt_zero c))
  have WC : Words 32 X1.C 0 (Model.copyInit (Model.counts w) ss).1 := by
    refine ⟨by rw [hcs1, H1.copyStart_size], fun k hk => ?_⟩
    rw [hcs1] at hk
    rw [(hcs3 k hk).1]
    exact (hcells k hk).1
  have WD : Words 32 X1.D 0 (words32 (Model.copyInit (Model.counts w) ss).2) := by
    refine ⟨by rw [Array.size_map, hcs2, H1.copyEnd_size], fun k hk => ?_⟩
    rw [Array.size_map, hcs2] at hk
    rw [words32_get (by rw [hcs2]; exact hk), (hcs3 k hk).2]
    exact (hcells k hk).2
  unfold Model.step2
  generalize (Model.copyInit (Model.counts w) ss).1 = cs0 at *
  generalize (Model.copyInit (Model.counts w) ss).2 = ce0 at *
  -- the bounds of the big bucket, as the code reads them
  obtain ⟨x1, x2, v0, x3, x4⟩ := big_load (dead := dead) h hc H1 (c := ss) (by omega)
  have R3 : Reach E (lab Label.bb441 m A w verb (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss)
      (BitVec.ofNat 32 ns)) (MM E m A X1 dead)
      (lab (Label.bb447 (BitVec.ofNat 32 (Model.counts w)[ss * 256]!)) m A w verb
        (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns)) (MM E m A X1 dead) := by
    refine Reach.one ?_
    change (bb441 E _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
    simp only [bb441, run_bind, run_shl (a := BitVec.ofNat 32 ss) (b := (8 : BitVec 32))
      (by decide), bucket_shift ss, x1, x2, x3, Bits.and_ofBitVec, x4, Bits.phi_ofBitVec, run_pure]
  -- the forward scan
  have hlenF : (fwdStart p (Model.counts w)[ss * 256]! (Model.counts w)[ss * 256 + ss]!).length =
      (Model.counts w)[ss * 256 + ss]! - (Model.counts w)[ss * 256]! := by simp [fwdStart]
  have F0 : FwdRel w bd ss (Model.counts w)[ss * 256]! cs0
      (fwdStart p (Model.counts w)[ss * 256]! (Model.counts w)[ss * 256 + ss]!) (fwdLayout hB) p
      (p, cs0, (Model.counts w)[ss * 256]!)
      ⟨fwdStart p (Model.counts w)[ss * 256]! (Model.counts w)[ss * 256 + ss]!,
        fun _ => [], 0⟩ := by
    refine ⟨Relation.ReflTransGen.refl, Nat.zero_le _, le_rfl,
      ⟨fun i h => ?_, fun c _ _ i h => ?_⟩, fun r _ _ => rfl, hp.1, hcs1, fun c hc _ => ?_, ?_, rfl⟩
    · dsimp only at h ⊢
      rw [hlenF] at h
      rw [fwdStart_get h]
      rfl
    · simp at h
    · rfl
    · show cs0[ss]! = _ + (fwdStart p _ _).length
      rw [(hcs3 ss hss).1, hlenF]
      have := hB.le1
      exact (Nat.add_sub_cancel' this).symm
  obtain ⟨⟨SF, OF, tF⟩, X2, F1, htF, H2, WC2, WD2, R4⟩ := fwd_sim h hbd verb (ly := fwdLayout hB)
    (fun i => rfl) (fun c i hc _ => by rw [(hcs3 c hc).1]; rfl)
    (fun st hst => fwd_within hw hp hB hlow hst) rfl
    (by have := hB.le1; have := hB.le2; have := hB.le3; have := hB.le4; omega)
    (fun st hst a ha => ((fwd_facts hw hp hB hlow hst).2.2.1 a ha).1) (dead := dead) F0 H1 WC WD
    i ns hss
  dsimp only at htF
  generalize Model.fwdScan w w.size bd ss p cs0 (Model.counts w)[ss * 256]! = rF at *
  obtain ⟨pF, csF, jF⟩ := rF
  dsimp only at H2 WC2 WD2 R4 ⊢
  obtain ⟨hSF, hSFe, hOF, hpFh⟩ := fwd_end hw hp hB hlow F1 htF
  have hcsF : csF[ss]! = _ := F1.csSelf
  have hcsz : csF.size = 256 := F1.csSize
  have hpF : pF.size = w.size := F1.size
  have hcapF := (fwd_within hw hp hB hlow F1.reach).1
  obtain ⟨y1, y2, v1, y3, y4⟩ := big_load (dead := dead) h hc H2 (c := ss + 1) (by omega)
  have hle1 := counts_le hc a4
  have R5 : Reach E (lab Label.bb478 m A w verb (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss)
      (BitVec.ofNat 32 ns)) (MM E m A X2 dead)
      (lab (Label.bb486 (BitVec.ofInt 32 (((Model.counts w)[(ss + 1) * 256]! : Int) - 1))) m A w
        verb (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns)) (MM E m A X2 dead) := by
    refine Reach.one ?_
    change (bb478 E _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
    have hadd : (add true false (Bits.ofBitVec (BitVec.ofNat 32 ss))
        (Bits.ofBitVec (1 : BitVec 32))).run (MM E m A X2 dead) =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 (ss + 1)), MM E m A X2 dead) :=
      run_addN ss 1 (by omega) true _
    simp only [bb478, run_bind, hadd, run_shl (a := BitVec.ofNat 32 (ss + 1))
      (b := (8 : BitVec 32)) (by decide), bucket_shift (ss + 1), y1, y2, y3, Bits.and_ofBitVec, y4,
      run_ptr_pred _ (Nat.lt_of_le_of_lt hle1 (show w.size < 2 ^ 31 by omega)), Bits.phi_ofBitVec,
      run_pure]
  -- the backward scan
  have hlenB : (bwdStart p (Model.counts w)[ss * 256 + ss + 1]!
      (Model.counts w)[(ss + 1) * 256]!).length =
      (Model.counts w)[(ss + 1) * 256]! - (Model.counts w)[ss * 256 + ss + 1]! := by
    simp [bwdStart]
  have B0 : BwdRel w bd ss (Model.counts w)[(ss + 1) * 256]!
      (fun c => (Model.counts w)[c * 256 + ss + 1]!)
      (bwdStart p (Model.counts w)[ss * 256 + ss + 1]! (Model.counts w)[(ss + 1) * 256]!)
      (bwdLayout hB SF.length fun c => (OF c).length) pF
      (pF, ce0, ((Model.counts w)[(ss + 1) * 256]! : Int) - 1)
      ⟨bwdStart p (Model.counts w)[ss * 256 + ss + 1]! (Model.counts w)[(ss + 1) * 256]!,
        fun _ => [], 0⟩ := by
    refine ⟨Relation.ReflTransGen.refl, Nat.zero_le _, le_rfl,
      ⟨fun i h => ?_, fun c _ _ i h => ?_⟩, fun r _ _ => rfl, hpF, hcs2, fun c hc _ => ?_, ?_, ?_⟩
    · dsimp only at h ⊢
      rw [hlenB] at h
      rw [bwdStart_get h]
      exact hpFh _ (back_place h).1 (back_place h).2
    · simp at h
    · show ce0[c]! = ((Model.counts w)[c * 256 + ss + 1]! : Int) - 1 -
        (([] : List Nat).length : Int)
      rw [(hcs3 c hc).2]
      simp
    · show ce0[ss]! = ((Model.counts w)[(ss + 1) * 256]! : Int) - 1 -
        ((bwdStart p _ _).length : Int)
      rw [(hcs3 ss hss).2, hlenB]
      exact back_end hB.le3
    · show _ = _ - ((0 : Nat) : Int)
      simp
  obtain ⟨⟨SB, OB, tB⟩, X3, B2, htB, H3, WC3, WD3, R6⟩ := bwd_sim h hbd verb
    (ly := bwdLayout hB SF.length fun c => (OF c).length)
    (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))
    (fun c _ _ => Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)) (fun i _ => rfl)
    (fun c i _ _ _ => rfl) (fun st hst => bwd_within hw hp hB hhigh hSF hSFe hOF hst) rfl hle1
    (fun st hst a ha => ((bwd_facts hw hp hB hhigh hst).2.2.1 a ha).1) (dead := dead) B0 H2 WC2 WD2
    i ns hss
  dsimp only at htB
  have hA := scan_1007 hw hp hB hnd hlow hhigh F1 htF B2 htB
  have R7 := assert_1007 (dead := dead) h verb hcsz B2.ceSize H3 WC3 WD3 i ns ss hss (by
    rw [hcsF]
    exact fwd_end_lt hB.le1 hB.le2 hB.le3 hB.le4 hn' hcapF) hA
  exact ⟨X3, H3, R1.trans (R2.trans (R3.trans (R4.trans (R5.trans (R6.trans R7)))))⟩

end

end Bzip2.Bridge.Fn.mainSort
