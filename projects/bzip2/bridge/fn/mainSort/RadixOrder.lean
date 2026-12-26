import fn.mainSort.RadixPlace

/-!
# `mainSort`: the running order

`bigDone` cleared, `runningOrder` started as `0 .. 255` (`blocksort.c:837-840`) and put in the
order of the sizes of the big buckets by a Shell sort (`blocksort.c:842-860`), which the proofs
library's `MainSort.Order` cuts into the parts of the C code (`slide`, `insertAt`, `shellPass`,
`shellRound`, `shellSort`).
-/

namespace Bzip2.Bridge.Fn.mainSort

open Bzip2.Bridge
open Bzip2.Proofs.Compress.MainSort
open Bzip2.Proofs.Compress.MainSort.Radix (countEq countLt countLe)
open Bzip2.Proofs.Compress.MainSort.Order (slide insertAt shellPass shellRound shellSort)
open Bzip2.Proofs.Huffman.Loops (forIn_loop_unfold)

/-- Every entry of the order is a byte. -/
def ByteOrder (o : Array Nat) : Prop := o.size = 256 ∧ ∀ k, k < 256 → o[k]! < 256

theorem byteOrder_set {o : Array Nat} (h : ByteOrder o) (j v : Nat) (hv : v < 256) :
    ByteOrder (o.set! j v) := by
  refine ⟨by simpa using h.1, fun k hk => ?_⟩
  rw [Bzip2.Bridge.get!_set! o j k v (by rw [h.1]; exact hk)]
  split
  · exact hv
  · exact h.2 k hk

/-- What `count` is to the sort: at most `n`, and not decreasing. -/
structure CountTable (w : ByteArray) (count : Array Nat) : Prop where
  le : ∀ b, b ≤ 65536 → count[b]! ≤ w.size
  mono : ∀ a b, a ≤ b → b ≤ 65536 → count[a]! ≤ count[b]!

theorem countTable (w : ByteArray) (hw : 0 < w.size) : CountTable w (Model.counts w) := by
  have h := (Radix.radix_spec w hw).1
  exact ⟨fun b hb => Buckets.counts_le h hb, fun a b hab hb => Buckets.counts_mono h hab hb⟩

theorem ofNat_sub32 (a b : Nat) (h : b ≤ a) (ha : a < 2 ^ 32) :
    BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show a - b < 2 ^ 32 by omega)]
  omega

theorem ult_ofNat32 (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ult (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (a < b) := by
  rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb]

theorem shl8 (u : Nat) (hu : u < 2 ^ 23) :
    (BitVec.ofNat 32 u) <<< (8 : BitVec 32).toNat = BitVec.ofNat 32 (u * 256) := by
  rw [show (8 : BitVec 32).toNat = 8 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show u < 2 ^ 32 by omega)]

section

variable {E : Env} {m : Mem} {A : Args} {O : Objs} {w : ByteArray} {wf : Nat}

/-! ## `bigDone` and the order at the start -/

/-- The bytes while `bigDone` and `runningOrder` are filled: `t` entries are. -/
structure Filling (t : Nat) (I J : Array Byte) : Prop where
  order : ∀ k, k < t → Cell 32 I 0 k k
  bigDone : ∀ k, k < t → Cell 8 J 0 k 0
  order_size : I.size = 1024
  bigDone_size : J.size = 256

theorem reach_fill (h : Hyps E m A O w wf) (verb : BitVec 32) (t : Nat) (ht : t ≤ 256)
    (X : Bytes) (hs : Sizes O X) (hc : Filling t X.I X.J) :
    ∃ I' J', Filling 256 I' J' ∧
      Reach E (lbl (.bb281 (BitVec.ofNat 32 t)) m A w verb) (mem E m A X)
        (lbl (.bb291 (BitVec.ofNat 32 1)) m A w verb)
        (mem E m A { X with I := I', J := J' }) := by
  induction hk : 256 - t generalizing t X with
  | zero =>
    have : t = 256 := by omega
    subst this
    refine ⟨X.I, X.J, hc, Reach.one ?_⟩
    show (bb281 E _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
    unfold bb281
    rw [Bits.sle_ofBitVec, show (255 : BitVec 32) = BitVec.ofNat 32 255 from rfl,
      sle_ofNat32 _ _ (by omega) (by omega), run_bind, Bits.run_branch]
    rfl
  | succ d ih =>
    have htlt : t < 256 := by omega
    let J1 := wr 8 X.J 0 t 0
    let I1 := wr 32 X.I 0 t t
    have hsJ : Sizes O { X with J := J1 } := { hs with J := by simp [J1, hs.J] }
    have hsIJ : Sizes O { X with I := I1, J := J1 } := { hsJ with I := by simp [I1, hs.I] }
    have hsI := hs.I
    have hsJ' := hs.J
    have hc1 : Filling (t + 1) I1 J1 := by
      refine ⟨fun k hk => ?_, fun k hk => ?_, by simp [I1, hs.I], by simp [J1, hs.J]⟩
      · by_cases e : k = t
        · subst e; exact cell_wr_same (by omega)
        · rw [show I1 = wr 32 X.I 0 t t from rfl, cell_wr_ne e]
          exact hc.order k (by omega)
      · by_cases e : k = t
        · subst e; exact cell_wr_same (by omega)
        · rw [show J1 = wr 8 X.J 0 t 0 from rfl, cell_wr_ne e]
          exact hc.bigDone k (by omega)
    obtain ⟨I', J', hc', hr⟩ := ih (t + 1) (by omega) { X with I := I1, J := J1 } hsIJ hc1
      (by omega)
    refine ⟨I', J', hc', Reach.head (l' := lbl (.bb283 · · · · · · · · · · · (BitVec.ofNat 32 t))
        m A w verb) (m2 := mem E m A X) ?_
      (Reach.head (m2 := mem E m A { X with I := I1, J := J1 }) ?_ hr)⟩
    · show (bb281 E _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
      unfold bb281
      rw [Bits.sle_ofBitVec, show (255 : BitVec 32) = BitVec.ofNat 32 255 from rfl,
        sle_ofNat32 _ _ (by omega) (by omega), run_bind, Bits.run_branch,
        decide_eq_true (by omega : t ≤ 255)]
      simp; rfl
    · show (bb283 E _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
      unfold bb283
      rw [run_bind, run_index_sext t (by omega)]
      dsimp only
      rw [run_bind, gep_J h hs t (by omega)]
      dsimp only
      rw [run_bind, show (0 : BitVec 8) = BitVec.ofNat 8 0 from rfl, store_J h hs t 0 htlt]
      dsimp only
      rw [run_bind, run_index_sext t (by omega)]
      dsimp only
      rw [run_bind, gep_I h hsJ t (by omega)]
      dsimp only
      rw [run_bind, store_I h hsJ t t htlt]
      dsimp only
      rw [run_bind, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
        run_addN t 1 (by omega)]
      dsimp only
      rw [run_pure, Bits.phi_ofBitVec]

/-- `h = 1; do h = 3 * h + 1; while (h <= 256);` ends with 364 (`blocksort.c:845`). -/
theorem reach_gap (verb : BitVec 32) (mm : Mem) :
    Reach E (lbl (.bb291 (BitVec.ofNat 32 1)) m A w verb) mm
      (lbl (.bb297 (BitVec.ofNat 32 364)) m A w verb) mm := by
  refine Reach.head (l' := lbl (.bb291 (BitVec.ofNat 32 4)) m A w verb) (m2 := mm) rfl ?_
  refine Reach.head (l' := lbl (.bb291 (BitVec.ofNat 32 13)) m A w verb) (m2 := mm) rfl ?_
  refine Reach.head (l' := lbl (.bb291 (BitVec.ofNat 32 40)) m A w verb) (m2 := mm) rfl ?_
  refine Reach.head (l' := lbl (.bb291 (BitVec.ofNat 32 121)) m A w verb) (m2 := mm) rfl ?_
  exact Reach.head (l' := lbl (.bb297 (BitVec.ofNat 32 364)) m A w verb) (m2 := mm) rfl
    (Reach.refl _ _ _)

/-! ## The Shell sort -/

/-- The bytes of `runningOrder` hold the order `o`. -/
structure InOrder (I : Array Byte) (o : Array Nat) : Prop where
  words : Words 32 I 0 o
  size : I.size = 1024
  bytes : ByteOrder o

theorem InOrder.cell {I : Array Byte} {o : Array Nat} (h : InOrder I o) {k : Nat} (hk : k < 256) :
    Cell 32 I 0 k o[k]! := h.words.2 k (by rw [h.bytes.1]; exact hk)

theorem InOrder.set {I : Array Byte} {o : Array Nat} (h : InOrder I o) {j v : Nat} (hj : j < 256)
    (hv : v < 256) : InOrder (wr 32 I 0 j v) (o.set! j v) :=
  ⟨words_wr h.words (by rw [h.bytes.1]; exact hj), by simpa using h.size,
    byteOrder_set h.bytes j v hv⟩

/-- The `while` of one insertion (`blocksort.c:851-855`): the blocks `bb305` and `bb335`, from
the hole at `j`, to `bb348` with the hole where `slide` leaves it. -/
theorem reach_slide (h : Hyps E m A O w wf) (verb : BitVec 32) (count : Array Nat)
    (hct : CountTable w count) (gap v i : Nat) (hg : 1 ≤ gap) (hg' : gap ≤ 256) (hv : v < 256)
    (j : Nat) (hj : gap ≤ j) (hj' : j < 256) (o : Array Nat) (X : Bytes) (hs : Sizes O X)
    (hF : Words 32 X.F 0 count) (hsz : count.size = 65537) (hI : InOrder X.I o) :
    let r := forIn (m := Id) Lean.Loop.mk (o, j)
      (slide count gap (count[(v + 1) * 256]! - count[v * 256]!))
    ∃ I', InOrder I' r.1 ∧ r.2 < 256 ∧
      Reach E
        (lbl (.bb305 (BitVec.ofNat 32 j) · · · · · · · · · · · (BitVec.ofNat 32 gap)
          (BitVec.ofNat 32 i) (BitVec.ofNat 32 v)) m A w verb) (mem E m A X)
        (lbl (.bb348 (BitVec.ofNat 32 r.2) · · · · · · · · · · · (BitVec.ofNat 32 gap)
          (BitVec.ofNat 32 i) (BitVec.ofNat 32 v)) m A w verb) (mem E m A { X with I := I' }) := by
  have hn := h.n_le
  induction j using Nat.strong_induction_on generalizing o X with
  | _ j ih =>
    intro r
    have hu : o[j - gap]! < 256 := hI.bytes.2 _ (by omega)
    obtain ⟨u, hu'⟩ : ∃ u, o[j - gap]! = u := ⟨_, rfl⟩
    rw [hu'] at hu
    have hFc : ∀ b, b < 65537 → Cell 32 X.F 0 b count[b]! := fun b hb => hF.2 b (by omega)
    have le1 : count[(u + 1) * 256]! ≤ w.size := hct.le _ (by omega)
    have le2 : count[u * 256]! ≤ count[(u + 1) * 256]! := hct.mono _ _ (by omega) (by omega)
    have le3 : count[(v + 1) * 256]! ≤ w.size := hct.le _ (by omega)
    have le4 : count[v * 256]! ≤ count[(v + 1) * 256]! := hct.mono _ _ (by omega) (by omega)
    have hix : ∀ mm : Mem, (sub true false (Bits.ofBitVec (BitVec.ofNat 32 j))
        (Bits.ofBitVec (BitVec.ofNat 32 gap))).run mm =
          .ok (Bits.ofBitVec (BitVec.ofNat 32 (j - gap)), mm) :=
      fun mm => run_subN j gap hj (by omega) true mm
    have hload : (load 32 (.mem m.size ((4 * (j - gap) : Nat) : Int)) 4).run (mem E m A X) =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 u), mem E m A X) :=
      load_I h hs (j - gap) u (by omega) (hu' ▸ hI.cell (by omega))
    have hstep : (bb305 E (BitVec.ofNat 32 j) (.mem A.pb 0) (.mem A.bb 0) (.mem A.bb (A.qo : Int))
        (.mem A.fb 0) (BitVec.ofNat 32 w.size) verb (.mem A.kb 0) (.mem m.size 0)
        (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) (.mem (m.size + 3) 0) (BitVec.ofNat 32 gap)
        (BitVec.ofNat 32 i) (BitVec.ofNat 32 v)).run (mem E m A X) =
        if count[(u + 1) * 256]! - count[u * 256]! >
            count[(v + 1) * 256]! - count[v * 256]! then
          (pure (.jump (lbl (.bb335 · · · · · · · · · · · (BitVec.ofNat 32 gap)
            (BitVec.ofNat 32 i) (BitVec.ofNat 32 v) (BitVec.ofNat 32 j)) m A w verb)) :
              M (Step Label Unit)).run (mem E m A X)
        else (pure (.jump (lbl (.bb348 (BitVec.ofNat 32 j) · · · · · · · · · · ·
          (BitVec.ofNat 32 gap) (BitVec.ofNat 32 i) (BitVec.ofNat 32 v)) m A w verb)) :
              M (Step Label Unit)).run (mem E m A X) := by
      unfold bb305
      rw [run_bind, hix]
      dsimp only
      rw [run_bind, run_index_sext (j - gap) (by omega)]
      dsimp only
      rw [run_bind, gep_I h hs (j - gap) (by omega)]
      dsimp only
      rw [run_bind, hload]
      dsimp only
      rw [run_bind, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
        run_addN u 1 (by omega)]
      dsimp only
      rw [run_bind, run_shl (by decide)]
      dsimp only
      rw [shl8 (u + 1) (by omega), run_bind, run_index_sext ((u + 1) * 256) (by omega)]
      dsimp only
      rw [run_bind, gep_F h hs ((u + 1) * 256) (by omega)]
      dsimp only
      rw [run_bind, load_F h hs ((u + 1) * 256) _ (by omega) (hFc _ (by omega))]
      dsimp only
      rw [run_bind, hix]
      dsimp only
      rw [run_bind, run_index_sext (j - gap) (by omega)]
      dsimp only
      rw [run_bind, gep_I h hs (j - gap) (by omega)]
      dsimp only
      rw [run_bind, hload]
      dsimp only
      rw [run_bind, run_shl (by decide)]
      dsimp only
      rw [shl8 u (by omega), run_bind, run_index_sext (u * 256) (by omega)]
      dsimp only
      rw [run_bind, gep_F h hs (u * 256) (by omega)]
      dsimp only
      rw [run_bind, load_F h hs (u * 256) _ (by omega) (hFc _ (by omega))]
      dsimp only
      rw [run_bind, run_sub (by simp) (by simp)]
      dsimp only
      rw [run_bind, run_addN v 1 (by omega)]
      dsimp only
      rw [run_bind, run_shl (by decide)]
      dsimp only
      rw [shl8 (v + 1) (by omega), run_bind, run_index_sext ((v + 1) * 256) (by omega)]
      dsimp only
      rw [run_bind, gep_F h hs ((v + 1) * 256) (by omega)]
      dsimp only
      rw [run_bind, load_F h hs ((v + 1) * 256) _ (by omega) (hFc _ (by omega))]
      dsimp only
      rw [run_bind, run_shl (by decide)]
      dsimp only
      rw [shl8 v (by omega), run_bind, run_index_sext (v * 256) (by omega)]
      dsimp only
      rw [run_bind, gep_F h hs (v * 256) (by omega)]
      dsimp only
      rw [run_bind, load_F h hs (v * 256) _ (by omega) (hFc _ (by omega))]
      dsimp only
      rw [run_bind, run_sub (by simp) (by simp)]
      dsimp only
      rw [ofNat_sub32 _ _ le2 (by omega), ofNat_sub32 _ _ le4 (by omega), Bits.ult_ofBitVec,
        ult_ofNat32 _ _ (by omega) (by omega), run_bind, Bits.run_branch]
      simp only [decide_eq_true_eq, gt_iff_lt]
      split <;> rfl
    by_cases hc : count[(u + 1) * 256]! - count[u * 256]! >
        count[(v + 1) * 256]! - count[v * 256]!
    · rw [ite_eq_left hc] at hstep
      have hI1 : InOrder (wr 32 X.I 0 j u) (o.set! j u) := hI.set hj' hu
      have hs1 : Sizes O { X with I := wr 32 X.I 0 j u } := { hs with I := by simp [hs.I] }
      have hslide : slide count gap (count[(v + 1) * 256]! - count[v * 256]!) () (o, j) =
          if j - gap ≤ gap - 1 then .done (o.set! j u, j - gap)
          else .yield (o.set! j u, j - gap) := by
        unfold slide
        dsimp only
        rw [hu', ite_eq_left hc]
        rfl
      have hbr : BitVec.sle (BitVec.ofNat 32 (j - gap)) (BitVec.ofNat 32 (gap - 1)) =
          decide (j - gap ≤ gap - 1) := sle_ofNat32 _ _ (by omega) (by omega)
      have h335 : (bb335 E (.mem A.pb 0) (.mem A.bb 0) (.mem A.bb (A.qo : Int)) (.mem A.fb 0)
          (BitVec.ofNat 32 w.size) verb (.mem A.kb 0) (.mem m.size 0) (.mem (m.size + 1) 0)
          (.mem (m.size + 2) 0) (.mem (m.size + 3) 0) (BitVec.ofNat 32 gap)
          (BitVec.ofNat 32 i) (BitVec.ofNat 32 v) (BitVec.ofNat 32 j)).run (mem E m A X) =
          if j - gap ≤ gap - 1 then
            (pure (.jump (lbl (.bb348 (BitVec.ofNat 32 (j - gap)) · · · · · · · · · · ·
              (BitVec.ofNat 32 gap) (BitVec.ofNat 32 i) (BitVec.ofNat 32 v)) m A w verb)) :
                M (Step Label Unit)).run (mem E m A { X with I := wr 32 X.I 0 j u })
          else (pure (.jump (lbl (.bb305 (BitVec.ofNat 32 (j - gap)) · · · · · · · · · · ·
            (BitVec.ofNat 32 gap) (BitVec.ofNat 32 i) (BitVec.ofNat 32 v)) m A w verb)) :
                M (Step Label Unit)).run (mem E m A { X with I := wr 32 X.I 0 j u }) := by
        unfold bb335
        rw [run_bind, hix]
        dsimp only
        rw [run_bind, run_index_sext (j - gap) (by omega)]
        dsimp only
        rw [run_bind, gep_I h hs (j - gap) (by omega)]
        dsimp only
        rw [run_bind, hload]
        dsimp only
        rw [run_bind, run_index_sext j (by omega)]
        dsimp only
        rw [run_bind, gep_I h hs j (by omega)]
        dsimp only
        rw [run_bind, store_I h hs j u hj']
        dsimp only
        rw [run_bind, hix]
        dsimp only
        rw [run_bind, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, run_subN gap 1 hg
          (by omega)]
        dsimp only
        rw [Bits.sle_ofBitVec, hbr, run_bind, Bits.run_branch]
        simp only [decide_eq_true_eq]
        split <;> rfl
      have hr : r = forIn (m := Id) Lean.Loop.mk (o, j)
          (slide count gap (count[(v + 1) * 256]! - count[v * 256]!)) := rfl
      rw [forIn_loop_unfold, hslide] at hr
      by_cases hd : j - gap ≤ gap - 1
      · rw [ite_eq_left hd] at hr h335
        dsimp only at hr
        rw [hr]
        refine ⟨_, hI1, show j - gap < 256 by omega,
          Reach.head (l' := lbl (.bb335 · · · · · · · · · · ·
          (BitVec.ofNat 32 gap) (BitVec.ofNat 32 i) (BitVec.ofNat 32 v) (BitVec.ofNat 32 j))
          m A w verb) (m2 := mem E m A X) hstep (Reach.one h335)⟩
      · rw [ite_eq_right hd] at hr h335
        dsimp only at hr
        obtain ⟨I', hI', hr2, hreach⟩ := ih (j - gap) (by omega) (by omega) (by omega)
          (o.set! j u) { X with I := wr 32 X.I 0 j u } hs1 hF hI1
        rw [hr]
        refine ⟨I', hI', hr2, Reach.head (l' := lbl (.bb335 · · · · · · · · · · ·
          (BitVec.ofNat 32 gap) (BitVec.ofNat 32 i) (BitVec.ofNat 32 v) (BitVec.ofNat 32 j))
          m A w verb) (m2 := mem E m A X) hstep (Reach.head h335 hreach)⟩
    · rw [ite_eq_right hc] at hstep
      have hslide : slide count gap (count[(v + 1) * 256]! - count[v * 256]!) () (o, j) =
          .done (o, j) := by
        unfold slide
        dsimp only
        rw [hu', ite_eq_right hc]
        rfl
      have hr : r = (o, j) := by
        show forIn (m := Id) Lean.Loop.mk (o, j) _ = _
        rw [forIn_loop_unfold, hslide]
      rw [hr]
      exact ⟨X.I, hI, hj', Reach.one hstep⟩

/-- The order after the insertions of the pass with the gap `gap` from the place `i` on. -/
def passFrom (count : Array Nat) (gap i : Nat) (o : Array Nat) : Array Nat :=
  (List.range' i (256 - i)).foldl (fun o i => insertAt count gap i o) o

theorem shellPass_eq (count : Array Nat) (gap : Nat) (o : Array Nat) :
    shellPass count gap o = passFrom count gap gap o := by
  unfold shellPass passFrom
  rw [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  simp [Std.Legacy.Range.size]
  rfl

theorem passFrom_cons (count : Array Nat) (gap i : Nat) (hi : i < 256) (o : Array Nat) :
    passFrom count gap i o = passFrom count gap (i + 1) (insertAt count gap i o) := by
  unfold passFrom
  rw [show 256 - i = (256 - (i + 1)) + 1 by omega, List.range'_succ, List.foldl_cons]

/-- One pass of the Shell sort (`blocksort.c:848-858`): the blocks from `bb299` to `bb354`. -/
theorem reach_pass (h : Hyps E m A O w wf) (verb : BitVec 32) (count : Array Nat)
    (hct : CountTable w count) (hsz : count.size = 65537) (gap : Nat) (hg : 1 ≤ gap)
    (hg' : gap ≤ 256) (i : Nat) (hi : gap ≤ i) (hi' : i ≤ 256) (o : Array Nat) (X : Bytes)
    (hs : Sizes O X) (hF : Words 32 X.F 0 count) (hI : InOrder X.I o) :
    ∃ I', InOrder I' (passFrom count gap i o) ∧
      Reach E
        (lbl (.bb299 (BitVec.ofNat 32 i) · · · · · · · · · · · (BitVec.ofNat 32 gap))
          m A w verb) (mem E m A X)
        (lbl (.bb354 · · · · · · · · · · · (BitVec.ofNat 32 gap)) m A w verb)
        (mem E m A { X with I := I' }) := by
  induction hk : 256 - i generalizing i o X with
  | zero =>
    have : i = 256 := by omega
    subst this
    refine ⟨X.I, by simpa [passFrom] using hI, Reach.one ?_⟩
    show (bb299 E _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
    unfold bb299
    rw [Bits.sle_ofBitVec, show (255 : BitVec 32) = BitVec.ofNat 32 255 from rfl,
      sle_ofNat32 _ _ (by omega) (by omega), run_bind, Bits.run_branch]
    rfl
  | succ d ih =>
    have hilt : i < 256 := by omega
    obtain ⟨v, hv'⟩ : ∃ v, o[i]! = v := ⟨_, rfl⟩
    have hv : v < 256 := hv' ▸ hI.bytes.2 i hilt
    have h299 : (bb299 E (BitVec.ofNat 32 i) (.mem A.pb 0) (.mem A.bb 0) (.mem A.bb (A.qo : Int))
        (.mem A.fb 0) (BitVec.ofNat 32 w.size) verb (.mem A.kb 0) (.mem m.size 0)
        (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) (.mem (m.size + 3) 0)
        (BitVec.ofNat 32 gap)).run (mem E m A X) =
        .ok (.jump (lbl (.bb301 · · · · · · · · · · · (BitVec.ofNat 32 gap)
          (BitVec.ofNat 32 i)) m A w verb), mem E m A X) := by
      unfold bb299
      rw [Bits.sle_ofBitVec, show (255 : BitVec 32) = BitVec.ofNat 32 255 from rfl,
        sle_ofNat32 _ _ (by omega) (by omega), run_bind, Bits.run_branch,
        decide_eq_true (by omega : i ≤ 255)]
      rfl
    have h301 : (bb301 E (.mem A.pb 0) (.mem A.bb 0) (.mem A.bb (A.qo : Int)) (.mem A.fb 0)
        (BitVec.ofNat 32 w.size) verb (.mem A.kb 0) (.mem m.size 0) (.mem (m.size + 1) 0)
        (.mem (m.size + 2) 0) (.mem (m.size + 3) 0) (BitVec.ofNat 32 gap)
        (BitVec.ofNat 32 i)).run (mem E m A X) =
        .ok (.jump (lbl (.bb305 (BitVec.ofNat 32 i) · · · · · · · · · · · (BitVec.ofNat 32 gap)
          (BitVec.ofNat 32 i) (BitVec.ofNat 32 v)) m A w verb), mem E m A X) := by
      unfold bb301
      rw [run_bind, run_index_sext i (by omega)]
      dsimp only
      rw [run_bind, gep_I h hs i (by omega)]
      dsimp only
      rw [run_bind, load_I h hs i v hilt (hv' ▸ hI.cell hilt)]
      dsimp only
      rw [run_pure, Bits.phi_ofBitVec]
    obtain ⟨I1, hI1, hr2, hreach⟩ := reach_slide h verb count hct gap v i hg hg' hv i hi hilt o
      X hs hF hsz hI
    obtain ⟨r, e⟩ : ∃ r : Array Nat × Nat, forIn (m := Id) Lean.Loop.mk (o, i)
        (slide count gap (count[(v + 1) * 256]! - count[v * 256]!)) = r := ⟨_, rfl⟩
    rw [e] at hI1 hr2 hreach
    have hins : insertAt count gap i o = r.1.set! r.2 v := by
      unfold insertAt
      dsimp only
      rw [hv', e]
    have hI2 : InOrder (wr 32 I1 0 r.2 v) (insertAt count gap i o) := by
      rw [hins]; exact hI1.set hr2 hv
    have hs1 : Sizes O { X with I := I1 } := { hs with I := hI1.size }
    have hs2 : Sizes O { X with I := wr 32 I1 0 r.2 v } := { hs with I := hI2.size }
    have h348 : (bb348 E (BitVec.ofNat 32 r.2) (.mem A.pb 0) (.mem A.bb 0)
        (.mem A.bb (A.qo : Int)) (.mem A.fb 0) (BitVec.ofNat 32 w.size) verb (.mem A.kb 0)
        (.mem m.size 0) (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) (.mem (m.size + 3) 0)
        (BitVec.ofNat 32 gap) (BitVec.ofNat 32 i) (BitVec.ofNat 32 v)).run
          (mem E m A { X with I := I1 }) =
        .ok (.jump (lbl (.bb299 (BitVec.ofNat 32 (i + 1)) · · · · · · · · · · ·
          (BitVec.ofNat 32 gap)) m A w verb), mem E m A { X with I := wr 32 I1 0 r.2 v }) := by
      unfold bb348
      rw [run_bind, run_index_sext r.2 (by omega)]
      dsimp only
      rw [run_bind, gep_I h hs1 r.2 (by omega)]
      dsimp only
      rw [run_bind, store_I h hs1 r.2 v hr2]
      dsimp only
      rw [run_bind, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
        run_addN i 1 (by omega)]
      dsimp only
      rw [run_pure, Bits.phi_ofBitVec]
    obtain ⟨I', hI', hrest⟩ := ih (i + 1) (by omega) (by omega) _
      { X with I := wr 32 I1 0 r.2 v } hs2 hF hI2 (by omega)
    refine ⟨I', ?_, ?_⟩
    · rw [passFrom_cons count gap i hilt]
      exact hI'
    · exact Reach.head (l' := lbl (.bb301 · · · · · · · · · · · (BitVec.ofNat 32 gap)
          (BitVec.ofNat 32 i)) m A w verb) (m2 := mem E m A X) h299
        (Reach.head (m2 := mem E m A X) h301
          (hreach.trans (Reach.head h348 hrest)))

/-- The loop over the gaps (`blocksort.c:846-859`), from the last gap `p`. -/
theorem reach_gaps (h : Hyps E m A O w wf) (verb : BitVec 32) (count : Array Nat)
    (hct : CountTable w count) (hsz : count.size = 65537) (p : Nat)
    (hp : p = 364 ∨ p = 121 ∨ p = 40 ∨ p = 13 ∨ p = 4) (o : Array Nat) (X : Bytes)
    (hs : Sizes O X) (hF : Words 32 X.F 0 count) (hI : InOrder X.I o) :
    ∃ I', InOrder I' (forIn (m := Id) Lean.Loop.mk (o, p) (shellRound count)).1 ∧
      Reach E (lbl (.bb297 (BitVec.ofNat 32 p)) m A w verb) (mem E m A X)
        (lbl (.bb357 (BitVec.ofNat 32 0) (BitVec.ofNat 32 0)) m A w verb)
        (mem E m A { X with I := I' }) := by
  induction p using Nat.strong_induction_on generalizing o X with
  | _ p ih =>
    obtain ⟨g, hg⟩ : ∃ g, p / 3 = g := ⟨_, rfl⟩
    have hg1 : 1 ≤ g := by omega
    have hg2 : g ≤ 256 := by omega
    have hdiv : (BitVec.ofNat 32 p).sdiv (3 : BitVec 32) = BitVec.ofNat 32 g := by
      subst hg
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
    have h297 : (bb297 E (BitVec.ofNat 32 p) (.mem A.pb 0) (.mem A.bb 0) (.mem A.bb (A.qo : Int))
        (.mem A.fb 0) (BitVec.ofNat 32 w.size) verb (.mem A.kb 0) (.mem m.size 0)
        (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) (.mem (m.size + 3) 0)).run (mem E m A X) =
        .ok (.jump (lbl (.bb299 (BitVec.ofNat 32 g) · · · · · · · · · · · (BitVec.ofNat 32 g))
          m A w verb), mem E m A X) := by
      unfold bb297
      have hne : ¬ (BitVec.ofNat 32 p = BitVec.intMin 32 ∧ (3 : BitVec 32) = -1) :=
        fun h' => absurd h'.2 (by decide)
      rw [run_bind, run_sdiv (by decide) hne]
      dsimp only
      rw [hdiv, run_pure, Bits.phi_ofBitVec]
    obtain ⟨I1, hI1, hpass⟩ := reach_pass h verb count hct hsz g hg1 hg2 g (Nat.le_refl _) hg2
      o X hs hF hI
    rw [← shellPass_eq] at hI1
    have hs1 : Sizes O { X with I := I1 } := { hs with I := hI1.size }
    have hround : shellRound count () (o, p) =
        if g = 1 then .done (shellPass count g o, g) else .yield (shellPass count g o, g) := by
      unfold shellRound
      dsimp only
      rw [hg]
      by_cases e : g = 1
      · subst e; rfl
      · rw [ite_eq_right (by simpa using e), ite_eq_right e]
        rfl
    have h354 : (bb354 E (.mem A.pb 0) (.mem A.bb 0) (.mem A.bb (A.qo : Int))
        (.mem A.fb 0) (BitVec.ofNat 32 w.size) verb (.mem A.kb 0) (.mem m.size 0)
        (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) (.mem (m.size + 3) 0)
        (BitVec.ofNat 32 g)).run (mem E m A { X with I := I1 }) =
        if g = 1 then
          (pure (.jump (lbl (.bb357 (BitVec.ofNat 32 0) (BitVec.ofNat 32 0)) m A w verb)) :
            M (Step Label Unit)).run (mem E m A { X with I := I1 })
        else (pure (.jump (lbl (.bb297 (BitVec.ofNat 32 g)) m A w verb)) :
            M (Step Label Unit)).run (mem E m A { X with I := I1 }) := by
      unfold bb354
      have hne : (BitVec.ofNat 32 g != (1 : BitVec 32)) = !decide (g = 1) := by
        by_cases e : g = 1
        · subst e; rfl
        · have : BitVec.ofNat 32 g ≠ (1 : BitVec 32) := by
            intro h'
            have := congrArg BitVec.toNat h'
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
            exact e this
          rw [bne_iff_ne.mpr this]
          simp [e]
      rw [Bits.ne_ofBitVec, hne, run_bind, Bits.run_branch]
      by_cases e : g = 1
      · subst e; rfl
      · simp only [e, decide_false, Bool.not_false, ↓reduceIte]
        rfl
    have hfor : forIn (m := Id) Lean.Loop.mk (o, p) (shellRound count) =
        if g = 1 then (shellPass count g o, g)
        else forIn (m := Id) Lean.Loop.mk (shellPass count g o, g) (shellRound count) := by
      rw [forIn_loop_unfold, hround]
      by_cases e : g = 1
      · rw [ite_eq_left e, ite_eq_left e]
      · rw [ite_eq_right e, ite_eq_right e]
    by_cases e : g = 1
    · rw [ite_eq_left e] at h354 hfor
      rw [hfor]
      exact ⟨I1, hI1, Reach.head h297 (hpass.trans (Reach.one h354))⟩
    · rw [ite_eq_right e] at h354 hfor
      have hgp : g = 121 ∨ g = 40 ∨ g = 13 ∨ g = 4 := by omega
      obtain ⟨I2, hI2, hrest⟩ := ih g (by omega) (by omega) _ { X with I := I1 } hs1 hF hI1
      rw [hfor]
      exact ⟨I2, hI2, Reach.head h297 (hpass.trans (Reach.head h354 hrest))⟩

/-! ## The phase -/

theorem range_get! (n k : Nat) (hk : k < n) : (Array.range n)[k]! = k := by
  rw [getElem!_pos (Array.range n) k (by rw [Array.size_range]; exact hk), Array.getElem_range]

/-- The order at the start, `runningOrder[i] = i`; `n` is 256. -/
theorem inOrder_range (n : Nat) (hn : n = 256) {I : Array Byte}
    (hc : ∀ k, k < n → Cell 32 I 0 k k) (hs : I.size = 1024) : InOrder I (Array.range n) := by
  refine ⟨⟨by rw [Array.size_range]; omega, fun k hk => ?_⟩, hs,
    by rw [Array.size_range]; exact hn, fun k hk => ?_⟩
  · rw [Array.size_range] at hk
    rw [range_get! n k hk]
    exact hc k hk
  · rw [range_get! n k (by omega)]
    exact hk

/-- What the radix sort and the running order leave, when the main loop starts. -/
structure Ordered (O : Objs) (w : ByteArray) (A : Args) (X : Bytes) : Prop where
  placed : Placed O w A X
  order : InOrder X.I (order w)
  bigDone : ∀ k, k < 256 → Cell 8 X.J 0 k 0

theorem reach_ordered (h : Hyps E m A O w wf) (verb : BitVec 32) (X : Bytes)
    (hX : Placed O w A X) :
    ∃ X', Ordered O w A X' ∧
      Reach E (lbl (.bb281 (BitVec.ofNat 32 0)) m A w verb) (mem E m A X)
        (lbl (.bb357 (BitVec.ofNat 32 0) (BitVec.ofNat 32 0)) m A w verb) (mem E m A X') := by
  have hn := h.n_ge
  have hs := hX.sizes
  obtain ⟨I, J, hfill, r1⟩ := reach_fill h verb 0 (by omega) X hs
    ⟨fun k hk => absurd hk (by omega), fun k hk => absurd hk (by omega), hs.I, hs.J⟩
  have hs1 : Sizes O { X with I := I, J := J } :=
    { hs with I := hfill.order_size, J := hfill.bigDone_size }
  have hrange : InOrder I (Array.range 256) := inOrder_range 256 rfl hfill.order hfill.order_size
  have hcounts : (Model.counts w).size = 65537 := (Radix.radix_spec w (by omega)).1.1
  obtain ⟨I2, hI2, r3⟩ := reach_gaps h verb (Model.counts w) (countTable w (by omega)) hcounts
    364 (Or.inl rfl) (Array.range 256) { X with I := I, J := J } hs1 hX.ftab hrange
  have hs2 : Sizes O { X with I := I2, J := J } := { hs1 with I := hI2.size }
  refine ⟨{ X with I := I2, J := J }, ⟨?_, ?_, hfill.bigDone⟩,
    r1.trans ((reach_gap verb _).trans r3)⟩
  · exact { hX with sizes := hs2 }
  · exact hI2

end

end Bzip2.Bridge.Fn.mainSort
