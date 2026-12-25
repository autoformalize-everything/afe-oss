import fn.BZ2_decompress.SymbolsMtf

/-!
# The general case of the move-to-front (`decompress.c:451-479`), and `mtf_move`

With `nn = 16 * lno + off`: the entry moves to the front of segment `lno` (`shift_loop`); then,
from `lno` down, segment `i`'s start moves down by one and takes the last entry of segment
`i - 1` (`lno_loop`); the entry goes to the new start of segment 0; and if that is `mtfa[0]`,
every segment is moved back to the top (`rebuild`).
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)
open Bzip2.Oracle.Stream.Decompress.Parser

namespace Sym

variable {E : Env} {L : Layout} {x : Locals}

/-- Where the segments are: in order, apart, inside `mtfa`. -/
structure Segs (b : Nat → Nat) : Prop where
  apart : ∀ i < 15, b i + 16 ≤ b (i + 1)
  le : b 15 + 16 ≤ 4096

theorem Segs.mono {b : Nat → Nat} (h : Segs b) {i j : Nat} (hij : i ≤ j) (hj : j < 16) :
    b i + 16 * (j - i) ≤ b j := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have := ih (by omega)
    have := h.apart n (by omega)
    omega

theorem Segs.top {b : Nat → Nat} (h : Segs b) {j : Nat} (hj : j < 16) : b j ≤ 3840 + 16 * j := by
  have := h.mono (i := j) (j := 15) (by omega) (by omega)
  have := h.le
  omega

theorem Segs.lt {b : Nat → Nat} (h : Segs b) {j : Nat} (hj : j < 16) : b j + 16 ≤ 4096 := by
  have := h.top hj
  omega

/-- A segment's entries are kept by a write outside it. -/
theorem cells_keep {m : Mem} {B q : Nat} {h : Nat → BitVec 8} {v : BitVec 8}
    (c : Cells16 L m B h) (ne : ∀ t < 16, B + t ≠ q) : Cells16 L (putCell L m q v) B h :=
  fun t ht => cell_keep (c t ht) (ne t ht)

theorem cells_base {m : Mem} {B i b : Nat} {h : Nat → BitVec 8} (c : Cells16 L m B h)
    (hB : B + 16 ≤ 4096) (hi : i < 16) : Cells16 L (putBase L m i b) B h :=
  fun t ht => cell_base (c t ht) (by omega) hi

/-! ## The loop in segment `lno` -/

theorem shift_loop {b off l : Nat} {f : Nat → BitVec 8} {uc : BitVec 8} (hb : b + 16 ≤ 4096)
    (hoff : off < 16) (hl : l < 16) :
    ∀ (t : Nat) (m : Mem), DS L m → BaseAt L m l b → t ≤ off → Cells16 L m b (shifted f off t) →
    ∃ m', Steps E (2 * t + 1) (b3238 L x (n32 (b + t)) (n32 l) (Bits.ofBitVec uc)) m
        (b3254 L x (n32 l) (Bits.ofBitVec uc)) m' ∧
      Frame (SegW L b) m m' ∧ Cells16 L m' b (shifted f off 0) := by
  intro t
  induction t with
  | zero =>
    intro m S hbase _ h
    refine ⟨m, Steps.one ?_, Frame.refl _ _, h⟩
    unfold b3238; dsimp only [step, step1]; unfold bb3238
    have c : Bits.slt (n32 b) (n32 (b + 0)) = Bits.ofBool false := by
      rw [slt_n32 _ _ (by omega) (by omega), decide_eq_false (by omega)]
    simp only [run_bind, S.gBase, index_n32 l (by omega), S.gEntry l hl, S.ldBase hbase, c,
      Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure, ok_bind]
    rfl
  | succ t ih =>
    intro m S hbase ht h
    have h1 := shift_move (n := t + 1) S.D hb (by omega) ht hoff h
    rw [Nat.add_sub_cancel] at h1
    have F1 := seg_frame L m b (t + 1) (f t) (by omega)
    have S1 := S.frame F1
    have hbase1 : BaseAt L (putCell L m (b + (t + 1)) (f t)) l b :=
      base_cell hbase (by omega)
    obtain ⟨m', s3, F2, h2⟩ := ih _ S1 hbase1 (by omega) h1
    refine ⟨m', ?_, F1.trans F2, h2⟩
    have r1 : Cell L m (b + t) (f t) := by
      have := h t (by omega)
      have e : shifted f off (t + 1) t = f t := by
        unfold shifted
        rw [if_neg (by omega)]
      rwa [e] at this
    have s1 : Steps E 1 (b3238 L x (n32 (b + (t + 1))) (n32 l) (Bits.ofBitVec uc)) m
        (b3244 L x (n32 l) (Bits.ofBitVec uc) (n32 (b + (t + 1)))) m := by
      refine Steps.one ?_
      unfold b3238; dsimp only [step, step1]; unfold bb3238
      have c : Bits.slt (n32 b) (n32 (b + (t + 1))) = Bits.ofBool true := by
        rw [slt_n32 _ _ (by omega) (by omega), decide_eq_true (by omega)]
      simp only [run_bind, S.gBase, index_n32 l (by omega), S.gEntry l hl, S.ldBase hbase, c,
        Bits.run_branch, ↓reduceIte, run_pure, ok_bind]
      rfl
    have s2 : Steps E 1 (b3244 L x (n32 l) (Bits.ofBitVec uc) (n32 (b + (t + 1)))) m
        (b3238 L x (n32 (b + t)) (n32 l) (Bits.ofBitVec uc)) (putCell L m (b + (t + 1)) (f t)) := by
      refine Steps.one ?_
      unfold b3244; dsimp only [step, step1]; unfold bb3244
      have p0 : b + (t + 1) < 4096 := by omega
      have p1 : b + t < 4096 := by omega
      have sb : (sub true false (n32 (b + (t + 1))) (Bits.ofBitVec (1 : BitVec 32))).run m =
          .ok (n32 (b + t), m) := by
        rw [show (Bits.ofBitVec (1 : BitVec 32)) = n32 1 from rfl,
          sub_n32 _ _ m (by omega) (by omega)]
        rfl
      have dec : ∀ m' : Mem, (add true false (n32 (b + (t + 1)))
          (Bits.ofBitVec (BitVec.ofInt 32 (-1)))).run m' = .ok (n32 (b + t), m') :=
        fun m' => add_neg_one _ m' (by omega) (by omega) true
      simp only [run_bind, S.gMtfa, sb, index_n32 (b + t) (by omega), S.gCell _ p1, S.ldByte r1,
        index_n32 (b + (t + 1)) (by omega), S.gCell _ p0, S.stByte p0, dec, run_pure, ok_bind]
      rfl
    exact ((s1.trans s2).trans s3).mono (by omega)

/-! ## Down through the segments -/

/-- The starts after the general case: the segments below `lno` moved down by one. -/
def lowered (b : Nat → Nat) (l j : Nat) : Nat := if j < l then b j - 1 else b j

theorem Segs.lowered {b : Nat → Nat} (h : Segs b) (h0 : 1 ≤ b 0) {l : Nat} (hl : l < 16) :
    Segs (lowered b l) := by
  have pos : ∀ i < 16, 1 ≤ b i := fun i hi => by
    have := h.mono (i := 0) (j := i) (by omega) hi
    omega
  constructor
  · intro i hi
    have := h.apart i hi
    have := pos i (by omega)
    unfold Sym.lowered
    split <;> split <;> omega
  · have := h.le
    unfold Sym.lowered
    split <;> omega

/-- The memory when the loop `while (lno > 0)` is at `lno = i`. `old k` is entry `k` before the
move, `new k` after it. -/
structure LnoInv (L : Layout) (m : Mem) (b : Nat → Nat) (l i : Nat) (old new : Nat → BitVec 8) :
    Prop where
  done : ∀ j, i < j → j < 16 →
    Cells16 L m (lowered b l j) (fun t => new (16 * j + t)) ∧ BaseAt L m j (lowered b l j)
  cur : ∀ t, 1 ≤ t → t < 16 → Cell L m (lowered b l i + t) (new (16 * i + t))
  curBase : BaseAt L m i (lowered b l i + 1)
  todo : ∀ j < i, Cells16 L m (b j) (fun t => old (16 * j + t)) ∧ BaseAt L m j (b j)

/-- One segment: `bb3260`, `bb3262`. -/
theorem lno_step {m : Mem} {b : Nat → Nat} {l i nn : Nat} {old new : Nat → BitVec 8}
    {uc : BitVec 8} (S : DS L m) (hs : Segs b) (h0 : 1 ≤ b 0) (hl : l < 16) (hil : i + 1 ≤ l)
    (hnn : 16 * l ≤ nn) (hnew : ∀ k, 1 ≤ k → k ≤ nn → new k = old (k - 1))
    (h : LnoInv L m b l (i + 1) old new) :
    ∃ m', Steps E 2 (b3260 L x (n32 (i + 1)) (Bits.ofBitVec uc)) m
        (b3260 L x (n32 i) (Bits.ofBitVec uc)) m' ∧
      Frame (MtfW L) m m' ∧ LnoInv L m' b l i old new := by
  have hs' := hs.lowered h0 hl
  have pos : ∀ j < 16, 1 ≤ b j := fun j hj => by
    have := hs.mono (i := 0) (j := j) (by omega) hj
    omega
  have hi16 : i + 1 < 16 := by omega
  have elo : lowered b l i = b i - 1 := by
    unfold lowered
    rw [if_pos (by omega)]
  have ebi := pos i (by omega)
  have eap := hs.apart i (by omega)
  have ehi : b i + 15 ≤ lowered b l (i + 1) := by
    unfold lowered
    split <;> omega
  have eq16 : lowered b l (i + 1) + 16 ≤ 4096 := hs'.lt (by omega)
  have eqlt : lowered b l (i + 1) < 4096 := by omega
  -- the byte that goes to the new start of segment `i + 1`
  have hnewv : new (16 * (i + 1)) = old (16 * i + 15) := by
    rw [hnew _ (by omega) (by omega)]
    congr 1
  have r : Cell L m (b i + 15) (old (16 * i + 15)) := (h.todo i (by omega)).1 15 (by omega)
  -- the memory after the two writes
  have Sb := S.frame (putBase_frame L m (i + 1) (lowered b l (i + 1)) hi16)
  have F1 := putBase_frame L m (i + 1) (lowered b l (i + 1)) hi16
  have F2 := putCell_frame L (putBase L m (i + 1) (lowered b l (i + 1))) (lowered b l (i + 1))
    (new (16 * (i + 1))) eqlt
  have r1 : Cell L (putBase L m (i + 1) (lowered b l (i + 1))) (b i + 15) (new (16 * (i + 1))) := by
    rw [hnewv]
    exact cell_base r (by omega) hi16
  have base_i : BaseAt L (putBase L m (i + 1) (lowered b l (i + 1))) i (b i) :=
    base_keep (h.todo i (by omega)).2 (by omega)
  have base_i1 : BaseAt L (putBase L m (i + 1) (lowered b l (i + 1))) (i + 1)
      (lowered b l (i + 1)) := base_new S.D hi16
  refine ⟨putCell L (putBase L m (i + 1) (lowered b l (i + 1))) (lowered b l (i + 1))
    (new (16 * (i + 1))), ?_, F1.trans F2, ?_⟩
  · have s1 : Steps E 1 (b3260 L x (n32 (i + 1)) (Bits.ofBitVec uc)) m
        (b3262 L x (Bits.ofBitVec uc) (n32 (i + 1))) m := by
      refine Steps.one ?_
      unfold b3260; dsimp only [step, step1]; unfold bb3260
      have c : Bits.slt (Bits.ofBitVec (0 : BitVec 32)) (n32 (i + 1)) = Bits.ofBool true := by
        rw [show (Bits.ofBitVec (0 : BitVec 32)) = n32 0 from rfl,
          slt_n32 _ _ (by omega) (by omega), decide_eq_true (by omega)]
      simp only [run_bind, c, Bits.run_branch, ↓reduceIte, run_pure, ok_bind]
      rfl
    refine Steps.trans s1 (Steps.one ?_)
    unfold b3262; dsimp only [step, step1]; unfold bb3262
    have dec1 : (add true false (n32 (lowered b l (i + 1) + 1))
        (Bits.ofBitVec (BitVec.ofInt 32 (-1)))).run m = .ok (n32 (lowered b l (i + 1)), m) := by
      rw [add_neg_one _ m (by omega) (by omega)]
      rfl
    have sb : ∀ m' : Mem,
        (sub true false (n32 (i + 1)) (Bits.ofBitVec (1 : BitVec 32))).run m' = .ok (n32 i, m') :=
      fun m' => by
        rw [show (Bits.ofBitVec (1 : BitVec 32)) = n32 1 from rfl,
          sub_n32 _ _ m' (by omega) (by omega)]
        rfl
    have a16 : ∀ m' : Mem, (add true false (n32 (b i)) (Bits.ofBitVec (16 : BitVec 32))).run m' =
        .ok (n32 (b i + 16), m') := fun m' => by
      have := hs.lt (j := i) (by omega)
      exact add_n32 (b i) 16 m' (by omega) true
    have s15 : ∀ m' : Mem, (sub true false (n32 (b i + 16)) (Bits.ofBitVec (1 : BitVec 32))).run m' =
        .ok (n32 (b i + 15), m') := fun m' => by
      have := hs.lt (j := i) (by omega)
      rw [show (Bits.ofBitVec (1 : BitVec 32)) = n32 1 from rfl,
        sub_n32 _ _ m' (by omega) (by omega)]
      rfl
    have dec2 : ∀ m' : Mem, (add true false (n32 (i + 1))
        (Bits.ofBitVec (BitVec.ofInt 32 (-1)))).run m' = .ok (n32 i, m') := fun m' => by
      rw [add_neg_one _ m' (by omega) (by omega)]
      rfl
    have p15 : b i + 15 < 4096 := by
      have := hs.lt (j := i) (by omega)
      omega
    simp only [run_bind, S.gBase, index_n32 (i + 1) (by omega), S.gEntry (i + 1) hi16,
      S.ldBase h.curBase, dec1, S.stBase hi16, Sb.gMtfa, Sb.gBase, sb, index_n32 i (by omega),
      Sb.gEntry i (by omega), Sb.ldBase base_i, a16, s15, index_n32 (b i + 15) (by omega),
      Sb.gCell _ p15, Sb.ldByte r1, Sb.gEntry (i + 1) hi16, Sb.ldBase base_i1,
      index_n32 (lowered b l (i + 1)) (by omega), Sb.gCell _ eqlt, Sb.stByte eqlt, dec2, run_pure,
      ok_bind]
    rfl
  · have keep : ∀ q v, Cell L m q v → q < 4096 → q ≠ lowered b l (i + 1) →
        Cell L (putCell L (putBase L m (i + 1) (lowered b l (i + 1))) (lowered b l (i + 1))
          (new (16 * (i + 1)))) q v :=
      fun q v c hq ne => cell_keep (cell_base c hq hi16) ne
    have keepB : ∀ j c, BaseAt L m j c → j ≠ i + 1 →
        BaseAt L (putCell L (putBase L m (i + 1) (lowered b l (i + 1))) (lowered b l (i + 1))
          (new (16 * (i + 1)))) j c :=
      fun j c a ne => base_cell (base_keep a ne) eqlt
    constructor
    · intro j hj hj16
      by_cases e : j = i + 1
      · subst e
        refine ⟨fun t ht => ?_, base_cell base_i1 eqlt⟩
        by_cases t0 : t = 0
        · subst t0
          exact cell_new Sb.D eqlt
        · exact keep _ _ (h.cur t (by omega) ht) (by omega) (by omega)
      · obtain ⟨c, a⟩ := h.done j (by omega) hj16
        have far : lowered b l (i + 1) + 16 ≤ lowered b l j := by
          have := hs'.mono (i := i + 1) (j := j) (by omega) hj16
          omega
        refine ⟨fun t ht => keep _ _ (c t ht) ?_ (by omega), keepB j _ a e⟩
        have := hs'.lt hj16
        omega
    · intro t t1 t16
      have c := (h.todo i (by omega)).1 (t - 1) (by omega)
      have e : new (16 * i + t) = old (16 * i + (t - 1)) := by
        rw [hnew _ (by omega) (by omega)]
        congr 1
        omega
      rw [e, show lowered b l i + t = b i + (t - 1) by omega]
      have := hs.lt (j := i) (by omega)
      exact keep _ _ c (by omega) (by omega)
    · rw [elo, show b i - 1 + 1 = b i by omega]
      exact keepB i _ (h.todo i (by omega)).2 (by omega)
    · intro j hj
      obtain ⟨c, a⟩ := h.todo j (by omega)
      have far : b j + 16 ≤ b i := by
        have := hs.mono (i := j) (j := i) (by omega) (by omega)
        omega
      have := hs.lt (j := i) (by omega)
      exact ⟨fun t ht => keep _ _ (c t ht) (by omega) (by omega), keepB j _ a (by omega)⟩

theorem lno_loop {b : Nat → Nat} {l nn : Nat} {old new : Nat → BitVec 8} {uc : BitVec 8}
    (hs : Segs b) (h0 : 1 ≤ b 0) (hl : l < 16) (hnn : 16 * l ≤ nn)
    (hnew : ∀ k, 1 ≤ k → k ≤ nn → new k = old (k - 1)) :
    ∀ (i : Nat) (m : Mem), DS L m → i ≤ l → LnoInv L m b l i old new →
    ∃ m', Steps E (2 * i + 1) (b3260 L x (n32 i) (Bits.ofBitVec uc)) m
        (b3287 L x (Bits.ofBitVec uc)) m' ∧
      Frame (MtfW L) m m' ∧ LnoInv L m' b l 0 old new := by
  intro i
  induction i with
  | zero =>
    intro m S _ h
    refine ⟨m, Steps.one ?_, Frame.refl _ _, h⟩
    unfold b3260; dsimp only [step, step1]; unfold bb3260
    have c : Bits.slt (Bits.ofBitVec (0 : BitVec 32)) (n32 0) = Bits.ofBool false := by
      rw [show (Bits.ofBitVec (0 : BitVec 32)) = n32 0 from rfl, slt_n32 _ _ (by omega) (by omega)]
      rfl
    simp only [run_bind, c, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure, ok_bind]
    rfl
  | succ i ih =>
    intro m S hi h
    obtain ⟨m1, s1, F1, h1⟩ := lno_step (E := E) (x := x) (uc := uc) S hs h0 hl hi hnn hnew h
    obtain ⟨m', s2, F2, h2⟩ := ih m1 (S.frame F1) (by omega) h1
    exact ⟨m', (s1.trans s2).mono (by omega), F1.trans F2, h2⟩

/-! ## Moving the segments back to the top -/

/-- Where entry `k` is while the entries from `K` on have been moved to the top. -/
def pos (b : Nat → Nat) (K k : Nat) : Nat := if K ≤ k then 3840 + k else b (k / 16) + k % 16

/-- All 256 entries, the ones from `K` on already at the top. -/
def Moved (L : Layout) (m : Mem) (b : Nat → Nat) (K : Nat) (v : Nat → BitVec 8) : Prop :=
  ∀ k < 256, Cell L m (pos b K k) (v k)

theorem Segs.below {b : Nat → Nat} (h : Segs b) {k k' : Nat} (hk : k < k') (hk' : k' < 256) :
    b (k / 16) + k % 16 < b (k' / 16) + k' % 16 := by
  by_cases e : k / 16 = k' / 16
  · rw [e]
    omega
  · have := h.mono (i := k / 16) (j := k' / 16) (by omega) (by omega)
    omega

theorem moved_step {L : Layout} {m : Mem} {b : Nat → Nat} {K : Nat} {v : Nat → BitVec 8}
    (D : Reg m L.db L.d 64144) (hs : Segs b) (hK : K < 256) (h : Moved L m b (K + 1) v) :
    Moved L (putCell L m (3840 + K) (v K)) b K v := by
  intro k hk
  by_cases e : k = K
  · subst e
    unfold pos
    rw [if_pos (le_refl _)]
    exact cell_new D (by omega)
  · have same : pos b K k = pos b (K + 1) k := by
      unfold pos
      by_cases c : K ≤ k
      · rw [if_pos c, if_pos (by omega)]
      · rw [if_neg c, if_neg (by omega)]
    rw [same]
    refine cell_keep (h k hk) ?_
    unfold pos
    by_cases c : K + 1 ≤ k
    · rw [if_pos c]
      omega
    · rw [if_neg c]
      have := hs.below (k := k) (k' := K) (by omega) hK
      have := hs.top (j := K / 16) (by omega)
      omega

/-- The loop `for (jj = MTFL_SIZE-1; jj >= 0; jj--)` (`bb3306`, `bb3308`). -/
theorem inner_loop {b : Nat → Nat} {v : Nat → BitVec 8} {uc : BitVec 8} {ii : Nat}
    (hs : Segs b) (hii : ii < 16) :
    ∀ (n : Nat) (m : Mem), DS L m → n ≤ 16 → BaseAt L m ii (b ii) → Moved L m b (16 * ii + n) v →
    ∃ m', Steps E (2 * n + 1)
        (b3306 L x (i32 ((n : Int) - 1)) (n32 (3839 + 16 * ii + n)) (Bits.ofBitVec uc) (n32 ii)) m
        (b3324 L x (Bits.ofBitVec uc) (n32 ii) (n32 (3839 + 16 * ii))) m' ∧
      Frame (MtfW L) m m' ∧ Moved L m' b (16 * ii) v ∧
      (∀ j c, BaseAt L m j c → BaseAt L m' j c) := by
  intro n
  induction n with
  | zero =>
    intro m S _ _ h
    refine ⟨m, Steps.one ?_, Frame.refl _ _, h, fun _ _ a => a⟩
    unfold b3306; dsimp only [step, step1]; unfold bb3306
    have c : Bits.sle (Bits.ofBitVec (0 : BitVec 32)) (i32 (((0 : Nat) : Int) - 1)) =
        Bits.ofBool false := by
      rw [show (Bits.ofBitVec (0 : BitVec 32)) = i32 0 from rfl, sle_i32 _ _ (by omega) (by omega)]
      rfl
    simp only [run_bind, c, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure, ok_bind]
    rfl
  | succ n ih =>
    intro m S hn hbase h
    have hK : 16 * ii + n < 256 := by omega
    have eK : 16 * ii + (n + 1) = 16 * ii + n + 1 := by omega
    rw [eK] at h
    have h1 := moved_step S.D hs hK h
    have p : 3840 + (16 * ii + n) < 4096 := by omega
    have F1 := putCell_frame L m (3840 + (16 * ii + n)) (v (16 * ii + n)) p
    have S1 := S.frame F1
    have hbase1 : BaseAt L (putCell L m (3840 + (16 * ii + n)) (v (16 * ii + n))) ii (b ii) :=
      base_cell hbase p
    obtain ⟨m', s3, F2, h2, keep⟩ := ih _ S1 (by omega) hbase1 h1
    refine ⟨m', ?_, F1.trans F2, h2, fun j c a => keep j c (base_cell a p)⟩
    have src : Cell L m (b ii + n) (v (16 * ii + n)) := by
      have := h (16 * ii + n) hK
      unfold pos at this
      rw [if_neg (by omega), show (16 * ii + n) / 16 = ii by omega,
        show (16 * ii + n) % 16 = n by omega] at this
      exact this
    have ej : ((n + 1 : Nat) : Int) - 1 = (n : Int) := by omega
    have ek : 3839 + 16 * ii + (n + 1) = 3840 + (16 * ii + n) := by omega
    rw [ej, ek, i32_natCast]
    have s1 : Steps E 1
        (b3306 L x (n32 n) (n32 (3840 + (16 * ii + n))) (Bits.ofBitVec uc) (n32 ii)) m
        (b3308 L x (Bits.ofBitVec uc) (n32 ii) (n32 n) (n32 (3840 + (16 * ii + n)))) m := by
      refine Steps.one ?_
      unfold b3306; dsimp only [step, step1]; unfold bb3306
      have c : Bits.sle (Bits.ofBitVec (0 : BitVec 32)) (n32 n) = Bits.ofBool true := by
        rw [show (Bits.ofBitVec (0 : BitVec 32)) = n32 0 from rfl,
          sle_n32 _ _ (by omega) (by omega), decide_eq_true (by omega)]
      simp only [run_bind, c, Bits.run_branch, ↓reduceIte, run_pure, ok_bind]
      rfl
    have s2 : Steps E 1
        (b3308 L x (Bits.ofBitVec uc) (n32 ii) (n32 n) (n32 (3840 + (16 * ii + n)))) m
        (b3306 L x (i32 ((n : Int) - 1)) (n32 (3839 + 16 * ii + n)) (Bits.ofBitVec uc) (n32 ii))
        (putCell L m (3840 + (16 * ii + n)) (v (16 * ii + n))) := by
      refine Steps.one ?_
      unfold b3308; dsimp only [step, step1]; unfold bb3308
      have hbt := hs.lt hii
      have ad : (add true false (n32 (b ii)) (n32 n)).run m = .ok (n32 (b ii + n), m) :=
        add_n32 _ _ m (by omega) true
      have d1 : ∀ m' : Mem, (add true false (n32 (3840 + (16 * ii + n)))
          (Bits.ofBitVec (BitVec.ofInt 32 (-1)))).run m' =
          .ok (n32 (3839 + 16 * ii + n), m') := fun m' => by
        rw [add_neg_one _ m' (by omega) (by omega),
          show 3840 + (16 * ii + n) - 1 = 3839 + 16 * ii + n by omega]
      have d2 : ∀ m' : Mem, (add true false (n32 n)
          (Bits.ofBitVec (BitVec.ofInt 32 (-1)))).run m' = .ok (i32 ((n : Int) - 1), m') := by
        intro m'
        rw [← i32_natCast]
        rw [add_i32 _ _ _ (by omega) (by omega) (by omega)]
        rfl
      have p0 : b ii + n < 4096 := by omega
      simp only [run_bind, S.gMtfa, S.gBase, index_n32 ii (by omega), S.gEntry ii hii,
        S.ldBase hbase, ad, index_n32 (b ii + n) (by omega), S.gCell _ p0, S.ldByte src,
        index_n32 (3840 + (16 * ii + n)) (by omega), S.gCell _ p, S.stByte p, d1, d2, run_pure,
        ok_bind]
      rfl
    exact ((s1.trans s2).trans s3).mono (by omega)

/-- The loop `for (ii = 256 / MTFL_SIZE-1; ii >= 0; ii--)` (`bb3303`, `bb3324`). -/
theorem outer_loop {b : Nat → Nat} {v : Nat → BitVec 8} {uc : BitVec 8} (hs : Segs b) :
    ∀ (n : Nat) (m : Mem), DS L m → n ≤ 16 →
    (∀ j < 16, BaseAt L m j (if j < n then b j else 3840 + 16 * j)) → Moved L m b (16 * n) v →
    ∃ m', Steps E (36 * n + 1)
        (b3303 L x (i32 ((n : Int) - 1)) (n32 (3839 + 16 * n)) (Bits.ofBitVec uc)) m
        (b3333 L x (Bits.ofBitVec uc)) m' ∧
      Frame (MtfW L) m m' ∧ Moved L m' b 0 v ∧ (∀ j < 16, BaseAt L m' j (3840 + 16 * j)) := by
  intro n
  induction n with
  | zero =>
    intro m S _ hbase h
    refine ⟨m, Steps.one ?_, Frame.refl _ _, h, fun j hj => ?_⟩
    · unfold b3303; dsimp only [step, step1]; unfold bb3303
      have c : Bits.sle (Bits.ofBitVec (0 : BitVec 32)) (i32 (((0 : Nat) : Int) - 1)) =
          Bits.ofBool false := by
        rw [show (Bits.ofBitVec (0 : BitVec 32)) = i32 0 from rfl,
          sle_i32 _ _ (by omega) (by omega)]
        rfl
      simp only [run_bind, c, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure, ok_bind]
      rfl
    · have := hbase j hj
      rwa [if_neg (by omega)] at this
  | succ n ih =>
    intro m S hn hbase h
    have hn16 : n < 16 := by omega
    have hb : BaseAt L m n (b n) := by
      have := hbase n hn16
      rwa [if_pos (by omega)] at this
    have e16 : 16 * (n + 1) = 16 * n + 16 := by omega
    rw [e16] at h
    obtain ⟨m1, s2, F1, h1, keep⟩ :=
      inner_loop (E := E) (x := x) (v := v) (uc := uc) hs hn16 16 m S (le_refl _) hb h
    have S1 := S.frame F1
    have F2 := putBase_frame L m1 n (3840 + 16 * n) hn16
    have S2 := S1.frame F2
    have h2 : Moved L (putBase L m1 n (3840 + 16 * n)) b (16 * n) v := by
      intro k hk
      refine cell_base (h1 k hk) ?_ hn16
      unfold pos
      split
      · omega
      · have := hs.lt (j := k / 16) (by omega)
        omega
    have hbase2 : ∀ j < 16, BaseAt L (putBase L m1 n (3840 + 16 * n)) j
        (if j < n then b j else 3840 + 16 * j) := by
      intro j hj
      by_cases e : j = n
      · subst e
        rw [if_neg (by omega)]
        exact base_new S1.D hn16
      · refine base_keep (keep _ _ ?_) e
        have := hbase j hj
        by_cases c : j < n
        · rw [if_pos c]
          rwa [if_pos (by omega)] at this
        · rw [if_neg c]
          rwa [if_neg (by omega)] at this
    obtain ⟨m', s4, F3, h3, hb3⟩ := ih _ S2 (by omega) hbase2 h2
    refine ⟨m', ?_, (F1.trans F2).trans F3, h3, hb3⟩
    have ei : ((n + 1 : Nat) : Int) - 1 = (n : Int) := by omega
    have ek : 3839 + 16 * (n + 1) = 3839 + 16 * n + 16 := by omega
    rw [ei, ek, i32_natCast]
    have s1 : Steps E 1
        (b3303 L x (n32 n) (n32 (3839 + 16 * n + 16)) (Bits.ofBitVec uc)) m
        (b3306 L x (i32 (((16 : Nat) : Int) - 1)) (n32 (3839 + 16 * n + 16)) (Bits.ofBitVec uc)
          (n32 n)) m := by
      refine Steps.one ?_
      unfold b3303; dsimp only [step, step1]; unfold bb3303
      have c : Bits.sle (Bits.ofBitVec (0 : BitVec 32)) (n32 n) = Bits.ofBool true := by
        rw [show (Bits.ofBitVec (0 : BitVec 32)) = n32 0 from rfl,
          sle_n32 _ _ (by omega) (by omega), decide_eq_true (by omega)]
      simp only [run_bind, c, Bits.run_branch, ↓reduceIte, run_pure, ok_bind]
      rfl
    have s3 : Steps E 1 (b3324 L x (Bits.ofBitVec uc) (n32 n) (n32 (3839 + 16 * n))) m1
        (b3303 L x (i32 ((n : Int) - 1)) (n32 (3839 + 16 * n)) (Bits.ofBitVec uc))
        (putBase L m1 n (3840 + 16 * n)) := by
      refine Steps.one ?_
      unfold b3324; dsimp only [step, step1]; unfold bb3324
      have a1 : (add true false (n32 (3839 + 16 * n)) (Bits.ofBitVec (1 : BitVec 32))).run m1 =
          .ok (n32 (3840 + 16 * n), m1) := by
        rw [show (Bits.ofBitVec (1 : BitVec 32)) = n32 1 from rfl,
          add_n32 _ _ m1 (by omega), show 3839 + 16 * n + 1 = 3840 + 16 * n by omega]
      have d : ∀ m' : Mem, (add true false (n32 n)
          (Bits.ofBitVec (BitVec.ofInt 32 (-1)))).run m' = .ok (i32 ((n : Int) - 1), m') := by
        intro m'
        rw [← i32_natCast]
        rw [add_i32 _ _ _ (by omega) (by omega) (by omega)]
        rfl
      simp only [run_bind, a1, S1.gBase, index_n32 n (by omega), S1.gEntry n hn16, S1.stBase hn16,
        d, run_pure, ok_bind]
      rfl
    exact ((s1.trans s2).trans (s3.trans s4)).mono (by omega)

/-! ## The whole move -/

/-- The entry `k` of the list. -/
abbrev ent (mtf : ByteArray) (k : Nat) : BitVec 8 := (mtf.get! k).toBitVec

theorem mtf_segs {m : Mem} {mtf base} (h : MtfMem L m mtf base) : Segs base :=
  ⟨h.apart, h.le⟩

theorem mtf_cells {m : Mem} {mtf base} (h : MtfMem L m mtf base) {j : Nat} (hj : j < 16) :
    Cells16 L m (base j) (fun t => ent mtf (16 * j + t)) := by
  intro t ht
  have := h.entries (16 * j + t) (by omega)
  rw [show (16 * j + t) / 16 = j by omega, show (16 * j + t) % 16 = t by omega,
    Nat.add_assoc] at this
  exact this

/-- `MtfMem` from the segments. -/
theorem mtfMem_of_cells {m : Mem} {mtf : ByteArray} {base : Nat → Nat}
    (hb : ∀ j < 16, BaseAt L m j (base j)) (h0 : 1 ≤ base 0) (hs : Segs base)
    (hc : ∀ j < 16, Cells16 L m (base j) (fun t => ent mtf (16 * j + t))) :
    MtfMem L m mtf base := by
  refine ⟨hb, h0, hs.apart, hs.le, fun k hk => ?_⟩
  have := hc (k / 16) (by omega) (k % 16) (by omega)
  simp only [Nat.div_add_mod] at this
  rw [Nat.add_assoc]
  exact this

/-- The new entry `k`, when the entry `nn` goes to the front. -/
abbrev entNew (mtf : ByteArray) (nn k : Nat) : BitVec 8 := (mtfAt mtf nn k).toBitVec

theorem mtfMem_new {m : Mem} {mtf : ByteArray} {nn : Nat} {base : Nat → Nat}
    (hsz : mtf.size = 256) (hnn : nn < 256)
    (hb : ∀ j < 16, BaseAt L m j (base j)) (h0 : 1 ≤ base 0) (hs : Segs base)
    (hc : ∀ j < 16, Cells16 L m (base j) (fun t => entNew mtf nn (16 * j + t))) :
    MtfMem L m (moveToFront mtf nn).2 base := by
  refine mtfMem_of_cells hb h0 hs fun j hj t ht => ?_
  have := hc j hj t ht
  show Cell L m (base j + t) ((moveToFront mtf nn).2.get! (16 * j + t)).toBitVec
  rw [moveToFront_get mtf nn (16 * j + t) (by omega) (by omega)]
  exact this

theorem entNew_zero (mtf : ByteArray) (nn : Nat) : entNew mtf nn 0 = ent mtf nn := rfl

theorem entNew_up (mtf : ByteArray) {nn k : Nat} (h1 : 1 ≤ k) (h2 : k ≤ nn) :
    entNew mtf nn k = ent mtf (k - 1) := by
  unfold entNew ent mtfAt
  rw [if_neg (by omega), if_pos h2]

theorem entNew_over (mtf : ByteArray) {nn k : Nat} (h : nn < k) : entNew mtf nn k = ent mtf k := by
  unfold entNew ent mtfAt
  rw [if_neg (by omega), if_neg (by omega)]

/-- `uc = MTF (nextSym-1)` for `nextSym - 1 < 16`. -/
theorem mtf_small {m : Mem} {mtf : ByteArray} {base : Nat → Nat} {nn : Nat} (S : DS L m)
    (hsz : mtf.size = 256) (hm : MtfMem L m mtf base) (hnn : nn < 16) :
    ∃ m', Steps E 40 (b3158 L x (n32 nn)) m (b3333 L x (Bits.ofBitVec (ent mtf nn))) m' ∧
      Frame (MtfW L) m m' ∧ MtfMem L m' (moveToFront mtf nn).2 base := by
  have hs := mtf_segs hm
  have h0 := hm.pos
  have c0 := mtf_cells hm (j := 0) (by omega)
  simp only [Nat.mul_zero, Nat.zero_add] at c0
  obtain ⟨m', s, F, c⟩ := fast_case (E := E) (x := x) S (hs.lt (by omega)) hnn
    (hm.base_at 0 (by omega)) c0
  have F' : Frame (MtfW L) m m' := F.mono fun b k ⟨c1, c2, c3⟩ => by
    have := hs.lt (j := 0) (by omega)
    exact Or.inl ⟨c1, by omega, by omega⟩
  refine ⟨m', s, F', mtfMem_new hsz (by omega) (fun j hj => ?_) h0 hs fun j hj t ht => ?_⟩
  · refine F.at_ (hm.base_at j hj) fun k h1 h2 c => ?_
    obtain ⟨_, c2, c3⟩ := c
    have := hs.lt (j := 0) (by omega)
    rw [enc32_length] at h2
    omega
  · by_cases j0 : j = 0
    · subst j0
      have := c t ht
      simp only [Nat.mul_zero, Nat.zero_add]
      have e : (if t = 0 then ent mtf nn else shifted (fun t => ent mtf t) nn 0 t) =
          entNew mtf nn t := by
        by_cases t0 : t = 0
        · subst t0
          rfl
        · rw [if_neg t0]
          unfold shifted
          by_cases le : t ≤ nn
          · rw [if_pos ⟨by omega, le⟩, entNew_up mtf (by omega) le]
          · rw [if_neg (by omega), entNew_over mtf (by omega)]
      beta_reduce at this
      rwa [e] at this
    · have old := mtf_cells hm hj t ht
      beta_reduce
      rw [entNew_over mtf (by omega)]
      refine F.at_ old fun k h1 h2 c => ?_
      obtain ⟨_, c2, c3⟩ := c
      simp only [List.length_singleton] at h2
      have := hs.mono (i := 0) (j := j) (by omega) hj
      omega

/-- `uc = MTF (nextSym-1)` for `nextSym - 1 ≥ 16`. -/
theorem mtf_large {m : Mem} {mtf : ByteArray} {base : Nat → Nat} {nn : Nat} (S : DS L m)
    (hsz : mtf.size = 256) (hm : MtfMem L m mtf base) (h16 : 16 ≤ nn) (hnn : nn < 256) :
    ∃ m' base', Steps E 700 (b3226 L x (n32 nn)) m (b3333 L x (Bits.ofBitVec (ent mtf nn))) m' ∧
      Frame (MtfW L) m m' ∧ MtfMem L m' (moveToFront mtf nn).2 base' := by
  obtain ⟨l, hldef⟩ : ∃ l, l = nn / 16 := ⟨_, rfl⟩
  obtain ⟨off, hodef⟩ : ∃ off, off = nn % 16 := ⟨_, rfl⟩
  have hl : l < 16 := by omega
  have hl1 : 1 ≤ l := by omega
  have hoff : off < 16 := by omega
  have en : nn = 16 * l + off := by omega
  have hs := mtf_segs hm
  have h0 := hm.pos
  have hbl := hs.lt hl
  have cl := mtf_cells hm hl
  -- `pp = s->mtfbase[lno] + off; uc = s->mtfa[pp];`
  have r0 : Cell L m (base l + off) (ent mtf nn) := by
    have := cl off hoff
    beta_reduce at this
    rwa [← en] at this
  have udiv16 : (udiv (n32 nn) (Bits.ofBitVec (16 : BitVec 32))).run m = .ok (n32 l, m) := by
    have e : (BitVec.ofNat 32 nn) / (16 : BitVec 32) = BitVec.ofNat 32 l := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (16 : BitVec 32).toNat = 16 from rfl]
      omega
    unfold udiv Bits.defd n32
    simp only [Bits.ofBitVec_mask, ↓reduceIte, Bits.ofBitVec_val, run_bind, run_pure, ok_bind]
    rw [if_neg (show ¬ (16 : BitVec 32) = 0 by decide), e]
    rfl
  have urem16 : (urem (n32 nn) (Bits.ofBitVec (16 : BitVec 32))).run m = .ok (n32 off, m) := by
    have e : (BitVec.ofNat 32 nn) % (16 : BitVec 32) = BitVec.ofNat 32 off := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (16 : BitVec 32).toNat = 16 from rfl]
      omega
    unfold urem Bits.defd n32
    simp only [Bits.ofBitVec_mask, ↓reduceIte, Bits.ofBitVec_val, run_bind, run_pure, ok_bind]
    rw [if_neg (show ¬ (16 : BitVec 32) = 0 by decide), e]
    rfl
  have s1 : Steps E 1 (b3226 L x (n32 nn)) m
      (b3238 L x (n32 (base l + off)) (n32 l) (Bits.ofBitVec (ent mtf nn))) m := by
    refine Steps.one ?_
    unfold b3226; dsimp only [step, step1]; unfold bb3226
    have ad : (add true false (n32 (base l)) (n32 off)).run m = .ok (n32 (base l + off), m) :=
      add_n32 _ _ m (by omega) true
    have p0 : base l + off < 4096 := by omega
    simp only [run_bind, udiv16, urem16, S.gBase, index_n32 l (by omega), S.gEntry l hl,
      S.ldBase (hm.base_at l hl), ad, S.gMtfa, index_n32 (base l + off) (by omega), S.gCell _ p0,
      S.ldCell r0, run_pure, ok_bind]
    rfl
  -- the move within segment `lno`
  obtain ⟨m1, s2, F1, c1⟩ := shift_loop (E := E) (x := x) (f := fun t => ent mtf (16 * l + t))
    (uc := ent mtf nn) hbl hoff hl off m S (hm.base_at l hl) (le_refl _)
    (fun t ht => by rw [shifted_top]; exact cl t ht)
  have S1 := S.frame F1
  have F1' : Frame (MtfW L) m m1 := F1.mono fun b k ⟨c1, c2, c3⟩ =>
    Or.inl ⟨c1, by omega, by omega⟩
  have outside : ∀ q v, Cell L m q v → (q < base l ∨ base l + 16 ≤ q) → Cell L m1 q v := by
    intro q v c hq
    refine F1.at_ c fun k k1 k2 w => ?_
    obtain ⟨_, w2, w3⟩ := w
    simp only [List.length_singleton] at k2
    omega
  have bases1 : ∀ j < 16, BaseAt L m1 j (base j) := by
    intro j hj
    refine F1.at_ (hm.base_at j hj) fun k k1 k2 w => ?_
    obtain ⟨_, w2, w3⟩ := w
    rw [enc32_length] at k2
    omega
  -- `s->mtfbase[lno]++;`
  have F2 := putBase_frame L m1 l (base l + 1) hl
  have S2 := S1.frame F2
  have s3 : Steps E 1 (b3254 L x (n32 l) (Bits.ofBitVec (ent mtf nn))) m1
      (b3260 L x (n32 l) (Bits.ofBitVec (ent mtf nn))) (putBase L m1 l (base l + 1)) := by
    refine Steps.one ?_
    unfold b3254; dsimp only [step, step1]; unfold bb3254
    have ad : (add true false (n32 (base l)) (Bits.ofBitVec (1 : BitVec 32))).run m1 =
        .ok (n32 (base l + 1), m1) := add_n32 (base l) 1 m1 (by omega) true
    simp only [run_bind, S1.gBase, index_n32 l (by omega), S1.gEntry l hl,
      S1.ldBase (bases1 l hl), ad, S1.stBase hl, run_pure, ok_bind]
    rfl
  have low_l : lowered base l l = base l := by
    unfold lowered
    rw [if_neg (by omega)]
  have inv : LnoInv L (putBase L m1 l (base l + 1)) base l l (ent mtf) (entNew mtf nn) := by
    have pc : ∀ q v, Cell L m1 q v → q < 4096 → Cell L (putBase L m1 l (base l + 1)) q v :=
      fun q v c hq => cell_base c hq hl
    constructor
    · intro j hj hj16
      have e : lowered base l j = base j := by
        unfold lowered
        rw [if_neg (by omega)]
      rw [e]
      refine ⟨fun t ht => ?_, base_keep (bases1 j hj16) (by omega)⟩
      beta_reduce
      rw [entNew_over mtf (by omega)]
      have far := hs.mono (i := l) (j := j) (by omega) hj16
      have := hs.lt hj16
      exact pc _ _ (outside _ _ (mtf_cells hm hj16 t ht) (Or.inr (by omega))) (by omega)
    · intro t t1 t16
      rw [low_l]
      have e : shifted (fun t => ent mtf (16 * l + t)) off 0 t = entNew mtf nn (16 * l + t) := by
        unfold shifted
        by_cases le : t ≤ off
        · rw [if_pos ⟨by omega, le⟩, entNew_up mtf (by omega) (by omega)]
          exact congrArg (ent mtf) (show 16 * l + (t - 1) = 16 * l + t - 1 by omega)
        · rw [if_neg (by omega), entNew_over mtf (by omega)]
      rw [← e]
      exact pc _ _ (c1 t t16) (by omega)
    · rw [low_l]
      exact base_new S1.D hl
    · intro j hj
      have far := hs.mono (i := j) (j := l) (by omega) hl
      refine ⟨fun t ht => ?_, base_keep (bases1 j (by omega)) (by omega)⟩
      exact pc _ _ (outside _ _ (mtf_cells hm (by omega) t ht) (Or.inl (by omega))) (by omega)
  have hnew : ∀ k, 1 ≤ k → k ≤ nn → entNew mtf nn k = ent mtf (k - 1) :=
    fun k h1 h2 => entNew_up mtf h1 h2
  obtain ⟨m3, s4, F3, inv3⟩ := lno_loop (E := E) (x := x) (uc := ent mtf nn) hs h0 hl
    (by omega) hnew l _ S2 (le_refl _) inv
  have S3 := S2.frame F3
  have hs' := hs.lowered h0 hl
  have low0 : lowered base l 0 = base 0 - 1 := by
    unfold lowered
    rw [if_pos (by omega)]
  have hb0 := inv3.curBase
  have e1 : lowered base l 0 + 1 = base 0 := by omega
  rw [e1] at hb0
  obtain ⟨z, hz⟩ : ∃ z, z = lowered base l 0 := ⟨_, rfl⟩
  have hz16 : z + 16 ≤ 4096 := by
    rw [hz]
    exact hs'.lt (by omega)
  -- `s->mtfbase[0]--; s->mtfa[s->mtfbase[0]] = uc;`
  have F4 := putBase_frame L m3 0 z (by omega)
  have S4 := S3.frame F4
  have zlt : z < 4096 := by omega
  have F5 := putCell_frame L (putBase L m3 0 z) z (ent mtf nn) zlt
  have S5 := S4.frame F5
  have hbz : BaseAt L (putCell L (putBase L m3 0 z) z (ent mtf nn)) 0 z :=
    base_cell (base_new S3.D (by omega)) zlt
  obtain ⟨m5, hm5⟩ : ∃ m5, m5 = putCell L (putBase L m3 0 z) z (ent mtf nn) := ⟨_, rfl⟩
  rw [← hm5] at S5 hbz F5
  have s5 : Steps E 1 (b3287 L x (Bits.ofBitVec (ent mtf nn))) m3
      (if z = 0 then b3303 L x (n32 15) (n32 4095) (Bits.ofBitVec (ent mtf nn))
        else b3333 L x (Bits.ofBitVec (ent mtf nn))) m5 := by
    refine Steps.one ?_
    unfold b3287; dsimp only [step, step1]; unfold bb3287
    have ad : (add true false (n32 (base 0)) (Bits.ofBitVec (BitVec.ofInt 32 (-1)))).run m3 =
        .ok (n32 z, m3) := by
      have := hs.lt (j := 0) (by omega)
      rw [add_neg_one _ m3 (by omega) (by omega), show base 0 - 1 = z by omega]
    have c : Bits.eq (n32 z) (Bits.ofBitVec (0 : BitVec 32)) = Bits.ofBool (decide (z = 0)) := by
      rw [show (Bits.ofBitVec (0 : BitVec 32)) = n32 0 from rfl, eq_n32 _ _ (by omega) (by omega)]
    have st0 : (store (n32 z) (.mem L.db (L.d + 7820 : Nat)) 4).run m3 =
        .ok ((), putBase L m3 0 z) := S3.stBase (i := 0) (by omega)
    have ld1 : (load 32 (.mem L.db (L.d + 7820 : Nat)) 4).run (putBase L m3 0 z) =
        .ok (n32 z, putBase L m3 0 z) := S4.ldBase0 (base_new S3.D (by omega))
    have sc : (store (Bits.ofBitVec (ent mtf nn)) (.mem L.db (L.d + 3724 + z : Nat)) 1).run
        (putBase L m3 0 z) = .ok ((), m5) := by
      rw [hm5]
      exact S4.stCell zlt
    have ld2 : (load 32 (.mem L.db (L.d + 7820 : Nat)) 4).run m5 = .ok (n32 z, m5) :=
      S5.ldBase0 hbz
    simp only [run_bind, S3.gBase, S3.gEntry0, S3.ldBase0 hb0, ad, st0, S4.gMtfa, S4.gBase,
      S4.gEntry0, ld1, index_n32 z (by omega), S4.gCell _ zlt, sc, S5.gBase, S5.gEntry0, ld2, c,
      Bits.run_branch, run_pure, ok_bind]
    by_cases e : z = 0
    · rw [decide_eq_true e, if_pos e]; rfl
    · rw [decide_eq_false e, if_neg e]; rfl
  have FF : Frame (MtfW L) m m5 :=
    (((F1'.trans F2).trans F3).trans F4).trans F5
  have keep5 : ∀ q v, Cell L m3 q v → q < 4096 → q ≠ z → Cell L m5 q v := fun q v c hq ne => by
    rw [hm5]
    exact cell_keep (cell_base c hq (by omega)) ne
  have keepB5 : ∀ j c, BaseAt L m3 j c → j ≠ 0 → BaseAt L m5 j c := fun j c a ne => by
    rw [hm5]
    exact base_cell (base_keep a ne) zlt
  -- all 16 segments, at the starts `lowered base l`
  have segs5 : ∀ j < 16, Cells16 L m5 (lowered base l j) (fun t => entNew mtf nn (16 * j + t)) ∧
      BaseAt L m5 j (lowered base l j) := by
    intro j hj
    by_cases j0 : j = 0
    · subst j0
      rw [← hz]
      refine ⟨fun t ht => ?_, hbz⟩
      by_cases t0 : t = 0
      · subst t0
        simp only [Nat.mul_zero, Nat.add_zero, entNew_zero]
        rw [hm5]
        exact cell_new S4.D zlt
      · have := inv3.cur t (by omega) ht
        rw [← hz] at this
        exact keep5 _ _ this (by omega) (by omega)
    · obtain ⟨c, a⟩ := inv3.done j (by omega) hj
      have far := hs'.mono (i := 0) (j := j) (by omega) hj
      have := hs'.lt hj
      exact ⟨fun t ht => keep5 _ _ (c t ht) (by omega) (by omega), keepB5 j _ a j0⟩
  by_cases e : z = 0
  case neg =>
    rw [if_neg e] at s5
    refine ⟨m5, lowered base l, ?_, FF, mtfMem_new hsz hnn (fun j hj => (segs5 j hj).2)
      (by omega) hs' (fun j hj => (segs5 j hj).1)⟩
    exact ((((s1.trans s2).trans s3).trans s4).trans s5).mono (by omega)
  rw [if_pos e] at s5
  have moved : Moved L m5 (lowered base l) (16 * 16) (entNew mtf nn) := by
    intro k hk
    unfold pos
    rw [if_neg (by omega)]
    have := (segs5 (k / 16) (by omega)).1 (k % 16) (by omega)
    simp only [Nat.div_add_mod] at this
    exact this
  obtain ⟨m6, s6, F6, mv, hb6⟩ := outer_loop (E := E) (x := x) (v := entNew mtf nn)
    (uc := ent mtf nn) hs' 16 m5 S5 (le_refl _)
    (fun j hj => by rw [if_pos hj]; exact (segs5 j hj).2) moved
  have top : Segs (fun j => 3840 + 16 * j) := ⟨fun i _ => by omega, by omega⟩
  have s6' : Steps E (36 * 16 + 1) (b3303 L x (n32 15) (n32 4095) (Bits.ofBitVec (ent mtf nn))) m5
      (b3333 L x (Bits.ofBitVec (ent mtf nn))) m6 := s6
  refine ⟨m6, fun j => 3840 + 16 * j, ?_, FF.trans F6,
    mtfMem_new hsz hnn hb6 (by omega) top fun j hj t ht => ?_⟩
  · exact (((((s1.trans s2).trans s3).trans s4).trans s5).trans s6').mono (by omega)
  · have := mv (16 * j + t) (by omega)
    unfold pos at this
    rw [if_pos (by omega)] at this
    rwa [← Nat.add_assoc] at this

/-- **The move-to-front** (`decompress.c:430-481`), from `bb3155` to where the byte is stored:
the list in memory is `Parser.moveToFront`'s, and `uc` is its front. -/
theorem mtf_move {m : Mem} {mtf : ByteArray} {base : Nat → Nat} {nn : Nat} (S : DS L m)
    (hsz : mtf.size = 256) (hm : MtfMem L m mtf base) (hnn : nn < 256)
    (hsym : x.nextSym = n32 (nn + 1)) :
    ∃ m' base', Steps E 702 (b3155 L x) m (b3333 L x (Bits.ofBitVec (ent mtf nn))) m' ∧
      Frame (MtfW L) m m' ∧ MtfMem L m' (moveToFront mtf nn).2 base' := by
  have s1 : Steps E 1 (b3155 L x) m
      (if nn < 16 then b3158 L x (n32 nn) else b3226 L x (n32 nn)) m := by
    refine Steps.one ?_
    unfold b3155; dsimp only [step, step1]; unfold bb3155
    have sb : (sub true false x.nextSym (Bits.ofBitVec (1 : BitVec 32))).run m =
        .ok (n32 nn, m) := by
      rw [hsym, show (Bits.ofBitVec (1 : BitVec 32)) = n32 1 from rfl,
        sub_n32 _ _ m (by omega) (by omega)]
      rfl
    have c : Bits.ult (n32 nn) (Bits.ofBitVec (16 : BitVec 32)) =
        Bits.ofBool (decide (nn < 16)) := by
      rw [show (Bits.ofBitVec (16 : BitVec 32)) = n32 16 from rfl,
        ult_n32 _ _ (by omega) (by omega)]
    simp only [run_bind, sb, c, Bits.run_branch, ok_bind]
    by_cases h : nn < 16
    · rw [decide_eq_true h, if_pos h]; rfl
    · rw [decide_eq_false h, if_neg h]; rfl
  by_cases h : nn < 16
  · rw [if_pos h] at s1
    obtain ⟨m', s2, F, r⟩ := mtf_small (E := E) (x := x) S hsz hm h
    exact ⟨m', base, (s1.trans s2).mono (show 1 + 40 ≤ 702 by omega), F, r⟩
  · rw [if_neg h] at s1
    obtain ⟨m', base', s2, F, r⟩ := mtf_large (E := E) (x := x) (nn := nn) S hsz hm (by omega)
      (by omega)
    exact ⟨m', base', (s1.trans s2).mono (show 1 + 700 ≤ 702 by omega), F, r⟩

end Sym

end Bzip2.Bridge.Fn.BZ2_decompress
