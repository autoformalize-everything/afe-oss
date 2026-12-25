import fn.BZ2_decompress.SymbolsMem
import fn.BZ2_decompress.SymbolsMtfSpec

/-!
# The move-to-front list in 16 segments (`decompress.c:427-481`)

`bb3155` takes `nn = nextSym - 1`. Below 16 the entry is moved within segment 0 (`bb3158` to
`bb3222`). Otherwise it is moved to the front of its segment (`bb3226` to `bb3254`), every lower
segment gives its last entry to the next one (`bb3260`, `bb3262`, `bb3287`), and when segment 0
reaches the start of `mtfa` all segments are moved back to the top (`bb3303` to `bb3324`).
`mtf_move` is all of it, against `Parser.moveToFront`.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)
open Bzip2.Oracle.Stream.Decompress.Parser

namespace Sym

/-! ## Cells and bases -/

/-- `s->mtfa[p]` is `v`. -/
abbrev Cell (L : Layout) (m : Mem) (p : Nat) (v : BitVec 8) : Prop :=
  At m L.db (L.d + 3724 + p) [.val v]

/-- `s->mtfbase[i]` is `b`. -/
abbrev BaseAt (L : Layout) (m : Mem) (i b : Nat) : Prop :=
  At m L.db (L.d + 7820 + 4 * i) (encode 32 (BitVec.ofNat 32 b))

/-- `mtfa` and `mtfbase`. -/
def MtfW (L : Layout) : Nat → Nat → Prop := fun b k =>
  Bytes L.db (L.d + 3724) 4096 b k ∨ Bytes L.db (L.d + 7820) 64 b k

/-- The memory after `s->mtfa[q] = v`. -/
abbrev putCell (L : Layout) (m : Mem) (q : Nat) (v : BitVec 8) : Mem :=
  putBytes m L.db (L.d + 3724 + q) [.val v]

/-- The memory after `s->mtfbase[i] = b`. -/
abbrev putBase (L : Layout) (m : Mem) (i b : Nat) : Mem :=
  putBytes m L.db (L.d + 7820 + 4 * i) (encode 32 (BitVec.ofNat 32 b))

theorem putCell_frame (L : Layout) (m : Mem) (q : Nat) (v : BitVec 8) (h : q < 4096) :
    Frame (MtfW L) m (putCell L m q v) :=
  (Frame.refl _ _).put fun k h1 h2 => by
    simp only [List.length_singleton] at h2
    exact Or.inl ⟨rfl, by omega, by omega⟩

theorem putBase_frame (L : Layout) (m : Mem) (i b : Nat) (h : i < 16) :
    Frame (MtfW L) m (putBase L m i b) :=
  (Frame.refl _ _).put fun k h1 h2 => by
    rw [enc32_length] at h2
    exact Or.inr ⟨rfl, by omega, by omega⟩

theorem cell_new {L m q v} (D : Reg m L.db L.d 64144) (h : q < 4096) :
    Cell L (putCell L m q v) q v :=
  at_put (D.sub (o' := L.d + 3724 + q) (n' := 1) (by omega) (by omega)) (le_refl _)

theorem cell_keep {L m q v p w} (h : Cell L m p w) (ne : p ≠ q) : Cell L (putCell L m q v) p w :=
  At.put h (by
    refine Or.inr ?_
    simp only [List.length_singleton]
    omega)

theorem cell_base {L m i b p w} (h : Cell L m p w) (hp : p < 4096) (hi : i < 16) :
    Cell L (putBase L m i b) p w :=
  At.put h (by
    refine Or.inr (Or.inl ?_)
    simp only [List.length_singleton]
    omega)

theorem base_cell {L m q v i b} (h : BaseAt L m i b) (hq : q < 4096) :
    BaseAt L (putCell L m q v) i b :=
  At.put h (by
    refine Or.inr (Or.inr ?_)
    simp only [List.length_singleton, enc32_length]
    omega)

theorem base_new {L m i b} (D : Reg m L.db L.d 64144) (h : i < 16) :
    BaseAt L (putBase L m i b) i b :=
  at_put (D.sub (o' := L.d + 7820 + 4 * i) (n' := 4) (by omega) (by omega))
    (by rw [enc32_length])

theorem base_keep {L m i b j c} (h : BaseAt L m j c) (ne : j ≠ i) :
    BaseAt L (putBase L m i b) j c :=
  At.put h (by
    refine Or.inr ?_
    simp only [enc32_length]
    omega)

/-! ## The instructions -/

section
variable {L : Layout} {m : Mem}

/-- What the blocks need of the `DState`. -/
structure DS (L : Layout) (m : Mem) : Prop where
  D : Reg m L.db L.d 64144
  dal : L.d % 8 = 0

theorem DS.frame {m' W} (h : DS L m) (F : Frame W m m') : DS L m' := ⟨F.reg h.D, h.dal⟩

theorem DS.put (h : DS L m) (b o : Nat) (bs : List Byte) : DS L (putBytes m b o bs) :=
  ⟨h.D.put, h.dal⟩

theorem DS.gMtfa (h : DS L m) :
    (gep L.dp [3724]).run m = .ok (.mem L.db (L.d + 3724 : Nat), m) :=
  gepN h.D 3724 (by omega) (by omega) (by omega)

theorem DS.gBase (h : DS L m) :
    (gep L.dp [7820]).run m = .ok (.mem L.db (L.d + 7820 : Nat), m) :=
  gepN h.D 7820 (by omega) (by omega) (by omega)

theorem DS.gCell (h : DS L m) (p : Nat) (hp : p < 4096) :
    (gep (.mem L.db (L.d + 3724 : Nat)) [(p : Int)]).run m =
      .ok (.mem L.db (L.d + 3724 + p : Nat), m) :=
  gepN h.D _ (by omega) (by omega) (by omega)

theorem DS.gEntry (h : DS L m) (i : Nat) (hi : i < 16) :
    (gep (.mem L.db (L.d + 7820 : Nat)) [(i : Int) * 4]).run m =
      .ok (.mem L.db (L.d + 7820 + 4 * i : Nat), m) :=
  gepN h.D _ (by omega) (by omega) (by omega)

theorem DS.gEntry0 (h : DS L m) :
    (gep (.mem L.db (L.d + 7820 : Nat)) []).run m = .ok (.mem L.db (L.d + 7820 : Nat), m) :=
  gepNil h.D (by omega)

theorem DS.ldBase (h : DS L m) {i b : Nat} (a : BaseAt L m i b) :
    (load 32 (.mem L.db (L.d + 7820 + 4 * i : Nat)) 4).run m = .ok (n32 b, m) := by
  have := h.dal
  exact ld32 h.D a (by omega)

theorem DS.ldBase0 (h : DS L m) {b : Nat} (a : BaseAt L m 0 b) :
    (load 32 (.mem L.db (L.d + 7820 : Nat)) 4).run m = .ok (n32 b, m) := h.ldBase a

theorem DS.stBase (h : DS L m) {i b : Nat} (hi : i < 16) :
    (store (n32 b) (.mem L.db (L.d + 7820 + 4 * i : Nat)) 4).run m = .ok ((), putBase L m i b) := by
  have := h.dal
  exact st32 h.D (by omega) (by omega) (by omega)

theorem DS.ldCell (h : DS L m) {p : Nat} {v} (a : Cell L m p v) :
    (load 8 (.mem L.db (L.d + 3724 + p : Nat)) 1).run m = .ok (Bits.ofBitVec v, m) :=
  ld8 h.D a

theorem DS.ldByte (h : DS L m) {p : Nat} {v} (a : Cell L m p v) :
    (loadByte (.mem L.db (L.d + 3724 + p : Nat)) 1).run m = .ok (.val v, m) :=
  Sym.ldByte h.D a

theorem DS.stByte (h : DS L m) {p : Nat} {v} (hp : p < 4096) :
    (storeByte (.val v) (.mem L.db (L.d + 3724 + p : Nat)) 1).run m = .ok ((), putCell L m p v) :=
  Sym.stByte h.D (by omega) (by omega)

theorem DS.stCell (h : DS L m) {p : Nat} {v} (hp : p < 4096) :
    (store (Bits.ofBitVec v) (.mem L.db (L.d + 3724 + p : Nat)) 1).run m =
      .ok ((), putCell L m p v) :=
  st8 h.D (by omega) (by omega)

end

/-! ## Moving an entry up within a segment -/

/-- The segment whose entries above `n`, up to `top`, have moved up by one. -/
def shifted (f : Nat → BitVec 8) (top n j : Nat) : BitVec 8 :=
  if n < j ∧ j ≤ top then f (j - 1) else f j

/-- The 16 entries from `B` are `h`. -/
def Cells16 (L : Layout) (m : Mem) (B : Nat) (h : Nat → BitVec 8) : Prop :=
  ∀ j < 16, Cell L m (B + j) (h j)

theorem shifted_top (f : Nat → BitVec 8) (top j : Nat) : shifted f top top j = f j := by
  unfold shifted
  rw [if_neg (by omega)]

theorem shifted_read (f : Nat → BitVec 8) (top n : Nat) (h : 1 ≤ n) :
    shifted f top n (n - 1) = f (n - 1) := by
  unfold shifted
  rw [if_neg (by omega)]

/-- One move: `mtfa[B + n] = mtfa[B + n - 1]`. -/
theorem shift_move {L : Layout} {m : Mem} {B top n : Nat} {f : Nat → BitVec 8}
    (D : Reg m L.db L.d 64144) (hB : B + 16 ≤ 4096) (hn : 1 ≤ n) (ht : n ≤ top)
    (htop : top < 16) (h : Cells16 L m B (shifted f top n)) :
    Cells16 L (putCell L m (B + n) (f (n - 1))) B (shifted f top (n - 1)) := by
  intro j hj
  by_cases e : j = n
  · subst e
    have : shifted f top (j - 1) j = f (j - 1) := by
      unfold shifted
      rw [if_pos (by omega)]
    rw [this]
    exact cell_new D (by omega)
  · have : shifted f top (n - 1) j = shifted f top n j := by
      unfold shifted
      by_cases c : n < j ∧ j ≤ top
      · rw [if_pos c, if_pos (by omega)]
      · rw [if_neg c, if_neg (by omega)]
    rw [this]
    exact cell_keep (h j hj) (by omega)

/-- The bytes of one segment. -/
def SegW (L : Layout) (B : Nat) : Nat → Nat → Prop := Bytes L.db (L.d + 3724 + B) 16

theorem seg_frame (L : Layout) (m : Mem) (B n : Nat) (v : BitVec 8) (h : n < 16) :
    Frame (SegW L B) m (putCell L m (B + n) v) :=
  (Frame.refl _ _).put fun k h1 h2 => by
    simp only [List.length_singleton] at h2
    exact ⟨rfl, by omega, by omega⟩

/-! ## The fast case (`nn < 16`) -/

section
variable {E : Env} {L : Layout} {x : Locals}

/-- One iteration of `while (nn > 3)` (`bb3169`): four moves. -/
theorem fast4 {m : Mem} {b n top : Nat} {f : Nat → BitVec 8} {uc : BitVec 8} (S : DS L m)
    (hb : b + 16 ≤ 4096) (hn : 3 < n) (ht : n ≤ top) (htop : top < 16)
    (h : Cells16 L m b (shifted f top n)) :
    ∃ m', Steps E 2 (b3167 L x (n32 n) (n32 b) (Bits.ofBitVec uc)) m
        (b3167 L x (n32 (n - 4)) (n32 b) (Bits.ofBitVec uc)) m' ∧
      Frame (SegW L b) m m' ∧ Cells16 L m' b (shifted f top (n - 4)) := by
  have h1 := shift_move S.D hb (by omega) ht htop h
  have S1 := S.put L.db (L.d + 3724 + (b + n)) [.val (f (n - 1))]
  have h2 := shift_move (n := n - 1) S1.D hb (by omega) (by omega) htop h1
  have S2 := S1.put L.db (L.d + 3724 + (b + (n - 1))) [.val (f (n - 1 - 1))]
  have h3 := shift_move (n := n - 1 - 1) S2.D hb (by omega) (by omega) htop h2
  have S3 := S2.put L.db (L.d + 3724 + (b + (n - 1 - 1))) [.val (f (n - 1 - 1 - 1))]
  have h4 := shift_move (n := n - 1 - 1 - 1) S3.D hb (by omega) (by omega) htop h3
  have F1 := seg_frame L m b n (f (n - 1)) (by omega)
  have F2 := seg_frame L (putCell L m (b + n) (f (n - 1))) b (n - 1) (f (n - 1 - 1)) (by omega)
  have F3 := seg_frame L (putCell L (putCell L m (b + n) (f (n - 1))) (b + (n - 1))
    (f (n - 1 - 1))) b (n - 1 - 1) (f (n - 1 - 1 - 1)) (by omega)
  have F4 := seg_frame L (putCell L (putCell L (putCell L m (b + n) (f (n - 1))) (b + (n - 1))
    (f (n - 1 - 1))) (b + (n - 1 - 1)) (f (n - 1 - 1 - 1))) b (n - 1 - 1 - 1)
    (f (n - 1 - 1 - 1 - 1)) (by omega)
  have e4 : n - 1 - 1 - 1 - 1 = n - 4 := by omega
  rw [e4] at h4
  refine ⟨_, ?_, ((F1.trans F2).trans F3).trans F4, h4⟩
  have r1 : Cell L m (b + (n - 1)) (f (n - 1)) := by
    have := h (n - 1) (by omega)
    rwa [shifted_read f top n (by omega)] at this
  have r2 : Cell L (putCell L m (b + n) (f (n - 1))) (b + (n - 2)) (f (n - 1 - 1)) := by
    have := h1 (n - 1 - 1) (by omega)
    rw [shifted_read f top (n - 1) (by omega)] at this
    rwa [show n - 2 = n - 1 - 1 by omega]
  have r3 : Cell L (putCell L (putCell L m (b + n) (f (n - 1))) (b + (n - 1)) (f (n - 1 - 1)))
      (b + (n - 3)) (f (n - 1 - 1 - 1)) := by
    have := h2 (n - 1 - 1 - 1) (by omega)
    rw [shifted_read f top (n - 1 - 1) (by omega)] at this
    rwa [show n - 3 = n - 1 - 1 - 1 by omega]
  have r4 : Cell L (putCell L (putCell L (putCell L m (b + n) (f (n - 1))) (b + (n - 1))
      (f (n - 1 - 1))) (b + (n - 1 - 1)) (f (n - 1 - 1 - 1))) (b + (n - 4))
      (f (n - 1 - 1 - 1 - 1)) := by
    have := h3 (n - 1 - 1 - 1 - 1) (by omega)
    rw [shifted_read f top (n - 1 - 1 - 1) (by omega)] at this
    rwa [show n - 4 = n - 1 - 1 - 1 - 1 by omega]
  have s1 : Steps E 1 (b3167 L x (n32 n) (n32 b) (Bits.ofBitVec uc)) m
      (b3169 L x (n32 b) (Bits.ofBitVec uc) (n32 n)) m := by
    refine Steps.one ?_
    unfold b3167; dsimp only [step, step1]; unfold bb3167
    have c : Bits.ult (Bits.ofBitVec (3 : BitVec 32)) (n32 n) = Bits.ofBool true := by
      rw [show (Bits.ofBitVec (3 : BitVec 32)) = n32 3 from rfl,
        ult_n32 _ _ (by omega) (by omega), decide_eq_true hn]
    simp only [run_bind, c, Bits.run_branch, ↓reduceIte, run_pure, ok_bind]
    rfl
  refine Steps.trans s1 (Steps.one ?_)
  unfold b3169; dsimp only [step, step1]; unfold bb3169
  have z : ∀ m' : Mem, (add false false (n32 b) (n32 n)).run m' = .ok (n32 (b + n), m') :=
    fun m' => add_n32 b n m' (by omega) false
  have sb : ∀ d : Nat, d ≤ b + n → ∀ m' : Mem,
      (sub true false (n32 (b + n)) (n32 d)).run m' = .ok (n32 (b + n - d), m') :=
    fun d hd m' => sub_n32 (b + n) d m' hd (by omega) true
  have S4 := S3.put L.db (L.d + 3724 + (b + (n - 1 - 1 - 1))) [.val (f (n - 1 - 1 - 1 - 1))]
  have dec : ∀ m' : Mem, (sub false false (n32 n) (n32 4)).run m' = .ok (n32 (n - 4), m') :=
    fun m' => sub_n32 n 4 m' (by omega) (by omega) false
  rw [show (Bits.ofBitVec (1 : BitVec 32)) = n32 1 from rfl,
    show (Bits.ofBitVec (2 : BitVec 32)) = n32 2 from rfl,
    show (Bits.ofBitVec (3 : BitVec 32)) = n32 3 from rfl,
    show (Bits.ofBitVec (4 : BitVec 32)) = n32 4 from rfl]
  have i1 : b + n - 1 = b + (n - 1) := by omega
  have i2 : b + n - 2 = b + (n - 2) := by omega
  have i3 : b + n - 3 = b + (n - 3) := by omega
  have i4 : b + n - 4 = b + (n - 4) := by omega
  have j2 : b + (n - 1 - 1) = b + (n - 2) := by omega
  have j3 : b + (n - 1 - 1 - 1) = b + (n - 3) := by omega
  have p0 : b + n < 4096 := by omega
  have p1 : b + (n - 1) < 4096 := by omega
  have p2 : b + (n - 2) < 4096 := by omega
  have p3 : b + (n - 3) < 4096 := by omega
  have p4 : b + (n - 4) < 4096 := by omega
  rw [j2] at S3 r4
  rw [j2] at S4
  rw [j3] at S4
  rw [j2, j3]
  simp only [run_bind, z, sb 1 (by omega), sb 2 (by omega), sb 3 (by omega), sb 4 (by omega),
    i1, i2, i3, i4, index_n32 (b + n) (by omega), index_n32 (b + (n - 1)) (by omega),
    index_n32 (b + (n - 2)) (by omega), index_n32 (b + (n - 3)) (by omega),
    index_n32 (b + (n - 4)) (by omega),
    S.gMtfa, S.gCell _ p0, S.gCell _ p1, S.ldByte r1, S.stByte p0,
    S1.gMtfa, S1.gCell _ p1, S1.gCell _ p2, S1.ldByte r2, S1.stByte p1,
    S2.gMtfa, S2.gCell _ p2, S2.gCell _ p3, S2.ldByte r3, S2.stByte p2,
    S3.gMtfa, S3.gCell _ p3, S3.gCell _ p4, S3.ldByte r4, S3.stByte p3,
    dec, run_pure, ok_bind]
  rfl

/-- One iteration of `while (nn > 0)` (`bb3208`, `bb3210`). -/
theorem fast1 {m : Mem} {b n top : Nat} {f : Nat → BitVec 8} {uc : BitVec 8} (S : DS L m)
    (hb : b + 16 ≤ 4096) (hn : 0 < n) (ht : n ≤ top) (htop : top < 16)
    (h : Cells16 L m b (shifted f top n)) :
    ∃ m', Steps E 2 (b3208 L x (n32 n) (n32 b) (Bits.ofBitVec uc)) m
        (b3208 L x (n32 (n - 1)) (n32 b) (Bits.ofBitVec uc)) m' ∧
      Frame (SegW L b) m m' ∧ Cells16 L m' b (shifted f top (n - 1)) := by
  have h1 := shift_move S.D hb (by omega) ht htop h
  refine ⟨_, ?_, seg_frame L m b n (f (n - 1)) (by omega), h1⟩
  have r1 : Cell L m (b + (n - 1)) (f (n - 1)) := by
    have := h (n - 1) (by omega)
    rwa [shifted_read f top n (by omega)] at this
  have s1 : Steps E 1 (b3208 L x (n32 n) (n32 b) (Bits.ofBitVec uc)) m
      (b3210 L x (n32 b) (Bits.ofBitVec uc) (n32 n)) m := by
    refine Steps.one ?_
    unfold b3208; dsimp only [step, step1]; unfold bb3208
    have c : Bits.ult (Bits.ofBitVec (0 : BitVec 32)) (n32 n) = Bits.ofBool true := by
      rw [show (Bits.ofBitVec (0 : BitVec 32)) = n32 0 from rfl,
        ult_n32 _ _ (by omega) (by omega), decide_eq_true hn]
    simp only [run_bind, c, Bits.run_branch, ↓reduceIte, run_pure, ok_bind]
    rfl
  refine Steps.trans s1 (Steps.one ?_)
  unfold b3210; dsimp only [step, step1]; unfold bb3210
  have z : ∀ m' : Mem, (add false false (n32 b) (n32 n)).run m' = .ok (n32 (b + n), m') :=
    fun m' => add_n32 b n m' (by omega) false
  have sb : ∀ m' : Mem, (sub false false (n32 (b + n)) (n32 1)).run m' =
      .ok (n32 (b + (n - 1)), m') := fun m' => by
    rw [sub_n32 (b + n) 1 m' (by omega) (by omega) false, show b + n - 1 = b + (n - 1) by omega]
  have dec : ∀ m' : Mem, (add false false (n32 n) (Bits.ofBitVec (BitVec.ofInt 32 (-1)))).run m' =
      .ok (n32 (n - 1), m') := fun m' => add_neg_one n m' hn (by omega) false
  have p0 : b + n < 4096 := by omega
  have p1 : b + (n - 1) < 4096 := by omega
  rw [show (Bits.ofBitVec (1 : BitVec 32)) = n32 1 from rfl]
  simp only [run_bind, S.gMtfa, z, sb, index_zext (b + n) (by omega),
    index_zext (b + (n - 1)) (by omega), S.gCell _ p1, S.ldByte r1, S.gCell _ p0, S.stByte p0,
    dec, run_pure, ok_bind]
  rfl

theorem fast_loop1 {b top : Nat} {f : Nat → BitVec 8} {uc : BitVec 8} (hb : b + 16 ≤ 4096)
    (htop : top < 16) :
    ∀ (n : Nat) (m : Mem), DS L m → n ≤ top → Cells16 L m b (shifted f top n) →
    ∃ m', Steps E (2 * n + 1) (b3208 L x (n32 n) (n32 b) (Bits.ofBitVec uc)) m
        (b3222 L x (n32 b) (Bits.ofBitVec uc)) m' ∧
      Frame (SegW L b) m m' ∧ Cells16 L m' b (shifted f top 0) := by
  intro n
  induction n with
  | zero =>
    intro m _ _ h
    refine ⟨m, Steps.one ?_, Frame.refl _ _, h⟩
    unfold b3208; dsimp only [step, step1]; unfold bb3208
    have c : Bits.ult (Bits.ofBitVec (0 : BitVec 32)) (n32 0) = Bits.ofBool false := by
      rw [show (Bits.ofBitVec (0 : BitVec 32)) = n32 0 from rfl,
        ult_n32 _ _ (by omega) (by omega)]
      rfl
    simp only [run_bind, c, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure, ok_bind]
    rfl
  | succ n ih =>
    intro m S hn h
    obtain ⟨m1, s1, F1, h1⟩ := fast1 (E := E) (x := x) (uc := uc) S hb (by omega) hn htop h
    rw [Nat.add_sub_cancel] at s1 h1
    obtain ⟨m', s2, F2, h2⟩ := ih m1 (S.frame F1) (by omega) h1
    exact ⟨m', (s1.trans s2).mono (by omega), F1.trans F2, h2⟩

theorem fast_loop4 {b top : Nat} {f : Nat → BitVec 8} {uc : BitVec 8} (hb : b + 16 ≤ 4096)
    (htop : top < 16) (n : Nat) (m : Mem) (S : DS L m) (hn : n ≤ top)
    (h : Cells16 L m b (shifted f top n)) :
    ∃ m', Steps E (2 * n + 2) (b3167 L x (n32 n) (n32 b) (Bits.ofBitVec uc)) m
        (b3222 L x (n32 b) (Bits.ofBitVec uc)) m' ∧
      Frame (SegW L b) m m' ∧ Cells16 L m' b (shifted f top 0) := by
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    by_cases c : 3 < n
    · obtain ⟨m1, s1, F1, h1⟩ := fast4 (E := E) (x := x) (uc := uc) S hb c hn htop h
      obtain ⟨m', s2, F2, h2⟩ := ih (n - 4) (by omega) m1 (S.frame F1) (by omega) h1
      exact ⟨m', (s1.trans s2).mono (by omega), F1.trans F2, h2⟩
    · have s1 : Steps E 1 (b3167 L x (n32 n) (n32 b) (Bits.ofBitVec uc)) m
          (b3208 L x (n32 n) (n32 b) (Bits.ofBitVec uc)) m := by
        refine Steps.one ?_
        unfold b3167; dsimp only [step, step1]; unfold bb3167
        have c' : Bits.ult (Bits.ofBitVec (3 : BitVec 32)) (n32 n) = Bits.ofBool false := by
          rw [show (Bits.ofBitVec (3 : BitVec 32)) = n32 3 from rfl,
            ult_n32 _ _ (by omega) (by omega), decide_eq_false c]
        simp only [run_bind, c', Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure,
          ok_bind]
        rfl
      obtain ⟨m', s2, F2, h2⟩ := fast_loop1 (E := E) (x := x) (uc := uc) hb htop n m S hn h
      exact ⟨m', (s1.trans s2).mono (by omega), F2, h2⟩

/-- **The fast case**: entry `nn` of segment 0 goes to its front. -/
theorem fast_case {m : Mem} {b nn : Nat} {f : Nat → BitVec 8} (S : DS L m) (hb : b + 16 ≤ 4096)
    (hnn : nn < 16) (hbase : BaseAt L m 0 b) (h : Cells16 L m b f) :
    ∃ m', Steps E 40 (b3158 L x (n32 nn)) m (b3333 L x (Bits.ofBitVec (f nn))) m' ∧
      Frame (SegW L b) m m' ∧
      Cells16 L m' b (fun j => if j = 0 then f nn else shifted f nn 0 j) := by
  have r0 : Cell L m (b + nn) (f nn) := h nn hnn
  have s1 : Steps E 1 (b3158 L x (n32 nn)) m
      (b3167 L x (n32 nn) (n32 b) (Bits.ofBitVec (f nn))) m := by
    refine Steps.one ?_
    unfold b3158; dsimp only [step, step1]; unfold bb3158
    have z : ∀ m' : Mem, (add false false (n32 b) (n32 nn)).run m' = .ok (n32 (b + nn), m') :=
      fun m' => add_n32 b nn m' (by omega) false
    have p0 : b + nn < 4096 := by omega
    simp only [run_bind, S.gBase, S.gEntry0, S.ldBase0 hbase, S.gMtfa, z,
      index_zext (b + nn) (by omega), S.gCell _ p0, S.ldCell r0, run_pure, ok_bind]
    rfl
  obtain ⟨m', s2, F, h2⟩ := fast_loop4 (E := E) (x := x) (f := f) (uc := f nn) hb hnn nn m S
    (le_refl _) (fun j hj => by rw [shifted_top]; exact h j hj)
  have S' := S.frame F
  have p : b < 4096 := by omega
  have s3 : Steps E 1 (b3222 L x (n32 b) (Bits.ofBitVec (f nn))) m'
      (b3333 L x (Bits.ofBitVec (f nn))) (putCell L m' b (f nn)) := by
    refine Steps.one ?_
    unfold b3222; dsimp only [step, step1]; unfold bb3222
    simp only [run_bind, S'.gMtfa, index_n32 b (by omega), S'.gCell _ p, S'.stCell p, run_pure,
      ok_bind]
    rfl
  refine ⟨_, ((s1.trans s2).trans s3).mono (by omega),
    F.trans (seg_frame L m' b 0 (f nn) (by omega)), fun j hj => ?_⟩
  by_cases e : j = 0
  · subst e
    exact cell_new S'.D p
  · simp only [if_neg e]
    exact cell_keep (h2 j hj) (by omega)

end

end Sym

end Bzip2.Bridge.Fn.BZ2_decompress
