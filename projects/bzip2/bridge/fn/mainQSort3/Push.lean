import fn.mainQSort3.Part

/-!
# `mainQSort3`: the three ranges, and the stack (`blocksort.c:691-715`)

What an iteration that partitions does after the partition with the local arrays, in the memory
`mm (stk E m S) L q B`:

* `At S k j R`: word `j` of the arrays `k`, `k + 1` and `k + 2` holds the range `R`; `St S st`: the
  stack arrays (`stackLo`, `stackHi`, `stackD`, 0 to 2) hold the ranges `st`; `Nx S t`: the arrays
  `nextLo`, `nextHi` and `nextD` (3 to 5) hold the three ranges `t`;
* `next_run`: from `bb232`, the three ranges are stored and sorted (`blocksort.c:699-708`), as
  `parts` and `sort3` say, to `bb343`;
* `push_run`: the three pushes (`blocksort.c:713-715`; `bb343`);
* `again_run`: the push of the whole range one byte deeper (`blocksort.c:692`; `bb168`).
-/

namespace Bzip2.Bridge.Fn.mainQSort3

open Bzip2.Bridge
open Bzip2.Bridge.Fn.mainGtU (toInt_ofNat32 toInt_ofInt32)
open Bzip2.Bridge.Fn.mainSimpleSort (Lay mm toInt_sext run_add_int run_sub_int run_add_nat)

/-- Word `j` of the arrays `k`, `k + 1` and `k + 2` is the range `R`. -/
structure At (S : Loc) (k j : Nat) (R : Range) : Prop where
  lo : S k j = some (BitVec.ofInt 32 R.1)
  hi : S (k + 1) j = some (BitVec.ofInt 32 R.2.1)
  d : S (k + 2) j = some (BitVec.ofNat 32 R.2.2)

/-- The stack arrays hold the ranges `st`, from the bottom. -/
def St (S : Loc) (st : Array Range) : Prop := ∀ j < st.size, At S 0 j st[j]!

/-- The bounds that keep the arithmetic on a range in `Int32`. -/
structure Small (R : Range) : Prop where
  lo0 : 0 ≤ R.1
  lo1 : R.1 ≤ 2 ^ 30
  hi0 : -1 ≤ R.2.1
  hi1 : R.2.1 < 2 ^ 30

/-- `nextLo`, `nextHi` and `nextD` hold the three ranges `t`. -/
structure Nx (S : Loc) (t : Range × Range × Range) : Prop where
  a : At S 3 0 t.1
  b : At S 3 1 t.2.1
  c : At S 3 2 t.2.2
  sa : Small t.1
  sb : Small t.2.1
  sc : Small t.2.2

/-- The stack arrays are the same in `S'`. -/
def SameSt (S S' : Loc) : Prop := ∀ k < 3, S' k = S k

theorem St.same {S S' : Loc} {st : Array Range} (h : St S st) (hs : SameSt S S') : St S' st := by
  intro j hj
  obtain ⟨h1, h2, h3⟩ := h j hj
  exact ⟨by rw [hs 0 (by omega)]; exact h1, by rw [hs 1 (by omega)]; exact h2,
    by rw [hs 2 (by omega)]; exact h3⟩

theorem St.pop {S : Loc} {st : Array Range} {R : Range} (h : St S (st.push R)) :
    St S st ∧ At S 0 st.size R := by
  constructor
  · intro j hj
    have := h j (by simp; omega)
    rwa [get!_push, ite_neg (by omega)] at this
  · have := h st.size (by simp)
    rwa [get!_push, ite_pos rfl] at this

/-- A push: the three stores of `mpush` (`blocksort.c:596-599`). -/
def Loc.push (S : Loc) (sp : Nat) (R : Range) : Loc :=
  ((S.upd 0 sp (BitVec.ofInt 32 R.1)).upd 1 sp (BitVec.ofInt 32 R.2.1)).upd 2 sp
    (BitVec.ofNat 32 R.2.2)

theorem St.push {S : Loc} {st : Array Range} (h : St S st) (R : Range) :
    St (S.push st.size R) (st.push R) := by
  intro j hj
  rw [Array.size_push] at hj
  rw [get!_push]
  by_cases e : j = st.size
  · rw [ite_pos e, e]
    constructor <;> simp [Loc.push, Loc.upd, upd]
  · rw [ite_neg e]
    obtain ⟨h1, h2, h3⟩ := h j (by omega)
    constructor
    · simpa [Loc.push, Loc.upd, upd, e] using h1
    · simpa [Loc.push, Loc.upd, upd, e] using h2
    · simpa [Loc.push, Loc.upd, upd, e] using h3

/-- `x - 1`, as `sub nsw`. -/
theorem run_sub_one (x : Int) (M : Mem) (h0 : -2 ^ 31 ≤ x - 1) (h1 : x < 2 ^ 31) :
    (sub true false (Bits.ofBitVec (BitVec.ofInt 32 x)) (Bits.ofBitVec (1 : BitVec 32))).run M =
      .ok (Bits.ofBitVec (BitVec.ofInt 32 (x - 1)), M) :=
  run_sub_int x 1 M (by omega) h1 (by omega) (by omega) h0 (by omega)

/-- `x + 1`, for a natural number. -/
theorem run_add_one (x : Nat) (M : Mem) (h : x + 1 < 2 ^ 31) :
    (add true false (Bits.ofBitVec (BitVec.ofNat 32 x)) (Bits.ofBitVec (1 : BitVec 32))).run M =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (x + 1)), M) :=
  run_add_nat x 1 M h

/-! ## The labels, with the arrays where the entry block puts them -/

/-- The registers of an iteration, in a run from `m`. -/
def regs (m : Mem) (L : Lay) (n sp : Nat) (lo hi : Int) (d : Nat) : Regs :=
  { L := L, n := n,
    i0 := .mem (m.size + 0) 0, i1 := .mem (m.size + 1) 0, i2 := .mem (m.size + 2) 0,
    i3 := .mem (m.size + 3) 0, i4 := .mem (m.size + 4) 0, i5 := .mem (m.size + 5) 0,
    sp := BitVec.ofNat 32 sp, lo := lo, hi := hi, d := d }

/-- The loop head (`blocksort.c:644`), with `sp` ranges pending. -/
def head (m : Mem) (L : Lay) (n sp : Nat) : Label :=
  .bb33 (BitVec.ofNat 32 sp) (.mem L.kp L.op) (.mem L.kb L.ob) (.mem L.kq L.oq)
    (BitVec.ofNat 32 n) (.mem L.kd L.od) (.mem (m.size + 0) 0) (.mem (m.size + 1) 0)
    (.mem (m.size + 2) 0) (.mem (m.size + 3) 0) (.mem (m.size + 4) 0) (.mem (m.size + 5) 0)

/-- A block of the sort of the three ranges (`blocksort.c:706-713`), `K` being its label. -/
abbrev onNext (m : Mem) (L : Lay) (n sp : Nat)
    (K : Ptr → Ptr → Ptr → Bits 32 → Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → Bits 32 →
      Label) : Label :=
  K (.mem L.kp L.op) (.mem L.kb L.ob) (.mem L.kq L.oq)
    (BitVec.ofNat 32 n) (.mem L.kd L.od) (.mem (m.size + 0) 0) (.mem (m.size + 1) 0)
    (.mem (m.size + 2) 0) (.mem (m.size + 3) 0) (.mem (m.size + 4) 0) (.mem (m.size + 5) 0)
    (BitVec.ofNat 32 sp)

section
variable {E : Env} {m : Mem} {L : Lay} {n : Nat} {q : Array Nat} {B : Int}

/-- The three ranges are stored (`blocksort.c:702-704`), and the first two compared (`706`). -/
theorem store3_run (o : Own m L) {sp : Nat} {lo hi : Int} {d : Nat} (S : Loc) (r : PState)
    (h0 : 0 ≤ lo) (hlh : lo ≤ hi) (h30 : hi < 2 ^ 30) (hd : d ≤ 15)
    (i1 : lo ≤ r.2.2.1) (i2 : r.2.2.1 ≤ r.2.1)
    (i3 : r.2.1 = r.2.2.2.1 + 1) (i4 : r.2.2.2.1 ≤ r.2.2.2.2) (i5 : r.2.2.2.2 ≤ hi) :
    ∃ S', Nx S' (parts lo hi d r) ∧ SameSt S S' ∧
      ∀ fuel, (Step.run (step E) (fuel + 1)
          (lab232 (regs m L n sp lo hi d) r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2)).run
          (mm (stk E m S) L q B) =
        (Step.run (step E) fuel
          (if dist (parts lo hi d r).1 < dist (parts lo hi d r).2.1 then onNext m L n sp .bb262
            else onNext m L n sp .bb281)).run (mm (stk E m S') L q B) := by
  obtain ⟨q', unLo, ltLo, unHi, gtHi⟩ := r
  dsimp only at i1 i2 i3 i4 i5
  have e1 := fun M => run_add_int lo unLo M (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have e2 := fun M => run_sub_int (lo + unLo) ltLo M (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have e3 := fun M => run_sub_one (lo + unLo - ltLo) M (by omega) (by omega)
  have e4 := fun M => run_sub_int gtHi unHi M (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have e5 := fun M => run_sub_int hi (gtHi - unHi) M (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have e6 := fun M => run_inc (hi - (gtHi - unHi)) M (by omega) (by omega)
  have e7 := fun M => run_inc (lo + unLo - ltLo - 1) M (by omega) (by omega)
  have e8 := fun M => run_sub_one (hi - (gtHi - unHi) + 1) M (by omega) (by omega)
  have e9 := fun M => run_add_one d M (by omega)
  have g3 := fun S : Loc => gep_0 (E := E) (S := S) (q := q) (B := B) o 3 (by omega)
  have g4 := fun S : Loc => gep_0 (E := E) (S := S) (q := q) (B := B) o 4 (by omega)
  have g5 := fun S : Loc => gep_0 (E := E) (S := S) (q := q) (B := B) o 5 (by omega)
  have g3' := fun S : Loc => gep_4 (E := E) (S := S) (q := q) (B := B) o 3 (by omega)
  have g4' := fun S : Loc => gep_4 (E := E) (S := S) (q := q) (B := B) o 4 (by omega)
  have g5' := fun S : Loc => gep_4 (E := E) (S := S) (q := q) (B := B) o 5 (by omega)
  have g3'' := fun S : Loc => gep_8 (E := E) (S := S) (q := q) (B := B) o 3 (by omega)
  have g4'' := fun S : Loc => gep_8 (E := E) (S := S) (q := q) (B := B) o 4 (by omega)
  have g5'' := fun S : Loc => gep_8 (E := E) (S := S) (q := q) (B := B) o 5 (by omega)
  have s := fun (S : Loc) (k j : Nat) (hk : k < 6) (hj : j < len k) (v : BitVec 32) =>
    store_s (E := E) (S := S) (q := q) (B := B) o k j hk hj v
  have s30 := fun S v => s S 3 0 (by decide) (by decide) v
  have s40 := fun S v => s S 4 0 (by decide) (by decide) v
  have s50 := fun S v => s S 5 0 (by decide) (by decide) v
  have s31 := fun S v => s S 3 1 (by decide) (by decide) v
  have s41 := fun S v => s S 4 1 (by decide) (by decide) v
  have s51 := fun S v => s S 5 1 (by decide) (by decide) v
  have s32 := fun S v => s S 3 2 (by decide) (by decide) v
  have s42 := fun S v => s S 4 2 (by decide) (by decide) v
  have s52 := fun S v => s S 5 2 (by decide) (by decide) v
  obtain ⟨S', hS'⟩ : ∃ S' : Loc, S' = ((((((((S.upd 3 0 (BitVec.ofInt 32 lo)).upd 4 0
      (BitVec.ofInt 32 (lo + unLo - ltLo - 1))).upd 5 0 (BitVec.ofNat 32 d)).upd 3 1
      (BitVec.ofInt 32 (hi - (gtHi - unHi) + 1))).upd 4 1 (BitVec.ofInt 32 hi)).upd 5 1
      (BitVec.ofNat 32 d)).upd 3 2 (BitVec.ofInt 32 (lo + unLo - ltLo - 1 + 1))).upd 4 2
      (BitVec.ofInt 32 (hi - (gtHi - unHi) + 1 - 1))).upd 5 2 (BitVec.ofNat 32 (d + 1)) := ⟨_, rfl⟩
  have hN : Nx S' (parts lo hi d (q', unLo, ltLo, unHi, gtHi)) := by
    subst hS'
    unfold parts
    refine ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_⟩ <;> constructor <;>
      dsimp only <;> omega
  refine ⟨S', hN, fun k hk => ?_, fun fuel => ?_⟩
  · subst hS'
    interval_cases k <;> rfl
  · obtain ⟨⟨a1, a2, -⟩, ⟨b1, b2, -⟩, -, ⟨sa1, sa2, sa3, sa4⟩, ⟨sb1, sb2, sb3, sb4⟩, -⟩ := hN
    have l1 := load_s (E := E) (q := q) (B := B) o 4 0 (by decide) (by decide) a2
    have l2 := load_s (E := E) (q := q) (B := B) o 3 0 (by decide) (by decide) a1
    have l3 := load_s (E := E) (q := q) (B := B) o 4 1 (by decide) (by decide) b2
    have l4 := load_s (E := E) (q := q) (B := B) o 3 1 (by decide) (by decide) b1
    generalize parts lo hi d (q', unLo, ltLo, unHi, gtHi) = t at *
    have d1 := fun M => run_sub_int t.1.2.1 t.1.1 M (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have d2 := fun M => run_sub_int t.2.1.2.1 t.2.1.1 M (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have c := slt_int (t.1.2.1 - t.1.1) (t.2.1.2.1 - t.2.1.1) (by omega) (by omega) (by omega)
      (by omega)
    simp only [run_step_succ, lab232, regs, step, bb232, run_bind, e1, e2, e3, e4, e5, e6, e7, e8,
      e9, g3, g4, g5, g3', g4', g5', g3'', g4'', g5'', s30, s40, s50, s31, s41, s51, s32, s42, s52]
    rw [← hS']
    simp only [g3, g3', g4', l1, l2, l3, l4, d1, d2, bits_simp, Bits.run_branch, c]
    unfold dist
    by_cases hc : t.1.2.1 - t.1.1 < t.2.1.2.1 - t.2.1.1
    · simp only [hc, decide_true, ↓reduceIte, run_pure]
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]

/-- The words of an exchange of the ranges `j` and `j + 1` (`mnextswap`, `blocksort.c:609-613`),
`x` and `y` before it: the three pairs of stores, in the order of the code. -/
def exLo (S : Loc) (j : Nat) (x y : Range) : Loc :=
  (S.upd 3 j (BitVec.ofInt 32 y.1)).upd 3 (j + 1) (BitVec.ofInt 32 x.1)

/-- As `exLo`, with `nextHi`. -/
def exHi (S : Loc) (j : Nat) (x y : Range) : Loc :=
  ((exLo S j x y).upd 4 j (BitVec.ofInt 32 y.2.1)).upd 4 (j + 1) (BitVec.ofInt 32 x.2.1)

/-- As `exHi`, with `nextD`: the exchange. -/
def exD (S : Loc) (j : Nat) (x y : Range) : Loc :=
  ((exHi S j x y).upd 5 j (BitVec.ofNat 32 y.2.2)).upd 5 (j + 1) (BitVec.ofNat 32 x.2.2)

theorem exD_same (S : Loc) (j : Nat) (x y : Range) : SameSt S (exD S j x y) := by
  intro k hk
  interval_cases k <;> rfl

theorem Nx.ex01 {S : Loc} {x y z : Range} (h : Nx S (x, y, z)) : Nx (exD S 0 x y) (y, x, z) :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨h.c.lo, h.c.hi, h.c.d⟩, h.sb, h.sa, h.sc⟩

theorem Nx.ex12 {S : Loc} {x y z : Range} (h : Nx S (x, y, z)) : Nx (exD S 1 y z) (x, z, y) :=
  ⟨⟨h.a.lo, h.a.hi, h.a.d⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, h.sa, h.sc, h.sb⟩

/-- The accesses of the three exchanges, for any contents of the arrays. -/
theorem ex_ops (o : Own m L) (S : Loc) :
    (∀ k < 6, (gep (.mem (m.size + k) 0) []).run (mm (stk E m S) L q B) =
      .ok (.mem (m.size + k) (((0 : Nat) : Int) * 4), mm (stk E m S) L q B)) ∧
    (∀ k < 6, (gep (.mem (m.size + k) 0) [4]).run (mm (stk E m S) L q B) =
      .ok (.mem (m.size + k) (((1 : Nat) : Int) * 4), mm (stk E m S) L q B)) ∧
    (∀ k < 6, (gep (.mem (m.size + k) 0) [8]).run (mm (stk E m S) L q B) =
      .ok (.mem (m.size + k) (((2 : Nat) : Int) * 4), mm (stk E m S) L q B)) ∧
    (∀ k < 6, ∀ j : Nat, j < 3 → ∀ v,
      (store (Bits.ofBitVec v) (.mem (m.size + k) ((j : Int) * 4)) 4).run (mm (stk E m S) L q B) =
        .ok ((), mm (stk E m (S.upd k j v)) L q B)) ∧
    (∀ k < 6, ∀ j : Nat, j < 3 → ∀ v, S k j = some v →
      (load 32 (.mem (m.size + k) ((j : Int) * 4)) 4).run (mm (stk E m S) L q B) =
        .ok (Bits.ofBitVec v, mm (stk E m S) L q B)) :=
  ⟨fun k hk => gep_0 o k hk, fun k hk => gep_4 o k hk, fun k hk => gep_8 o k hk,
    fun k hk j hj v => store_s o k j hk (by unfold len; split_ifs <;> omega) v,
    fun k hk j hj _ hv => load_s o k j hk (by unfold len; split_ifs <;> omega) hv⟩

/-- `mnextswap(0,1)` of `blocksort.c:706` (`bb262`). -/
theorem swap262_run (o : Own m L) {sp : Nat} {S : Loc} {x y z : Range} (h : Nx S (x, y, z))
    (fuel : Nat) :
    (Step.run (step E) (fuel + 1) (onNext m L n sp .bb262)).run (mm (stk E m S) L q B) =
      (Step.run (step E) fuel (onNext m L n sp .bb281)).run
        (mm (stk E m (exD S 0 x y)) L q B) := by
  have w := fun S => ex_ops (E := E) (q := q) (B := B) o S
  simp only [run_step_succ, step, bb262, run_bind, run_pure,
    (w _).1 3 (by decide), (w _).2.1 3 (by decide), (w _).1 4 (by decide),
    (w S).2.2.2.2 3 (by decide) 0 (by decide) _ h.a.lo,
    (w S).2.2.2.2 3 (by decide) 1 (by decide) _ h.b.lo,
    (w _).2.2.2.1 3 (by decide) 0 (by decide), (w _).2.2.2.1 3 (by decide) 1 (by decide)]
  rw [show (S.upd 3 0 (BitVec.ofInt 32 (x, y, z).2.1.1)).upd 3 1
    (BitVec.ofInt 32 (x, y, z).1.1) = exLo S 0 x y from rfl]
  simp only [(w (exLo S 0 x y)).2.2.2.2 4 (by decide) 0 (by decide) _ h.a.hi,
    (w (exLo S 0 x y)).2.2.2.2 4 (by decide) 1 (by decide) _ h.b.hi,
    (w _).1 4 (by decide), (w _).2.1 4 (by decide), (w _).1 5 (by decide),
    (w _).2.2.2.1 4 (by decide) 0 (by decide), (w _).2.2.2.1 4 (by decide) 1 (by decide)]
  rw [show ((exLo S 0 x y).upd 4 0 (BitVec.ofInt 32 (x, y, z).2.1.2.1)).upd 4 1
    (BitVec.ofInt 32 (x, y, z).1.2.1) = exHi S 0 x y from rfl]
  simp only [(w (exHi S 0 x y)).2.2.2.2 5 (by decide) 0 (by decide) _ h.a.d,
    (w (exHi S 0 x y)).2.2.2.2 5 (by decide) 1 (by decide) _ h.b.d,
    (w _).1 5 (by decide), (w _).2.1 5 (by decide),
    (w _).2.2.2.1 5 (by decide) 0 (by decide), (w _).2.2.2.1 5 (by decide) 1 (by decide)]
  rfl

/-- `mnextswap(1,2)` of `blocksort.c:707` (`bb293`). -/
theorem swap293_run (o : Own m L) {sp : Nat} {S : Loc} {x y z : Range} (h : Nx S (x, y, z))
    (fuel : Nat) :
    (Step.run (step E) (fuel + 1) (onNext m L n sp .bb293)).run (mm (stk E m S) L q B) =
      (Step.run (step E) fuel (onNext m L n sp .bb312)).run
        (mm (stk E m (exD S 1 y z)) L q B) := by
  have w := fun S => ex_ops (E := E) (q := q) (B := B) o S
  simp only [run_step_succ, step, bb293, run_bind, run_pure,
    (w _).2.1 3 (by decide), (w _).2.2.1 3 (by decide), (w _).2.1 4 (by decide),
    (w S).2.2.2.2 3 (by decide) 1 (by decide) _ h.b.lo,
    (w S).2.2.2.2 3 (by decide) 2 (by decide) _ h.c.lo,
    (w _).2.2.2.1 3 (by decide) 1 (by decide), (w _).2.2.2.1 3 (by decide) 2 (by decide)]
  rw [show (S.upd 3 1 (BitVec.ofInt 32 (x, y, z).2.2.1)).upd 3 2
    (BitVec.ofInt 32 (x, y, z).2.1.1) = exLo S 1 y z from rfl]
  simp only [(w (exLo S 1 y z)).2.2.2.2 4 (by decide) 1 (by decide) _ h.b.hi,
    (w (exLo S 1 y z)).2.2.2.2 4 (by decide) 2 (by decide) _ h.c.hi,
    (w _).2.1 4 (by decide), (w _).2.2.1 4 (by decide), (w _).2.1 5 (by decide),
    (w _).2.2.2.1 4 (by decide) 1 (by decide), (w _).2.2.2.1 4 (by decide) 2 (by decide)]
  rw [show ((exLo S 1 y z).upd 4 1 (BitVec.ofInt 32 (x, y, z).2.2.2.1)).upd 4 2
    (BitVec.ofInt 32 (x, y, z).2.1.2.1) = exHi S 1 y z from rfl]
  simp only [(w (exHi S 1 y z)).2.2.2.2 5 (by decide) 1 (by decide) _ h.b.d,
    (w (exHi S 1 y z)).2.2.2.2 5 (by decide) 2 (by decide) _ h.c.d,
    (w _).2.1 5 (by decide), (w _).2.2.1 5 (by decide),
    (w _).2.2.2.1 5 (by decide) 1 (by decide), (w _).2.2.2.1 5 (by decide) 2 (by decide)]
  rfl

/-- `mnextswap(0,1)` of `blocksort.c:708` (`bb324`). -/
theorem swap324_run (o : Own m L) {sp : Nat} {S : Loc} {x y z : Range} (h : Nx S (x, y, z))
    (fuel : Nat) :
    (Step.run (step E) (fuel + 1) (onNext m L n sp .bb324)).run (mm (stk E m S) L q B) =
      (Step.run (step E) fuel (onNext m L n sp .bb343)).run
        (mm (stk E m (exD S 0 x y)) L q B) := by
  have w := fun S => ex_ops (E := E) (q := q) (B := B) o S
  simp only [run_step_succ, step, bb324, run_bind, run_pure,
    (w _).1 3 (by decide), (w _).2.1 3 (by decide), (w _).1 4 (by decide),
    (w S).2.2.2.2 3 (by decide) 0 (by decide) _ h.a.lo,
    (w S).2.2.2.2 3 (by decide) 1 (by decide) _ h.b.lo,
    (w _).2.2.2.1 3 (by decide) 0 (by decide), (w _).2.2.2.1 3 (by decide) 1 (by decide)]
  rw [show (S.upd 3 0 (BitVec.ofInt 32 (x, y, z).2.1.1)).upd 3 1
    (BitVec.ofInt 32 (x, y, z).1.1) = exLo S 0 x y from rfl]
  simp only [(w (exLo S 0 x y)).2.2.2.2 4 (by decide) 0 (by decide) _ h.a.hi,
    (w (exLo S 0 x y)).2.2.2.2 4 (by decide) 1 (by decide) _ h.b.hi,
    (w _).1 4 (by decide), (w _).2.1 4 (by decide), (w _).1 5 (by decide),
    (w _).2.2.2.1 4 (by decide) 0 (by decide), (w _).2.2.2.1 4 (by decide) 1 (by decide)]
  rw [show ((exLo S 0 x y).upd 4 0 (BitVec.ofInt 32 (x, y, z).2.1.2.1)).upd 4 1
    (BitVec.ofInt 32 (x, y, z).1.2.1) = exHi S 0 x y from rfl]
  simp only [(w (exHi S 0 x y)).2.2.2.2 5 (by decide) 0 (by decide) _ h.a.d,
    (w (exHi S 0 x y)).2.2.2.2 5 (by decide) 1 (by decide) _ h.b.d,
    (w _).1 5 (by decide), (w _).2.1 5 (by decide),
    (w _).2.2.2.1 5 (by decide) 0 (by decide), (w _).2.2.2.1 5 (by decide) 1 (by decide)]
  rfl

/-- The comparison of `blocksort.c:707` (`bb281`). -/
theorem cmp281_run (o : Own m L) {sp : Nat} {S : Loc} {t : Range × Range × Range} (h : Nx S t)
    (fuel : Nat) :
    (Step.run (step E) (fuel + 1) (onNext m L n sp .bb281)).run (mm (stk E m S) L q B) =
      (Step.run (step E) fuel (if dist t.2.1 < dist t.2.2 then onNext m L n sp .bb293
        else onNext m L n sp .bb312)).run (mm (stk E m S) L q B) := by
  have w := ex_ops (E := E) (q := q) (B := B) o S
  obtain ⟨a1, a2, a3, a4⟩ := h.sb
  obtain ⟨b1, b2, b3, b4⟩ := h.sc
  have d1 := fun M => run_sub_int t.2.1.2.1 t.2.1.1 M (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have d2 := fun M => run_sub_int t.2.2.2.1 t.2.2.1 M (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have c := slt_int (t.2.1.2.1 - t.2.1.1) (t.2.2.2.1 - t.2.2.1) (by omega) (by omega) (by omega)
    (by omega)
  unfold dist
  by_cases hc : t.2.1.2.1 - t.2.1.1 < t.2.2.2.1 - t.2.2.1 <;>
  simp only [run_step_succ, step, bb281, run_bind,
    w.2.1 3 (by decide), w.2.1 4 (by decide), w.2.2.1 3 (by decide), w.2.2.1 4 (by decide),
    w.2.2.2.2 3 (by decide) 1 (by decide) _ h.b.lo,
    w.2.2.2.2 3 (by decide) 2 (by decide) _ h.c.lo,
    w.2.2.2.2 4 (by decide) 1 (by decide) _ h.b.hi,
    w.2.2.2.2 4 (by decide) 2 (by decide) _ h.c.hi, d1, d2, bits_simp, Bits.run_branch, c,
    hc, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]

/-- The comparison of `blocksort.c:708` (`bb312`). -/
theorem cmp312_run (o : Own m L) {sp : Nat} {S : Loc} {t : Range × Range × Range} (h : Nx S t)
    (fuel : Nat) :
    (Step.run (step E) (fuel + 1) (onNext m L n sp .bb312)).run (mm (stk E m S) L q B) =
      (Step.run (step E) fuel (if dist t.1 < dist t.2.1 then onNext m L n sp .bb324
        else onNext m L n sp .bb343)).run (mm (stk E m S) L q B) := by
  have w := ex_ops (E := E) (q := q) (B := B) o S
  obtain ⟨a1, a2, a3, a4⟩ := h.sa
  obtain ⟨b1, b2, b3, b4⟩ := h.sb
  have d1 := fun M => run_sub_int t.1.2.1 t.1.1 M (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have d2 := fun M => run_sub_int t.2.1.2.1 t.2.1.1 M (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have c := slt_int (t.1.2.1 - t.1.1) (t.2.1.2.1 - t.2.1.1) (by omega) (by omega) (by omega)
    (by omega)
  unfold dist
  by_cases hc : t.1.2.1 - t.1.1 < t.2.1.2.1 - t.2.1.1 <;>
  simp only [run_step_succ, step, bb312, run_bind,
    w.1 3 (by decide), w.1 4 (by decide), w.2.1 3 (by decide), w.2.1 4 (by decide),
    w.2.2.2.2 3 (by decide) 0 (by decide) _ h.a.lo,
    w.2.2.2.2 3 (by decide) 1 (by decide) _ h.b.lo,
    w.2.2.2.2 4 (by decide) 0 (by decide) _ h.a.hi,
    w.2.2.2.2 4 (by decide) 1 (by decide) _ h.b.hi, d1, d2, bits_simp, Bits.run_branch, c,
    hc, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]

/-- **The three ranges of a split** (`blocksort.c:699-708`): stored and sorted, as `parts` and
`sort3` say, from `bb232` to `bb343`. -/
theorem next_run (o : Own m L) {sp : Nat} {lo hi : Int} {d : Nat} (S : Loc) (r : PState)
    (h0 : 0 ≤ lo) (hlh : lo ≤ hi) (h30 : hi < 2 ^ 30) (hd : d ≤ 15) (i1 : lo ≤ r.2.2.1)
    (i2 : r.2.2.1 ≤ r.2.1) (i3 : r.2.1 = r.2.2.2.1 + 1) (i4 : r.2.2.2.1 ≤ r.2.2.2.2)
    (i5 : r.2.2.2.2 ≤ hi) :
    ∃ k S', k ≤ 6 ∧ Nx S' (sort3 (parts lo hi d r)) ∧ SameSt S S' ∧
      ∀ fuel, (Step.run (step E) (fuel + k)
          (lab232 (regs m L n sp lo hi d) r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2)).run
          (mm (stk E m S) L q B) =
        (Step.run (step E) fuel (onNext m L n sp .bb343)).run (mm (stk E m S') L q B) := by
  obtain ⟨S1, n1, s1, run1⟩ := store3_run (E := E) (n := n) (q := q) (B := B) o (sp := sp) S r h0
    hlh h30 hd i1 i2 i3 i4 i5
  generalize parts lo hi d r = t at n1 run1 ⊢
  -- `if (mnextsize(0) < mnextsize(1)) mnextswap(0,1);`
  obtain ⟨k2, S2, hk2, n2, s2, run2⟩ : ∃ k S', k ≤ 1 ∧ Nx S' (cmp01 t) ∧ SameSt S1 S' ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (if dist t.1 < dist t.2.1 then onNext m L n sp .bb262
          else onNext m L n sp .bb281)).run (mm (stk E m S1) L q B) =
        (Step.run (step E) fuel (onNext m L n sp .bb281)).run (mm (stk E m S') L q B) := by
    obtain ⟨x, y, z⟩ := t
    unfold cmp01
    by_cases hc : dist x < dist y
    · simp only [hc, ↓reduceIte]
      exact ⟨1, _, le_refl _, n1.ex01, exD_same _ _ _ _, fun fuel => swap262_run o n1 fuel⟩
    · simp only [hc, ↓reduceIte]
      exact ⟨0, S1, by omega, n1, fun _ _ => rfl, fun _ => rfl⟩
  -- `if (mnextsize(1) < mnextsize(2)) mnextswap(1,2);`
  obtain ⟨k3, S3, hk3, n3, s3, run3⟩ : ∃ k S', k ≤ 1 ∧ Nx S' (cmp12 (cmp01 t)) ∧ SameSt S2 S' ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (if dist (cmp01 t).2.1 < dist (cmp01 t).2.2 then
          onNext m L n sp .bb293 else onNext m L n sp .bb312)).run (mm (stk E m S2) L q B) =
        (Step.run (step E) fuel (onNext m L n sp .bb312)).run (mm (stk E m S') L q B) := by
    generalize cmp01 t = t at n2 ⊢
    obtain ⟨x, y, z⟩ := t
    unfold cmp12
    by_cases hc : dist y < dist z
    · simp only [hc, ↓reduceIte]
      exact ⟨1, _, le_refl _, n2.ex12, exD_same _ _ _ _, fun fuel => swap293_run o n2 fuel⟩
    · simp only [hc, ↓reduceIte]
      exact ⟨0, S2, by omega, n2, fun _ _ => rfl, fun _ => rfl⟩
  -- `if (mnextsize(0) < mnextsize(1)) mnextswap(0,1);`
  obtain ⟨k4, S4, hk4, n4, s4, run4⟩ : ∃ k S', k ≤ 1 ∧ Nx S' (sort3 t) ∧ SameSt S3 S' ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (if dist (cmp12 (cmp01 t)).1 <
          dist (cmp12 (cmp01 t)).2.1 then onNext m L n sp .bb324
          else onNext m L n sp .bb343)).run (mm (stk E m S3) L q B) =
        (Step.run (step E) fuel (onNext m L n sp .bb343)).run (mm (stk E m S') L q B) := by
    unfold sort3
    generalize cmp12 (cmp01 t) = t at n3 ⊢
    obtain ⟨x, y, z⟩ := t
    unfold cmp01
    by_cases hc : dist x < dist y
    · simp only [hc, ↓reduceIte]
      exact ⟨1, _, le_refl _, n3.ex01, exD_same _ _ _ _, fun fuel => swap324_run o n3 fuel⟩
    · simp only [hc, ↓reduceIte]
      exact ⟨0, S3, by omega, n3, fun _ _ => rfl, fun _ => rfl⟩
  refine ⟨k4 + 1 + k3 + 1 + k2 + 1, S4, by omega, n4, fun k hk => ?_, fun fuel => ?_⟩
  · rw [s4 k hk, s3 k hk, s2 k hk, s1 k hk]
  · rw [show fuel + (k4 + 1 + k3 + 1 + k2 + 1) = fuel + k4 + 1 + k3 + 1 + k2 + 1 by omega, run1,
      run2, cmp281_run o n2, run3, cmp312_run o n3, run4]

/-- **The three pushes** (`blocksort.c:713-715`): from `bb343` to the loop head. -/
theorem push_run (o : Own m L) {st : Array Range} {S : Loc} {t : Range × Range × Range}
    (h : Nx S t) (hS : St S st) (hs : st.size ≤ 21) :
    ∃ S', St S' (push3 st t) ∧ ∀ fuel,
      (Step.run (step E) (fuel + 1) (onNext m L n st.size .bb343)).run (mm (stk E m S) L q B) =
        (Step.run (step E) fuel (head m L n (push3 st t).size)).run (mm (stk E m S') L q B) := by
  obtain ⟨x, y, z⟩ := t
  have hSt := ((hS.push x).push y).push z
  simp only [Array.size_push] at hSt
  refine ⟨_, hSt, fun fuel => ?_⟩
  have w := fun S => ex_ops (E := E) (q := q) (B := B) o S
  have g := fun (S : Loc) (k j : Nat) (hk : k < 3) (hj : j < 100) =>
    gep_s (E := E) (S := S) (q := q) (B := B) o k j (by omega)
      (by unfold len; rw [ite_pos hk]; omega)
  have s := fun (S : Loc) (k j : Nat) (hk : k < 3) (hj : j < 100) =>
    store_s (E := E) (S := S) (q := q) (B := B) o k j (by omega)
      (by unfold len; rw [ite_pos hk]; omega)
  have x0 := toInt_sext st.size (by omega)
  have x1 := toInt_sext (st.size + 1) (by omega)
  have x2 := toInt_sext (st.size + 1 + 1) (by omega)
  have a0 := fun M => run_add_one st.size M (by omega)
  have a1 := fun M => run_add_one (st.size + 1) M (by omega)
  have a2 := fun M => run_add_one (st.size + 1 + 1) M (by omega)
  -- the loads of a range read what the pushes before them do not change
  have l := fun (P : Loc) (hP : ∀ k, P (k + 3) = S (k + 3)) (i j : Nat) (hj : j < 3) (R : Range)
    (hR : At S 3 j R) (v w' : BitVec 32) =>
      And.intro ((w P).2.2.2.2 3 (by decide) j hj _ (by rw [hP 0]; exact hR.lo))
        (And.intro ((w (P.upd 0 i v)).2.2.2.2 4 (by decide) j hj (BitVec.ofInt 32 R.2.1)
            (show P (1 + 3) j = _ by rw [hP 1]; exact hR.hi))
          ((w ((P.upd 0 i v).upd 1 i w')).2.2.2.2 5 (by decide) j hj (BitVec.ofNat 32 R.2.2)
            (show P (2 + 3) j = _ by rw [hP 2]; exact hR.d)))
  have l1 := l S (fun _ => rfl) st.size 0 (by decide) x h.a (BitVec.ofInt 32 x.1)
    (BitVec.ofInt 32 x.2.1)
  have l2 := l (S.push st.size x) (fun _ => rfl) (st.size + 1) 1 (by decide) y h.b
    (BitVec.ofInt 32 y.1) (BitVec.ofInt 32 y.2.1)
  have l3 := l ((S.push st.size x).push (st.size + 1) y) (fun _ => rfl) (st.size + 1 + 1) 2
    (by decide) z h.c (BitVec.ofInt 32 z.1) (BitVec.ofInt 32 z.2.1)
  simp only [Loc.push] at l1 l2 l3
  simp only [run_step_succ, step, bb343, run_bind, bits_simp, Bits.run_index, x0, x1, x2, a0, a1,
    a2, (w _).1 3 (by decide), (w _).1 4 (by decide), (w _).1 5 (by decide),
    (w _).2.1 3 (by decide), (w _).2.1 4 (by decide), (w _).2.1 5 (by decide),
    (w _).2.2.1 3 (by decide), (w _).2.2.1 4 (by decide), (w _).2.2.1 5 (by decide),
    g _ 0 st.size (by decide) (by omega), g _ 1 st.size (by decide) (by omega),
    g _ 2 st.size (by decide) (by omega), g _ 0 (st.size + 1) (by decide) (by omega),
    g _ 1 (st.size + 1) (by decide) (by omega), g _ 2 (st.size + 1) (by decide) (by omega),
    g _ 0 (st.size + 1 + 1) (by decide) (by omega), g _ 1 (st.size + 1 + 1) (by decide) (by omega),
    g _ 2 (st.size + 1 + 1) (by decide) (by omega),
    s _ 0 st.size (by decide) (by omega), s _ 1 st.size (by decide) (by omega),
    s _ 2 st.size (by decide) (by omega), s _ 0 (st.size + 1) (by decide) (by omega),
    s _ 1 (st.size + 1) (by decide) (by omega), s _ 2 (st.size + 1) (by decide) (by omega),
    s _ 0 (st.size + 1 + 1) (by decide) (by omega), s _ 1 (st.size + 1 + 1) (by decide) (by omega),
    s _ 2 (st.size + 1 + 1) (by decide) (by omega),
    l1, l2, l3, run_pure]
  simp only [push3, Array.size_push, Loc.push, head]

/-- **The range again, one byte deeper** (`blocksort.c:691-694`): from the end of the partition with
`gtHi < ltLo` to the loop head. -/
theorem again_run (o : Own m L) {st : Array Range} {S : Loc} {lo hi : Int} {d : Nat}
    (hS : St S st) (hs : st.size ≤ 21) (hd : d ≤ 15) {unLo ltLo unHi gtHi : Int}
    (h1 : -2 ^ 31 ≤ gtHi) (h2 : gtHi < ltLo) (h3 : ltLo < 2 ^ 31) :
    ∃ S', St S' (st.push (lo, hi, d + 1)) ∧ ∀ fuel,
      (Step.run (step E) (fuel + 2) (lab166 (regs m L n st.size lo hi d) unLo ltLo unHi gtHi)).run
          (mm (stk E m S) L q B) =
        (Step.run (step E) fuel (head m L n (st.push (lo, hi, d + 1)).size)).run
          (mm (stk E m S') L q B) := by
  refine ⟨_, hS.push (lo, hi, d + 1), fun fuel => ?_⟩
  have g := fun (S : Loc) (k j : Nat) (hk : k < 3) (hj : j < 100) =>
    gep_s (E := E) (S := S) (q := q) (B := B) o k j (by omega)
      (by unfold len; rw [ite_pos hk]; omega)
  have s := fun (S : Loc) (k j : Nat) (hk : k < 3) (hj : j < 100) =>
    store_s (E := E) (S := S) (q := q) (B := B) o k j (by omega)
      (by unfold len; rw [ite_pos hk]; omega)
  have x0 := toInt_sext st.size (by omega)
  have a0 := fun M => run_add_one st.size M (by omega)
  have a1 := fun M => run_add_one d M (by omega)
  have c := slt_int gtHi ltLo (by omega) (by omega) (by omega) (by omega)
  rw [decide_eq_true h2] at c
  simp only [run_step_succ, lab166, regs, step, bb166, bb168, run_bind, bits_simp, Bits.run_branch,
    c, ↓reduceIte, run_pure, Bits.run_index, x0, a0, a1,
    g _ 0 st.size (by decide) (by omega), g _ 1 st.size (by decide) (by omega),
    g _ 2 st.size (by decide) (by omega), s _ 0 st.size (by decide) (by omega),
    s _ 1 st.size (by decide) (by omega), s _ 2 st.size (by decide) (by omega), Array.size_push]
  rfl

end

end Bzip2.Bridge.Fn.mainQSort3
