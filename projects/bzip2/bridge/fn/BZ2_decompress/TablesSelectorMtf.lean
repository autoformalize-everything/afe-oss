import fn.BZ2_decompress.TablesStraight

/-!
# Undoing the selectors' move-to-front

`decompress.c:308-320`: the list `pos` of the groups, the loop over the selectors that takes each
one's group and moves it to the front, and the way on to `coding1`. `selectors_done` runs it from
`bb2287` and says that the memory holds `Parser.undoMtf`.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes putBytes_get? writeBytes_size)
open Bzip2.Oracle.Stream.Decompress.Machine (Pc Ret getBits fill)
open Bzip2.Oracle.Stream.Decompress.Parser

namespace SelectorMtf

open Straight (slt_nat)
open Coding2 (n32 sext_index add_one Runs)

/-! ## `undoMtf` as a fold -/

/-- `pos[v - k] = pos[v - k - 1]`. -/
def shiftStep (v : Nat) (p : Array Nat) (k : Nat) : Array Nat := p.set! (v - k) p[v - k - 1]!

/-- One selector: its group, moved to the front of the list. -/
def mtfStep (p : Array Nat × Array Nat) (v : Nat) : Array Nat × Array Nat :=
  (((List.range' 0 v).foldl (shiftStep v) p.1).set! 0 p.1[v]!, p.2.push p.1[v]!)

/-- The list and the selectors after the codes `l`. -/
def mtfRun (n : Nat) (l : List Nat) : Array Nat × Array Nat :=
  l.foldl mtfStep (Array.range n, #[])

theorem undoMtf_eq (n : Nat) (mtf : Array Nat) : undoMtf n mtf = (mtfRun n mtf.toList).2 := by
  have inner : ∀ (v : Nat) (p : Array Nat),
      (forIn (m := Id) [0:v] p fun k r => pure (ForInStep.yield (shiftStep v r k))) =
        pure ((List.range' 0 v).foldl (shiftStep v) p) := by
    intro v p
    rw [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
    simp [Std.Legacy.Range.size]
  have outer : ∀ (l : List Nat) (p : Array Nat × Array Nat),
      (forIn (m := Id) l p fun v s => do
        let pos ← forIn (m := Id) [0:v] s.1 fun k pos =>
          pure (ForInStep.yield (shiftStep v pos k))
        pure (ForInStep.yield (pos.set! 0 s.1[v]!, s.2.push s.1[v]!))) =
        pure (l.foldl mtfStep p) := by
    intro l
    induction l with
    | nil => intro p; rfl
    | cons v l ih =>
      intro p
      rw [List.forIn_cons, inner]
      exact ih (mtfStep p v)
  unfold undoMtf mtfRun
  simp only [← Array.forIn_toList]
  exact congrArg Prod.snd (outer mtf.toList (Array.range n, #[]))

/-! ## The list stays a list of groups -/

theorem set_get (a : Array Nat) (i x k : Nat) (hk : k < a.size) :
    (a.set! i x)[k]! = if i = k then x else a[k]! := by
  have hk' : k < (a.set! i x).size := by simpa using hk
  rw [getElem!_pos (a.set! i x) k hk', getElem!_pos a k hk]
  simp only [Array.set!_eq_setIfInBounds]
  exact Array.getElem_setIfInBounds hk

/-- `p` holds `n` groups below `n`. -/
structure Groups (n : Nat) (p : Array Nat) : Prop where
  size : p.size = n
  lt : ∀ k < n, p[k]! < n

theorem Groups.range (n : Nat) : Groups n (Array.range n) :=
  ⟨by simp, fun k hk => by
    rw [getElem!_pos (Array.range n) k (by simpa using hk)]
    simpa using hk⟩

theorem Groups.set {n p i x} (h : Groups n p) (hx : x < n) : Groups n (p.set! i x) :=
  ⟨by simp [h.size], fun k hk => by
    rw [set_get p i x k (by rw [h.size]; exact hk)]
    split
    · exact hx
    · exact h.lt k hk⟩

theorem Groups.shift {n v p} (h : Groups n p) (hv : v < n) (l : List Nat) :
    Groups n (l.foldl (shiftStep v) p) := by
  induction l generalizing p with
  | nil => exact h
  | cons k l ih => exact ih (h.set (h.lt _ (by omega)))

theorem Groups.step {n v} {p : Array Nat × Array Nat} (h : Groups n p.1) (hv : v < n) :
    Groups n (mtfStep p v).1 :=
  (h.shift hv _).set (h.lt v hv)

theorem mtfRun_spec (n : Nat) (l : List Nat) (hl : ∀ v ∈ l, v < n) :
    Groups n (mtfRun n l).1 ∧ (mtfRun n l).2.size = l.length ∧
      ∀ k < l.length, (mtfRun n l).2[k]! < n := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨Groups.range n, rfl, fun k hk => absurd hk (by simp)⟩
  | append_singleton l v ih =>
    obtain ⟨g, sz, lt⟩ := ih fun w hw => hl w (by simp [hw])
    have hv : v < n := hl v (by simp)
    have e : mtfRun n (l ++ [v]) = mtfStep (mtfRun n l) v := by simp [mtfRun]
    rw [e]
    refine ⟨g.step hv, by simp [mtfStep, sz], fun k hk => ?_⟩
    have hk' : k < l.length + 1 := by simpa using hk
    have hks : k < (mtfStep (mtfRun n l) v).2.size := by simpa [mtfStep, sz] using hk'
    rw [getElem!_pos _ k hks]
    simp only [mtfStep, Array.getElem_push]
    split
    · rename_i c
      have := lt k (by omega)
      rwa [getElem!_pos _ k c] at this
    · exact g.lt v hv

/-! ## The memory of `pos` -/

/-- The first `c` bytes of `pos` hold the list `p`. -/
def PosAt (L : Layout) (m : Mem) (p : Array Nat) (c : Nat) : Prop :=
  ∀ k < c, At m L.pb k [.val (BitVec.ofNat 8 p[k]!)]

theorem PosAt.put {L : Layout} {m p c n} (h : PosAt L m p c) (hr : Reg m L.pb 0 6)
    (hc : c ≤ 6) (hs : p.size = n) (hn : c ≤ n) (w x : Nat) (hw : w < 6) :
    PosAt L (putBytes m L.pb w [.val (BitVec.ofNat 8 x)]) (p.set! w x) c := fun k hk => by
  rw [set_get p w x k (by omega)]
  split
  · rename_i e
    subst e
    exact at_put (hr.sub (o' := w) (n' := 1) (by omega) (by omega)) (le_refl _)
  · refine (h k hk).put ?_
    simp only [Disj, List.length_singleton]
    omega

theorem run_loadByte' {m : Mem} {b o n k : Nat} {z : Int} {c : Byte} (h : Reg m b o n)
    (hz : z = (k : Int)) (hat : At m b k [c]) : (loadByte (.mem b z) 1).run m = .ok (c, m) := by
  obtain ⟨obj, hb, hl, _, _⟩ := h
  obtain ⟨obj', hb', hs, hr⟩ := hat
  rw [hb, Option.some.injEq] at hb'
  subst hb' hz
  have hk : k < obj.bytes.size := by simpa using hs
  have e : obj.bytes[k]! = c := by
    have := hr 0 (by simp)
    rw [getElem!_def]
    simp only [Nat.add_zero] at this
    rw [this]
    rfl
  rw [run_loadByte_raw (run_access hb hl (Int.natCast_nonneg _) (by omega) (by omega))]
  rw [Int.toNat_natCast, e]

theorem run_storeByte' {m : Mem} {b o n k : Nat} {z : Int} (c : Byte) (h : Reg m b o n)
    (hz : z = (k : Int)) (h0 : o ≤ k) (h1 : k + 1 ≤ o + n) :
    (storeByte c (.mem b z) 1).run m = .ok ((), putBytes m b k [c]) := by
  rw [run_storeByte]
  exact run_storeBytes' h hz h0 (by simpa using h1) (by omega)

/-! ## The blocks -/

/-- `for (v = 0; v < nGroups; v++)`: the test. -/
def initHead (L : Layout) (x : Locals) (N : Nat) (w : Bits 8) : Label :=
  .g0 (.bb2291 w L.dp L.pp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N
    x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nGroups x.alphaSize
    x.j (n32 N))

/-- `pos[v] = v`. -/
def initBody (L : Layout) (x : Locals) (N : Nat) (w : Bits 8) : Label :=
  .g0 (.bb2294 L.dp L.pp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N
    x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nGroups x.alphaSize
    x.j (n32 N) w)

/-- `for (i = 0; i < nSelectors; i++)`: the test. -/
def outHead (L : Layout) (x : Locals) (N i : Nat) : Label :=
  .g0 (.bb2300 (n32 i) L.dp L.pp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N
    x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nGroups x.alphaSize
    x.j (n32 N))

/-- `v = s->selectorMtf[i]; tmp = pos[v]`. -/
def outBody (L : Layout) (x : Locals) (N i : Nat) : Label :=
  .g0 (.bb2302 L.dp L.pp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N
    x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nGroups x.alphaSize
    x.j (n32 N) (n32 i))

/-- `while (v > 0)`: the test. -/
def inHead (L : Layout) (x : Locals) (N i : Nat) (tmp : Byte) (w : Bits 8) : Label :=
  .g0 (.bb2310 w L.dp L.pp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N
    x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nGroups x.alphaSize
    x.j (n32 N) (n32 i) tmp)

/-- `pos[v] = pos[v-1]; v--`. -/
def inBody (L : Layout) (x : Locals) (N i : Nat) (tmp : Byte) (w : Bits 8) : Label :=
  .g1 (.bb2313 L.dp L.pp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N
    x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nGroups x.alphaSize
    x.j (n32 N) (n32 i) tmp w)

/-- `pos[0] = tmp; s->selector[i] = tmp; i++`. -/
def outStore (L : Layout) (x : Locals) (N i : Nat) (tmp : Byte) : Label :=
  .g1 (.bb2322 L.dp L.pp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N
    x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nGroups x.alphaSize
    x.j (n32 N) (n32 i) tmp)

/-- `t = 0`, and the test of the loop over the groups (`decompress.c:323`). -/
def afterBlock (L : Layout) (x : Locals) (N i : Nat) : Label :=
  .g1 (.bb2330 x.curr (n32 N) x.nGroups x.alphaSize (Bits.ofBitVec (0 : BitVec 32)) x.j (n32 i)
    L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn x.zvec x.zj
    x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)

/-- A small `UChar` widened. -/
theorem widen (w n : Nat) (h : w < 256) (hn : 8 ≤ n) :
    (BitVec.ofNat 8 w).setWidth n = BitVec.ofNat n w := by
  apply BitVec.eq_of_toNat_eq
  have : 2 ^ 8 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem wide_index (w : Nat) (h : w < 256) (m : Mem) :
    ((Bits.ofBitVec (BitVec.ofNat 8 w)).setWidth 64).index.run m = .ok ((w : Int), m) := by
  have e : (BitVec.ofNat 64 w).toInt = w := by
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
    omega
  rw [Bits.setWidth_ofBitVec, widen w 64 h (by omega), Bits.run_index, e]

/-! ## `pos[v] = v` -/

theorem init_run (E : Env) (L : Layout) (x : Locals) (N n : Nat) (hn : n ≤ 6)
    (hg : x.nGroups = n32 n) : ∀ (d w : Nat) (m : Mem), w + d = n → Reg m L.pb 0 6 →
    PosAt L m (Array.range n) w →
    ∃ m', Frame (Bytes L.pb 0 6) m m' ∧ PosAt L m' (Array.range n) n ∧
      Runs E (2 * d + 1) (initHead L x N (Bits.ofBitVec (BitVec.ofNat 8 w))) m
        (outHead L x N 0) m' := by
  intro d
  induction d with
  | zero =>
    intro w m hw hr hp
    obtain rfl : w = n := by omega
    refine ⟨m, Frame.refl _ _, hp, Runs.one ?_⟩
    have c : (Bits.slt ((Bits.ofBitVec (BitVec.ofNat 8 w)).setWidth 32) x.nGroups) =
        Bits.ofBool false := by
      rw [hg, Bits.setWidth_ofBitVec, widen w 32 (by omega) (by omega), Bits.slt_ofBitVec,
        slt_nat w w (by omega) (by omega), decide_eq_false (by omega)]
    show (bb2291 E _ L.dp L.pp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run m = _
    unfold bb2291
    simp only [run_bind, c, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, ok_bind, run_pure]
    rfl
  | succ d ih =>
    intro w m hw hr hp
    have hw6 : w < 6 := by omega
    have h1 : (step E (initHead L x N (Bits.ofBitVec (BitVec.ofNat 8 w)))).run m =
        .ok (.jump (initBody L x N (Bits.ofBitVec (BitVec.ofNat 8 w))), m) := by
      have c : (Bits.slt ((Bits.ofBitVec (BitVec.ofNat 8 w)).setWidth 32) x.nGroups) =
          Bits.ofBool true := by
        rw [hg, Bits.setWidth_ofBitVec, widen w 32 (by omega) (by omega), Bits.slt_ofBitVec,
          slt_nat w n (by omega) (by omega), decide_eq_true (by omega)]
      show (bb2291 E _ L.dp L.pp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run m = _
      unfold bb2291
      simp only [run_bind, c, Bits.run_branch, ↓reduceIte, ok_bind, run_pure]
      rfl
    set m1 := putBytes m L.pb w [.val (BitVec.ofNat 8 w)] with hm1
    have h2 : (step E (initBody L x N (Bits.ofBitVec (BitVec.ofNat 8 w)))).run m =
        .ok (.jump (initHead L x N (Bits.ofBitVec (BitVec.ofNat 8 (w + 1)))), m1) := by
      have g0 : (gep L.pp [(w : Int)]).run m = .ok (.mem L.pb ((0 : Int) + w), m) :=
        run_gep1 hr w (by omega) (by omega) (by omega) (by omega)
      have s0 : (store (Bits.ofBitVec (BitVec.ofNat 8 w)) (.mem L.pb ((0 : Int) + w)) 1).run m =
          .ok ((), m1) := run_store8 (k := w) hr (by omega) (by omega) (by omega)
      have a0 : (add false false (Bits.ofBitVec (BitVec.ofNat 8 w))
          (Bits.ofBitVec (1 : BitVec 8))).run m1 =
          .ok (Bits.ofBitVec (BitVec.ofNat 8 (w + 1)), m1) := by
        rw [run_add (by simp) (by simp), BitVec.ofNat_add]
        rfl
      show (bb2294 E L.dp L.pp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run m = _
      unfold bb2294
      simp only [run_bind, wide_index w (by omega), g0, s0, a0, ok_bind, run_pure]
      rfl
    have hp1 : PosAt L m1 (Array.range n) (w + 1) := fun k hk => by
      have e : (Array.range n)[k]! = k := by
        rw [getElem!_pos (Array.range n) k (by simp; omega)]
        simp
      rw [e, hm1]
      by_cases c : k = w
      · subst c
        exact at_put (hr.sub (o' := k) (n' := 1) (by omega) (by omega)) (le_refl _)
      · have := hp k (by omega)
        rw [e] at this
        refine this.put ?_
        simp only [Disj, List.length_singleton]
        omega
    obtain ⟨m', F, hp', run⟩ := ih (w + 1) m1 (by omega) (hm1 ▸ hr.put) hp1
    have F1 : Frame (Bytes L.pb 0 6) m m1 := (Frame.refl _ _).put fun j j1 j2 => by
      simp only [List.length_singleton] at j2
      exact ⟨rfl, by omega, by omega⟩
    refine ⟨m', F1.trans F, hp', ?_⟩
    rw [show 2 * (d + 1) + 1 = 1 + (1 + (2 * d + 1)) by omega]
    exact (Runs.one h1).trans ((Runs.one h2).trans run)

/-! ## `while (v > 0)` -/

theorem in_run (E : Env) (L : Layout) (x : Locals) (N i : Nat) (tmp : Byte) (n v : Nat)
    (hn : n ≤ 6) (hv : v < n) : ∀ (w : Nat) (p : Array Nat) (m : Mem), w ≤ v → Groups n p →
    Reg m L.pb 0 6 → PosAt L m p n →
    ∃ m', Frame (Bytes L.pb 0 6) m m' ∧
      PosAt L m' ((List.range' (v - w) w).foldl (shiftStep v) p) n ∧
      Runs E (2 * w + 1) (inHead L x N i tmp (Bits.ofBitVec (BitVec.ofNat 8 w))) m
        (outStore L x N i tmp) m' := by
  intro w
  induction w with
  | zero =>
    intro p m _ _ _ hp
    refine ⟨m, Frame.refl _ _, hp, Runs.one ?_⟩
    show (bb2310 E _ L.dp L.pp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run m = _
    unfold bb2310
    have c : (Bits.slt (Bits.ofBitVec (0 : BitVec 32))
        ((Bits.ofBitVec (BitVec.ofNat 8 0)).setWidth 32)) = Bits.ofBool false := by
      rw [Bits.setWidth_ofBitVec, Bits.slt_ofBitVec]
      rfl
    simp only [run_bind, c, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, ok_bind, run_pure]
    rfl
  | succ w ih =>
    intro p m hwv hg hr hp
    have hw6 : w + 1 < 6 := by omega
    have h1 : (step E (inHead L x N i tmp (Bits.ofBitVec (BitVec.ofNat 8 (w + 1))))).run m =
        .ok (.jump (inBody L x N i tmp (Bits.ofBitVec (BitVec.ofNat 8 (w + 1)))), m) := by
      have c : (Bits.slt (Bits.ofBitVec (0 : BitVec 32))
          ((Bits.ofBitVec (BitVec.ofNat 8 (w + 1))).setWidth 32)) = Bits.ofBool true := by
        rw [Bits.setWidth_ofBitVec, widen (w + 1) 32 (by omega) (by omega), Bits.slt_ofBitVec,
          show (0 : BitVec 32) = BitVec.ofNat 32 0 from rfl,
          slt_nat 0 (w + 1) (by omega) (by omega), decide_eq_true (by omega)]
      show (bb2310 E _ L.dp L.pp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run m = _
      unfold bb2310
      simp only [run_bind, c, Bits.run_branch, ↓reduceIte, ok_bind, run_pure]
      rfl
    obtain ⟨y, hy⟩ : ∃ y, y = p[w]! := ⟨_, rfl⟩
    set m1 := putBytes m L.pb (w + 1) [.val (BitVec.ofNat 8 y)] with hm1
    have h2 : (step E (inBody L x N i tmp (Bits.ofBitVec (BitVec.ofNat 8 (w + 1))))).run m =
        .ok (.jump (inHead L x N i tmp (Bits.ofBitVec (BitVec.ofNat 8 w))), m1) := by
      have s0 : (sub true false ((Bits.ofBitVec (BitVec.ofNat 8 (w + 1))).setWidth 32)
          (Bits.ofBitVec (1 : BitVec 32))).run m = .ok (n32 w, m) := by
        have e : BitVec.ofNat 32 (w + 1) - BitVec.ofNat 32 1 = BitVec.ofNat 32 w := by
          rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
        rw [Bits.setWidth_ofBitVec, widen (w + 1) 32 (by omega) (by omega),
          show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
          run_sub_nsw (ssub_small _ _ (by omega) (by omega)), e]
      have g0 : (gep L.pp [(w : Int)]).run m = .ok (.mem L.pb ((0 : Int) + w), m) :=
        run_gep1 hr w (by omega) (by omega) (by omega) (by omega)
      have l0 : (loadByte (.mem L.pb ((0 : Int) + w)) 1).run m =
          .ok (.val (BitVec.ofNat 8 y), m) :=
        run_loadByte' (k := w) hr (by omega) (hy ▸ hp w (by omega))
      have g1 : (gep L.pp [((w + 1 : Nat) : Int)]).run m =
          .ok (.mem L.pb ((0 : Int) + (w + 1 : Nat)), m) :=
        run_gep1 hr ((w + 1 : Nat) : Int) (by omega) (by omega) (by omega) (by omega)
      have s1 : (storeByte (.val (BitVec.ofNat 8 y)) (.mem L.pb ((0 : Int) + (w + 1 : Nat))) 1).run
          m = .ok ((), m1) := run_storeByte' (k := w + 1) _ hr (by omega) (by omega) (by omega)
      have a0 : (add false false (Bits.ofBitVec (BitVec.ofNat 8 (w + 1)))
          (Bits.ofBitVec (BitVec.ofInt 8 (-1)))).run m1 =
          .ok (Bits.ofBitVec (BitVec.ofNat 8 w), m1) := by
        have e : BitVec.ofNat 8 (w + 1) + BitVec.ofInt 8 (-1) = BitVec.ofNat 8 w := by
          rw [BitVec.ofNat_add, show BitVec.ofInt 8 (-1) = -(BitVec.ofNat 8 1) by decide,
            BitVec.add_neg_eq_sub, BitVec.add_sub_cancel]
        rw [run_add (by simp) (by simp), e]
      show (bb2313 E L.dp L.pp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run m = _
      unfold bb2313
      simp only [run_bind, s0, sext_index w (by omega), g0, l0, wide_index (w + 1) (by omega), g1,
        s1, a0, ok_bind, run_pure]
      rfl
    have hp1 : PosAt L m1 (shiftStep v p (v - (w + 1))) n := by
      have e : v - (v - (w + 1)) = w + 1 := by omega
      unfold shiftStep
      rw [e, show w + 1 - 1 = w by omega, ← hy, hm1]
      exact hp.put hr hn hg.size (le_refl _) (w + 1) y hw6
    have hg1 : Groups n (shiftStep v p (v - (w + 1))) := hg.set (hg.lt _ (by omega))
    obtain ⟨m', F, hp', run⟩ := ih _ m1 (by omega) hg1 (hm1 ▸ hr.put) hp1
    have F1 : Frame (Bytes L.pb 0 6) m m1 := (Frame.refl _ _).put fun j j1 j2 => by
      simp only [List.length_singleton] at j2
      exact ⟨rfl, by omega, by omega⟩
    refine ⟨m', F1.trans F, ?_, ?_⟩
    · rw [List.range'_succ, List.foldl_cons, show v - (w + 1) + 1 = v - w by omega]
      exact hp'
    · rw [show 2 * (w + 1) + 1 = 1 + (1 + (2 * w + 1)) by omega]
      exact (Runs.one h1).trans ((Runs.one h2).trans run)

/-! ## The loop over the selectors -/

/-- `pos` and `s->selector` (`bzlib_private.h:411`). -/
def SelW (L : Layout) : Nat → Nat → Prop := fun b j =>
  Bytes L.pb 0 6 b j ∨ Bytes L.db (L.d + 7884) 18002 b j

/-- One selector (`decompress.c:315-319`). -/
theorem out_step (E : Env) (L : Layout) (x : Locals) (N i n v : Nat) (hn : n ≤ 6) (hv : v < n)
    (hN : N ≤ 18002) (hi : i < N) (p : Array Nat) (m : Mem) (hg : Groups n p)
    (hr : Reg m L.pb 0 6) (hD : Reg m L.db L.d 64144) (hpd : Disj L.pb 0 6 L.db L.d 64144)
    (hp : PosAt L m p n) (hmtf : At m L.db (L.d + 25886 + i) [.val (BitVec.ofNat 8 v)]) :
    ∃ m', Frame (SelW L) m m' ∧ PosAt L m' (((List.range' 0 v).foldl (shiftStep v) p).set! 0 p[v]!)
        n ∧
      At m' L.db (L.d + 7884 + i) [.val (BitVec.ofNat 8 p[v]!)] ∧
      (∀ k, L.d ≤ k → k < L.d + 64144 → k ≠ L.d + 7884 + i → ∀ bs, At m L.db k [bs] →
        At m' L.db k [bs]) ∧
      ∃ c ≤ 14, Runs E c (outHead L x N i) m (outHead L x N (i + 1)) m' := by
  obtain ⟨y, hy⟩ : ∃ y, y = p[v]! := ⟨_, rfl⟩
  rw [← hy]
  have hyn : y < n := hy ▸ hg.lt v hv
  have h1 : (step E (outHead L x N i)).run m = .ok (.jump (outBody L x N i), m) := by
    have c : (Bits.slt (n32 i) (n32 N)) = Bits.ofBool true := by
      rw [Bits.slt_ofBitVec, slt_nat i N (by omega) (by omega), decide_eq_true hi]
    show (bb2300 E _ L.dp L.pp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run m = _
    unfold bb2300
    simp only [run_bind, c, Bits.run_branch, ↓reduceIte, ok_bind, run_pure]
    rfl
  have h2 : (step E (outBody L x N i)).run m =
      .ok (.jump (inHead L x N i (.val (BitVec.ofNat 8 y))
        (Bits.ofBitVec (BitVec.ofNat 8 v))), m) := by
    have g0 : (gep L.dp [25886]).run m = .ok (.mem L.db ((L.d : Int) + 25886), m) :=
      run_gep1 hD 25886 (by omega) (by omega) (by omega) (by omega)
    have g1 : (gep (.mem L.db ((L.d : Int) + 25886)) [(i : Int)]).run m =
        .ok (.mem L.db ((L.d : Int) + 25886 + i), m) :=
      run_gep1 hD i (by omega) (by omega) (by omega) (by omega)
    have l0 : (load 8 (.mem L.db ((L.d : Int) + 25886 + i)) 1).run m =
        .ok (Bits.ofBitVec (BitVec.ofNat 8 v), m) :=
      run_load8 (k := L.d + 25886 + i) hD (by omega) hmtf
    have g2 : (gep L.pp [(v : Int)]).run m = .ok (.mem L.pb ((0 : Int) + v), m) :=
      run_gep1 hr v (by omega) (by omega) (by omega) (by omega)
    have l1 : (loadByte (.mem L.pb ((0 : Int) + v)) 1).run m =
        .ok (.val (BitVec.ofNat 8 y), m) :=
      run_loadByte' (k := v) hr (by omega) (hy ▸ hp v hv)
    show (bb2302 E L.dp L.pp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run m = _
    unfold bb2302
    simp only [run_bind, g0, sext_index i (by omega), g1, l0, wide_index v (by omega), g2, l1,
      ok_bind, run_pure]
    rfl
  obtain ⟨m1, F1, hp1, run1⟩ := in_run E L x N i (.val (BitVec.ofNat 8 y)) n v hn hv v p m
    (le_refl _) hg hr hp
  rw [Nat.sub_self] at hp1
  have hr1 := F1.reg hr
  have hD1 := F1.reg hD
  have hg1 : Groups n ((List.range' 0 v).foldl (shiftStep v) p) := hg.shift hv _
  set m2 := putBytes m1 L.pb 0 [.val (BitVec.ofNat 8 y)] with hm2
  set m3 := putBytes m2 L.db (L.d + 7884 + i) [.val (BitVec.ofNat 8 y)] with hm3
  have hr2 : Reg m2 L.pb 0 6 := hm2 ▸ hr1.put
  have hD2 : Reg m2 L.db L.d 64144 := hm2 ▸ hD1.put
  have h3 : (step E (outStore L x N i (.val (BitVec.ofNat 8 y)))).run m1 =
      .ok (.jump (outHead L x N (i + 1)), m3) := by
    have g0 : (gep L.pp []).run m1 = .ok (L.pp, m1) := run_gep0 hr1 (by omega) (by omega)
    have s0 : (storeByte (.val (BitVec.ofNat 8 y)) L.pp 1).run m1 = .ok ((), m2) :=
      run_storeByte' (k := 0) _ hr1 (by omega) (by omega) (by omega)
    have g1 : (gep L.dp [7884]).run m2 = .ok (.mem L.db ((L.d : Int) + 7884), m2) :=
      run_gep1 hD2 7884 (by omega) (by omega) (by omega) (by omega)
    have g2 : (gep (.mem L.db ((L.d : Int) + 7884)) [(i : Int)]).run m2 =
        .ok (.mem L.db ((L.d : Int) + 7884 + i), m2) :=
      run_gep1 hD2 i (by omega) (by omega) (by omega) (by omega)
    have s1 : (storeByte (.val (BitVec.ofNat 8 y)) (.mem L.db ((L.d : Int) + 7884 + i)) 1).run m2 =
        .ok ((), m3) :=
      run_storeByte' (k := L.d + 7884 + i) _ hD2 (by omega) (by omega) (by omega)
    have a0 := add_one i (by omega) m3
    show (bb2322 E L.dp L.pp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run m1 = _
    unfold bb2322
    simp only [run_bind, g0, s0, g1, sext_index i (by omega), g2, s1, a0, ok_bind, run_pure]
    rfl
  have F2 : Frame (SelW L) m m2 :=
    (F1.mono fun _ _ h => Or.inl h).put fun j j1 j2 => by
      simp only [List.length_singleton] at j2
      exact Or.inl ⟨rfl, by omega, by omega⟩
  have F3 : Frame (SelW L) m m3 := F2.put fun j j1 j2 => by
    simp only [List.length_singleton] at j2
    exact Or.inr ⟨rfl, by omega, by omega⟩
  refine ⟨m3, F3, ?_, at_put (hD2.sub (o' := L.d + 7884 + i) (n' := 1) (by omega) (by omega))
    (le_refl _), fun k lo hi' hk bs h => ?_, 1 + (1 + (2 * v + 1 + 1)), by omega,
    (Runs.one h1).trans ((Runs.one h2).trans (run1.trans (Runs.one h3)))⟩
  · have hp2 : PosAt L m2 (((List.range' 0 v).foldl (shiftStep v) p).set! 0 y) n := by
      rw [hm2]
      exact hp1.put hr1 hn hg1.size (le_refl _) 0 y (by omega)
    intro k hk
    refine (hp2 k hk).put ?_
    unfold Disj at hpd ⊢
    simp only [List.length_singleton]
    omega
  · have h' : At m1 L.db k [bs] := by
      refine F1.at_ h fun j j1 j2 c => ?_
      obtain ⟨c1, c2, c3⟩ := c
      unfold Disj at hpd
      simp only [List.length_singleton] at j2
      omega
    refine (h'.put ?_).put ?_
    · unfold Disj at hpd ⊢
      simp only [List.length_singleton]
      omega
    · simp only [Disj, List.length_singleton]
      omega

/-- The loop, from selector `i`, to the block after it. -/
theorem out_run (E : Env) (L : Layout) (x : Locals) (n : Nat) (l : List Nat) (hn : n ≤ 6)
    (hl : ∀ v ∈ l, v < n) (hN : l.length ≤ 18002) (hpd : Disj L.pb 0 6 L.db L.d 64144) :
    ∀ (d i : Nat) (m : Mem), i + d = l.length → Reg m L.pb 0 6 → Reg m L.db L.d 64144 →
    PosAt L m (mtfRun n (l.take i)).1 n →
    (∀ k < i, At m L.db (L.d + 7884 + k) [.val (BitVec.ofNat 8 (mtfRun n (l.take i)).2[k]!)]) →
    (∀ k < l.length, At m L.db (L.d + 25886 + k) [.val (BitVec.ofNat 8 l[k]!)]) →
    ∃ m', Frame (SelW L) m m' ∧
      (∀ k < l.length, At m' L.db (L.d + 7884 + k) [.val (BitVec.ofNat 8 (mtfRun n l).2[k]!)]) ∧
      ∃ c ≤ 14 * d + 1, Runs E c (outHead L x l.length i) m (afterBlock L x l.length l.length) m' := by
  intro d
  induction d with
  | zero =>
    intro i m hi hr hD _ hsel _
    obtain rfl : i = l.length := by omega
    rw [List.take_length] at hsel
    refine ⟨m, Frame.refl _ _, hsel, 1, le_refl _, Runs.one ?_⟩
    have c : (Bits.slt (n32 l.length) (n32 l.length)) = Bits.ofBool false := by
      rw [Bits.slt_ofBitVec, slt_nat _ _ (by omega) (by omega), decide_eq_false (by omega)]
    show (bb2300 E _ L.dp L.pp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run m = _
    unfold bb2300
    simp only [run_bind, c, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, ok_bind, run_pure]
    rfl
  | succ d ih =>
    intro i m hi hr hD hp hsel hmtf
    have hil : i < l.length := by omega
    have hget : l[i]! = l[i] := getElem!_pos l i hil
    have hv : l[i]! < n := hget ▸ hl _ (List.getElem_mem hil)
    have htake : ∀ w ∈ l.take i, w < n := fun w hw => hl w (List.mem_of_mem_take hw)
    obtain ⟨g, sz, _⟩ := mtfRun_spec n (l.take i) htake
    have szi : (mtfRun n (l.take i)).2.size = i := by
      rw [sz, List.length_take]
      omega
    have next : mtfRun n (l.take (i + 1)) = mtfStep (mtfRun n (l.take i)) l[i]! := by
      rw [List.take_succ_eq_append_getElem hil, hget]
      simp only [mtfRun, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨m1, F1, hp1, hnew, hkeep, c1, hc1, run1⟩ := out_step E L x l.length i n l[i]! hn hv
      hN hil _ m g hr hD hpd hp (hmtf i hil)
    have hp1' : PosAt L m1 (mtfRun n (l.take (i + 1))).1 n := by
      rw [next]
      exact hp1
    have hsel1 : ∀ k < i + 1, At m1 L.db (L.d + 7884 + k)
        [.val (BitVec.ofNat 8 (mtfRun n (l.take (i + 1))).2[k]!)] := by
      intro k hk
      have hks : k < (mtfStep (mtfRun n (l.take i)) l[i]!).2.size := by
        simp only [mtfStep, Array.size_push, szi]
        exact hk
      rw [next, getElem!_pos _ k hks]
      simp only [mtfStep, Array.getElem_push]
      split
      · rename_i c
        have := hsel k (by omega)
        rw [getElem!_pos _ k c] at this
        exact hkeep _ (by omega) (by omega) (by omega) _ this
      · have e : k = i := by omega
        subst e
        exact hnew
    have hmtf1 : ∀ k < l.length, At m1 L.db (L.d + 25886 + k) [.val (BitVec.ofNat 8 l[k]!)] :=
      fun k hk => hkeep _ (by omega) (by omega) (by omega) _ (hmtf k hk)
    obtain ⟨m', F, hsel', c, hc, run⟩ := ih (i + 1) m1 (by omega) (F1.reg hr) (F1.reg hD) hp1'
      hsel1 hmtf1
    exact ⟨m', F1.trans F, hsel', c1 + c, by omega, run1.trans run⟩

/-- **After the last selector** (`decompress.c:308-323`): from `bb2287` to `coding1`, with
`s->selector` holding the selectors. `M` is `nSelectors` before the cap, `l` the codes kept. -/
theorem selectors_done (E : Env) (L : Layout) (x : Locals) (n M : Nat) (l : List Nat)
    (hn : 2 ≤ n) (hn6 : n ≤ 6) (hg : x.nGroups = n32 n) (hM : M < 2 ^ 31)
    (hlen : l.length = min M 18002) (hl : ∀ v ∈ l, v < n) (i413 : Bits 32) (m : Mem)
    (hr : Reg m L.pb 0 6) (hD : Reg m L.db L.d 64144) (hpd : Disj L.pb 0 6 L.db L.d 64144)
    (hmtf : ∀ k < l.length, At m L.db (L.d + 25886 + k) [.val (BitVec.ofNat 8 l[k]!)]) :
    ∃ m', Frame (SelW L) m m' ∧
      (∀ k < l.length, At m' L.db (L.d + 7884 + k) [.val (BitVec.ofNat 8 (mtfRun n l).2[k]!)]) ∧
      ∃ c ≤ 14 * 18002 + 20, Runs E c
        (.g0 (.bb2287 L.dp L.pp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es
          x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm (n32 M)
          x.nGroups x.alphaSize x.j)) m
        (labelBlock L { x with nSelectors := n32 l.length, t := n32 0, i := n32 l.length }
          .coding1) m' := by
  have h0 : (step E (.g0 (.bb2287 L.dp L.pp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX
        x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm
        (n32 M) x.nGroups x.alphaSize x.j))).run m =
      .ok (.jump (initHead L x l.length (Bits.ofBitVec (BitVec.ofNat 8 0))), m) := by
    have c : (Bits.slt (Bits.ofBitVec (18002 : BitVec 32)) (n32 M)) =
        Bits.ofBool (decide (18002 < M)) := by
      rw [Bits.slt_ofBitVec, show (18002 : BitVec 32) = BitVec.ofNat 32 18002 from rfl,
        slt_nat _ _ (by omega) hM]
    have sel : (if decide (18002 < M) = true then (18002 : BitVec 32) else BitVec.ofNat 32 M) =
        BitVec.ofNat 32 l.length := by
      rw [hlen]
      by_cases h : 18002 < M
      · rw [decide_eq_true h, ite_eq_left rfl, Nat.min_eq_right (by omega)]
        rfl
      · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true, Nat.min_eq_left (by omega)]
    show (bb2287 E L.dp L.pp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run m = _
    unfold bb2287
    simp only [run_bind, c, Bits.run_select, ok_bind, run_pure, sel]
    rfl
  have hN : l.length ≤ 18002 := by omega
  obtain ⟨m1, F1, hp1, run1⟩ := init_run E L x l.length n hn6 hg n 0 m (by omega) hr
    (fun k hk => absurd hk (by omega))
  have hmtf1 : ∀ k < l.length, At m1 L.db (L.d + 25886 + k) [.val (BitVec.ofNat 8 l[k]!)] :=
    fun k hk => by
      refine F1.at_ (hmtf k hk) fun j j1 j2 c => ?_
      obtain ⟨c1, c2, c3⟩ := c
      unfold Disj at hpd
      simp only [List.length_singleton] at j2
      omega
  obtain ⟨m2, F2, hsel, c, hc, run2⟩ := out_run E L x n l hn6 hl hN hpd l.length 0 m1 (by omega)
    (F1.reg hr) (F1.reg hD) (by simpa [mtfRun] using hp1) (fun k hk => absurd hk (by omega)) hmtf1
  have h3 : (step E (afterBlock L x l.length l.length)).run m2 =
      .ok (.jump (labelBlock L
        { x with nSelectors := n32 l.length, t := n32 0, i := n32 l.length } .coding1), m2) := by
    have c : (Bits.slt (Bits.ofBitVec (0 : BitVec 32)) x.nGroups) = Bits.ofBool true := by
      rw [hg, Bits.slt_ofBitVec, show (0 : BitVec 32) = BitVec.ofNat 32 0 from rfl,
        slt_nat 0 n (by omega) (by omega), decide_eq_true (by omega)]
    show (bb2330 E _ _ _ _ _ _ _ L.dp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run m2 = _
    unfold bb2330
    simp only [run_bind, c, Bits.run_branch, ↓reduceIte, ok_bind, run_pure]
    rfl
  refine ⟨m2, (F1.mono fun _ _ h => Or.inl h).trans F2, hsel, 1 + (2 * n + 1 + (c + 1)), by omega,
    ?_⟩
  exact (Runs.one h0).trans (run1.trans (run2.trans (Runs.one h3)))

end SelectorMtf

end Bzip2.Bridge.Fn.BZ2_decompress
