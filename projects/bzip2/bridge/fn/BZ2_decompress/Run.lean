import fn.BZ2_decompress.RunOracle
import fn.BZ2_decompress.StateEntry
import fn.BZ2_decompress.StateBlkhdr2
import fn.BZ2_decompress.HeaderBlkhdr1
import fn.BZ2_decompress.HeaderChecks
import fn.BZ2_decompress.HeaderMagic4
import fn.BZ2_decompress.Tables
import fn.BZ2_decompress.Symbols
import fn.BZ2_decompress.OutputNext
import Bzip2.Proofs.StreamInvariance.Resume.Run

/-!
# `BZ2_decompress`: the arms put together, over `Parser.go`

`go_run` is the call from a label to its end, by induction on the fuel of `Parser.go`: one arm
(`armSpec_all`, the theorems of the parts), then the call from the label it goes on at. An arm that
ends the call ends it: at the common exit with the arm's `Post`, or, at the end-of-block symbol,
through `output_run` (`decompress.c:497-584`). The fuel is enough when it is above the bits the state
can read (`bits s + 1 ≤ n`): every arm that goes on reads at least one bit (`nb_pos`,
`Resume.Call.arm_bits`), so `Parser.go`'s `needInput` for want of fuel never happens.

What the environment must give a call from a label (`GoEnv`) is `ArmEnv` for all the labels the
call can reach: the allocations at `magic4` for every memory the arms before it can leave, the
diagnostic globals and `BZ2_rNums[0]`. The arms before `magic4` keep the mode, the arrays, the
level, the allocator and the input (`kept_of_arm`, `RunOracle.lean`); `magic4` can allocate and
change the layout (`Workspaces`), and no arm after it does (`late_of_arm`).

`GoPost` is what the call leaves: the layout, what changed (a `GrowingFrame` over the function's
bytes in the first and in the last layout and the allocator's), and `Ends`, how it ended. On
`needInput` it gives `Rep` and `Inv` at the label where the input ran out, with `currBlockNo`
increased by one exactly when the call went from the headers into a block's body (`bump`; only
`blkhdr6` does, `decompress.c:237`). On a block it gives what `output_run` gives, and `Rep` and
`Inv` at `blkhdr1` of the state the Oracle resumes at for the next block (`rep_nextBlock`,
`OutputNext.lean`). On an error it gives `Failed`.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2 Bzip2.Bridge Bzip2.Oracle Bzip2.Oracle.Stream.Decompress
  Bzip2.Oracle.Stream.Decompress.Machine
open Bzip2.Proofs.StreamInvariance.Resume.Read (bits)
open Bzip2.Proofs.StreamInvariance.Resume.Arms (nb)

/-! ## Every label -/

/-- A bound on the blocks of any arm: the largest of the parts' bounds (`armBound`, the symbol
arms). -/
def armMax : Nat := 20000100

/-- A bound on the blocks of the end of a block (`output_run`), for `nblock ≤ 900000`. -/
def outMax : Nat := 7 * 900000 + 4400

theorem ArmSpec.mono {E : Env} {pc : Pc} {b b' : Nat} (h : ArmSpec E pc b) (hb : b ≤ b') :
    ArmSpec E pc b' := by
  intro hc L g x s m h1 h2 h3 h4 h5
  obtain ⟨k, hk, l, m', run, post⟩ := h hc L g x s m h1 h2 h3 h4 h5
  exact ⟨k, le_trans hk hb, l, m', run, post⟩

/-- **Every label's arm**, from the parts. -/
theorem armSpec_all (E : Env) : ∀ pc, ArmSpec E pc armMax
  | .magic1 => (armSpec_magic1 E).mono (by decide)
  | .magic2 => (armSpec_magic2 E).mono (by decide)
  | .magic3 => (armSpec_magic3 E).mono (by decide)
  | .magic4 => (armSpec_magic4 E).mono (by decide)
  | .blkhdr1 => (armSpec_blkhdr1 E).mono (by decide)
  | .blkhdr2 => (armSpec_blkhdr2 E).mono (by decide)
  | .blkhdr3 => (armSpec_blkhdr3 E).mono (by decide)
  | .blkhdr4 => (armSpec_blkhdr4 E).mono (by decide)
  | .blkhdr5 => (armSpec_blkhdr5 E).mono (by decide)
  | .blkhdr6 => (armSpec_blkhdr6 E).mono (by decide)
  | .bcrc1 => (armSpec_bcrc1 E).mono (by decide)
  | .bcrc2 => (armSpec_bcrc2 E).mono (by decide)
  | .bcrc3 => (armSpec_bcrc3 E).mono (by decide)
  | .bcrc4 => (armSpec_bcrc4 E).mono (by decide)
  | .randbit => (armSpec_randbit E).mono (by decide)
  | .origptr1 => (armSpec_origptr1 E).mono (by decide)
  | .origptr2 => (armSpec_origptr2 E).mono (by decide)
  | .origptr3 => (armSpec_origptr3 E).mono (by decide)
  | .mapping1 => (armSpec_mapping1 E).mono (by decide)
  | .mapping2 => (Mapping2.armSpec_mapping2 E).mono (by decide)
  | .selector1 => (Straight.armSpec_selector1 E).mono (by decide)
  | .selector2 => (Straight.armSpec_selector2 E).mono (by decide)
  | .selector3 => (Selector3.armSpec_selector3 E).mono (by decide)
  | .coding1 => (Straight.armSpec_coding1 E).mono (by decide)
  | .coding2 => (armSpec_coding2 E).mono (by decide)
  | .coding3 => (Straight.armSpec_coding3 E).mono (by decide)
  | .mtf1 => (armSpec_mtf1 E).mono (by decide)
  | .mtf2 => (armSpec_mtf2 E).mono (by decide)
  | .mtf3 => (armSpec_mtf3 E).mono (by decide)
  | .mtf4 => (armSpec_mtf4 E).mono (by decide)
  | .mtf5 => (armSpec_mtf5 E).mono (by decide)
  | .mtf6 => (armSpec_mtf6 E).mono (by decide)
  | .endhdr2 => (armSpec_endhdr2 E).mono (by decide)
  | .endhdr3 => (armSpec_endhdr3 E).mono (by decide)
  | .endhdr4 => (armSpec_endhdr4 E).mono (by decide)
  | .endhdr5 => (armSpec_endhdr5 E).mono (by decide)
  | .endhdr6 => (armSpec_endhdr6 E).mono (by decide)
  | .ccrc1 => (armSpec_ccrc1 E).mono (by decide)
  | .ccrc2 => (armSpec_ccrc2 E).mono (by decide)
  | .ccrc3 => (armSpec_ccrc3 E).mono (by decide)
  | .ccrc4 => (armSpec_ccrc4 E).mono (by decide)

/-! ## The Oracle's side of one arm -/

/-- `Parser.arm` through `armF`. -/
theorem arm_run_armF (pc : Pc) (s : PState) : (Parser.arm pc).run.run s =
    match (armF pc).run.run s with
    | (.ok n, s1) => (finishNext n).run.run s1
    | (.error e, s1) => (.error e, s1) := by
  rw [arm_eq_armF, Bzip2.Proofs.StreamInvariance.Machine.Fill.run_bind]
  rcases (armF pc).run.run s with ⟨_ | _, _⟩ <;> rfl

/-- Only the symbol arms reach the end-of-block symbol. -/
theorem armF_finish {pc : Pc} {s s1 : PState} (h : (armF pc).run.run s = (.ok .finish, s1)) :
    SymL pc := by
  have key : ∀ x : OM Pc, (Next.label <$> x).run.run s ≠ (.ok .finish, s1) := by
    intro x hx
    rw [map_eq_pure_bind, Bzip2.Proofs.StreamInvariance.Machine.Fill.run_bind] at hx
    rcases hr : x.run.run s with ⟨_ | a, m1⟩
    · rw [hr] at hx
      have : (Except.error _ : Except Ret Next) = .ok .finish := congrArg Prod.fst hx
      cases this
    · rw [hr] at hx
      have : (Except.ok (Next.label a) : Except Ret Next) = .ok .finish := congrArg Prod.fst hx
      cases this
  cases pc
  case mtf1 | mtf2 | mtf3 | mtf4 | mtf5 | mtf6 => all_goals decide
  all_goals exact absurd h (key _)

/-- An arm that ran out of input stopped at its own label. -/
theorem arm_need_pc {pc : Pc} {s s1 : PState}
    (h : (Parser.arm pc).run.run s = (.error .needInput, s1)) : s1.pc = pc := by
  obtain ⟨rfl, _⟩ := Bzip2.Proofs.StreamInvariance.Resume.Call.arm_need_eq h
  exact Bzip2.Proofs.StreamInvariance.Resume.Call.filled_pc pc s

/-- Under `Inv`, an arm reads at least one bit: at the first bits of a symbol `zn` is the
table's shortest code length, which is positive (`TableOk.minLen_pos`). -/
theorem nb_pos {pc : Pc} {s : PState} (hinv : Inv pc s) : 1 ≤ nb pc s := by
  cases pc
  case mtf1 | mtf3 | mtf5 =>
    all_goals
      show 1 ≤ s.zn
      have sym := hinv.symbols (by decide) (by decide)
      have hz := hinv.first (by decide) rfl
      have hsel := hinv.selector (by decide) (by decide)
      have hu1 := sym.groupsUsed_pos
      have hu2 := sym.groupsUsed_le
      have hg : s.gSel < s.nGroups := by
        rw [sym.gSel]
        exact hsel.2 _ (by rw [hsel.1]; omega)
      rw [hz]
      exact (sym.tables_ok _ hg).minLen_pos
  all_goals simp [nb]

/-! ## Labels along a call -/

/-- Where a call from `pc` can be, as `Late` over any number of arms. -/
def Reaches (pc q : Pc) : Prop :=
  (4 ≤ idx pc → 4 ≤ idx q) ∧ (10 ≤ idx pc → idx pc ≤ 31 → 10 ≤ idx q ∧ idx q ≤ 31) ∧
    (32 ≤ idx pc → 32 ≤ idx q)

theorem reaches_refl (pc : Pc) : Reaches pc pc :=
  ⟨id, fun a b => ⟨a, b⟩, id⟩

theorem reaches_step {pc q pl : Pc} (late : Late pc q) (h : Reaches q pl) : Reaches pc pl := by
  obtain ⟨a, b, c, d, _, _⟩ := late
  obtain ⟨r1, r2, r3⟩ := h
  refine ⟨fun h4 => r1 (a (by omega)), fun h1 h2 => r2 (b (by omega)) (c h1 h2), fun h1 => r3 (d h1)⟩

/-- `s->currBlockNo` goes up by one on a call from `pc` that ends at `pl` exactly when the call
went from the headers into a block (through `blkhdr6`, `decompress.c:237`). -/
def bump (pc pl : Pc) : BitVec 32 := if idx pc ≤ 9 ∧ 10 ≤ idx pl ∧ idx pl ≤ 31 then 1 else 0

theorem bump_self (pc : Pc) : bump pc pc = 0 := by
  unfold bump
  rw [if_neg (by omega)]

theorem bump_step {pc q pl : Pc} (late : Late pc q) (h : Reaches q pl) (c : BitVec 32) :
    (if pc = .blkhdr6 then c + 1 else c) + bump q pl = c + bump pc pl := by
  obtain ⟨a, b, cc, d, e, f⟩ := late
  obtain ⟨r1, r2, r3⟩ := h
  have h9 : idx Pc.blkhdr6 = 9 := rfl
  unfold bump
  by_cases hp : pc = .blkhdr6
  · subst hp
    have hq1 := b (by omega)
    have hq2 := f rfl
    have hl := r2 hq1 hq2
    rw [if_pos rfl, if_neg (by omega), if_pos (by omega)]
    exact BitVec.add_zero _
  · rw [if_neg hp]
    by_cases hpc : idx pc ≤ 9
    · by_cases hq : idx q ≤ 9
      · by_cases hl : 10 ≤ idx pl ∧ idx pl ≤ 31
        · rw [if_pos ⟨hq, hl⟩, if_pos ⟨hpc, hl⟩]
        · rw [if_neg (fun c => hl c.2), if_neg (fun c => hl c.2)]
      · have hq32 : 32 ≤ idx q := by
          by_contra c
          exact hp (e hpc (by omega) (by omega))
        have := r3 hq32
        rw [if_neg (by omega), if_neg (by omega)]
    · have hq := b (by omega)
      rw [if_neg (by omega), if_neg (by omega)]

/-! ## What changes -/

theorem kept_fields {s s1 : PState} (hk : kept s1 = kept s) :
    s1.small = s.small ∧ s1.hasTt = s.hasTt ∧ s1.hasLl16 = s.hasLl16 ∧ s1.hasLl4 = s.hasLl4 ∧
      s1.blockSize100k = s.blockSize100k ∧ s1.alloc = s.alloc ∧ s1.inp = s.inp ∧
      s1.inEnd = s.inEnd := by
  simp only [kept, Prod.mk.injEq] at hk
  exact hk

theorem own_congr (L : Layout) {s s1 : PState} (hk : kept s1 = kept s) : Own L s1 = Own L s := by
  obtain ⟨_, h1, h2, h3, h4, _⟩ := kept_fields hk
  funext b k
  simp only [Own, WorkBytes, cap, h1, h2, h3, h4]

theorem reach_congr (L : Layout) {s s1 : PState} (hk : kept s1 = kept s) :
    Reach L s1 = Reach L s := by
  funext b k
  simp only [Reach, own_congr L hk]

theorem HeapApart.mono {L : Layout} {s s1 : PState} (h : HeapApart L s) (hpos : s.pos ≤ s1.pos)
    (he : s1.inEnd = s.inEnd) : HeapApart L s1 :=
  ⟨h.d, h.s_, h.p, fun k h1 h2 => h.input k (by omega) (by omega)⟩

theorem Workspaces.mono {L L' : Layout} {m m1 : Mem} {s' : PState} (w : Workspaces L L' m1 s')
    (hs : m.size ≤ m1.size) : Workspaces L L' m s' :=
  ⟨w.1, fun h => (w.2.1 h).mono hs, fun h => (w.2.2.1 h).mono hs, fun h => (w.2.2.2 h).mono hs⟩

theorem Workspaces.congr {L L' : Layout} {m : Mem} {s1 s' : PState} (w : Workspaces L L' m s1)
    (hk : kept s' = kept s1) : Workspaces L L' m s' := by
  obtain ⟨_, h1, h2, h3, h4, _⟩ := kept_fields hk
  refine ⟨w.1, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := w.2.1 (h1 ▸ h)
    simpa only [cap, h4] using this
  · have := w.2.2.1 (h2 ▸ h)
    simpa only [cap, h4] using this
  · have := w.2.2.2 (h3 ▸ h)
    simpa only [cap, h4] using this

theorem Blocks.congr {L : Layout} {m : Mem} {s s' : PState} (h : Blocks L s m)
    (hk : kept s' = kept s) : Blocks L s' m := by
  obtain ⟨_, h1, h2, h3, h4, _⟩ := kept_fields hk
  have hc : cap s' = cap s := by unfold cap; rw [h4]
  exact ⟨fun e => hc ▸ h.tt (h1 ▸ e), fun e => hc ▸ h.ll16 (h2 ▸ e), fun e => hc ▸ h.ll4 (h3 ▸ e),
    fun e e' => hc ▸ h.apart (h2 ▸ e) (h3 ▸ e')⟩

theorem Shape.congr {s s' : PState} (h : Shape s) (hk : kept s' = kept s) : Shape s' := by
  obtain ⟨_, h1, h2, h3, h4, _⟩ := kept_fields hk
  exact ⟨by rw [h1, h2, h3, h4]; exact h.level, by rw [h1, h2, h3]; exact h.one⟩

/-- No arrays: the layout stays. -/
theorem workspaces_none (L : Layout) (m : Mem) {s' : PState}
    (h : s'.hasTt = false ∧ s'.hasLl16 = false ∧ s'.hasLl4 = false) : Workspaces L L m s' :=
  ⟨rfl, fun c => absurd (h.1 ▸ c) (by decide), fun c => absurd (h.2.1 ▸ c) (by decide),
    fun c => absurd (h.2.2 ▸ c) (by decide)⟩

/-- A byte of an old object that the new layout's function may change, the old one's function
or the allocator may change. -/
theorem reach_ws {L L' : Layout} {s s' : PState} {m : Mem} {b k : Nat}
    (w : Workspaces L L' m s') (hb : b < m.size) (c : Reach L' s' b k) : Reach L s b k := by
  obtain ⟨e, wt, w16, w4⟩ := w
  have new : ∀ {b' o' n'}, Placed L m b' o' n' → Bytes b' o' n' b k → L.heap b k := by
    rintro b' o' n' hp' ⟨rfl, h₁, h₂⟩
    rcases hp' with c | c
    · omega
    · exact c k h₁ h₂
  rw [e] at c
  rcases c with (c | c | c | ⟨t, c⟩ | ⟨t, c⟩ | ⟨t, c⟩) | c
  · exact Or.inl (Or.inl c)
  · exact Or.inl (Or.inr (Or.inl c))
  · exact Or.inl (Or.inr (Or.inr (Or.inl c)))
  · exact Or.inr (new (wt t) c)
  · exact Or.inr (new (w16 t) c)
  · exact Or.inr (new (w4 t) c)
  · exact Or.inr c

/-- `BZ2_rNums[0]` across the allocations of `magic4`, as `PrintGlobals.magic4`. -/
theorem RandHead.magic4 {E : Env} {L L' : Layout} {s s' : PState} {m m' : Mem}
    (h : RandHead E (Reach L s) m) (F : GrowingFrame (Reach L s) m m')
    (w : Workspaces L L' m s') : RandHead E (Reach L' s') m' := by
  obtain ⟨b, o, obj, hg, ha, hb, hl, hat, hd⟩ := h.table
  obtain ⟨obj', hb', hl', _⟩ := F.obj b obj hb
  have old := (Array.getElem?_eq_some_iff.mp hb).1
  refine ⟨b, o, obj', hg, ha, hb', hl'.trans hl, F.at_ hat fun k a c d => ?_,
    fun k h1 h2 c => hd k h1 h2 (reach_ws w old c)⟩
  rw [enc32_length] at c
  exact hd k a c d

/-! ## What a call needs of its environment -/

/-- `ArmEnv` for every label a call from `pc` can reach, and `BZ2_rNums[0]` for the end of a
block (`output_run`). Before `magic4`, the allocations are given for every memory that differs
from this one in the function's bytes only, and every state with the same mode and allocator. -/
structure GoEnv (E : Env) (pc : Pc) (L : Layout) (g : Ghost) (s : PState) (m : Mem) : Prop where
  alloc : idx pc ≤ 3 → ∀ s' m', Frame (Own L s) m m' → kept s' = kept s →
    AllocationCalls E L s' m'
  apart : idx pc ≤ 3 → HeapApart L s
  printing : 2 ≤ g.verbosity.toInt → PrintGlobals E (Reach L s) m
  rand : RandHead E (Reach L s) m

theorem GoEnv.armEnv {E pc L g s m} (h : GoEnv E pc L g s m) : ArmEnv E pc L g s m :=
  ⟨fun e => h.alloc (by subst e; decide) s m (Frame.refl _ _) rfl,
    fun e => h.apart (by subst e; decide), fun _ hv => h.printing hv⟩

theorem GoEnv.next {E pc q L g g' s s1 m m1} (h : GoEnv E pc L g s m)
    (F : Frame (Own L s) m m1) (hk : kept s1 = kept s) (hpos : s.pos ≤ s1.pos) (late : Late pc q)
    (hv : g'.verbosity = g.verbosity) : GoEnv E q L g' s1 m1 where
  alloc hq s' m' F' hk' := by
    have hpc : idx pc ≤ 3 := by
      by_contra c
      have := late.1 (by omega)
      omega
    rw [own_congr L hk] at F'
    exact h.alloc hpc s' m' (F.trans F') (hk'.trans hk)
  apart hq := by
    have hpc : idx pc ≤ 3 := by
      by_contra c
      have := late.1 (by omega)
      omega
    exact (h.apart hpc).mono hpos (kept_fields hk).2.2.2.2.2.2.2
  printing hv2 := by
    rw [reach_congr L hk]
    exact (h.printing (hv ▸ hv2)).frame (F.mono fun _ _ c => Or.inl c)
  rand := by
    rw [reach_congr L hk]
    exact h.rand.frame F fun _ _ c => Or.inl c

theorem GoEnv.magic4 {E q L L1 g g' s s1 m m1} (h : GoEnv E .magic4 L g s m)
    (F : GrowingFrame (Reach L s) m m1) (w : Workspaces L L1 m s1) (hq : 4 ≤ idx q)
    (hv : g'.verbosity = g.verbosity) : GoEnv E q L1 g' s1 m1 where
  alloc hq' := absurd hq' (by omega)
  apart hq' := absurd hq' (by omega)
  printing hv2 := PrintGlobals.magic4 (h.printing (hv ▸ hv2)) F w
  rand := RandHead.magic4 h.rand F w

/-! ## How a call ends -/

/-- How a call from `pc` ended, in the layout `L` it ended with: see the module doc. -/
def Ends (L : Layout) (g : Ghost) (pc : Pc) (r : Except Ret Unit) (s' : PState) (l : Label)
    (m' : Mem) : Prop :=
  match r with
  | .ok _ => False
  | .error .needInput => ∃ g' x', g'.currBlockNo = g.currBlockNo + bump pc s'.pc ∧
      g'.verbosity = g.verbosity ∧ g'.totalIn = g.totalIn ∧ g'.combinedCRC = g.combinedCRC ∧
      l = exitBlock L x' 0 ∧ Inv s'.pc s' ∧ Rep L g' s'.pc x' s' m' ∧
      At m' L.db (L.d + 8) (encode 32 (pcCode s'.pc)) ∧ Reaches pc s'.pc
  | .error .streamEnd => ∃ g' x', g'.currBlockNo = g.currBlockNo ∧
      g'.verbosity = g.verbosity ∧ g'.totalIn = g.totalIn ∧ g'.combinedCRC = g.combinedCRC ∧
      l = exitBlock L x' 4 ∧ Inv .ccrc4 s' ∧ Rep L g' .ccrc4 x' s' m' ∧
      At m' L.db (L.d + 8) (encode 32 (1 : BitVec 32)) ∧ ¬ (10 ≤ idx pc ∧ idx pc ≤ 31)
  | .error (.block o) => ∃ s1 x', s' = { s1 with tt := #[] } ∧
      Parser.finishBlock.run.run s1 = (.error (.block o), s') ∧
      l = exitBlock L x' 0 ∧ x'.nblock = Bits.ofBitVec (BitVec.ofNat 32 o.nblock) ∧
      (s1.small = false → FastExit L o m') ∧
      (s1.small = true → SmallExit L (block s1) s1.origPtr
        (smallState (block s1) s1.origPtr s1.blockRandomised s1.storedBlockCRC) m') ∧
      o = fastState (block s1) s1.origPtr s1.blockRandomised s1.storedBlockCRC ∧
      ∃ g', g'.currBlockNo = g.currBlockNo + bump pc .mtf1 ∧ g'.verbosity = g.verbosity ∧
        g'.totalIn = g.totalIn ∧ g'.combinedCRC = g.combinedCRC ∧
        Inv .blkhdr1 { s' with pc := .blkhdr1 } ∧
        Rep L g' .blkhdr1 x' { s' with pc := .blkhdr1 } m' ∧ Reaches pc .mtf1
  | .error e => ∃ x', l = exitBlock L x' (retCode e) ∧ Failed L s' m'

/-- What a call from `pc` leaves: see the module doc. -/
def GoPost (E : Env) (L : Layout) (g : Ghost) (pc : Pc) (s : PState) (m : Mem)
    (p : Except Ret Unit × PState) (l : Label) (m' : Mem) : Prop :=
  ∃ L', (4 ≤ idx pc → L' = L ∧ kept p.2 = kept s) ∧ (idx pc ≤ 3 → Workspaces L L' m p.2) ∧
    GrowingFrame (fun b k => Reach L s b k ∨ Own L' p.2 b k) m m' ∧ Ends L' g pc p.1 p.2 l m' ∧
    Shape p.2 ∧ (Blocks L s m → Blocks L' p.2 m') ∧ NewObjects E pc L L' m p.2 m'

theorem Ends.cont {L g g' pc q r s' l m'} (h : Ends L g' q r s' l m') (late : Late pc q)
    (hcb : g'.currBlockNo = if pc = .blkhdr6 then g.currBlockNo + 1 else g.currBlockNo)
    (hv : g'.verbosity = g.verbosity) (ht : g'.totalIn = g.totalIn)
    (hcc : g'.combinedCRC = g.combinedCRC) : Ends L g pc r s' l m' := by
  rcases r with e | u
  · cases e with
    | needInput =>
      obtain ⟨g'', x', h1, h2, h3, h3', h4, h5, h6, h7, h8⟩ := h
      refine ⟨g'', x', ?_, h2.trans hv, h3.trans ht, h3'.trans hcc, h4, h5, h6, h7,
        reaches_step late h8⟩
      rw [h1, hcb, bump_step late h8]
    | streamEnd =>
      obtain ⟨g'', x', h1, h2, h3, h3', h4, h5, h6, h7, h8⟩ := h
      obtain ⟨a, b, c, d, e, f⟩ := late
      have h9 : idx Pc.blkhdr6 = 9 := rfl
      refine ⟨g'', x', ?_, h2.trans hv, h3.trans ht, h3'.trans hcc, h4, h5, h6, h7, ?_⟩
      · rw [h1, hcb, if_neg]
        rintro rfl
        exact h8 ⟨b (by omega), f rfl⟩
      · rintro ⟨h10, h31⟩
        exact h8 ⟨b (by omega), c h10 h31⟩
    | block o =>
      obtain ⟨s1, x', h1, h2, h3, h4, h5, h6, h6', g'', c1, c2, c3, c3', c4, c5, c6⟩ := h
      refine ⟨s1, x', h1, h2, h3, h4, h5, h6, h6', g'', ?_, c2.trans hv, c3.trans ht, c3'.trans hcc,
        c4, c5, reaches_step late c6⟩
      rw [c1, hcb, bump_step late c6]
    | dataError => exact h
    | dataErrorMagic => exact h
    | memError => exact h
  · exact h.elim

/-- `ArmPost`, the same way for every label. -/
theorem ArmPost.split {E pc L g s m r s1 l m1} (h : ArmPost E pc L g s m r s1 l m1) :
    ∃ L1, GrowingFrame (Reach L s) m m1 ∧ (pc ≠ .magic4 → L1 = L ∧ Frame (Own L s) m m1) ∧
      (pc = .magic4 → Workspaces L L1 m s1 ∧ Shape s1 ∧ Blocks L1 s1 m1) ∧
      NewObjects E pc L L1 m s1 m1 ∧
      Post pc L1 g r s1 l m1 := by
  by_cases hp : pc = .magic4
  · subst hp
    obtain ⟨F, L1, w, b, o, p⟩ := h
    exact ⟨L1, F, fun c => absurd rfl c, fun _ => ⟨w, b⟩, o, p⟩
  · have h' : Frame (Own L s) m m1 ∧ Post pc L g r s1 l m1 := by
      unfold ArmPost at h
      split at h
      · exact absurd rfl hp
      · exact h
    exact ⟨L, h'.1.growing.mono fun _ _ c => Or.inl c, fun _ => ⟨rfl, h'.1⟩,
      fun c => absurd c hp, .of_frame h'.1, h'.2⟩

/-- At a label before `magic4` there are no arrays. -/
theorem noArrays_of {pc : Pc} {s s1 : PState} (hinv : Inv pc s) (hpc : idx pc ≤ 3)
    (hk : kept s1 = kept s) : s1.hasTt = false ∧ s1.hasLl16 = false ∧ s1.hasLl4 = false := by
  obtain ⟨_, h1, h2, h3, _⟩ := kept_fields hk
  obtain ⟨a, b, c⟩ := hinv.noArrays hpc
  exact ⟨h1.trans a, h2.trans b, h3.trans c⟩

/-- **The call from a label, over `Parser.go`**, by induction on its fuel `n`, which is above
the bits the state can read: from the block of the label `pc`, within `n * armMax + outMax`
blocks, the run is where `GoPost` says for what `Parser.go n pc` gives. -/
theorem go_run (E : Env) (hc : Callees E) : ∀ (n : Nat) (pc : Pc) (L : Layout) (g : Ghost)
    (x : Locals) (s : PState) (m : Mem),
    StackRoom E m 0 → Inv pc s → Rep L g pc x s m → GoEnv E pc L g s m →
    (idx pc ≤ 9 → g.currBlockNo ≠ BitVec.intMax 32) → bits s + 1 ≤ n →
    ∃ k ≤ n * armMax + outMax, ∃ l m',
      (∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x pc)).run m =
        (Step.run (step E) fuel l).run m') ∧
      GoPost E L g pc s m ((Parser.go n pc).run.run s) l m'
  | 0, _, _, _, _, _, _, _, _, _, _, _, hn => absurd hn (by omega)
  | n + 1, pc, L, g, x, s, m, hroom, hinv, hrep, henv, hblk, hn => by
    have h9 : idx Pc.blkhdr6 = 9 := rfl
    obtain ⟨k1, hk1, l1, m1, run1, post1⟩ := armSpec_all E pc hc L g x s m hroom hinv hrep
      henv.armEnv (fun e => hblk (by subst e; decide))
    rcases hF : (armF pc).run.run s with ⟨r1, s1⟩
    have post1' : ArmPost E pc L g s m r1 s1 l1 m1 := by
      rw [hF] at post1
      exact post1
    obtain ⟨L1, GF, hnm, hm4, new1, post⟩ := post1'.split
    have hgo1 : (Parser.go (n + 1) pc).run.run s =
        match (Parser.arm pc).run.run s with
        | (.ok next, m₁) => (Parser.go n next).run.run m₁
        | (.error e, m₁) => (.error e, m₁) :=
      Bzip2.Proofs.StreamInvariance.Resume.Run.go_succ n pc s
    rcases r1 with e | nx
    · -- the arm ends the call
      have harm : (Parser.arm pc).run.run s = (.error e, s1) := by
        rw [arm_run_armF, hF]
      have hgo : (Parser.go (n + 1) pc).run.run s = (.error e, s1) := by
        rw [hgo1, harm]
      rw [hgo]
      refine ⟨k1, by unfold armMax outMax at *; nlinarith, l1, m1, run1, L1, fun h4 => ?_,
        fun h3 => ?_, GF.mono fun _ _ c => Or.inl c, ?_, ?_⟩
      · have hp : pc ≠ .magic4 := by rintro rfl; exact absurd h4 (by decide)
        exact ⟨(hnm hp).1, (kept_of_arm hp harm).1⟩
      · by_cases hp : pc = .magic4
        · exact (hm4 hp).1
        · rw [(hnm hp).1]
          exact workspaces_none L m (noArrays_of hinv h3 (kept_of_arm hp harm).1)
      · cases e with
        | needInput =>
          obtain ⟨g', x', h1, h2, h3, h3', h4, h5, h6, h7⟩ := post
          have hpc := arm_need_pc harm
          refine ⟨g', x', ?_, h2, h3, h3', h4, h5, h6, h7, hpc ▸ reaches_refl pc⟩
          rw [h1, hpc, bump_self]
          exact (BitVec.add_zero _).symm
        | streamEnd =>
          obtain ⟨g', x', h1, h2, h3, h3', h4, h5, h6, h7⟩ := post
          have hpc : pc = .ccrc4 := Bzip2.Proofs.StreamInvariance.Machine.halts_streamEnd harm
          subst hpc
          exact ⟨g', x', h1, h2, h3, h3', h4, h5, h6, h7, by decide⟩
        | block o => exact post.elim
        | dataError => exact post
        | dataErrorMagic => exact post
        | memError => exact post
      · by_cases hp : pc = .magic4
        · exact ⟨(hm4 hp).2.1, fun _ => (hm4 hp).2.2, new1⟩
        · have hk := (kept_of_arm hp harm).1
          refine ⟨hinv.toInvCommon.shape.congr hk, fun b => ?_, new1⟩
          rw [(hnm hp).1]
          exact (b.preserves GF.obj).congr hk
    cases nx with
    | label q =>
      have harm : (Parser.arm pc).run.run s = (.ok q, s1) := by
        rw [arm_run_armF, hF]
        rfl
      have hgo : (Parser.go (n + 1) pc).run.run s = (Parser.go n q).run.run s1 := by
        rw [hgo1, harm]
      rw [hgo]
      obtain ⟨g', x', hcb, hv, ht, hcc, rfl, hinv1, hrep1⟩ := post
      have late := late_of_arm harm
      have hbits := (Bzip2.Proofs.StreamInvariance.Resume.Call.arm_bits harm).2
      have hnb := nb_pos hinv
      by_cases hp : pc = .magic4
      · subst hp
        obtain ⟨w, -, blk1⟩ := hm4 rfl
        have hq : 4 ≤ idx q := late.1 (by decide)
        have hcb' : g'.currBlockNo = g.currBlockNo := by rw [hcb, if_neg (by decide)]
        obtain ⟨k2, hk2, l2, m2, run2, L', h4, -, GF2, ends, shape, blocks, new2⟩ :=
          go_run E hc n q L1 g' x' s1 m1
          (hroom.of_same GF.same) hinv1 hrep1 (henv.magic4 GF w hq hv)
          (fun _ => by rw [hcb']; exact hblk (by decide)) (by omega)
        obtain ⟨hL', hk'⟩ := h4 hq
        subst hL'
        refine ⟨k1 + k2, by unfold armMax outMax at *; nlinarith, l2, m2, fun fuel => ?_,
          L', fun c => absurd c (by decide), fun _ => w.congr hk', ?_,
          ends.cont late hcb hv ht hcc, shape, fun _ => blocks blk1,
          ⟨fun c => absurd c (by decide), fun _ => ?_⟩⟩
        · rw [show fuel + (k1 + k2) = fuel + k2 + k1 by omega, run1, run2]
        · refine GF.mono (fun _ _ c => Or.inl c) |>.trans (GF2.mono fun b k c => ?_)
          rcases c with (c | c) | c
          · exact Or.inr (by rw [own_congr L' hk']; exact c)
          · refine Or.inl (Or.inr ?_)
            have := congrArg Layout.heap w.1
            rw [this] at c
            exact c
          · exact Or.inr c
        · obtain ⟨bs, sup, two, arr⟩ := new1.early (by decide)
          refine ⟨bs, .store sup (new2.late hq), two, fun b hb => ?_⟩
          obtain ⟨_, e1, e2, e3, _⟩ := kept_fields hk'
          unfold ArrayObj
          rw [e1, e2, e3]
          exact arr b hb
      · have hL1 := (hnm hp).1
        subst hL1
        have F := (hnm hp).2
        obtain ⟨hk, hpos⟩ := kept_of_arm hp harm
        have hblk1 : idx q ≤ 9 → g'.currBlockNo ≠ BitVec.intMax 32 := by
          intro hq
          have hpc9 : idx pc ≤ 8 := by
            by_contra c
            have := late.2.1 (by omega)
            omega
          have hne : pc ≠ .blkhdr6 := by
            rintro rfl
            exact absurd hpc9 (by decide)
          rw [hcb, if_neg hne]
          exact hblk (by omega)
        obtain ⟨k2, hk2, l2, m2, run2, L', h4, h3, GF2, ends, shape, blocks, new2⟩ :=
          go_run E hc n q L1 g' x' s1 m1
          (F.stackRoom hroom) hinv1 hrep1 (henv.next F hk hpos late hv) hblk1 (by omega)
        refine ⟨k1 + k2, by unfold armMax outMax at *; nlinarith, l2, m2, fun fuel => ?_,
          L', fun c => ?_, fun c => ?_, ?_, ends.cont late hcb hv ht hcc, shape,
          fun b => blocks ((b.preserves F.obj).congr hk), ⟨fun c => ?_, fun c => ?_⟩⟩
        · rw [show fuel + (k1 + k2) = fuel + k2 + k1 by omega, run1, run2]
        · obtain ⟨e1, e2⟩ := h4 (late.1 (by omega))
          exact ⟨e1, e2.trans hk⟩
        · by_cases hq : idx q ≤ 3
          · exact (h3 hq).mono (le_of_eq F.size.symm)
          · obtain ⟨e1, e2⟩ := h4 (by omega)
            rw [e1]
            exact workspaces_none L1 m (noArrays_of hinv c (e2.trans hk))
        · refine (F.growing.mono fun _ _ c => Or.inl (Or.inl c)).trans (GF2.mono fun b k c => ?_)
          rcases c with c | c
          · exact Or.inl (by rw [reach_congr L1 hk] at c; exact c)
          · exact Or.inr c
        · exact (F.mono fun _ _ _ => trivial).trans (new2.late (late.1 (by omega)))
        · by_cases hq : idx q ≤ 3
          · obtain ⟨bs, sup, two, arr⟩ := new2.early hq
            exact ⟨bs, sup.after F, two, arr⟩
          · exact ⟨[], .store (.store .start F) (new2.late (by omega)), by simp, by simp⟩
    | finish =>
      have hsym := armF_finish hF
      have hp : pc ≠ .magic4 := by
        rintro rfl
        exact absurd hsym (by decide)
      have hL1 := (hnm hp).1
      subst hL1
      have F := (hnm hp).2
      obtain ⟨g', hcb, hv, ht, hcc, hat⟩ := post
      have harm : (Parser.arm pc).run.run s = Parser.finishBlock.run.run s1 := by
        rw [arm_run_armF, hF]
        rfl
      rcases hfb : Parser.finishBlock.run.run s1 with ⟨r2, s2⟩
      have hk2' := kept_of_arm hp (harm.trans hfb)
      have hkf := keeps_finish.out s1
      rw [hfb] at hkf
      have hk : kept s1 = kept s := hkf.1.symm.trans hk2'.1
      have hroom1 := F.stackRoom hroom
      have env' : ArmEnv E .mtf1 L1 g' s1 m1 := by
        refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ hv2 => ?_⟩
        rw [reach_congr L1 hk]
        exact (henv.printing (hv ▸ hv2)).frame (F.mono fun _ _ c => Or.inl c)
      have rand' : s1.blockRandomised = true → RandHead E (Own L1 s1) m1 := fun _ =>
        randHead_mono (henv.rand.frame F fun _ _ c => Or.inl c) fun b k c => by
          rw [own_congr L1 hk] at c
          exact Or.inl c
      have hcap : s1.tt.size ≤ cap s1 := by
        have ic := hat.inv.toInvCommon
        have sym := ic.symbols (by decide) (by decide)
        have := sym.nblock_le
        rw [sym.nblockMAX] at this
        exact this
      have hsize : s1.tt.size ≤ 900000 := by
        have ic := hat.inv.toInvCommon
        have sym := ic.symbols (by decide) (by decide)
        have lvl := ic.level (by decide)
        have := sym.nblock_le
        rw [sym.nblockMAX] at this
        omega
      obtain ⟨k2, hk2, x2, ret, m2, run2, F2, hmatch⟩ :=
        output_run E hc L1 g' s1 l1 m1 hat env' hroom1 rand'
      rw [hfb] at hmatch
      rcases r2 with e | u
      · have hgo : (Parser.go (n + 1) pc).run.run s = (.error e, s2) := by
          rw [hgo1, harm, hfb]
        rw [hgo]
        have hb : k1 + k2 ≤ (n + 1) * armMax + outMax := by
          unfold armMax outMax at *
          nlinarith
        have F12 : Frame (Own L1 s) m m2 := F.trans (F2.mono fun b k c => by
          have := OutW_Own L1 s1 hcap b k c
          rw [own_congr L1 hk] at this
          exact this)
        have FF : GrowingFrame (fun b k => Reach L1 s b k ∨ Own L1 s2 b k) m m2 :=
          F12.growing.mono fun _ _ c => Or.inl (Or.inl c)
        have hns : ¬ idx pc ≤ 3 := by
          unfold SymL at hsym
          omega
        refine ⟨k1 + k2, hb, exitBlock L1 x2 ret, m2, fun fuel => ?_, L1, fun _ => ⟨rfl, hk2'.1⟩,
          fun c => absurd c hns, FF, ?_, hinv.toInvCommon.shape.congr hk2'.1,
          fun b => (b.preserves FF.obj).congr hk2'.1, .of_frame F12⟩
        · rw [show fuel + (k1 + k2) = fuel + k2 + k1 by omega, run1, run2]
        · cases e with
          | dataError =>
            obtain ⟨rfl, rfl, hf⟩ := hmatch
            exact ⟨x2, rfl, hf⟩
          | block o =>
            obtain ⟨hs2, rfl, hnb, hfast, hsmall, hstate⟩ := hmatch
            obtain ⟨x1, -, hrep1⟩ := hat.at_
            have ar := hat.inv.arrays (by decide)
            have hll4 : s1.hasLl4 = true →
                IntBytes m2 L1.lb L1.l ((s1.tt.size + 1) / 2) := fun e => by
              have := (hsmall (ar.2.2.symm.trans e)).links.int
              rwa [block_length] at this
            have hne : pc ≠ .blkhdr6 := by
              rintro rfl
              exact absurd hsym (by decide)
            have hsym' := hsym
            unfold SymL at hsym'
            subst hs2
            refine ⟨s1, x2, rfl, hfb, rfl, hnb, hfast, hsmall, hstate, g', ?_, hv, ht, hcc,
              inv_nextBlock hat.inv.toInvCommon,
              rep_nextBlock x2 hrep1 hat.inv.toInvCommon F2 hll4,
              ⟨fun _ => by decide, fun _ _ => by decide, fun c => absurd c (by omega)⟩⟩
            rw [hcb, if_neg hne]
            unfold bump
            rw [if_neg (by omega)]
            exact (BitVec.add_zero _).symm
          | needInput => exact hmatch.elim
          | streamEnd => exact hmatch.elim
          | dataErrorMagic => exact hmatch.elim
          | memError => exact hmatch.elim
      · exact hmatch.elim

end Bzip2.Bridge.Fn.BZ2_decompress
