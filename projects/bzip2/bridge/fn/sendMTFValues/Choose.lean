import fn.sendMTFValues.ChooseGroup
import fn.sendMTFValues.StateFill
import fn.BZ2_hbMakeCodeLengths.Spec

/-!
# `sendMTFValues`: choosing the tables (`compress.c:267-452`)

`choose_sect`: the first section of `sendMTFValues` (`State.lean`, `ChooseSect`). From the block
after the entry to `compress.c:455`, with `BZ2_hbMakeCodeLengths` as its `Spec` says, the run
changes only `selector`, `len`, `rfreq`, `len_pack`, `cost` and `fave`, and leaves in `len` and
`selector` the Oracle's `choose` of the block's symbols.

* `lengths_run`: the calls of `BZ2_hbMakeCodeLengths` (`compress.c:449-451`);
* `iteration_run`: one of the four iterations is the Oracle's `improve`;
* `iterations_run`: the four of them.

The other parts are in `ChooseInit` (the initial tables), `ChooseClear` (what an iteration starts
with), `ChooseCost`, `ChooseCount` and `ChooseGroup` (the loop over the groups).
-/

namespace Bzip2.Bridge.Fn.sendMTFValues

open Bzip2.Bridge
open Bzip2.Oracle.Compress.Huffman (choose numTables makeCodeLengths maxCodeLen numIters)
open Bzip2.Proofs.Huffman.Choose (symbolFreq improve passes groupsLoop)
open Bzip2.Proofs.Huffman.Loops
open private initialLens from Bzip2.Oracle.Compress.Huffman

/-! ### A call of `BZ2_hbMakeCodeLengths` -/

/-- A dead object pushed after the caller's keeps everything. -/
private theorem unchanged_push_dead (W : Nat → Nat → Prop) (m : Mem) (o : Obj)
    (ho : o.live = false) : Unchanged W m (m.push o) where
  size_le := by simp
  old b o' h := by
    have := lt_of_get? h
    refine ⟨o'.bytes, ?_, rfl, fun _ _ => rfl⟩
    rw [Array.getElem?_push, if_neg (by omega)]
    exact h
  new b o' hb h := by
    rw [Array.getElem?_push] at h
    split at h
    · cases Option.some.inj h
      exact ho
    · have := lt_of_get? h
      omega

private theorem sum_range_gsum (f : Nat → Nat) (n : Nat) :
    ∑ i ∈ Finset.range n, f i = gsum f 0 n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ih, gsum_succ, Nat.zero_add]

/-- The lengths made from the counts `rf`. -/
def newLens (rf : Array (Array Nat)) : Array (Array Nat) :=
  rf.map fun f => makeCodeLengths f maxCodeLen

section
variable (E : Env) (c : Call) (st iter k : Nat)

private def callHead (t : Nat) : Label :=
  .bb2094 (BitVec.ofNat 32 t) (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0)
    (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
    (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)

variable (hmk : BZ2_hbMakeCodeLengths.Spec E (E.call "BZ2_hbMakeCodeLengths"))
include hmk

/-- **One call** (`compress.c:450-451`): `len[t]` becomes the Oracle's lengths of the counts
`rfreq[t]`. -/
private theorem call_run (t : Nat) (ht : t < c.nGroups) (rf : Array (Array Nat)) (n : Nat)
    (hn : n ≤ c.nMTF) (hok : CountsOK rf c.nGroups c.alpha n) (m : Mem) (h : AtCut E c st m)
    (hr : RfAt m c rf) :
    ∃ m', Run E 1 (.bb2096 (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0)
          (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
          (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter)
          (BitVec.ofNat 32 k) (BitVec.ofNat 32 t)) m (callHead c st iter k (t + 1)) m' ∧
      Unchanged (InField c (37708 + 258 * t) c.alpha) m m' ∧
      ∀ v < c.alpha, (bytesOf m' c.sb)[c.so + 37708 + 258 * t + v]! =
        .val (BitVec.ofNat 8 (((newLens rf)[t]!)[v]!)) := by
  have H := h.hyps
  have hg := nGroups_bounds c
  have ha := alpha_bounds H.toInputs
  have so8 := H.s_align
  have hmtf := H.nMTF_le
  have htr : t < rf.size := by rw [hok.shape.1]; exact ht
  have hF : (rf[t]!).size = c.alpha := hok.shape.2 t htr
  obtain ⟨o, ho, hlive, hwr, hsize⟩ := H.s_obj
  have hbytes : bytesOf m c.sb = o.bytes := bytesOf_eq ho
  have pre : BZ2_hbMakeCodeLengths.Hyps m c.sb (c.so + 37708 + 258 * t) c.sb
      (c.so + 45448 + 1032 * t) o o (rf[t]!) :=
    { len_obj := ho
      len_live := hlive
      len_writable := hwr
      len_size := by omega
      freq_obj := ho
      freq_live := hlive
      freq_align := by omega
      freq_size := by omega
      freq := fun v hv => by
        rw [hF] at hv
        rw [← hbytes, hr t ht v hv, bsW.decode_encode32]
      alpha_ge := by omega
      alpha_le := by omega
      sum_le := by
        rw [sum_range_gsum, hF]
        exact le_trans (hok.sum t ht) (le_trans hn (by omega)) }
  have args : [Val.ptr (.mem c.sb (c.so + 37708 + 258 * t : Nat)),
        .ptr (.mem c.sb (c.so + 45448 + 1032 * t : Nat)),
        .int 32 (BitVec.ofNat 32 c.alpha), .int 32 (17 : BitVec 32)] =
      BZ2_hbMakeCodeLengths.callArgs c.sb (c.so + 37708 + 258 * t) c.sb
        (c.so + 45448 + 1032 * t) (rf[t]!) 17 := by
    unfold BZ2_hbMakeCodeLengths.callArgs
    rw [hF]
    rfl
  obtain ⟨r, m', hcall, -, hpost⟩ := hmk _ m h.stack
    ⟨_, _, _, _, o, o, rf[t]!, 17, args, pre, by omega, by omega⟩
  obtain ⟨Hh, W, P, hm'⟩ := hpost _ _ _ _ o o (rf[t]!) 17 args pre (by omega) (by omega)
  have lens : makeCodeLengths (rf[t]!) 17 = (newLens rf)[t]! := by
    unfold newLens
    rw [getElem!_pos (rf.map _) t (by simpa using htr), getElem!_pos rf t htr, Array.getElem_map]
    rfl
  have u : Unchanged (InField c (37708 + 258 * t) c.alpha) m m' := by
    rw [hm']
    unfold BZ2_hbMakeCodeLengths.after
    refine (((Unchanged.set ho (BZ2_hbMakeCodeLengths.putLens_size _ _ _ _) ?_).trans
      (unchanged_push_dead _ _ _ rfl)).trans (unchanged_push_dead _ _ _ rfl)).trans
      (unchanged_push_dead _ _ _ rfl)
    intro i hi
    rcases Nat.lt_or_ge i o.bytes.size with hlt | hge
    · rw [BZ2_hbMakeCodeLengths.putLens_get _ _ _ _ _ hlt, if_neg]
      intro x
      exact hi ⟨rfl, by omega, by omega⟩
    · rw [getElem!_neg _ _ (by rw [BZ2_hbMakeCodeLengths.putLens_size]; omega),
        getElem!_neg _ _ (by omega)]
  have new : ∀ v < c.alpha, (bytesOf m' c.sb)[c.so + 37708 + 258 * t + v]! =
      .val (BitVec.ofNat 8 (((newLens rf)[t]!)[v]!)) := by
    intro v hv
    have at_m' : m'[c.sb]? = some { o with
        bytes := BZ2_hbMakeCodeLengths.putLens o.bytes (c.so + 37708 + 258 * t)
          (makeCodeLengths (rf[t]!) 17) (rf[t]!).size } := by
      rw [hm']
      unfold BZ2_hbMakeCodeLengths.after
      have := lt_of_get? ho
      simp only [Array.set!_eq_setIfInBounds, Array.getElem?_push, Array.size_push,
        Array.size_setIfInBounds]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        Array.getElem?_setIfInBounds_self_of_lt this]
    rw [bytesOf_eq at_m']
    simp only
    rw [BZ2_hbMakeCodeLengths.putLens_get _ _ _ _ _ (by omega), if_pos (by omega), lens,
      show c.so + 37708 + 258 * t + v - (c.so + 37708 + 258 * t) = v by omega]
  refine ⟨m', Run.one ?_, u, new⟩
  have g1 : (gep (.mem c.sb c.so) [37708]).run m = .ok (.mem c.sb (c.so + 37708 : Nat), m) :=
    gepN H.s_obj _ 37708 _ rfl (by omega)
  have g2 : (gep (.mem c.sb (c.so + 37708 : Nat)) [(t : Int) * 258]).run m =
      .ok (.mem c.sb (c.so + 37708 + 258 * t : Nat), m) :=
    gepN H.s_obj _ (258 * t) _ (by omega) (by omega)
  have g3 : (gep (.mem c.sb (c.so + 37708 + 258 * t : Nat)) []).run m =
      .ok (.mem c.sb (c.so + 37708 + 258 * t : Nat), m) :=
    gep0 H.s_obj _ (by omega) (by omega)
  have g4 : (gep (.mem c.sb c.so) [45448]).run m = .ok (.mem c.sb (c.so + 45448 : Nat), m) :=
    gepN H.s_obj _ 45448 _ rfl (by omega)
  have g5 : (gep (.mem c.sb (c.so + 45448 : Nat)) [(t : Int) * 1032]).run m =
      .ok (.mem c.sb (c.so + 45448 + 1032 * t : Nat), m) :=
    gepN H.s_obj _ (1032 * t) _ (by omega) (by omega)
  have g6 : (gep (.mem c.sb (c.so + 45448 + 1032 * t : Nat)) []).run m =
      .ok (.mem c.sb (c.so + 45448 + 1032 * t : Nat), m) :=
    gep0 H.s_obj _ (by omega) (by omega)
  have inc : (add true false (Bits.ofBitVec (BitVec.ofNat 32 t))
      (Bits.ofBitVec (1 : BitVec 32))).run m' =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (t + 1)), m') := inc32 t (by omega) m'
  have hcall' : (E.call "BZ2_hbMakeCodeLengths"
      [.ptr (.mem c.sb (c.so + 37708 + 258 * t : Nat)),
        .ptr (.mem c.sb (c.so + 45448 + 1032 * t : Nat)),
        .int 32 (Bits.ofBitVec (BitVec.ofNat 32 c.alpha)),
        .int 32 (Bits.ofBitVec (17 : BitVec 32))]).run m = .ok (r, m') := hcall
  simp only [step, callHead, bb2096, run_bind, run_pure, bits_simp, g1, idx32 t (by omega), g2,
    g3, g4, g5, g6, hcall', inc]

/-- **The calls** (`compress.c:449-451`): `len[t]` for the tables `t < nGroups`. -/
private theorem lengths_run (rf : Array (Array Nat)) (cnt : Nat) (hcnt : cnt ≤ c.nMTF)
    (hok : CountsOK rf c.nGroups c.alpha cnt) :
    ∀ n t, t + n = c.nGroups → ∀ m, AtCut E c st m → RfAt m c rf →
      LenAt m c (newLens rf) t →
      ∃ m', Run E (n * 2 + 1) (callHead c st iter k t) m
          (.bb2108 (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0)
            (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
            (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter)
            (BitVec.ofNat 32 k)) m' ∧
        Unchanged (InField c 37708 1548) m m' ∧ LenAt m' c (newLens rf) c.nGroups := by
  have hg := nGroups_bounds c
  intro n
  induction n with
  | zero =>
    intro t ht m _ _ hl
    have e : t = c.nGroups := by omega
    subst e
    refine ⟨m, Run.one ?_, Unchanged.refl _ _, hl⟩
    simp only [step, callHead, bb2094, run_bind,
      br_slt c.nGroups c.nGroups (by omega) (by omega), Nat.lt_irrefl, decide_false,
      Bool.false_eq_true, ↓reduceIte, run_pure]
  | succ n ih =>
    intro t ht m h hr hl
    have H := h.hyps
    have ha := (alpha_bounds H.toInputs).2
    have hlt : t < c.nGroups := by omega
    have b1 : Run E 1 (callHead c st iter k t) m (.bb2096 (.mem c.sb c.so)
        (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
        (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
        (BitVec.ofNat 32 t)) m := by
      refine Run.one ?_
      simp only [step, callHead, bb2094, run_bind,
        br_slt t c.nGroups (by omega) (by omega), hlt, decide_true, ↓reduceIte, run_pure]
    obtain ⟨m1, r1, u1, f1⟩ := call_run E c st iter k hmk t hlt rf cnt hcnt hok m h hr
    have w1 : Unchanged (chooseWrites c st) m m1 := u1.mono fun _ _ ⟨e, x, y⟩ =>
      Or.inr (Or.inl ⟨e, by omega, by omega⟩)
    have h1 := h.of_chooseWrites w1
    have rf1 : RfAt m1 c rf :=
      hr.frame u1 H.s_obj.lt ha fun i _ _ x => by unfold InField at x; omega
    have l1 : LenAt m1 c (newLens rf) (t + 1) := by
      intro j hj v hv
      rcases Nat.lt_or_ge j t with hjt | hjt
      · rw [u1.byte H.s_obj.lt (by unfold InField; omega)]
        exact hl j hjt v hv
      · have : j = t := by omega
        subst this
        exact f1 v hv
    obtain ⟨m', r, u, f⟩ := ih (t + 1) (by omega) m1 h1 rf1 l1
    exact ⟨m', ((b1.trans r1).trans r).mono (by omega),
      (u1.mono fun _ _ ⟨e, x, y⟩ => ⟨e, by omega, by omega⟩).trans u, f⟩

end

/-! ### The iterations -/

theorem newLens_ok {rf : Array (Array Nat)} {nG alpha n : Nat} (h : CountsOK rf nG alpha n)
    (h2 : 2 ≤ alpha) (h258 : alpha ≤ 258) : LenOK (newLens rf) nG alpha := by
  have row : ∀ t < nG, (newLens rf)[t]! = makeCodeLengths (rf[t]!) maxCodeLen := by
    intro t ht
    have htr : t < rf.size := by rw [h.shape.1]; exact ht
    unfold newLens
    rw [getElem!_pos (rf.map _) t (by simpa using htr), getElem!_pos rf t htr, Array.getElem_map]
  have spec : ∀ t < nG, (makeCodeLengths (rf[t]!) maxCodeLen).size = alpha ∧
      ∀ l ∈ makeCodeLengths (rf[t]!) maxCodeLen, 1 ≤ l ∧ l ≤ 17 := by
    intro t ht
    have htr : t < rf.size := by rw [h.shape.1]; exact ht
    have hs := h.shape.2 t htr
    have := Bzip2.Proofs.Huffman.Tables.table_lengths (rf[t]!) (by omega) (by omega)
    exact ⟨this.1.trans hs, this.2.1⟩
  refine ⟨by simp [newLens, h.shape.1], fun t ht => ?_, fun t ht v hv => ?_⟩
  · rw [row t ht]
    exact (spec t ht).1
  · rw [row t ht]
    have hv' : v < (makeCodeLengths (rf[t]!) maxCodeLen).size := by
      rw [(spec t ht).1]; exact hv
    rw [getElem!_pos _ v hv']
    exact ((spec t ht).2 _ (Array.getElem_mem hv')).2

/-- The lengths and the selectors after `it` iterations, from the initial tables. -/
def after (c : Call) (it : Nat) : Array (Array Nat) × Array Nat :=
  (List.range' 0 it).foldl (fun s _ => improve c.mtfv c.nGroups c.alpha s.1) (initTables c, #[])

theorem after_succ (c : Call) (it : Nat) :
    after c (it + 1) = improve c.mtfv c.nGroups c.alpha (after c it).1 := by
  unfold after
  rw [List.range'_concat]
  simp

/-- After the four iterations: the tables and the selectors of the Oracle's `choose`. -/
theorem tables_after (c : Call) :
    c.tables.len = (after c numIters).1 ∧ c.tables.selector = (after c numIters).2 := by
  have init : initialLens (symbolFreq c.mtfv c.alpha) c.alpha c.mtfv.size
      (numTables c.mtfv.size) = initTables c := initialLens_eq _ _ _ _
  have p : passes c.mtfv c.alpha = after c numIters := by
    unfold passes after
    rw [init]
    rfl
  unfold Call.tables
  rw [Bzip2.Proofs.Huffman.Choose.choose_eq_copy, Bzip2.Proofs.Huffman.Choose.chooseCopy_eq]
  exact ⟨by rw [← p], by rw [← p]⟩

section
variable (E : Env) (c : Call) (st : Nat)
variable (hmk : BZ2_hbMakeCodeLengths.Spec E (E.call "BZ2_hbMakeCodeLengths"))
include hmk

/-- **One iteration** (`compress.c:322-452`) is the Oracle's `improve`. -/
private theorem iteration_run (iter : Nat) (hi : iter < 4) (nsel : Bits 32)
    (len : Array (Array Nat)) (hok : LenOK len c.nGroups c.alpha) (m : Mem)
    (h : AtCut E c st m) (hl : LenAt m c len c.nGroups) :
    ∃ m', Run E 40000000 (iterHead c st nsel iter) m
        (iterHead c st (BitVec.ofNat 32 c.nSelectors) (iter + 1)) m' ∧
      Unchanged (chooseWrites c st) m m' ∧ AtCut E c st m' ∧
      LenOK (improve c.mtfv c.nGroups c.alpha len).1 c.nGroups c.alpha ∧
      LenAt m' c (improve c.mtfv c.nGroups c.alpha len).1 c.nGroups ∧
      SelAt m' c (improve c.mtfv c.nGroups c.alpha len).2 := by
  have H := h.hyps
  have hg := nGroups_bounds c
  have ha := alpha_bounds H.toInputs
  have hmtf := H.nMTF_le
  have so8 := H.s_align
  have hsel : c.nSelectors ≤ 18002 := by unfold Call.nSelectors; omega
  obtain ⟨m1, r1, u1, h1, l1, rf1, fv1, p1⟩ := clear_run E c st iter nsel hi len hok m h hl
  have inv : GroupInv E c st len 0 0 (fun _ => 0) m1 :=
    { cut := h1
      lens := l1
      pack := p1
      rf := rf1
      sel := fun i hi => by simp [grps] at hi
      fave := fv1
      fave_le := fun _ _ => Nat.le_refl _
      totc_le := Nat.zero_le _
      counts := by
        rw [Nat.mul_zero, Nat.zero_min]
        exact countsOK_zero _ _ }
  obtain ⟨totc, F, m2, r2, u2, h2⟩ := groups_run E c st iter len hok c.nSelectors 0 (by omega)
    0 _ m1 inv
  rw [Nat.mul_zero, Nat.zero_min] at r2
  have H2 := h2.cut.hyps
  have e : min (50 * c.nSelectors) c.nMTF = c.nMTF := by
    unfold Call.nSelectors
    omega
  have counts := h2.counts
  rw [e] at counts
  have imp : improve c.mtfv c.nGroups c.alpha len =
      (newLens (grps c.mtfv c.nGroups c.alpha len c.nSelectors).2,
        (grps c.mtfv c.nGroups c.alpha len c.nSelectors).1) := by
    unfold improve
    rw [groupsLoop_eq]
    rfl
  have v : BitVec.sle (3 : BitVec 32) c.verbosity = false := by
    rw [BitVec.sle, show (3 : BitVec 32).toInt = 3 from rfl, decide_eq_false_iff_not]
    have := H.verbosity_lt
    omega
  have g656 : (gep (.mem c.sb c.so) [656]).run m2 = .ok (.mem c.sb (c.so + 656 : Nat), m2) :=
    gepN H2.s_obj _ 656 _ rfl (by omega)
  have l656 : (load 32 (.mem c.sb (c.so + 656 : Nat)) 8).run m2 =
      .ok (Bits.ofBitVec c.verbosity, m2) :=
    load_32 H2.s_obj _ 8 _ (by omega) (by omega) H2.verbosity_word
  have b3 : Run E 2 (groupsExit c st iter c.nSelectors totc) m2
      (callHead c st iter c.nSelectors 0) m2 := by
    have t1 : Run E 1 (groupsExit c st iter c.nSelectors totc) m2 (.bb2093 (.mem c.sb c.so)
        (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
        (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter)
        (BitVec.ofNat 32 c.nSelectors)) m2 := by
      refine Run.one ?_
      simp only [step, groupsExit, bb2071, run_bind, run_pure, bits_simp, g656, l656, v,
        Bits.run_branch, Bool.false_eq_true, ↓reduceIte]
    refine t1.trans (Run.one ?_)
    simp only [step, callHead, bb2093, run_pure]
    rfl
  obtain ⟨m3, r4, u4, l3⟩ := lengths_run E c st iter c.nSelectors hmk _ c.nMTF le_rfl counts
    c.nGroups 0 (by omega) m2 h2.cut h2.rf (fun t ht => by omega)
  have w4 : Unchanged (chooseWrites c st) m2 m3 := u4.mono fun _ _ x => Or.inr (Or.inl x)
  have h3 := h2.cut.of_chooseWrites w4
  have b5 : Run E 1 (.bb2108 (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0)
        (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
        (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter)
        (BitVec.ofNat 32 c.nSelectors)) m3
      (iterHead c st (BitVec.ofNat 32 c.nSelectors) (iter + 1)) m3 := by
    refine Run.one ?_
    simp only [step, iterHead, bb2108, run_bind, run_pure, bits_simp, inc32 iter (by omega)]
  have ok' := newLens_ok counts ha.1 ha.2
  rw [imp]
  refine ⟨m3, ((((r1.trans r2).trans b3).trans r4).trans b5).mono (by omega),
    (u1.trans u2).trans w4, h3, ok', l3, ?_⟩
  intro i hi
  have hi' : i < c.nSelectors := by
    have := grps_size c.mtfv c.nGroups c.alpha len c.nSelectors
    change i < (grps c.mtfv c.nGroups c.alpha len c.nSelectors).1.size at hi
    omega
  rw [u4.byte H2.s_obj.lt (by unfold InField; omega)]
  exact h2.sel i hi

/-- The iterations from `it` on (`compress.c:322`). -/
private theorem iterations_run :
    ∀ n it, it + n = 4 → ∀ (nsel : Bits 32) (m : Mem), AtCut E c st m →
      LenOK (after c it).1 c.nGroups c.alpha → LenAt m c (after c it).1 c.nGroups →
      (n = 0 → nsel = Bits.ofBitVec (BitVec.ofNat 32 c.nSelectors) ∧ SelAt m c (after c it).2) →
      ∃ m', Run E (n * 40000000 + 1) (iterHead c st nsel it) m (chosenCut c st) m' ∧
        Unchanged (chooseWrites c st) m m' ∧ AtCut E c st m' ∧
        LenAt m' c (after c 4).1 c.nGroups ∧ SelAt m' c (after c 4).2 := by
  intro n
  induction n with
  | zero =>
    intro it hit nsel m h _ hl hs
    have e : it = 4 := by omega
    subst e
    obtain ⟨rfl, hsel⟩ := hs rfl
    refine ⟨m, Run.one ?_, Unchanged.refl _ _, h, hl, hsel⟩
    simp only [step, iterHead, chosenCut, bb200, run_bind,
      show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl, br_slt 4 4 (by omega) (by omega),
      Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]
  | succ n ih =>
    intro it hit nsel m h hok hl _
    obtain ⟨m1, r1, u1, h1, ok1, l1, s1⟩ := iteration_run E c st hmk it (by omega) nsel _ hok
      m h hl
    rw [← after_succ] at ok1 l1 s1
    obtain ⟨m', r, u, f⟩ := ih (it + 1) (by omega) _ m1 h1 ok1 l1 fun _ => ⟨rfl, s1⟩
    exact ⟨m', (r1.trans r).mono (by omega), u1.trans u, f⟩

/-- **The first section of `sendMTFValues`** (`compress.c:267-452`): from the block after the
entry, the run reaches `compress.c:455` within a number of blocks that does not depend on the
call, changes only `selector`, `len`, `rfreq`, `len_pack`, `cost` and `fave`, and leaves in `len`
and `selector` the tables' lengths and the selectors of the Oracle's `choose`. -/
theorem choose_sectK :
    SectK E 200000000 (AtCut E) fillCut chosenCut chooseWrites (AtChosen E) := by
  intro c st m h
  have H := h.hyps
  have hg := nGroups_bounds c
  have ha := alpha_bounds H.toInputs
  obtain ⟨m1, r1, u1, f1⟩ := fill_len E c st m H.s_obj ha.2
  have w1 : Unchanged (chooseWrites c st) m m1 := u1.mono fun _ _ x => Or.inr (Or.inl x)
  have h1 := h.of_chooseWrites w1
  obtain ⟨m2, r2, u2, l2⟩ := init_tables E c st m1 h1 f1
  have w2 : Unchanged (chooseWrites c st) m1 m2 := u2.mono fun _ _ x => Or.inr (Or.inl x)
  have h2 := h1.of_chooseWrites w2
  obtain ⟨m3, r3, u3, h3, l3, s3⟩ := iterations_run E c st hmk 4 0 rfl _ m2 h2
    (initTables_ok c) l2 (by omega)
  have r1' : Run E 3121 (fillCut c st) m (.bb88 (.mem c.sb c.so) (.mem (st : Nat) 0)
      (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
      (BitVec.ofNat 32 c.alpha)) m1 := ⟨_, by omega, r1⟩
  obtain ⟨k, hk, r⟩ := (r1'.trans r2).trans r3
  have t := tables_after c
  have sizes := sizes_of_hyps H
  refine ⟨k, by omega, m3, r, (w1.trans w2).trans u3, h3, ?_⟩
  refine ⟨sizes.1, sizes.2, fun t' ht v hv => ?_, fun i hi => ?_⟩
  · rw [t.1]
    exact l3 t' ht v hv
  · rw [t.2]
    refine s3 i ?_
    change i < (after c numIters).2.size
    rw [← t.2, sizes.2]
    exact hi

/-- `choose_sectK` as `State.lean` states the first section, `ChooseSect`. -/
theorem choose_sect : ChooseSect E := (choose_sectK E hmk).sect

end

end Bzip2.Bridge.Fn.sendMTFValues
