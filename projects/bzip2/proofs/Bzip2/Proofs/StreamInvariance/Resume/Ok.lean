import Bzip2.Proofs.StreamInvariance.Machine
import Bzip2.Proofs.StreamInvariance.Resume.Arms
import Bzip2.Proofs.StreamInvariance.Resume.Read
import Bzip2.Proofs.Huffman.DecodeTables

/-!
# Stream invariance: what every state the parser reaches satisfies

`ParserOk m pc` is what the state `m` of the parser satisfies at the label `pc` it is to go on
at. It is what the proof that `Parser.run`'s fuel is enough needs: `go` is given `bsLive` plus 8
per byte of the window plus two arms, and every arm takes at least one bit (`ok_nb`), so a call
ends, in `Ret.needInput` or otherwise, before the fuel does. An arm reads `nb pc m` bits, which is
`zn` for the first bits of a symbol (`decompress.c:88-89`), so the invariant has to say that `zn`
is not 0 at the symbol labels. That is where a table starts reading, `minLen`, from the code
lengths that `codingCheck` bounds by 1 and 20 (`decompress.c:327`); the table is `tables[gSel]`,
and `gSel` is a selector (`decompress.c:76-88`), which `undoMtf` makes of the unary codes
(`decompress.c:308-320`) and which names one of the tables however the codes read.

What is proved:
* `ParserOk` (`Wf`, the tables and the code lengths read so far; `At`, what holds at the label:
  the selectors name a table, the table and `zn` of the symbol being read, the code length being
  adjusted), `parserOk_init`, `parserOk_win` (the windows and the allocator are not part of it)
  and `parserOk_blkhdr1` (the label a block is followed by).
* `cont_out`: the code after an arm's read keeps it, whatever the bits read: it goes on at a
  state that is `ParserOk` at the next label, and ends the call in a state that is `ParserOk` at
  the label it started at, however far through the arm it got. The arms of the symbols are
  `Resume.Sim`'s (`sim_lookup`), the others are run (`cont_simp`) and their branches closed.
* `ok_nb`, `ok_arm` and `ok_halts`: the same for the whole arm, `GET_BITS` included
  (`Resume.Read.run_getBits`): the read that ran out of input leaves the filled state at the arm's
  own label.
-/

namespace Bzip2.Proofs.StreamInvariance.Resume.Ok

open Bzip2.Oracle Bzip2.Oracle.Stream.Decompress Bzip2.Oracle.Stream.Decompress.Machine
  Bzip2.Proofs.StreamInvariance.Machine Bzip2.Proofs.StreamInvariance.Resume.Arms
  Bzip2.Proofs.StreamInvariance.Resume.Sim Bzip2.Proofs.StreamInvariance.Resume.Read

/-! ### The facts -/

/-- Every entry of `a` is below `n`. -/
def AllLt (a : Array Nat) (n : Nat) : Prop := ∀ x ∈ a, x < n

/-- What holds at every label: every table made so far starts reading at one bit or more
(`decompress.c:337-353`: `minLen` is the least code length, and a code length is 1 to 20,
`decompress.c:327`), and so does every code length of the table being read. -/
def Wf (m : State) : Prop :=
  (∀ t ∈ m.tables, 1 ≤ t.minLen) ∧ ∀ l ∈ m.row, 1 ≤ l.toNat

/-- While the tables are read: there is at least one table, every selector names one, and the
number of tables made is `t`. -/
def CodeTab (m : State) : Prop :=
  0 < m.nGroups ∧ AllLt m.selector m.nGroups ∧ m.t = m.tables.size

/-- While the symbols are read: every selector names a table (there is one), the table of the
group exists, and the code being read has at least one bit (`zn`). -/
def SymTab (m : State) : Prop :=
  0 < m.tables.size ∧ AllLt m.selector m.tables.size ∧ m.gSel < m.tables.size ∧ 1 ≤ m.zn

/-- What holds at the label `pc` besides `Wf`. -/
def At : Pc → State → Prop
  | .selector2 | .selector3 => fun m => 0 < m.nGroups
  | .coding1 | .coding3 => CodeTab
  | .coding2 => fun m => CodeTab m ∧ 1 ≤ m.curr ∧ m.curr ≤ 20
  | .mtf1 | .mtf2 | .mtf3 | .mtf4 | .mtf5 | .mtf6 => SymTab
  | _ => fun _ => True

/-- What every state the parser reaches satisfies, at the label it is to go on at. -/
def ParserOk (m : State) (pc : Pc) : Prop := Wf m ∧ At pc m

/-- `ParserOk` is about the tables, the code lengths, the selectors and a few counters only. -/
theorem parserOk_congr {m₁ m₂ : State} {pc : Pc} (h : ParserOk m₁ pc)
    (h1 : m₂.tables = m₁.tables) (h2 : m₂.row = m₁.row) (h3 : m₂.selector = m₁.selector)
    (h4 : m₂.nGroups = m₁.nGroups) (h5 : m₂.t = m₁.t) (h6 : m₂.curr = m₁.curr)
    (h7 : m₂.gSel = m₁.gSel) (h8 : m₂.zn = m₁.zn) : ParserOk m₂ pc := by
  cases pc <;>
    simpa only [ParserOk, Wf, At, CodeTab, SymTab, AllLt, h1, h2, h3, h4, h5, h6, h7, h8] using h

/-! ### Entries of arrays -/

/-- An entry of an array of numbers below `n > 0`: out of range it is 0. -/
theorem allLt_get {a : Array Nat} {n : Nat} (hn : 0 < n) (h : AllLt a n) (i : Nat) :
    a[i]! < n := by
  by_cases hi : i < a.size
  · rw [getElem!_pos a i hi]
    exact h _ (Array.getElem_mem hi)
  · rw [getElem!_neg a i hi]
    exact hn

/-- Setting an entry to a number below `n`. -/
theorem allLt_set {a : Array Nat} {n i x : Nat} (h : AllLt a n) (hx : x < n) :
    AllLt (a.set! i x) n := by
  intro y hy
  rcases Array.mem_or_eq_of_mem_setIfInBounds hy with hy | rfl
  · exact h y hy
  · exact hx

/-- Pushing a number below `n`. -/
theorem allLt_push {a : Array Nat} {n x : Nat} (h : AllLt a n) (hx : x < n) :
    AllLt (a.push x) n := by
  intro y hy
  rcases Array.mem_push.1 hy with hy | rfl
  · exact h y hy
  · exact hx

/-- A weaker bound. -/
theorem allLt_mono {a : Array Nat} {n n' : Nat} (h : AllLt a n) (hn : n ≤ n') : AllLt a n' :=
  fun x hx => Nat.lt_of_lt_of_le (h x hx) hn

/-- The entry of a table list whose tables all start reading at one bit or more. -/
theorem minLen_get {ts : Array Bzip2.Oracle.Decompress.Huffman.Tables}
    (h : ∀ t ∈ ts, 1 ≤ t.minLen) {i : Nat} (hi : i < ts.size) : 1 ≤ ts[i]!.minLen := by
  rw [getElem!_pos ts i hi]
  exact h _ (Array.getElem_mem hi)

/-! ### The selectors the move-to-front code is undone to -/

/-- A step of `undoMtf`: the shifts of the list, and the selector pushed. -/
def mtfStep (s : Array Nat × Array Nat) (v : Nat) : Array Nat × Array Nat :=
  (((List.range' 0 v).foldl (fun pos k => pos.set! (v - k) pos[v - k - 1]!) s.1).set! 0 s.1[v]!,
    s.2.push s.1[v]!)

/-- `undoMtf` as a fold. -/
theorem undoMtf_eq (n : Nat) (sel : Array Nat) :
    Parser.undoMtf n sel =
      (sel.foldl mtfStep (Array.range n, Array.emptyWithCapacity sel.size)).2 := by
  unfold Parser.undoMtf
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, Array.forIn_pure_yield_eq_foldl, pure_bind, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  rfl

/-- The shifts keep the entries below `n`. -/
theorem allLt_shift {n : Nat} (hn : 0 < n) (v : Nat) (l : List Nat) :
    ∀ pos : Array Nat, AllLt pos n →
      AllLt (l.foldl (fun pos k => pos.set! (v - k) pos[v - k - 1]!) pos) n := by
  induction l with
  | nil => intro pos h; exact h
  | cons k l ih => intro pos h; exact ih _ (allLt_set h (allLt_get hn h _))

/-- The steps keep the list and the selectors below `n`, whatever the codes. -/
theorem allLt_mtfStep {n : Nat} (hn : 0 < n) (l : List Nat) :
    ∀ s : Array Nat × Array Nat, AllLt s.1 n → AllLt s.2 n →
      AllLt (l.foldl mtfStep s).1 n ∧ AllLt (l.foldl mtfStep s).2 n := by
  induction l with
  | nil => intro s h1 h2; exact ⟨h1, h2⟩
  | cons v l ih =>
    intro s h1 h2
    exact ih _ (allLt_set (allLt_shift hn v _ _ h1) (allLt_get hn h1 v))
      (allLt_push h2 (allLt_get hn h1 v))

/-- The selectors are all below the number of tables, whatever the codes: an entry that is out
of range reads as the first table (`m.selector[k]!` is 0, there is a table). -/
theorem allLt_undoMtf {n : Nat} (hn : 0 < n) (sel : Array Nat) :
    AllLt (Parser.undoMtf n sel) n := by
  rw [undoMtf_eq, ← Array.foldl_toList]
  refine (allLt_mtfStep hn sel.toList _ ?_ ?_).2
  · intro x hx
    simpa using hx
  · intro x hx
    simp at hx

/-! ### The code lengths -/

/-- The least code length is at least 1 when every one is. -/
theorem one_le_foldl_min (row : Array UInt8) (h : ∀ l ∈ row, 1 ≤ l.toNat) :
    1 ≤ row.foldl (fun a l => min a l.toNat) 32 := by
  rw [← Array.foldl_toList]
  have key : ∀ (l : List UInt8) (a : Nat), 1 ≤ a → (∀ x ∈ l, 1 ≤ x.toNat) →
      1 ≤ l.foldl (fun a l => min a l.toNat) a := by
    intro l
    induction l with
    | nil => intro a ha _; exact ha
    | cons x l ih =>
      intro a ha hl
      exact ih _ (Nat.le_min.2 ⟨ha, hl x (by simp)⟩) (fun y hy => hl y (by simp [hy]))
  exact key _ 32 (by omega) (fun x hx => h x (by simpa using hx))

/-- The table `createDecodeTables` makes starts reading where it is told. -/
theorem minLen_createDecodeTables (row : Array UInt8) (a b : Nat) :
    (Bzip2.Oracle.Decompress.Huffman.createDecodeTables row a b).minLen = a := by
  rw [Bzip2.Proofs.Huffman.DecodeTables.createDecodeTables_eq]

/-! ### The code of an arm, run -/

/-- Running `if c then x else y`. -/
theorem run_ite {α : Type} (c : Prop) [Decidable c] (x y : M α) (m : State) :
    (if c then x else y).run.run m = if c then x.run.run m else y.run.run m := by
  split <;> rfl

/-- Running `test p`. -/
theorem run_test (p : State → Prop) [DecidablePred p] (m : State) :
    (test p : M Bool).run.run m = (.ok (decide (p m)), m) := rfl

/-- Running `expectK`. -/
theorem run_expectK (want : UInt32) (err : Ret) (next : Pc) (uc : UInt32) (m : State) :
    (expectK want err next uc).run.run m =
      if uc != want then (.error err, m) else (.ok next, m) := by
  unfold expectK
  split <;> rfl

/-- Running `expectK` and then more code. -/
theorem run_expectK_bind {β : Type} (want : UInt32) (err : Ret) (next : Pc) (uc : UInt32)
    (f : Pc → M β) (m : State) :
    (expectK want err next uc >>= f).run.run m =
      if uc != want then (.error err, m) else (f next).run.run m := by
  unfold expectK
  split <;> rfl

/-- What the code after the read of the arm of `pc` leaves, from the state `m`: at the label it
goes on at, a state that is `ParserOk` there; when it ends the call, a state that is `ParserOk`
at `pc` and has the label it started with. -/
def Out (pc : Pc) (m : State) : Except Ret Pc × State → Prop
  | (.ok pc', m') => ParserOk m' pc'
  | (.error _, m') => ParserOk m' pc ∧ m'.pc = m.pc

/-- Runs the code of an arm after its read into the conditions it tests and the states it
leaves. -/
macro "cont_simp" : tactic => `(tactic|
  (simp only [cont]
   try simp only [run_expectK_bind, run_expectK]
   simp only [run_bind, run_pure, run_stop, run_modify, run_gets, run_modifyGet, run_ite,
     run_test, Parser.mapDone, Parser.selectorsDone, Parser.codingCheck, Parser.groupDone,
     Parser.startSymbols, Parser.symHead, bind_assoc, beq_iff_eq, decide_eq_true_eq,
     bne_iff_ne, ne_eq, Bool.or_eq_true, Bool.not_eq_true, Bool.and_eq_true]))

/-! ### The arms before the symbols -/

/-- The code lengths with one more, in 1 to 20: all at least 1. -/
theorem row_push {m : State} (hR : ∀ l ∈ m.row, 1 ≤ l.toNat) (h1 : 1 ≤ m.curr)
    (h2 : m.curr ≤ 20) : ∀ l ∈ m.row.push m.curr.toUInt8, 1 ≤ l.toNat := by
  intro l hl
  rcases Array.mem_push.1 hl with hl | rfl
  · exact hR l hl
  · simp only [Nat.toUInt8, UInt8.toNat_ofNat']
    omega

/-- A table made of code lengths that are all at least 1 starts reading at one bit or more. -/
theorem tables_push {ts : Array Bzip2.Oracle.Decompress.Huffman.Tables}
    (hT : ∀ t ∈ ts, 1 ≤ t.minLen) {row : Array UInt8} (hR : ∀ l ∈ row, 1 ≤ l.toNat) (b : Nat) :
    ∀ t ∈ ts.push (Bzip2.Oracle.Decompress.Huffman.createDecodeTables row
      (row.foldl (fun a l => min a l.toNat) 32) b), 1 ≤ t.minLen := by
  intro t ht
  rcases Array.mem_push.1 ht with ht | rfl
  · exact hT t ht
  · rw [minLen_createDecodeTables]
    exact one_le_foldl_min row hR

/-- When all the tables are made, the symbol phase starts with a table for the first group and
a code of at least one bit. -/
theorem symTab_start {ts : Array Bzip2.Oracle.Decompress.Huffman.Tables} {sel : Array Nat}
    {n : Nat} (hT : ∀ t ∈ ts, 1 ≤ t.minLen) (hs : AllLt sel n) (hpos : 0 < n)
    (hn : n ≤ ts.size) :
    0 < ts.size ∧ AllLt sel ts.size ∧ sel[0]! < ts.size ∧ 1 ≤ ts[sel[0]!]!.minLen :=
  have h0 : sel[0]! < ts.size := Nat.lt_of_lt_of_le (allLt_get hpos hs 0) hn
  ⟨Nat.lt_of_lt_of_le hpos hn, allLt_mono hs hn, h0, minLen_get hT h0⟩

/-- The code of `selector1`: two to six tables. -/
theorem out_selector1 (v : UInt32) (m : State) (h : ParserOk m .selector1) :
    Out .selector1 m ((cont .selector1 v).run.run m) := by
  obtain ⟨hW, -⟩ := h
  cont_simp
  split
  · exact ⟨⟨hW, trivial⟩, rfl⟩
  · rename_i hc
    refine ⟨hW, ?_⟩
    show 0 < v.toNat
    rw [not_or] at hc
    have h2 : ¬ v.toNat < 2 := hc.1
    omega

/-- The code of `selector2`: at least one selector. -/
theorem out_selector2 (v : UInt32) (m : State) (h : ParserOk m .selector2) :
    Out .selector2 m ((cont .selector2 v).run.run m) := by
  obtain ⟨hW, hA⟩ := h
  cont_simp
  split
  · exact ⟨⟨hW, hA⟩, rfl⟩
  · exact ⟨hW, hA⟩

/-- The code of `selector3`: the selectors the code is undone to name tables. -/
theorem out_selector3 (v : UInt32) (m : State) (h : ParserOk m .selector3) :
    Out .selector3 m ((cont .selector3 v).run.run m) := by
  obtain ⟨⟨hT, hR⟩, hA⟩ := h
  cont_simp
  split
  · split
    · split <;> exact ⟨⟨hT, hR⟩, hA⟩
    · split
      · exact ⟨⟨fun t ht => by simp at ht, hR⟩, hA, allLt_undoMtf hA _, rfl⟩
      · exact ⟨⟨fun t ht => by simp at ht, hR⟩, hA, allLt_undoMtf hA _, rfl⟩
  · split
    · exact ⟨⟨⟨hT, hR⟩, hA⟩, rfl⟩
    · exact ⟨⟨hT, hR⟩, hA⟩

/-- The code of `coding1`: a first code length in 1 to 20. -/
theorem out_coding1 (v : UInt32) (m : State) (h : ParserOk m .coding1) :
    Out .coding1 m ((cont .coding1 v).run.run m) := by
  obtain ⟨⟨hT, hR⟩, hA⟩ := h
  cont_simp
  split
  · exact ⟨⟨⟨hT, fun l hl => by simp at hl⟩, hA⟩, rfl⟩
  · rename_i hc
    simp only [not_or, not_lt, Bzip2.Oracle.Decompress.Huffman.longestCode] at hc
    exact ⟨⟨hT, fun l hl => by simp at hl⟩, hA, by dsimp only; omega, by dsimp only; omega⟩

/-- The code of `coding3`: the code length after a step is in 1 to 20. -/
theorem out_coding3 (v : UInt32) (m : State) (h : ParserOk m .coding3) :
    Out .coding3 m ((cont .coding3 v).run.run m) := by
  obtain ⟨hW, hA⟩ := h
  cont_simp
  split_ifs
  · exact ⟨⟨hW, hA⟩, rfl⟩
  · rename_i hc
    simp only [not_or, not_lt, Bzip2.Oracle.Decompress.Huffman.longestCode] at hc
    exact ⟨hW, hA, by dsimp only; omega, by dsimp only; omega⟩
  · exact ⟨⟨hW, hA⟩, rfl⟩
  · rename_i hc
    simp only [not_or, not_lt, Bzip2.Oracle.Decompress.Huffman.longestCode] at hc
    exact ⟨hW, hA, by dsimp only; omega, by dsimp only; omega⟩

/-- The code of `coding2`: the lengths of a table, then the next table, or the symbols. -/
theorem out_coding2 (v : UInt32) (m : State) (h : ParserOk m .coding2) :
    Out .coding2 m ((cont .coding2 v).run.run m) := by
  obtain ⟨⟨hT, hR⟩, ⟨hn, hs, ht⟩, hc1, hc2⟩ := h
  have hRow := row_push hR hc1 hc2
  have hTab := tables_push hT hRow
    ((m.row.push m.curr.toUInt8).foldl (fun a l => max a l.toNat) 0)
  cont_simp
  split_ifs <;> (try dsimp only)
  · exact ⟨⟨⟨hT, hRow⟩, ⟨hn, hs, ht⟩, hc1, hc2⟩, rfl⟩
  · exact ⟨⟨hT, hRow⟩, ⟨hn, hs, ht⟩, hc1, hc2⟩
  · exact ⟨⟨hTab, fun l hl => by simp at hl⟩, hn, hs, by simp [ht]⟩
  · exact ⟨⟨⟨hTab, fun l hl => by simp at hl⟩, ⟨hn, hs, by simp [ht]⟩, hc1, hc2⟩, rfl⟩
  · rename_i hg0 _
    exact ⟨⟨hTab, fun l hl => by simp at hl⟩,
      symTab_start hTab hs hn (by simp only [Array.size_push]; omega)⟩
  · exact ⟨⟨hT, hR⟩, ⟨hn, hs, ht⟩⟩

/-! ### The symbol arms -/

/-- What the symbol arms keep, at the label `c` they started at. -/
def SymInv (c : Pc) (m : State) : Prop := (Wf m ∧ SymTab m) ∧ m.pc = c

/-- The labels the symbol arms go on at: the symbol labels, but the first. -/
abbrev SymPc (pc : Pc) : Prop :=
  pc = .mtf2 ∨ pc = .mtf3 ∨ pc = .mtf4 ∨ pc = .mtf5 ∨ pc = .mtf6

/-- `symHead` (`decompress.c:76-88`) takes a table of the group and its shortest code length from
tables that all start reading at one bit or more. -/
theorem sim_symHead (c : Pc) : Sim (Same (SymInv c)) (fun _ => True) Any Parser.symHead := by
  unfold Parser.symHead
  sim
  · rintro m ⟨⟨⟨hT, hR⟩, hn, hs, hg, hz⟩, hp⟩
    exact ⟨⟨⟨hT, hR⟩, hn, hs, allLt_get hn hs _, minLen_get hT (allLt_get hn hs _)⟩, hp⟩
  · rintro m ⟨⟨⟨hT, hR⟩, hn, hs, hg, hz⟩, hp⟩
    exact ⟨⟨⟨hT, hR⟩, hn, hs, hg, minLen_get hT hg⟩, hp⟩

/-- The end-of-block symbol ends the call (`decompress.c:494-584`) and keeps what the symbol
arms keep. -/
theorem sim_finishBlock (c : Pc) {A : Pc → Prop} :
    Sim (Same (SymInv c)) (fun _ => True) A Parser.finishBlock := by
  unfold Parser.finishBlock
  sim

/-- The first RUNA or RUNB of a run, or the next (`decompress.c:389-400`). -/
theorem sim_runDigit (c : Pc) :
    Sim (Same (SymInv c)) (fun _ => True) SymPc Parser.runDigit := by
  unfold Parser.runDigit
  repeat' (first | exact sim_symHead c | sim_step)

/-- A byte of the move-to-front list (`decompress.c:427-487`). -/
theorem sim_byteSym (c : Pc) :
    Sim (Same (SymInv c)) (fun _ => True) SymPc Parser.byteSym := by
  unfold Parser.byteSym
  repeat' (first | exact sim_symHead c | sim_step)

/-- The end of a run (`decompress.c:404-423`). -/
theorem sim_runEnd (c : Pc) : Sim (Same (SymInv c)) (fun _ => True) Any Parser.runEnd := by
  unfold Parser.runEnd
  sim

/-- The top of the symbol loop (`decompress.c:381-427`). -/
theorem sim_topOfLoop (c : Pc) :
    Sim (Same (SymInv c)) (fun _ => True) SymPc Parser.topOfLoop := by
  unfold Parser.topOfLoop
  repeat' (first | exact sim_finishBlock c | exact sim_runDigit c | exact sim_byteSym c | sim_step)

/-- After a symbol (`decompress.c:98-101`). -/
theorem sim_afterSym (c l : Pc) (n : Nat) :
    Sim (Same (SymInv c)) (fun _ => True) SymPc (Parser.afterSym l n) := by
  unfold Parser.afterSym
  repeat' (first | exact sim_runEnd c | exact sim_runDigit c | exact sim_topOfLoop c | sim_step)

/-- The loop of `GET_MTF_VAL` after the first bits (`decompress.c:90-101`). -/
theorem sim_lookup (c l2 : Pc) (hl : l2 = .mtf2 ∨ l2 = .mtf4 ∨ l2 = .mtf6) :
    Sim (Same (SymInv c)) (fun _ => True) SymPc (Parser.lookup l2) := by
  unfold Parser.lookup
  repeat' (first | exact sim_afterSym c _ _ | sim_step)
  · rintro m ⟨⟨⟨hT, hR⟩, hn, hs, hg, hz⟩, hp⟩
    exact ⟨⟨⟨hT, hR⟩, hn, hs, hg, by dsimp only; omega⟩, hp⟩
  · rcases hl with rfl | rfl | rfl <;> decide

/-- The code of a symbol arm after its read (`decompress.c:89-101`). -/
theorem sim_cont_sym (c pc : Pc) (hp : IsSym pc) (v : UInt32) :
    Sim (Same (SymInv c)) (fun _ => True) SymPc (cont pc v) := by
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [cont]
    repeat' (first | exact sim_lookup c _ (by decide) | sim_step)

/-- The invariant at a symbol label. -/
theorem at_sym {pc : Pc} (hp : IsSym pc) : At pc = SymTab := by
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The code of a symbol arm. -/
theorem out_sym (pc : Pc) (hp : IsSym pc) (v : UInt32) (m : State) (h : ParserOk m pc) :
    Out pc m ((cont pc v).run.run m) := by
  have hSym := at_sym hp
  obtain ⟨hW, hS⟩ : Wf m ∧ SymTab m := by
    rw [ParserOk, hSym] at h
    exact h
  rcases hr : (cont pc v).run.run m with ⟨e | pc', m'⟩
  · obtain ⟨⟨⟨hW', hS'⟩, hp'⟩, -, -⟩ := Sim.inv (sim_cont_sym m.pc pc hp v) ⟨⟨hW, hS⟩, rfl⟩ hr
    exact ⟨⟨hW', by rw [hSym]; exact hS'⟩, hp'⟩
  · obtain ⟨⟨⟨hW', hS'⟩, -⟩, -, hA⟩ := Sim.inv (sim_cont_sym m.pc pc hp v) ⟨⟨hW, hS⟩, rfl⟩ hr
    refine ⟨hW', ?_⟩
    rcases hA pc' rfl with rfl | rfl | rfl | rfl | rfl <;> exact hS'

/-! ### Every arm -/

/-- The code after the read of every arm. -/
theorem cont_out (pc : Pc) (v : UInt32) (m : State) (h : ParserOk m pc) :
    Out pc m ((cont pc v).run.run m) := by
  cases pc
  case selector1 => exact out_selector1 v m h
  case selector2 => exact out_selector2 v m h
  case selector3 => exact out_selector3 v m h
  case coding1 => exact out_coding1 v m h
  case coding2 => exact out_coding2 v m h
  case coding3 => exact out_coding3 v m h
  case mtf1 => exact out_sym .mtf1 (Or.inl rfl) v m h
  case mtf2 => exact out_sym .mtf2 (Or.inr (Or.inl rfl)) v m h
  case mtf3 => exact out_sym .mtf3 (Or.inr (Or.inr (Or.inl rfl))) v m h
  case mtf4 => exact out_sym .mtf4 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) v m h
  case mtf5 => exact out_sym .mtf5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) v m h
  case mtf6 => exact out_sym .mtf6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) v m h
  all_goals
    cont_simp
    repeat' split
    all_goals first
      | exact ⟨h.1, trivial⟩
      | exact ⟨⟨h.1, trivial⟩, rfl⟩

/-! ### The arms, with their reads -/

/-- `GET_BITS` does not touch what `ParserOk` is about. -/
theorem parserOk_fill {x : State} {pc : Pc} (n b : Nat) (h : ParserOk x pc) :
    ParserOk { fill x n with bsLive := b } pc := by
  rw [fill_eq]
  exact parserOk_congr h rfl rfl rfl rfl rfl rfl rfl rfl

/-- `GET_BITS` sets the label and nothing else the labels are about. -/
theorem fill_pc (x : State) (n : Nat) : (fill x n).pc = x.pc := by
  rw [fill_eq]

/-- The state the parser starts with is `ParserOk`. -/
theorem parserOk_init (small : Bool) : ParserOk (State.init small) .magic1 :=
  ⟨⟨fun t ht => by simp [State.init] at ht, fun l hl => by simp [State.init] at hl⟩, trivial⟩

/-- The windows and the allocator are not part of `ParserOk`. -/
theorem parserOk_win {m : State} {pc : Pc} (h : ParserOk m pc) (input : ByteArray) (p e : Nat)
    (a : Bzip2.Oracle.Stream.Alloc) : ParserOk { win m input p e with alloc := a } pc :=
  parserOk_congr h rfl rfl rfl rfl rfl rfl rfl rfl

/-- After a block, `Decompress.loop` goes on parsing at the first label of the next block's
magic; `ParserOk` does not depend on the label there. -/
theorem parserOk_blkhdr1 {m : State} (h : ParserOk m m.pc) :
    ParserOk { m with pc := .blkhdr1 } .blkhdr1 :=
  ⟨h.1, trivial⟩

/-- The arm of a `ParserOk` state reads at least one bit first. -/
theorem ok_nb {m : State} {pc : Pc} (h : ParserOk m pc) : 1 ≤ nb pc m := by
  cases pc <;> first
    | exact h.2.2.2.2
    | simp [nb]

/-- An arm that goes on from a `ParserOk` state goes on at a `ParserOk` state. -/
theorem ok_arm {pc pc' : Pc} {m m' : State} (h : ParserOk m pc) (ha : Arm pc m pc' m') :
    ParserOk m' pc' := by
  unfold Arm at ha
  rw [run_arm, Sim.run_bind, run_getBits] at ha
  dsimp only at ha
  split_ifs at ha
  all_goals dsimp only at ha
  · have hx := cont_out pc (taken (fill { m with pc := pc } (nb pc m)) (nb pc m))
      { fill { m with pc := pc } (nb pc m) with
        bsLive := (fill { m with pc := pc } (nb pc m)).bsLive - nb pc m }
      (parserOk_fill _ _ (parserOk_congr h rfl rfl rfl rfl rfl rfl rfl rfl))
    rw [ha] at hx
    exact hx
  · cases ha

/-- An arm that ends the call (`Ret.needInput` when its `GET_BITS` ran out of input, a block, the
end of the stream, an error) leaves a state that is `ParserOk` at the label it resumes at. -/
theorem ok_halts {pc : Pc} {m m' : State} {ret : Ret} (h : ParserOk m pc)
    (ha : Halts pc m ret m') : ParserOk m' m'.pc := by
  unfold Halts at ha
  rw [run_arm, Sim.run_bind, run_getBits] at ha
  dsimp only at ha
  have hf := parserOk_fill (x := { m with pc := pc }) (pc := pc) (nb pc m)
    (fill { m with pc := pc } (nb pc m)).bsLive
    (parserOk_congr h rfl rfl rfl rfl rfl rfl rfl rfl)
  split_ifs at ha
  all_goals dsimp only at ha
  · have hx := cont_out pc (taken (fill { m with pc := pc } (nb pc m)) (nb pc m))
      { fill { m with pc := pc } (nb pc m) with
        bsLive := (fill { m with pc := pc } (nb pc m)).bsLive - nb pc m }
      (parserOk_fill _ _ (parserOk_congr h rfl rfl rfl rfl rfl rfl rfl rfl))
    rw [ha] at hx
    have hpc : m'.pc = pc := by
      rw [hx.2]
      exact fill_pc { m with pc := pc } (nb pc m)
    rw [hpc]
    exact hx.1
  · obtain ⟨-, rfl⟩ := Prod.mk.inj ha
    rw [fill_pc]
    exact hf

end Bzip2.Proofs.StreamInvariance.Resume.Ok
