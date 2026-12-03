import Bzip2.Proofs.StreamInvariance.Machine
import Bzip2.Proofs.StreamInvariance.Resume.Arms
import Bzip2.Proofs.StreamInvariance.Resume.Read
import Bzip2.Proofs.Huffman.DecodeTables

/-!
# Stream invariance: what every state the parser reaches satisfies (STUB)

STUB: work in progress.

`ParserOk m pc` is what every state the parser reaches satisfies at the label `pc` it is to go
on at, so that the fuel of `Parser.run` (`bsLive + 8 * (inEnd - pos)` plus two arms) is enough:
each arm that goes on from such a state reads at least one bit (`ok_nb`), and goes on at a state
that is `ParserOk` again (`ok_arm`); an arm that ends the call leaves a `ParserOk` state too
(`ok_halts`). The windows and the allocator are not part of it (`parserOk_win`).
-/

namespace Bzip2.Proofs.StreamInvariance.Resume.Ok

open Bzip2.Oracle Bzip2.Oracle.Stream.Decompress Bzip2.Oracle.Stream.Decompress.Machine
  Bzip2.Proofs.StreamInvariance.Machine Bzip2.Proofs.StreamInvariance.Resume.Arms
  Bzip2.Proofs.StreamInvariance.Resume.Sim Bzip2.Proofs.StreamInvariance.Resume.Read

/-! ### The facts -/

/-- Every entry of `a` is below `n`. -/
def AllLt (a : Array Nat) (n : Nat) : Prop := ∀ x ∈ a, x < n

/-- What holds at every label: every table made so far starts reading at one bit or more
(`decompress.c:326-353`, a code length is 1 to 20), and so does every code length of the table
being read. -/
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

/-- The state the parser starts with is `ParserOk`. -/
theorem parserOk_init (small : Bool) : ParserOk (State.init small) .magic1 := by
  sorry

/-- The windows and the allocator are not part of `ParserOk`. -/
theorem parserOk_win {m : State} {pc : Pc} (h : ParserOk m pc) (input : ByteArray) (p e : Nat)
    (a : Bzip2.Oracle.Stream.Alloc) : ParserOk { win m input p e with alloc := a } pc := by
  sorry

/-- After a block, `Decompress.loop` goes on parsing at the first label of the next block's
magic; `ParserOk` does not depend on the label there. -/
theorem parserOk_blkhdr1 {m : State} (h : ParserOk m m.pc) :
    ParserOk { m with pc := .blkhdr1 } .blkhdr1 := by
  sorry

/-- The arm of a `ParserOk` state reads at least one bit first. -/
theorem ok_nb {m : State} {pc : Pc} (h : ParserOk m pc) : 1 ≤ nb pc m := by
  sorry

/-- An arm that goes on from a `ParserOk` state goes on at a `ParserOk` state. -/
theorem ok_arm {pc pc' : Pc} {m m' : State} (h : ParserOk m pc) (ha : Arm pc m pc' m') :
    ParserOk m' pc' := by
  sorry

/-- An arm that ends the call (`Ret.needInput` when its `GET_BITS` ran out of input, a block, the
end of the stream, an error) leaves a state that is `ParserOk` at the label it resumes at. -/
theorem ok_halts {pc : Pc} {m m' : State} {ret : Ret} (h : ParserOk m pc)
    (ha : Halts pc m ret m') : ParserOk m' m'.pc := by
  sorry

end Bzip2.Proofs.StreamInvariance.Resume.Ok
