import Bzip2.Proofs.Compress.Fallback.Arrays
import Bzip2.Proofs.Compress.MainSort.Buckets
import Bzip2.Proofs.Compress.MainSort.Model
import Bzip2.Proofs.Huffman.Loops

/-!
# Step 2 of the main sort: the arrays of a scan and the lists that describe them

`Model.fwdScan` and `Model.bwdScan` (the loops of `blocksort.c:923-934`) work on arrays: the
rotation map `p`, and the cursors `copyStart` and `copyEnd` (`blocksort.c:919-922`). The lists of
`Basic.ScanStep` say what they do without the arrays: `stream` is the places of the big bucket
read in turn, and `out c` the rotations written to the small bucket `[c, ss]`. This module has
what the simulations of the two scans by those lists (`Step2Forward`, `Step2Backward`) share.

* `pred`, `col`, `Reach`: the rotation before `a` (`k = ptr[j] - 1`, `blocksort.c:925`), the first
  byte `c1` of it (`blocksort.c:926`), and the states of a scan that start from the entries `L0`.
* `Layout`: where the arrays keep the lists. The place `rpos i` holds `stream[i]` and `wpos c i`
  holds `(out c)[i]`; the scan forward reads from the start of the big bucket and writes from the
  start of each small bucket, the scan backward does both from the end.
* `ArrRel`, `Untouched`: the array holds what the lists say, and has not been written anywhere
  else; `ArrRel.self`, `ArrRel.other`, `Untouched.self`, `Untouched.other` carry them through a
  step of the scan.
* `copyInit_get`: what `copyInit` makes of `count` (`blocksort.c:919-922`).
-/

namespace Bzip2.Proofs.Compress.MainSort.Step2

open Bzip2.Proofs.Compress.MainSort.Basic
open Bzip2.Proofs.Compress.MainSort.Buckets

/-! ### The rotation before -/

/-- The start of the rotation before the one that starts at `a`, `k = ptr[j] - 1` and `nblock` more
if that is negative (`blocksort.c:925`). -/
def pred (n a : Nat) : Nat := (a + n - 1) % n

/-- The first byte of the rotation before the one that starts at `a`, `c1 = block[k]`
(`blocksort.c:926`). -/
def col (w : ByteArray) (a : Nat) : Nat := byte w (pred w.size a)

/-- The states a scan reaches from the stream `L0`, with nothing written yet, when `bigDone` says
which big buckets are done and `ss` is the big bucket scanned. -/
def Reach (w : ByteArray) (bigDone : Array Bool) (ss : Nat) (L0 : List Nat)
    (st : ScanState) : Prop :=
  Relation.ReflTransGen (ScanStep (pred w.size) (col w) (fun c => bigDone[c]!) ss)
    ⟨L0, fun _ => [], 0⟩ st

/-- The byte before is read as the loops read it: `block[k]`. -/
theorem col_eq (w : ByteArray) (a : Nat) :
    col w a = (w.get! ((a + w.size - 1) % w.size)).toNat := by
  unfold col pred byte
  rw [Nat.mod_mod]

/-- The rotation before a start of a rotation is a start of a rotation. -/
theorem pred_lt {n : Nat} (hn : 0 < n) (a : Nat) : pred n a < n := Nat.mod_lt _ hn

/-- The first byte of the rotation before is a byte. -/
theorem col_lt (w : ByteArray) (hw : 0 < w.size) (a : Nat) : col w a < 256 :=
  byte_lt w hw _

/-! ### Where the arrays keep the lists -/

/-- Where a scan keeps its lists in the rotation map, for streams of at most `capS` entries and
out lists of at most `capC c` entries: the place `rpos i` is for `stream[i]`, the place `wpos c i`
for `(out c)[i]`, all inside an array of `bound` places, no two the same. -/
structure Layout (ss capS : Nat) (capC : Nat → Nat) where
  /-- the number of places of the rotation map -/
  bound : Nat
  /-- the place of `stream[i]` -/
  rpos : Nat → Nat
  /-- the place of `(out c)[i]` -/
  wpos : Nat → Nat → Nat
  rpos_lt : ∀ i, i < capS → rpos i < bound
  wpos_lt : ∀ c i, c < 256 → c ≠ ss → i < capC c → wpos c i < bound
  rpos_inj : ∀ i j, i < capS → j < capS → rpos i = rpos j → i = j
  wpos_inj : ∀ c d i j, c < 256 → d < 256 → c ≠ ss → d ≠ ss → i < capC c → j < capC d →
    wpos c i = wpos d j → c = d ∧ i = j
  disj : ∀ c i j, c < 256 → c ≠ ss → i < capS → j < capC c → rpos i ≠ wpos c j

variable {ss capS : Nat} {capC : Nat → Nat}

/-- The rotation map `p` holds what the lists of the state say: the stream where the stream
is kept, and what was written for `c` where that is kept. -/
def ArrRel (ly : Layout ss capS capC) (st : ScanState) (p : Array Nat) : Prop :=
  (∀ i, i < st.stream.length → p[ly.rpos i]! = st.stream[i]!) ∧
    ∀ c, c < 256 → c ≠ ss → ∀ i, i < (st.out c).length → p[ly.wpos c i]! = (st.out c)[i]!

/-- The rotation map `p` is the first one `p0` except at the places the scan has written: the
places of the stream after the first `L0len` entries and the places of the out lists. -/
def Untouched (ly : Layout ss capS capC) (L0len : Nat) (st : ScanState) (p p0 : Array Nat) :
    Prop :=
  ∀ r, (∀ i, L0len ≤ i → i < st.stream.length → r ≠ ly.rpos i) →
    (∀ c, c < 256 → c ≠ ss → ∀ j, j < (st.out c).length → r ≠ ly.wpos c j) → p[r]! = p0[r]!

/-- The lists of a state fit in the places: the stream has at most `capS` entries and the out lists
at most `capC c`. -/
def Within (ss capS : Nat) (capC : Nat → Nat) (st : ScanState) : Prop :=
  st.stream.length ≤ capS ∧ ∀ c, c < 256 → c ≠ ss → (st.out c).length ≤ capC c

/-- A read of an entry that is not written. -/
theorem getElem!_set!_ne {α : Type} [Inhabited α] (a : Array α) {i n : Nat} (v : α)
    (h : i ≠ n) : (a.set! i v)[n]! = a[n]! := by
  rw [Huffman.Loops.getElem!_set!]
  exact Huffman.Loops.ite_of_false (fun hh => h hh.1) _ _

/-- A read of the entry that is written. -/
theorem getElem!_set!_self {α : Type} [Inhabited α] (a : Array α) {i : Nat} (v : α)
    (h : i < a.size) : (a.set! i v)[i]! = v := by
  rw [Huffman.Loops.getElem!_set!]
  exact Huffman.Loops.ite_of_true ⟨rfl, h⟩ _ _

/-- A step that reads a place and puts nothing in the lists keeps `ArrRel`. -/
theorem ArrRel.skip {ly : Layout ss capS capC} {S : List Nat} {o : Nat → List Nat} {t t' : Nat}
    {p : Array Nat} (h : ArrRel ly ⟨S, o, t⟩ p) : ArrRel ly ⟨S, o, t'⟩ p := h

/-- A step that appends `k` to the stream writes it where the stream is kept. -/
theorem ArrRel.self {ly : Layout ss capS capC} {S : List Nat} {o : Nat → List Nat} {t t' : Nat}
    {p : Array Nat} (h : ArrRel ly ⟨S, o, t⟩ p) (hS : S.length < capS)
    (hoc : ∀ c, c < 256 → c ≠ ss → (o c).length ≤ capC c) (hp : p.size = ly.bound) (k : Nat) :
    ArrRel ly ⟨S ++ [k], o, t'⟩ (p.set! (ly.rpos S.length) k) := by
  have hlt : ly.rpos S.length < p.size := hp ▸ ly.rpos_lt _ hS
  refine ⟨fun i hi => ?_, fun c hc hcs i hi => ?_⟩
  · dsimp only at hi ⊢
    rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · rw [getElem!_set!_ne _ _ (fun e => absurd (ly.rpos_inj _ _ hS (by omega) e) (by omega))]
      rw [h.1 i hi, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
        List.getElem?_append_left hi]
    · subst hi
      rw [getElem!_set!_self _ _ hlt, List.getElem!_eq_getElem?_getD]
      simp
  · dsimp only at hi ⊢
    rw [getElem!_set!_ne _ _ (ly.disj c _ _ hc hcs hS (Nat.lt_of_lt_of_le hi (hoc c hc hcs)))]
    exact h.2 c hc hcs i hi

/-- A step that appends `k` to the out list of `c` writes it where that list is kept. -/
theorem ArrRel.other {ly : Layout ss capS capC} {S : List Nat} {o : Nat → List Nat} {t t' : Nat}
    {p : Array Nat} (h : ArrRel ly ⟨S, o, t⟩ p) (hS : S.length ≤ capS) {c : Nat} (hc : c < 256)
    (hcs : c ≠ ss) (hoc : ∀ d, d < 256 → d ≠ ss → (o d).length ≤ capC d)
    (hnew : (o c).length < capC c) (hp : p.size = ly.bound) (k : Nat) :
    ArrRel ly ⟨S, Function.update o c (o c ++ [k]), t'⟩ (p.set! (ly.wpos c (o c).length) k) := by
  have hlt : ly.wpos c (o c).length < p.size := hp ▸ ly.wpos_lt c _ hc hcs hnew
  refine ⟨fun i hi => ?_, fun d hd hds i hi => ?_⟩
  · dsimp only at hi ⊢
    have hne : ly.wpos c (o c).length ≠ ly.rpos i := fun e => ly.disj c i _ hc hcs (by omega) hnew e.symm
    rw [getElem!_set!_ne _ _ hne]
    exact h.1 i hi
  · dsimp only at hi ⊢
    by_cases hdc : d = c
    · subst hdc
      rw [Function.update_self] at hi ⊢
      rw [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · have hne : ly.wpos d (o d).length ≠ ly.wpos d i := fun e =>
          absurd (ly.wpos_inj d d _ _ hd hd hds hds hnew (Nat.lt_of_lt_of_le hi (hoc d hd hds))
            e).2 (by omega)
        rw [getElem!_set!_ne _ _ hne, h.2 d hd hds i hi, List.getElem!_eq_getElem?_getD,
          List.getElem!_eq_getElem?_getD, List.getElem?_append_left hi]
      · subst hi
        rw [getElem!_set!_self _ _ hlt, List.getElem!_eq_getElem?_getD]
        simp
    · rw [Function.update_of_ne hdc] at hi ⊢
      have hne : ly.wpos c (o c).length ≠ ly.wpos d i := fun e =>
        hdc (ly.wpos_inj c d _ _ hc hd hcs hds hnew (Nat.lt_of_lt_of_le hi (hoc d hd hds)) e).1.symm
      rw [getElem!_set!_ne _ _ hne]
      exact h.2 d hd hds i hi

/-- A step that reads a place and writes nothing keeps `Untouched`. -/
theorem Untouched.skip {ly : Layout ss capS capC} {L0len : Nat} {S : List Nat}
    {o : Nat → List Nat} {t t' : Nat} {p p0 : Array Nat}
    (h : Untouched ly L0len ⟨S, o, t⟩ p p0) : Untouched ly L0len ⟨S, o, t'⟩ p p0 := h

/-- A step that appends to the stream keeps `Untouched`. -/
theorem Untouched.self {ly : Layout ss capS capC} {L0len : Nat} {S : List Nat}
    {o : Nat → List Nat} {t t' : Nat} {p p0 : Array Nat}
    (h : Untouched ly L0len ⟨S, o, t⟩ p p0) (hL : L0len ≤ S.length) (k : Nat) :
    Untouched ly L0len ⟨S ++ [k], o, t'⟩ (p.set! (ly.rpos S.length) k) p0 := by
  intro r h1 h2
  dsimp only at h1 h2 ⊢
  have hne : ly.rpos S.length ≠ r := fun e =>
    h1 S.length hL (by rw [List.length_append]; simp) e.symm
  rw [getElem!_set!_ne _ _ hne]
  refine h r (fun i hi hi' => h1 i hi ?_) h2
  rw [List.length_append]
  dsimp only at hi'
  simp only [List.length_singleton]
  omega

/-- A step that appends to the out list of `c` keeps `Untouched`. -/
theorem Untouched.other {ly : Layout ss capS capC} {L0len : Nat} {S : List Nat}
    {o : Nat → List Nat} {t t' : Nat} {p p0 : Array Nat}
    (h : Untouched ly L0len ⟨S, o, t⟩ p p0) {c : Nat} (hc : c < 256) (hcs : c ≠ ss) (k : Nat) :
    Untouched ly L0len ⟨S, Function.update o c (o c ++ [k]), t'⟩
      (p.set! (ly.wpos c (o c).length) k) p0 := by
  intro r h1 h2
  dsimp only at h1 h2 ⊢
  have hne : ly.wpos c (o c).length ≠ r := fun e =>
    h2 c hc hcs (o c).length (by rw [Function.update_self, List.length_append]; simp) e.symm
  rw [getElem!_set!_ne _ _ hne]
  refine h r h1 (fun d hd hds j hj => ?_)
  by_cases hdc : d = c
  · subst hdc
    refine h2 d hd hds j ?_
    have hj' : j < (o d).length := hj
    rw [Function.update_self, List.length_append]
    simp only [List.length_singleton]
    omega
  · refine h2 d hd hds j ?_
    rw [Function.update_of_ne hdc]
    exact hj

/-! ### The cursors -/

/-- `copyInit` makes `copyStart[c] = ftab[(c << 8) + ss]` and `copyEnd[c] = ftab[(c << 8) + ss +
1] - 1` for every `c` (`blocksort.c:919-922`), in arrays of 256. -/
theorem copyInit_get (count : Array Nat) (ss : Nat) :
    (Model.copyInit count ss).1.size = 256 ∧ (Model.copyInit count ss).2.size = 256 ∧
      ∀ c, c < 256 → (Model.copyInit count ss).1[c]! = count[c * 256 + ss]! ∧
        (Model.copyInit count ss).2[c]! = (count[c * 256 + ss + 1]! : Int) - 1 := by
  have step : ∀ (i : Nat) (s : Array Nat × Array Int), i < 256 →
      (s.1.size = 256 ∧ s.2.size = 256 ∧ ∀ c, c < i →
        s.1[c]! = count[c * 256 + ss]! ∧ s.2[c]! = (count[c * 256 + ss + 1]! : Int) - 1) →
      ∃ s' : Array Nat × Array Int,
        (pure (ForInStep.yield (s.1.set! i count[i * 256 + ss]!,
          s.2.set! i ((count[i * 256 + ss + 1]! : Int) - 1))) : Id _) = ForInStep.yield s' ∧
        (s'.1.size = 256 ∧ s'.2.size = 256 ∧ ∀ c, c < i + 1 →
          s'.1[c]! = count[c * 256 + ss]! ∧ s'.2[c]! = (count[c * 256 + ss + 1]! : Int) - 1) := by
    intro i s hi ⟨h1, h2, h3⟩
    refine ⟨(s.1.set! i count[i * 256 + ss]!, s.2.set! i ((count[i * 256 + ss + 1]! : Int) - 1)),
      rfl, by simpa using h1, by simpa using h2, fun c hc => ?_⟩
    dsimp only
    by_cases hci : c = i
    · subst hci
      rw [getElem!_set!_self _ _ (by omega), getElem!_set!_self _ _ (by omega)]
      exact ⟨rfl, rfl⟩
    · have hc' : c < i := by omega
      rw [getElem!_set!_ne _ _ (fun e => hci e.symm), getElem!_set!_ne _ _ (fun e => hci e.symm)]
      exact h3 c hc'
  have key := Fallback.Arrays.forIn_range_inv (β := Array Nat × Array Int)
    (fun j s => pure (ForInStep.yield (s.1.set! j count[j * 256 + ss]!,
      s.2.set! j ((count[j * 256 + ss + 1]! : Int) - 1))))
    (fun i s => s.1.size = 256 ∧ s.2.size = 256 ∧ ∀ c, c < i →
      s.1[c]! = count[c * 256 + ss]! ∧ s.2[c]! = (count[c * 256 + ss + 1]! : Int) - 1) 256
    step (Array.replicate 256 0, Array.replicate 256 0)
    ⟨by simp, by simp, fun c hc => absurd hc (Nat.not_lt_zero _)⟩
  unfold Model.copyInit
  exact key

end Bzip2.Proofs.Compress.MainSort.Step2
