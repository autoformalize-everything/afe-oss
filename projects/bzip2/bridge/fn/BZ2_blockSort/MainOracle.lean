import fn.BZ2_blockSort.MainPath

/-!
# The order `mainSort` leaves, against the Oracle's `ExactBwt.bwt`

`main_path` (`MainPath.lean`) says that `ptr` holds the order `p` of `sort? w wf` and `s->origPtr`
the first row `t` of 0 in it. Here `p` and `t` are related to `ExactBwt.bwt w wf`:
* `last_column`: the byte before the rotation of row `i` is the Oracle's last column at `i`;
* `row_isOrigPtr`: `t` is a valid `origPtr` in the sense of the Spec;
* `row_eq_oracle`: `t` is the Oracle's pointer, on a block that repeats a shorter one.
`main_path_oracle` puts them together with the run.

Missing for the pointer on the other blocks: there the Oracle returns `Bwt.bwt`'s pointer, which is
a valid `origPtr` too, but that only one row is valid needs that the rotations of a block with
`rootSize w = w.size` are distinct. No theorem of `proofs/` says so.
-/

namespace Bzip2.Bridge.Fn.BZ2_blockSort

open Bzip2.Oracle.Compress
open Bzip2.Proofs.Compress.Exact (SortsRotations)
open Bzip2.Spec.Bwt (rotation sortedRotations IsOrigPtr)

variable {w : ByteArray} {wf : Nat} {p : Array Nat} {t : Nat}

theorem sorted_eq (h : SortsRotations w p) :
    sortedRotations w.data.toList = p.toList.map (rotation w.data.toList) :=
  Bzip2.Proofs.Bwt.Rotations.eq_sortedRotations _ _
    (by simpa using h.1.map (rotation w.data.toList)) h.2

theorem bwt_fst (w : ByteArray) (wf : Nat) : (ExactBwt.bwt w wf).1 = (Bwt.bwt w).1 := by
  unfold ExactBwt.bwt
  simp only [Id.run]
  split <;> rfl

/-- The last byte of a rotation is the one before its start. -/
theorem rotation_last (b : List UInt8) (v : Nat) (hv : v < b.length) :
    (rotation b v).getLastD 0 = b[(v + b.length - 1) % b.length]'(Nat.mod_lt _ (by omega)) := by
  have hne : rotation b v ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [rotation] at this
    subst this; simp at hv
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil hne, Option.getD_some,
    List.getLast_eq_getElem]
  simp only [rotation, List.getElem_rotate, List.length_rotate]
  congr 2
  omega

/-- **The last column.** `block[(ptr[i] + nblock - 1) % nblock]` is the Oracle's last column at
`i`. -/
theorem last_column (h : SortsRotations w p) (i : Nat) (hi : i < w.size) :
    ∃ hp : i < p.size, (ExactBwt.bwt w wf).1.data.toList[i]? =
      some (w.data.toList[(p[i] + w.size - 1) % w.size]'(by
        simpa using Nat.mod_lt _ (by omega))) := by
  have hl : p.size = w.size := by simpa using h.1.length_eq
  have hlt : p[i] < w.size := List.mem_range.1
    (h.1.mem_iff.1 (Array.mem_toList_iff.2 (Array.getElem_mem (by omega))))
  refine ⟨by omega, ?_⟩
  rw [bwt_fst, (Bzip2.Proofs.Bwt.bwt_eq_spec w).1, Bzip2.Spec.Bwt.bwt, sorted_eq h]
  have hp : i < p.size := by omega
  simp only [List.map_map, List.getElem?_map, Array.getElem?_toList,
    Array.getElem?_eq_getElem hp, Option.map_some, Function.comp]
  rw [rotation_last _ _ (by simpa using hlt)]
  simp

/-- **`origPtr` is valid**: the row of 0 is the block's row in the Spec's sorted rotations. -/
theorem row_isOrigPtr (h : SortsRotations w p) (ht : p.findIdx? (· == 0) = some t) :
    IsOrigPtr w.data.toList t := by
  obtain ⟨h1, h2, -⟩ := Array.findIdx?_eq_some_iff_getElem.1 ht
  have hl : p.size = w.size := by simpa using h.1.length_eq
  have h0 : p[t] = 0 := by simpa using h2
  refine ⟨by simpa using hl ▸ h1, ?_⟩
  rw [sorted_eq h]
  simp [Array.getElem?_eq_getElem h1, h0, rotation]

/-- **`origPtr` is the Oracle's** on a block that repeats a shorter one, where the order of equal
rotations decides which row it is. -/
theorem row_eq_oracle (hn : 10000 ≤ w.size) (hr : Bwt.rootSize w ≠ w.size)
    (hp : MainSort.sort? w wf = some p) (ht : p.findIdx? (· == 0) = some t) :
    (ExactBwt.bwt w wf).2 = t := by
  unfold ExactBwt.bwt
  have h1 : (w.size == 0) = false := beq_eq_false_iff_ne.2 (by omega)
  have h2 : (Bwt.rootSize w == w.size) = false := by simpa using hr
  simp only [Id.run, h1, h2, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    show ¬ w.size < 10000 by omega, hp]
  exact congrArg (fun o => Option.getD o _) ht

open Bzip2.Bridge in
/-- **The main-sort path against the Oracle**: `main_path`, with its order `p` and its row `t` of 0
related to `ExactBwt.bwt w wf` and to the Spec. The Oracle's pointer is given only for a block that
repeats a shorter one. -/
theorem main_path_oracle {E : Env} {m : Mem} {sb pb bb fb : Nat} {s op ob oh : Obj}
    {verb : BitVec 32} (h : MainPre E.glob m sb pb bb fb s op ob oh w wf verb)
    (hs : StackRoom E m 4704) (hmain : mainSort.Spec E (E.call "mainSort"))
    (hp : MainSort.sort? w wf = some p) :
    (∃ k m', MainPost m sb pb bb fb s op ob w p m' ∧
      ∀ fuel, (lifted E (fuel + k) (.mem sb 0)).run m = .ok ((), m')) ∧
    (∀ i < w.size, ∃ (hi : i < p.size) (hj : (p[i] + w.size - 1) % w.size < w.data.toList.length),
      (ExactBwt.bwt w wf).1.data.toList[i]? =
        some (w.data.toList[(p[i] + w.size - 1) % w.size]'hj)) ∧
    ∀ t, p.findIdx? (· == 0) = some t → IsOrigPtr w.data.toList t ∧
      (Bwt.rootSize w ≠ w.size → (ExactBwt.bwt w wf).2 = t) := by
  have hsr := mainSort.sort?_sorts h.n_ge h.n_le hp
  refine ⟨main_path h hs hmain hp, fun i hi => ?_, fun t ht =>
    ⟨row_isOrigPtr hsr ht, fun hr => row_eq_oracle h.n_ge hr hp ht⟩⟩
  obtain ⟨h1, h2⟩ := last_column (wf := wf) hsr i hi
  exact ⟨h1, _, h2⟩

end Bzip2.Bridge.Fn.BZ2_blockSort
