import Bzip2.Proofs.Compress.Fallback.Arrays
import Bzip2.Proofs.Compress.MainSort.Basic
import Bzip2.Proofs.Compress.MainSort.Buckets
import Bzip2.Proofs.Huffman.Loops

/-!
# The quadrant values: the start and step 3 keep what the comparison relies on

The main sort keeps a table of quadrant values, one for each of the `n + 34` places of the block
and its overshoot (`n` is the block size, `BZ_N_OVERSHOOT = 34`, `bzlib_private.h:186-189`), which
the comparison of rotations (`mainGtU`) reads to skip bytes. What they mean is written in
`blocksort.c:964-985`: for two places with the same byte, if `quadrant[i] < quadrant[j]` then the
rotation that starts at `i` precedes the one that starts at `j`; for places with different bytes
the values mean nothing. `Basic.QuadOk` says this, and that the 34 places after the end have the
values of the first 34 (`blocksort.c:797`, `blocksort.c:1000-1001`). This module proves that the
table has it at the start and that step 3 for a big bucket keeps it.

* `quadOk_init`: at the start every value is `0` (`blocksort.c:775-798`), so no two places are
  ordered by them.
* `step3_spec` (`Basic.Step3Spec`): step 3 for the big bucket `ss` (`blocksort.c:987-1004`) gives
  the rotation at the place `j` of the bucket, `a2update = ptr[bbStart + j]`, the value
  `j >> shifts` (`blocksort.c:997-999`), and the copy of its place after the end too if it is one
  of the first 34 places (`blocksort.c:1000-1001`). If the bucket is in order, a smaller value
  comes from a smaller `j` and so from a rotation that does not come later, which is what `QuadOk`
  asks for the places of the bucket; the values of the places of other bytes are not touched.

The loop is cut into `quadStep`, one iteration, and `writeQuad`, the loop; `step3_eq` says by
`rfl` that `Model.step3` is `writeQuad`. `writeQuad_spec` says what the loop does to every place,
`quadOk_writeQuad` what that gives for `QuadOk`, from facts about the bucket
(`bucket_places`, which come from `Buckets`).

Choices: the proof uses nothing of `shifts` (`Model.shiftsOf`, `blocksort.c:994`) but that
`j >> shifts` does not decrease with `j` (`lt_of_shiftRight_lt`), so it holds for every number of
shifts and `shiftsOf` is not unfolded. The oracle writes the places of the bucket from the first
one on, and C from the last one (`blocksort.c:996`); the places written are all different, so the
order does not matter, and `writeQuad_spec` is about the places and not about the order. The values
are naturals and C's are `UInt16`: `blocksort.c:1003` asserts that they fit, which is not needed
here. The test `if (i < 255)` that skips the last big bucket (`blocksort.c:989`) is not part of
step 3 here: it is in the loop over the big buckets.
-/

namespace Bzip2.Proofs.Compress.MainSort.Quadrant

open Bzip2.Proofs.Compress.MainSort.Basic
open Bzip2.Proofs.Compress.MainSort.Buckets

/-! ### The start -/

/-- The quadrant values at the start, all `0`, have `QuadOk`: the 34 places after the end have
the values of the first 34, and no two places are ordered by their values
(`blocksort.c:775-798`). -/
theorem quadOk_init (w : ByteArray) (_h : 34 ≤ w.size) :
    QuadOk w (Array.replicate (w.size + 34) 0) := by
  have hget : ∀ x, x < w.size + 34 → (Array.replicate (w.size + 34) 0)[x]! = 0 := fun x hx => by
    rw [Huffman.Loops.getElem!_replicate, Huffman.Loops.ite_of_true hx]
  refine ⟨by simp, fun a ha => ?_, fun u v hu hv _ huv => ?_⟩
  · rw [hget a (by omega), hget (a + w.size) (by omega)]
  · rw [hget u (by omega), hget v (by omega)] at huv
    exact absurd huv (Nat.lt_irrefl 0)

/-! ### The loop of step 3 -/

/-- One iteration of the loop of step 3 (`blocksort.c:996-1002`), for the place `j` of the big
bucket that starts at the place `st` of the rotation map `p`: the quadrant value of the rotation
there, `a2update = p[st + j]`, becomes `j >> s` (`blocksort.c:997-999`), and so does the value at
the place `a2update + n` after the end of the block if `a2update` is one of the first 34 places
(`blocksort.c:1000-1001`). -/
def quadStep (p : Array Nat) (st n s j : Nat) (q : Array Nat) : Id (ForInStep (Array Nat)) :=
  if p[st + j]! < 34 then
    pure (ForInStep.yield ((q.set! p[st + j]! (j >>> s)).set! (p[st + j]! + n) (j >>> s)))
  else pure (ForInStep.yield (q.set! p[st + j]! (j >>> s)))

/-- The loop of step 3 over the places `0 ≤ j < size` of a big bucket (`blocksort.c:996-1002`),
from the quadrant values `quadrant`. -/
def writeQuad (p : Array Nat) (st size n s : Nat) (quadrant : Array Nat) : Array Nat :=
  forIn (m := Id) [0:size] quadrant (quadStep p st n s)

/-- The oracle's step 3 for the big bucket `ss` is `writeQuad` for the bucket that starts at
`count[ss * 256]` and has `count[(ss + 1) * 256] - count[ss * 256]` rotations
(`blocksort.c:990-991`), with the shifts `shiftsOf` finds (`blocksort.c:992-994`). -/
theorem step3_eq (count p quadrant : Array Nat) (n ss : Nat) :
    Model.step3 count p quadrant n ss =
      writeQuad p count[ss * 256]! (count[(ss + 1) * 256]! - count[ss * 256]!) n
        (Model.shiftsOf (count[(ss + 1) * 256]! - count[ss * 256]!)) quadrant := rfl

/-- The iteration `j` of step 3 writes the place `x` of the quadrant values: the place of the
rotation at the place `j` of the bucket, and its copy after the end of the block if it is one of
the first 34 places. -/
abbrev Writes (p : Array Nat) (st n j x : Nat) : Prop :=
  x = p[st + j]! ∨ (p[st + j]! < 34 ∧ x = p[st + j]! + n)

/-- One iteration of step 3 for a place inside the block, from quadrant values of the right size,
gives values of the same size: the places it writes hold its value and every other place is as
it was. -/
theorem quadStep_apply (p : Array Nat) (st n s j : Nat) (q : Array Nat) (hq : q.size = n + 34)
    (hlt : p[st + j]! < n) :
    ∃ q', quadStep p st n s j q = .yield q' ∧ q'.size = n + 34 ∧
      ∀ y, q'[y]! = if Writes p st n j y then j >>> s else q[y]! := by
  unfold quadStep
  by_cases ha : p[st + j]! < 34
  · rw [Huffman.Loops.ite_of_true ha]
    refine ⟨_, rfl, by simp [hq], fun y => ?_⟩
    rw [Fallback.Arrays.getElem!_set!, Fallback.Arrays.getElem!_set!, Array.size_set!]
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [Huffman.Loops.ite_of_false ha]
    refine ⟨_, rfl, by simp [hq], fun y => ?_⟩
    rw [Fallback.Arrays.getElem!_set!]
    split_ifs <;> first | rfl | (exfalso; omega)

/-- The loop of step 3 over places that hold different rotations of the block (`hlt`, `hinj`),
from quadrant values with one value for each of the `n + 34` places: the size stays, a place
that no iteration writes is as it was, and a place that the iteration `j` writes holds
`j >> s`. -/
theorem writeQuad_spec (p : Array Nat) (st size n s : Nat) (quadrant : Array Nat)
    (hq : quadrant.size = n + 34) (hlt : ∀ j, j < size → p[st + j]! < n)
    (hinj : ∀ j k, j < size → k < size → p[st + j]! = p[st + k]! → j = k) :
    (writeQuad p st size n s quadrant).size = n + 34 ∧
      (∀ x, (∀ j, j < size → ¬ Writes p st n j x) →
        (writeQuad p st size n s quadrant)[x]! = quadrant[x]!) ∧
      ∀ j x, j < size → Writes p st n j x →
        (writeQuad p st size n s quadrant)[x]! = j >>> s := by
  unfold writeQuad
  refine Fallback.Arrays.forIn_range_inv (quadStep p st n s)
    (fun m q => q.size = n + 34 ∧
      (∀ x, (∀ j, j < m → ¬ Writes p st n j x) → q[x]! = quadrant[x]!) ∧
      ∀ j x, j < m → Writes p st n j x → q[x]! = j >>> s) size ?_ quadrant
    ⟨hq, fun x _ => rfl, fun j x hj => absurd hj (Nat.not_lt_zero j)⟩
  intro m q hm hI
  obtain ⟨hqs, hun, hset⟩ := hI
  obtain ⟨q', hstep, hsz', hget⟩ := quadStep_apply p st n s m q hqs (hlt m hm)
  refine ⟨q', hstep, hsz', fun x hx => ?_, fun j x hj hw => ?_⟩
  · rw [hget x, Huffman.Loops.ite_of_false (hx m (by omega))]
    exact hun x fun j hj => hx j (by omega)
  · by_cases hjm : j = m
    · subst hjm
      rw [hget x, Huffman.Loops.ite_of_true hw]
    · have hjlt : j < m := by omega
      have hne : p[st + j]! ≠ p[st + m]! := fun h => hjm (hinj j m (by omega) hm h)
      have hj1 := hlt j (by omega)
      have hm1 := hlt m hm
      have hnw : ¬ Writes p st n m x := by
        intro hw'
        omega
      rw [hget x, Huffman.Loops.ite_of_false hnw]
      exact hset j x hjlt hw

/-! ### The big bucket -/

/-- A shift does not decrease: if `a >> s < b >> s` then `a < b`. -/
theorem lt_of_shiftRight_lt (a b s : Nat) (h : a >>> s < b >>> s) : a < b := by
  by_contra hge
  have h2 : b >>> s ≤ a >>> s := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div_right (by omega)
  omega

/-- The places `st + j`, `j < size`, of the big bucket `ss` (`st = count[ss * 256]`, `size` its
number of rotations, `blocksort.c:990-991`) hold starts of rotations, all different, and every
start of a rotation whose first byte is `ss`. -/
theorem bucket_places {w : ByteArray} {count p : Array Nat} {ss st size : Nat}
    (hc : Counts w count) (hp : KeySorted w p) (hss : ss < 256)
    (hst : st = count[ss * 256]!) (hsize : size = count[(ss + 1) * 256]! - st) :
    st + size ≤ w.size ∧ (∀ j, j < size → p[st + j]! < w.size ∧ byte w p[st + j]! = ss) ∧
      (∀ j k, j < size → k < size → p[st + j]! = p[st + k]! → j = k) ∧
      ∀ u, u < w.size → byte w u = ss → ∃ j, j < size ∧ p[st + j]! = u := by
  have hmono : count[ss * 256]! ≤ count[(ss + 1) * 256]! :=
    counts_mono hc (by omega) (by omega)
  have hle : count[(ss + 1) * 256]! ≤ w.size := counts_le hc (by omega)
  have hmem : ∀ r, r < w.size → ((st ≤ r ∧ r < st + size) ↔ byte w p[r]! = ss) := by
    intro r hr
    rw [← mem_bigBucket hc hp hss hr]
    omega
  refine ⟨by omega, fun j hj => ⟨keySorted_lt hp (by omega),
    (hmem _ (by omega)).1 ⟨by omega, by omega⟩⟩, fun j k hj hk h => ?_, fun u hu hb => ?_⟩
  · have := keySorted_inj hp (by omega) (by omega) h
    omega
  · obtain ⟨r, hr, hru⟩ := keySorted_surj hp hu
    have := (hmem r hr).2 (by rw [hru]; exact hb)
    exact ⟨r - st, by omega, by rw [show st + (r - st) = r by omega]; exact hru⟩

/-- The loop of step 3 keeps `QuadOk` for a block of at least 34 bytes if the places of the big
bucket hold the rotations that begin with `ss`, each once (`hmem`, `hinj`, `hsurj`) and in order
(`hsorted`): the places of the bucket get `j >> s`, which does not decrease with `j`, and no
other place of a byte is written. -/
theorem quadOk_writeQuad {w : ByteArray} {p quadrant : Array Nat} {ss st size s : Nat}
    (hw : 34 ≤ w.size) (hq : QuadOk w quadrant)
    (hmem : ∀ j, j < size → p[st + j]! < w.size ∧ byte w p[st + j]! = ss)
    (hinj : ∀ j k, j < size → k < size → p[st + j]! = p[st + k]! → j = k)
    (hsurj : ∀ u, u < w.size → byte w u = ss → ∃ j, j < size ∧ p[st + j]! = u)
    (hsorted : ∀ j k, j ≤ k → k < size → rot w p[st + j]! ≤ rot w p[st + k]!) :
    QuadOk w (writeQuad p st size w.size s quadrant) := by
  obtain ⟨hsz, hun, hset⟩ :=
    writeQuad_spec p st size w.size s quadrant hq.1 (fun j hj => (hmem j hj).1) hinj
  refine ⟨hsz, fun a ha => ?_, fun u v hu hv hbyte huv => ?_⟩
  · by_cases hex : ∃ j, j < size ∧ p[st + j]! = a
    · obtain ⟨j, hj, hja⟩ := hex
      rw [hset j (a + w.size) hj (Or.inr ⟨by omega, by omega⟩), hset j a hj (Or.inl hja.symm)]
    · have hn1 : ∀ j, j < size → ¬ Writes p st w.size j a := by
        intro j hj hwr
        rcases hwr with h | ⟨_, h⟩
        · exact hex ⟨j, hj, h.symm⟩
        · omega
      have hn2 : ∀ j, j < size → ¬ Writes p st w.size j (a + w.size) := by
        intro j hj hwr
        have := (hmem j hj).1
        rcases hwr with h | ⟨_, h⟩
        · omega
        · exact hex ⟨j, hj, by omega⟩
      rw [hun a hn1, hun (a + w.size) hn2]
      exact hq.2.1 a ha
  · by_cases hb : byte w u = ss
    · obtain ⟨ju, hju, hpu⟩ := hsurj u hu hb
      obtain ⟨jv, hjv, hpv⟩ := hsurj v hv (hbyte ▸ hb)
      rw [hset ju u hju (Or.inl hpu.symm), hset jv v hjv (Or.inl hpv.symm)] at huv
      have hjlt := lt_of_shiftRight_lt ju jv s huv
      have := hsorted ju jv hjlt.le hjv
      rw [hpu, hpv] at this
      exact this
    · have hb' : ¬ byte w v = ss := hbyte ▸ hb
      have hnu : ∀ j, j < size → ¬ Writes p st w.size j u := by
        intro j hj hwr
        have := (hmem j hj).1
        rcases hwr with h | ⟨_, h⟩
        · exact hb (h ▸ (hmem j hj).2)
        · omega
      have hnv : ∀ j, j < size → ¬ Writes p st w.size j v := by
        intro j hj hwr
        have := (hmem j hj).1
        rcases hwr with h | ⟨_, h⟩
        · exact hb' (h ▸ (hmem j hj).2)
        · omega
      rw [hun u hnu, hun v hnv] at huv
      exact hq.2.2 u v hu hv hbyte huv

/-- Step 3 for the big bucket `ss` (`blocksort.c:987-1004`) keeps the quadrant values `QuadOk`,
if the big bucket is in order. -/
theorem step3_spec : Step3Spec := by
  intro w count p quadrant ss hw hc hp hss hq hsorted
  obtain ⟨hle, hmem, hinj, hsurj⟩ := bucket_places hc hp hss
    (st := count[ss * 256]!) (size := count[(ss + 1) * 256]! - count[ss * 256]!) rfl rfl
  rw [step3_eq]
  exact quadOk_writeQuad (by omega) hq hmem hinj hsurj fun j k hjk hk =>
    hsorted _ _ (by omega) (by omega) (by omega)

end Bzip2.Proofs.Compress.MainSort.Quadrant
