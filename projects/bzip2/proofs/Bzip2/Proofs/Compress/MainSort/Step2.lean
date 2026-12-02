import Bzip2.Proofs.Compress.Fallback.Marks
import Bzip2.Proofs.Compress.MainSort.Buckets
import Bzip2.Proofs.Compress.MainSort.ListScan
import Bzip2.Proofs.Compress.MainSort.Rot
import Bzip2.Proofs.Compress.MainSort.Step2Scan
import Bzip2.Proofs.Compress.MainSort.Step2Sim

/-!
# Step 2 of the main sort orders the big bucket and the small buckets `[c, ss]`

`step2_spec` proves `Basic.Step2Spec`: step 2 for the big bucket `ss` (`blocksort.c:918-935`,
`Model.step2`) leaves the rotation map `KeySorted`, puts the big bucket `ss` and every small
bucket `[c, ss]` in order, and writes only to the small buckets `[c, ss]` of the big buckets not
done. Before it the small buckets `[ss, j]`, `j ≠ ss`, are in order (step 1), and so are the
places of the big bucket below `[ss, ss]` and the ones above it.

The forward scan (`blocksort.c:923-928`) reads the big bucket from its first place up, the
backward scan (`blocksort.c:929-934`) from its last place down; for each rotation read, the
rotation before it goes to the next free place of the small bucket `[c, ss]` of its first byte
`c`, from the start of that bucket up or from its end down, unless the big bucket of `c` is done.
For `c = ss` that place is one the scan reads later. `Step2Scan` and `Step2Sim` show that the
arrays hold what the lists of a `Basic.ScanState` say, and `ListScan.scan_spec` what the lists
are; this module puts that together.

* `Bounds`, `bounds_of_counts`: the bounds of the big bucket (`B0`, `B1`) and of the small
  buckets `[c, ss]` (`lo c`, `hi c`) as plain numbers, which rotations each holds, and how many.
* `fwd_facts`, `bwd_facts`: `ListScan.scan_spec` for the two scans. The forward scan reads, in
  order, rotations of `FwdElem`: they begin with `ss`, and the first byte after that is not `ss`
  is below `ss`. The backward scan reads, in the reverse order, rotations of `BwdElem`, where
  that byte is above `ss`. Every rotation of the first kind is below every one of the second
  (`rot_lt_of_fwd_bwd`).
* `fwd_within`, `bwd_within`: every state a scan reaches fits its places. This is counting: the
  rotations a list holds are all different and of the kind its places are for.
* `fwdLayout`, `bwdLayout`, `fwd_run`, `bwd_run`: where the scans keep their lists, and that
  `Model.fwdScan` and `Model.bwdScan` end in a scan state that has read its whole stream.
* `Scanned`, `scanned`: what the two scans leave in the rotation map.
* `Scanned.complete`, `Scanned.complete_small`: unless every byte of the block is `ss`, every
  rotation that begins with `ss` is in one of the two streams, and every rotation of `[c, ss]`
  whose big bucket is not done is in one of the two out lists of `c` (`Rot.lowM_or_highM`: a run
  of `ss` ends with a byte below or above `ss`). So the lists fill their buckets
  (`Scanned.len_big`, `Scanned.len_small`).
* `Scanned.keys`, `Scanned.surj`, `Scanned.keySorted`, `Scanned.result`: every place keeps the
  bucket of the rotation it held and every rotation is somewhere, so the map is a permutation and
  still `KeySorted`; each bucket holds a list in order from below and a list in the reverse order
  from above, the first below the second, so it is in order (`sortedIn_two`).

A block of one byte repeated is the case the assertion after the scans makes room for
(`blocksort.c:937-944`): the small bucket `[ss, ss]` is the whole block, the scans read nothing,
and the map stays as it was (`Scanned.const`), which is in order since all rotations are the same
(`sortedIn_const`).

Choices: the bounds `count[...]!` are named by plain numbers (`Bounds`), so that `omega` never
has to tell `count[ss * 256 + ss]!` from `count[ss * 256 + ss + 1]!`, which unfolds the product
by 256 to the recursion limit (as in `MainSort.Sort`). That the map is a permutation is shown
from every start of a rotation being in it (`isPerm_of_surj`), which needs only where each
rotation went, not that no place is written twice.
-/

namespace Bzip2.Proofs.Compress.MainSort.Step2

open Bzip2.Proofs.Compress.MainSort.Basic
open Bzip2.Proofs.Compress.MainSort.Buckets
open Bzip2.Proofs.Compress.MainSort.Rot
open Bzip2.Proofs.Compress.MainSort.Step2Scan
open Bzip2.Proofs.Compress.MainSort.Step2Sim
open Bzip2.Proofs.Bwt.CountingSort (IsPerm)

/-! ### Counting -/

/-- The entries of a list without repeats that are below `n` and have `Q` are at most as many
as the numbers below `n` with `Q`. -/
theorem length_le_countP {l : List Nat} {n : Nat} {Q : Nat → Prop} [DecidablePred Q]
    (hnd : l.Nodup) (hl : ∀ x ∈ l, x < n ∧ Q x) :
    l.length ≤ (List.range n).countP fun x => decide (Q x) := by
  rw [List.countP_eq_length_filter]
  refine (List.subperm_of_subset hnd fun x hx => ?_).length_le
  obtain ⟨h1, h2⟩ := hl x hx
  simpa [List.mem_filter, List.mem_range] using And.intro h1 h2

/-- `length_le_countP` with every number below `n` with `Q` in the list: the two are as many. -/
theorem length_eq_countP {l : List Nat} {n : Nat} {Q : Nat → Prop} [DecidablePred Q]
    (hnd : l.Nodup) (hl : ∀ x ∈ l, x < n ∧ Q x) (hall : ∀ x, x < n → Q x → x ∈ l) :
    l.length = (List.range n).countP fun x => decide (Q x) := by
  refine le_antisymm (length_le_countP hnd hl) ?_
  rw [List.countP_eq_length_filter]
  refine (List.subperm_of_subset ((List.nodup_range).filter _) fun x hx => ?_).length_le
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hx
  exact hall x hx.1 hx.2

/-- The numbers with a value below `b` are those below `a` and those from `a` to `b`. -/
theorem countP_split (l : List Nat) (f : Nat → Nat) {a b : Nat} (hab : a ≤ b) :
    l.countP (fun x => decide (f x < b)) =
      l.countP (fun x => decide (f x < a)) +
        l.countP (fun x => decide (a ≤ f x ∧ f x < b)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.countP_cons, ih, decide_eq_true_eq]
    split_ifs <;> omega

variable {w : ByteArray} {count p : Array Nat}

/-- The rotations in the buckets from `a` to `b` are `count[b] - count[a]`. -/
theorem countP_between (hc : Counts w count) {a b : Nat} (hab : a ≤ b) (hb : b ≤ 65536) :
    (List.range w.size).countP (fun x => decide (a ≤ key2 w x ∧ key2 w x < b)) =
      count[b]! - count[a]! := by
  rw [hc.2 b hb, hc.2 a (by omega), countP_split _ (key2 w) hab]
  omega

/-! ### The rotation before -/

/-- The rotation before `a` is `a - 1`, or the last one before the first. -/
theorem pred_eq {n a : Nat} (ha : a < n) : pred n a = if a = 0 then n - 1 else a - 1 := by
  unfold pred
  by_cases h0 : a = 0
  · subst h0
    rw [Huffman.Loops.ite_of_true rfl, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  · rw [Huffman.Loops.ite_of_false h0, show a + n - 1 = a - 1 + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

/-- Different rotations have different rotations before them. -/
theorem pred_inj {n a b : Nat} (ha : a < n) (hb : b < n) (h : pred n a = pred n b) : a = b := by
  rw [pred_eq ha, pred_eq hb] at h
  split at h <;> split at h <;> omega

/-- The byte `k + 1` places on from the place before `a` is the byte `k` places on from `a`. -/
theorem byte_pred_add (hw : 0 < w.size) (a k : Nat) :
    byte w (pred w.size a + (k + 1)) = byte w (a + k) := by
  unfold pred
  rw [← byte_mod w (_ + (k + 1)), Nat.mod_add_mod,
    show a + w.size - 1 + (k + 1) = a + k + w.size by omega, Nat.add_mod_right, byte_mod]

/-- Places with the same remainder have the same byte. -/
theorem byte_congr {a b : Nat} (h : a % w.size = b % w.size) : byte w a = byte w b := by
  rw [← byte_mod w a, h, byte_mod]

/-- Adding to two numbers with the same remainder keeps the remainders the same. -/
theorem mod_add_congr {n a b : Nat} (e : a % n = b % n) (k : Nat) : (a + k) % n = (b + k) % n := by
  rw [Nat.add_mod, e, ← Nat.add_mod]

/-- `LowM` depends on the place only modulo the size. -/
theorem lowM_of_mod {ss k : Nat} (h : LowM w ss k) :
    ∀ {k'}, k % w.size = k' % w.size → LowM w ss k' := by
  induction h with
  | base h0 h1 h2 =>
    intro k' e
    exact LowM.base ((byte_congr e).symm.trans h0) ((byte_congr (mod_add_congr e 1)).symm.trans h1)
      (lt_of_eq_of_lt (byte_congr (mod_add_congr e 2)).symm h2)
  | step h0 h1 h2 _ ih =>
    intro k' e
    exact LowM.step ((byte_congr e).symm.trans h0) ((byte_congr (mod_add_congr e 1)).symm.trans h1)
      ((byte_congr (mod_add_congr e 2)).symm.trans h2) (ih (mod_add_congr e 1))

/-- `HighM` depends on the place only modulo the size. -/
theorem highM_of_mod {ss k : Nat} (h : HighM w ss k) :
    ∀ {k'}, k % w.size = k' % w.size → HighM w ss k' := by
  induction h with
  | base h0 h1 h2 =>
    intro k' e
    exact HighM.base ((byte_congr e).symm.trans h0) ((byte_congr (mod_add_congr e 1)).symm.trans h1)
      (lt_of_lt_of_eq h2 (byte_congr (mod_add_congr e 2)))
  | step h0 h1 h2 _ ih =>
    intro k' e
    exact HighM.step ((byte_congr e).symm.trans h0) ((byte_congr (mod_add_congr e 1)).symm.trans h1)
      ((byte_congr (mod_add_congr e 2)).symm.trans h2) (ih (mod_add_congr e 1))

/-- The place one on from the place before `a` has the remainder of `a`. -/
theorem pred_add_one_mod (hw : 0 < w.size) (a : Nat) :
    (pred w.size a + 1) % w.size = a % w.size := by
  unfold pred
  rw [Nat.mod_add_mod, show a + w.size - 1 + 1 = a + w.size by omega, Nat.add_mod_right]

/-! ### What the two scans read -/

/-- The rotations the forward scan reads (`blocksort.c:923-928`): they begin with `ss`, then a
byte below `ss` (the small buckets `[ss, j]`, `j < ss`) or a run of `ss` that ends below `ss`
(`Rot.LowM`). -/
def FwdElem (w : ByteArray) (ss a : Nat) : Prop :=
  a < w.size ∧ byte w a = ss ∧ (byte w (a + 1) < ss ∨ LowM w ss a)

/-- The rotations the backward scan reads (`blocksort.c:929-934`): they begin with `ss`, then a
byte above `ss` (the small buckets `[ss, j]`, `ss < j`) or a run of `ss` that ends above `ss`
(`Rot.HighM`). -/
def BwdElem (w : ByteArray) (ss a : Nat) : Prop :=
  a < w.size ∧ byte w a = ss ∧ (ss < byte w (a + 1) ∨ HighM w ss a)

/-- The rotation before one the forward scan reads, if it begins with `ss`, is read too. -/
theorem fwdElem_pred (hw : 0 < w.size) {ss a : Nat} (h : FwdElem w ss a) (hc : col w a = ss) :
    FwdElem w ss (pred w.size a) := by
  obtain ⟨_, h0, h1⟩ := h
  have hc' : byte w (pred w.size a) = ss := hc
  have e1 : byte w (pred w.size a + 1) = byte w a := by simpa using byte_pred_add hw a 0
  have e2 : byte w (pred w.size a + 2) = byte w (a + 1) := byte_pred_add hw a 1
  refine ⟨pred_lt hw a, hc', Or.inr ?_⟩
  rcases h1 with h1 | h1
  · exact LowM.base hc' (e1.trans h0) (e2 ▸ h1)
  · exact LowM.step hc' (e1.trans h0) (e2.trans h1.byte_eq.2)
      (lowM_of_mod h1 (pred_add_one_mod hw a).symm)

/-- The rotation before one the backward scan reads, if it begins with `ss`, is read too. -/
theorem bwdElem_pred (hw : 0 < w.size) {ss a : Nat} (h : BwdElem w ss a) (hc : col w a = ss) :
    BwdElem w ss (pred w.size a) := by
  obtain ⟨_, h0, h1⟩ := h
  have hc' : byte w (pred w.size a) = ss := hc
  have e1 : byte w (pred w.size a + 1) = byte w a := by simpa using byte_pred_add hw a 0
  have e2 : byte w (pred w.size a + 2) = byte w (a + 1) := byte_pred_add hw a 1
  refine ⟨pred_lt hw a, hc', Or.inr ?_⟩
  rcases h1 with h1 | h1
  · exact HighM.base hc' (e1.trans h0) (e2 ▸ h1)
  · exact HighM.step hc' (e1.trans h0) (e2.trans h1.byte_eq.2)
      (highM_of_mod h1 (pred_add_one_mod hw a).symm)

/-- What the forward scan reads comes before what the backward scan reads. -/
theorem rot_lt_of_fwd_bwd (hw : 0 < w.size) {ss a b : Nat} (ha : FwdElem w ss a)
    (hb : BwdElem w ss b) : rot w a < rot w b := by
  obtain ⟨_, ha0, ha1⟩ := ha
  obtain ⟨_, hb0, hb1⟩ := hb
  rcases ha1 with ha1 | ha1 <;> rcases hb1 with hb1 | hb1
  · exact rot_lt_of_L_U hw ha0 ha1 hb0 hb1
  · exact rot_lt_of_L_highM hw ha0 ha1 hb1
  · exact rot_lt_of_lowM_U hw ha1 hb0 hb1
  · exact rot_lt_of_lowM_highM hw ha1 hb1

/-- Rotations in a smaller bucket are smaller. -/
theorem rot_lt_of_key2_lt (hw : 0 < w.size) {x y : Nat} (h : key2 w x < key2 w y) :
    rot w x < rot w y := by
  have hx := byte_lt w hw (x + 1)
  have hy := byte_lt w hw (y + 1)
  unfold key2 at h
  by_cases h0 : byte w x = byte w y
  · exact rot_lt_of_second hw h0 (by omega)
  · exact rot_lt_of_byte_lt hw 0 hw (fun i hi => absurd hi (Nat.not_lt_zero _))
      (by simpa using (show byte w x < byte w y by omega))

/-- The places from `count[a]` to `count[b]` hold the rotations of the buckets from `a` to `b`. -/
theorem mem_between (hc : Counts w count) (hp : KeySorted w p) {a b r : Nat} (ha : a ≤ 65536)
    (hb : b ≤ 65536) (hr : r < w.size) :
    (count[a]! ≤ r ∧ r < count[b]!) ↔ (a ≤ key2 w p[r]! ∧ key2 w p[r]! < b) := by
  have h1 := lt_count_iff hc hp ha hr
  have h2 := lt_count_iff hc hp hb hr
  constructor
  · rintro ⟨h3, h4⟩
    exact ⟨Nat.le_of_not_lt fun h => absurd (h1.2 h) (Nat.not_lt.2 h3), h2.1 h4⟩
  · rintro ⟨h3, h4⟩
    exact ⟨Nat.le_of_not_lt fun h => absurd (h1.1 h) (Nat.not_lt.2 h3), h2.2 h4⟩

/-- The places from `count[a]` to `count[b]` are in order if the place of each bucket from `a`
to `b` is: rotations of different buckets are in the order of their buckets. -/
theorem sortedIn_of_buckets (hc : Counts w count) (hp : KeySorted w p) {a b : Nat}
    (hab : a ≤ b) (hb : b ≤ 65536)
    (h : ∀ ce, a ≤ ce → ce < b → SortedIn w p count[ce]! count[ce + 1]!) :
    SortedIn w p count[a]! count[b]! := by
  intro r s hr hrs hs
  have hsn : s < w.size := Nat.lt_of_lt_of_le hs (counts_le hc hb)
  have hw : 0 < w.size := by omega
  have hk := hp.2.2 r s hrs hsn
  rcases Nat.lt_or_eq_of_le hk with hlt | heq
  · exact le_of_lt (rot_lt_of_key2_lt hw hlt)
  · have hmr := (mem_between hc hp (by omega) hb (r := r) (by omega)).1 ⟨hr, by omega⟩
    have hce := key2_lt w hw p[r]!
    have hin_r := (mem_bucket hc hp hce (r := r) (by omega)).2 rfl
    have hin_s := (mem_bucket hc hp hce hsn).2 heq.symm
    exact h _ hmr.1 hmr.2 r s hin_r.1 hrs hin_s.2

/-- The entries of `p` at the places from `a` up, as a list, are in order if the places are. -/
theorem pairwise_up {a b : Nat} (h : SortedIn w p a b) :
    ((List.range (b - a)).map fun i => p[a + i]!).Pairwise fun x y => rot w x ≤ rot w y := by
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.imp_of_mem fun hi hj hij => by
    have := List.mem_range.1 hj
    exact h _ _ (Nat.le_add_right a _) (by omega) (by omega)

/-- The entries of `p` at the places from `b - 1` down, as a list, are in the reverse order if
the places are in order. -/
theorem pairwise_down {a b : Nat} (h : SortedIn w p a b) :
    ((List.range (b - a)).map fun i => p[b - 1 - i]!).Pairwise fun x y => rot w y ≤ rot w x := by
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.imp_of_mem fun hi hj hij => by
    have := List.mem_range.1 hj
    exact h _ _ (by omega) (by omega) (by omega)

/-- The entries of a `KeySorted` rotation map at different places are different, as a list. -/
theorem nodup_places (hp : KeySorted w p) {f : Nat → Nat} {m : Nat}
    (hf : ∀ i, i < m → f i < w.size) (hinj : ∀ i j, i < m → j < m → f i = f j → i = j) :
    ((List.range m).map fun i => p[f i]!).Nodup := by
  refine (List.nodup_range).map_on fun i hi j hj e => ?_
  have hi' := List.mem_range.1 hi
  have hj' := List.mem_range.1 hj
  exact hinj i j hi' hj' (keySorted_inj hp (hf i hi') (hf j hj') e)

/-! ### The bounds -/

/-- What step 2 uses of the bounds: `B0` and `B1` bound the big bucket `ss`, `lo c` and `hi c`
the small bucket `[c, ss]`; each is told by the bytes of the rotations at its places, and the
numbers of rotations of each kind are the distances between the bounds. -/
structure Bounds (w : ByteArray) (p : Array Nat) (ss B0 B1 : Nat) (lo hi : Nat → Nat) :
    Prop where
  /-- the bounds are in order -/
  le1 : B0 ≤ lo ss
  /-- the bounds are in order -/
  le2 : lo ss ≤ hi ss
  /-- the bounds are in order -/
  le3 : hi ss ≤ B1
  /-- the bounds are places -/
  le4 : B1 ≤ w.size
  /-- the small buckets have bounds in order -/
  loHi : ∀ c, c < 256 → lo c ≤ hi c
  /-- the small buckets end inside the rotation map -/
  hiN : ∀ c, c < 256 → hi c ≤ w.size
  /-- the places of the big bucket `ss` -/
  big : ∀ r, r < w.size → (B0 ≤ r ∧ r < B1 ↔ byte w p[r]! = ss)
  /-- the places of the small buckets `[ss, j]`, `j < ss` -/
  low : ∀ r, r < w.size → (B0 ≤ r ∧ r < lo ss ↔ byte w p[r]! = ss ∧ byte w (p[r]! + 1) < ss)
  /-- the places of the small buckets `[ss, j]`, `ss < j` -/
  high : ∀ r, r < w.size → (hi ss ≤ r ∧ r < B1 ↔ byte w p[r]! = ss ∧ ss < byte w (p[r]! + 1))
  /-- the places of the small bucket `[c, ss]` -/
  small : ∀ c r, c < 256 → r < w.size →
    (lo c ≤ r ∧ r < hi c ↔ byte w p[r]! = c ∧ byte w (p[r]! + 1) = ss)
  /-- the number of rotations of `[c, ss]` -/
  cardSmall : ∀ c, c < 256 →
    (List.range w.size).countP (fun x => decide (byte w x = c ∧ byte w (x + 1) = ss)) = hi c - lo c
  /-- the number of rotations that begin with `ss` and a byte up to `ss` -/
  cardLow : (List.range w.size).countP (fun x => decide (byte w x = ss ∧ byte w (x + 1) ≤ ss)) =
    hi ss - B0
  /-- the number of rotations that begin with `ss` -/
  cardBig : (List.range w.size).countP (fun x => decide (byte w x = ss)) = B1 - B0

/-- The bucket of a rotation, said with its bytes. -/
theorem key2_eq_iff (hw : 0 < w.size) {x c d : Nat} (hd : d < 256) :
    key2 w x = c * 256 + d ↔ byte w x = c ∧ byte w (x + 1) = d := by
  have h1 := byte_lt w hw (x + 1)
  unfold key2
  omega

/-- The indices of the bounds of step 2 in `count`, in order. Proved in one go, apart from the
proofs that use them: `omega` reaches the recursion limit on goals about `ss * 256 + ss` with a
hypothesis `ss * 256 ≤ 65536` around. -/
theorem bounds_arith {ss : Nat} (hss : ss < 256) :
    ss * 256 ≤ 65536 ∧ ss * 256 + ss ≤ 65536 ∧ ss * 256 + ss + 1 ≤ 65536 ∧
      (ss + 1) * 256 ≤ 65536 ∧ ss * 256 ≤ ss * 256 + ss ∧ ss * 256 + ss ≤ ss * 256 + ss + 1 ∧
      ss * 256 + ss + 1 ≤ (ss + 1) * 256 ∧ ss * 256 ≤ (ss + 1) * 256 ∧
      ss * 256 ≤ ss * 256 + ss + 1 := by omega

/-- The index of the end of the small bucket `[c, ss]` in `count`. -/
theorem idx_succ_le {c ss : Nat} (hc : c < 256) (hss : ss < 256) : c * 256 + ss + 1 ≤ 65536 := by
  omega

/-- The index of the small bucket `[c, ss]` in `count`. -/
theorem idx_lt' {c ss : Nat} (hc : c < 256) (hss : ss < 256) : c * 256 + ss < 65536 := by
  omega

/-- The bounds of `count`, for a nonempty block, are `Bounds`. -/
theorem bounds_of_counts (hw : 0 < w.size) (hc : Counts w count) (hp : KeySorted w p)
    {ss : Nat} (hss : ss < 256) :
    Bounds w p ss count[ss * 256]! count[(ss + 1) * 256]! (fun c => count[c * 256 + ss]!)
      (fun c => count[c * 256 + ss + 1]!) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := bounds_arith hss
  refine ⟨counts_mono hc a5 a2, counts_mono hc a6 a3, counts_mono hc a7 a4, counts_le hc a4,
    fun c hc256 => counts_mono hc (Nat.le_succ _) (idx_succ_le hc256 hss),
    fun c hc256 => counts_le hc (idx_succ_le hc256 hss), fun r hr => ?_, fun r hr => ?_,
    fun r hr => ?_, fun c r hc256 hr => ?_, fun c hc256 => ?_, ?_, ?_⟩
  · exact mem_bigBucket hc hp hss hr
  · rw [mem_between hc hp a1 a2 hr]
    clear a1 a2 a3 a4 a5 a6 a7 a8 a9
    have h1 := byte_lt w hw (p[r]! + 1)
    have h2 := byte_lt w hw p[r]!
    unfold key2
    constructor
    · intro h
      omega
    · intro h
      omega
  · rw [mem_between hc hp a3 a4 hr]
    clear a1 a2 a3 a4 a5 a6 a7 a8 a9
    have h1 := byte_lt w hw (p[r]! + 1)
    have h2 := byte_lt w hw p[r]!
    unfold key2
    constructor
    · intro h
      omega
    · intro h
      omega
  · rw [mem_bucket hc hp (idx_lt' hc256 hss) hr, key2_eq_iff hw hss]
  · rw [bucket_card hc (idx_lt' hc256 hss)]
    exact List.countP_congr fun x _ => by simp only [key2_eq_iff hw hss]
  · rw [← countP_between hc a9 a3]
    clear a1 a2 a3 a4 a5 a6 a7 a8 a9
    exact List.countP_congr fun x _ => by
      have h1 := byte_lt w hw (x + 1)
      have h2 := byte_lt w hw x
      simp only [decide_eq_true_eq]
      unfold key2
      omega
  · rw [← countP_between hc a8 a4]
    clear a1 a2 a3 a4 a5 a6 a7 a8 a9
    exact List.countP_congr fun x _ => by
      have h1 := byte_lt w hw (x + 1)
      have h2 := byte_lt w hw x
      simp only [decide_eq_true_eq]
      unfold key2
      omega

/-! ### The facts of the two scans -/

/-- What `Basic.ScanSpec` says of a scan state `st` reached from `L0`. -/
def ScanFacts (pred col : Nat → Nat) (done : Nat → Bool) (ss : Nat) (R : Nat → Nat → Prop)
    (Elem : Nat → Prop) (L0 : List Nat) (st : ScanState) : Prop :=
  st.t ≤ st.stream.length ∧ st.stream.Pairwise R ∧ (∀ a ∈ st.stream, Elem a) ∧
    st.stream.Nodup ∧
    st.stream = L0 ++ (st.stream.take st.t).filterMap
      (fun a => if done (col a) = false ∧ col a = ss then some (pred a) else none) ∧
    (∀ c, c ≠ ss → st.out c = (st.stream.take st.t).filterMap
      (fun a => if done (col a) = false ∧ col a = c then some (pred a) else none)) ∧
    (∀ c, (st.out c).Pairwise R) ∧
    ∀ P : Nat → Prop, (∀ l ∈ L0, P l) → (∀ a, Elem a → P a → col a = ss → P (pred a)) →
      ∀ a ∈ st.stream, P a

/-- The stream of the forward scan at the start: the rotations at the places from `B0` to
`S0`, the small buckets `[ss, j]`, `j < ss`. -/
def fwdStart (p : Array Nat) (B0 S0 : Nat) : List Nat :=
  (List.range (S0 - B0)).map fun i => p[B0 + i]!

/-- The stream of the backward scan at the start: the rotations at the places from `B1 - 1`
down to `S1`, the small buckets `[ss, j]`, `ss < j`. -/
def bwdStart (p : Array Nat) (S1 B1 : Nat) : List Nat :=
  (List.range (B1 - S1)).map fun i => p[B1 - 1 - i]!

variable {ss B0 B1 : Nat} {lo hi : Nat → Nat} {bigDone : Array Bool}

/-- The entries of the forward scan's first stream. -/
theorem mem_fwdStart (hp : KeySorted w p) (hB : Bounds w p ss B0 B1 lo hi) {l : Nat}
    (hl : l ∈ fwdStart p B0 (lo ss)) :
    l < w.size ∧ byte w l = ss ∧ byte w (l + 1) < ss := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
  have hi' := List.mem_range.1 hi
  have hr : B0 + i < w.size := by have := hB.le2; have := hB.le3; have := hB.le4; omega
  exact ⟨keySorted_lt hp hr, (hB.low _ hr).1 ⟨by omega, by omega⟩⟩

/-- The entries of the backward scan's first stream. -/
theorem mem_bwdStart (hp : KeySorted w p) (hB : Bounds w p ss B0 B1 lo hi) {l : Nat}
    (hl : l ∈ bwdStart p (hi ss) B1) :
    l < w.size ∧ byte w l = ss ∧ ss < byte w (l + 1) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
  have hi' := List.mem_range.1 hi
  have hr : B1 - 1 - i < w.size := by have := hB.le4; omega
  exact ⟨keySorted_lt hp hr, (hB.high _ hr).1 ⟨by omega, by omega⟩⟩

/-- `Basic.ScanSpec` for the forward scan: it reads in order (`≤`) the rotations of
`FwdElem`. -/
theorem fwd_facts (hw : 0 < w.size) (hp : KeySorted w p) (hB : Bounds w p ss B0 B1 lo hi)
    (hsorted : SortedIn w p B0 (lo ss)) {st : ScanState}
    (hst : Reach w bigDone ss (fwdStart p B0 (lo ss)) st) :
    ScanFacts (pred w.size) (col w) (fun c => bigDone[c]!) ss (fun a b => rot w a ≤ rot w b)
      (FwdElem w ss) (fwdStart p B0 (lo ss)) st := by
  refine ListScan.scan_spec (pred w.size) (col w) (fun c => bigDone[c]!) ss
    (fun a b => rot w a ≤ rot w b) (FwdElem w ss) (fwdStart p B0 (lo ss))
    (fun _ _ _ h1 h2 => le_trans h1 h2) (fun _ _ => le_total _ _)
    (fun _ _ _ _ hab hc => (rot_pred_le_iff hw hc).2 hab) (fun _ ha hc => fwdElem_pred hw ha hc)
    (fun l hl => ?_) (pairwise_up hsorted) (fun l hl a ha hc => ?_) ?_
    (fun a b ha hb h => pred_inj ha.1 hb.1 h) (fun l hl a ha hc e => ?_) st hst
  · obtain ⟨h1, h2, h3⟩ := mem_fwdStart hp hB hl
    exact ⟨h1, h2, Or.inl h3⟩
  · obtain ⟨_, h2, h3⟩ := mem_fwdStart hp hB hl
    have e1 : byte w (pred w.size a + 1) = byte w a := by simpa using byte_pred_add hw a 0
    exact le_of_lt (rot_lt_of_L_M hw h2 h3 hc (e1.trans ha.2.1))
  · exact nodup_places hp (fun i hi => by
      have := List.mem_range.1 (List.mem_range.2 hi); have := hB.le2; have := hB.le3
      have := hB.le4; omega) (fun i j _ _ e => by omega)
  · obtain ⟨_, _, h3⟩ := mem_fwdStart hp hB hl
    have e1 : byte w (pred w.size a + 1) = byte w a := by simpa using byte_pred_add hw a 0
    rw [← e, e1, ha.2.1] at h3
    exact Nat.lt_irrefl _ h3

/-- `Basic.ScanSpec` for the backward scan: it reads in the reverse order (`≥`) the rotations of
`BwdElem`. -/
theorem bwd_facts (hw : 0 < w.size) (hp : KeySorted w p) (hB : Bounds w p ss B0 B1 lo hi)
    (hsorted : SortedIn w p (hi ss) B1) {st : ScanState}
    (hst : Reach w bigDone ss (bwdStart p (hi ss) B1) st) :
    ScanFacts (pred w.size) (col w) (fun c => bigDone[c]!) ss (fun a b => rot w b ≤ rot w a)
      (BwdElem w ss) (bwdStart p (hi ss) B1) st := by
  refine ListScan.scan_spec (pred w.size) (col w) (fun c => bigDone[c]!) ss
    (fun a b => rot w b ≤ rot w a) (BwdElem w ss) (bwdStart p (hi ss) B1)
    (fun _ _ _ h1 h2 => le_trans h2 h1) (fun _ _ => le_total _ _)
    (fun _ _ _ _ hab hc => (rot_pred_le_iff hw hc.symm).2 hab)
    (fun _ ha hc => bwdElem_pred hw ha hc)
    (fun l hl => ?_) (pairwise_down hsorted) (fun l hl a ha hc => ?_) ?_
    (fun a b ha hb h => pred_inj ha.1 hb.1 h) (fun l hl a ha hc e => ?_) st hst
  · obtain ⟨h1, h2, h3⟩ := mem_bwdStart hp hB hl
    exact ⟨h1, h2, Or.inl h3⟩
  · obtain ⟨_, h2, h3⟩ := mem_bwdStart hp hB hl
    have e1 : byte w (pred w.size a + 1) = byte w a := by simpa using byte_pred_add hw a 0
    exact le_of_lt (rot_lt_of_M_U hw hc (e1.trans ha.2.1) h2 h3)
  · exact nodup_places hp (fun i hi => by have := hB.le4; omega) (fun i j hi hj e => by
      have := hB.le3; have := hB.le2; omega)
  · obtain ⟨_, _, h3⟩ := mem_bwdStart hp hB hl
    have e1 : byte w (pred w.size a + 1) = byte w a := by simpa using byte_pred_add hw a 0
    rw [← e, e1, ha.2.1] at h3
    exact Nat.lt_irrefl _ h3

/-! ### The lists fit their places -/

/-- A `filterMap` of a list without repeats by a function that sends different entries to
different values has no repeats. -/
theorem nodup_filterMap_of_inj {l : List Nat} {f : Nat → Option Nat} (hnd : l.Nodup)
    (hinj : ∀ a ∈ l, ∀ a' ∈ l, ∀ b, f a = some b → f a' = some b → a = a') :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.nodup_cons.1 hnd
    have ih' := ih hl fun a ha a' ha' b h1 h2 =>
      hinj a (List.mem_cons_of_mem _ ha) a' (List.mem_cons_of_mem _ ha') b h1 h2
    rw [List.filterMap_cons]
    cases hfx : f x with
    | none => exact ih'
    | some b =>
      refine List.nodup_cons.2 ⟨fun hb => ?_, ih'⟩
      obtain ⟨a, ha, hfa⟩ := List.mem_filterMap.1 hb
      have := hinj x List.mem_cons_self a (List.mem_cons_of_mem _ ha) b hfx hfa
      exact hx (this ▸ ha)

/-- What a scan wrote to the small bucket `[c, ss]` while reading the entries `S`, which begin
with `ss` and have no repeats: rotations of `[c, ss]` without repeats, each one before an entry
of `S` whose `c1` is `c`. -/
theorem out_facts (hw : 0 < w.size) {done : Nat → Bool} {S : List Nat} {c : Nat}
    (hnd : S.Nodup) (hS : ∀ a ∈ S, a < w.size ∧ byte w a = ss) :
    (S.filterMap fun a => if done (col w a) = false ∧ col w a = c then some (pred w.size a)
      else none).Nodup ∧
    ∀ x ∈ S.filterMap (fun a => if done (col w a) = false ∧ col w a = c then
        some (pred w.size a) else none),
      x < w.size ∧ byte w x = c ∧ byte w (x + 1) = ss ∧
        ∃ a ∈ S, done (col w a) = false ∧ col w a = c ∧ pred w.size a = x := by
  refine ⟨nodup_filterMap_of_inj hnd fun a ha a' ha' b h1 h2 => ?_, fun x hx => ?_⟩
  · split at h1 <;> split at h2 <;> simp only [Option.some.injEq, reduceCtorEq] at h1 h2
    exact pred_inj (hS a ha).1 (hS a' ha').1 (h1.trans h2.symm)
  · obtain ⟨a, ha, hfa⟩ := List.mem_filterMap.1 hx
    split at hfa
    · rename_i hcnd
      simp only [Option.some.injEq] at hfa
      subst hfa
      have e1 : byte w (pred w.size a + 1) = byte w a := by simpa using byte_pred_add hw a 0
      exact ⟨pred_lt hw a, hcnd.2, e1.trans (hS a ha).2, a, ha, hcnd.1, hcnd.2, rfl⟩
    · cases hfa

/-- Every state the forward scan reaches fits its places: the stream the big bucket from `B0`
up to the end of `[ss, ss]`, the out list of `c` the small bucket `[c, ss]`. -/
theorem fwd_within (hw : 0 < w.size) (hp : KeySorted w p) (hB : Bounds w p ss B0 B1 lo hi)
    (hsorted : SortedIn w p B0 (lo ss)) {st : ScanState}
    (hst : Reach w bigDone ss (fwdStart p B0 (lo ss)) st) :
    Within ss (hi ss - B0) (fun c => hi c - lo c) st := by
  obtain ⟨-, -, helem, hnd, -, hout, -, -⟩ := fwd_facts hw hp hB hsorted hst
  refine ⟨?_, fun c hc hcs => ?_⟩
  · rw [← hB.cardLow]
    refine length_le_countP hnd fun x hx => ?_
    obtain ⟨h1, h2, h3⟩ := helem x hx
    refine ⟨h1, h2, ?_⟩
    rcases h3 with h3 | h3
    · exact h3.le
    · exact h3.byte_eq.2.le
  · rw [hout c hcs]
    show _ ≤ hi c - lo c
    rw [← hB.cardSmall c hc]
    have hS : ∀ a ∈ st.stream.take st.t, a < w.size ∧ byte w a = ss := fun a ha =>
      ⟨(helem a (List.mem_of_mem_take ha)).1, (helem a (List.mem_of_mem_take ha)).2.1⟩
    obtain ⟨hnd', hxo⟩ := out_facts (c := c) (done := fun c => bigDone[c]!) hw
      (hnd.sublist (List.take_sublist _ _)) hS
    exact length_le_countP hnd' fun x hx' => ⟨(hxo x hx').1, (hxo x hx').2.1, (hxo x hx').2.2.1⟩

/-- Every state the backward scan reaches fits its places, after a forward scan that left the
stream `SF` and the out lists `OF`: the stream the rest of the big bucket, the out list of `c`
the rest of the small bucket `[c, ss]`. -/
theorem bwd_within (hw : 0 < w.size) (hp : KeySorted w p) (hB : Bounds w p ss B0 B1 lo hi)
    (hsorted : SortedIn w p (hi ss) B1) {SF : List Nat} {OF : Nat → List Nat}
    (hSF : SF.Nodup) (hSFe : ∀ a ∈ SF, FwdElem w ss a)
    (hOF : ∀ c, c < 256 → c ≠ ss → (OF c).Nodup ∧ ∀ x ∈ OF c,
      byte w x = c ∧ byte w (x + 1) = ss ∧ ∃ a, FwdElem w ss a ∧ pred w.size a = x)
    {st : ScanState} (hst : Reach w bigDone ss (bwdStart p (hi ss) B1) st) :
    Within ss (B1 - B0 - SF.length) (fun c => hi c - lo c - (OF c).length) st := by
  obtain ⟨-, -, helem, hnd, -, hout, -, -⟩ := bwd_facts hw hp hB hsorted hst
  refine ⟨?_, fun c hc hcs => ?_⟩
  · have hall : (SF ++ st.stream).Nodup := List.nodup_append.2 ⟨hSF, hnd, fun a ha b hb e => by
      subst e
      exact List.lt_irrefl _ (rot_lt_of_fwd_bwd hw (hSFe a ha) (helem a hb))⟩
    have := length_le_countP hall fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact ⟨(hSFe x hx).1, (hSFe x hx).2.1⟩
      · exact ⟨(helem x hx).1, (helem x hx).2.1⟩
    rw [hB.cardBig, List.length_append] at this
    omega
  · rw [hout c hcs]
    show _ ≤ hi c - lo c - (OF c).length
    have hS : ∀ a ∈ st.stream.take st.t, a < w.size ∧ byte w a = ss := fun a ha =>
      ⟨(helem a (List.mem_of_mem_take ha)).1, (helem a (List.mem_of_mem_take ha)).2.1⟩
    obtain ⟨hnd', hxo⟩ := out_facts (c := c) (done := fun c => bigDone[c]!) hw
      (hnd.sublist (List.take_sublist _ _)) hS
    have hall := List.nodup_append.2 ⟨(hOF c hc hcs).1, hnd', fun x hx y hy e => by
      subst e
      obtain ⟨-, -, a, ha, rfl⟩ := (hOF c hc hcs).2 x hx
      obtain ⟨-, -, -, b, hb, -, -, e⟩ := hxo _ hy
      have hab := pred_inj (hS b hb).1 ha.1 e
      rw [← hab] at ha
      exact List.lt_irrefl _ (rot_lt_of_fwd_bwd hw ha (helem b (List.mem_of_mem_take hb)))⟩
    have := length_le_countP (n := w.size) (Q := fun x => byte w x = c ∧ byte w (x + 1) = ss)
      hall fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨h1, h2, a, -, rfl⟩ := (hOF c hc hcs).2 x hx
        exact ⟨pred_lt hw a, h1, h2⟩
      · exact ⟨(hxo x hx).1, (hxo x hx).2.1, (hxo x hx).2.2.1⟩
    rw [hB.cardSmall c hc, List.length_append] at this
    dsimp only at this ⊢
    omega

/-! ### Running the scans -/

/-- Two small buckets that share a place are the same. -/
theorem Bounds.small_eq (hB : Bounds w p ss B0 B1 lo hi) {c d r : Nat} (hc : c < 256)
    (hd : d < 256) (h1 : lo c ≤ r ∧ r < hi c) (h2 : lo d ≤ r ∧ r < hi d) : c = d := by
  have hr : r < w.size := Nat.lt_of_lt_of_le h1.2 (hB.hiN c hc)
  exact ((hB.small c r hc hr).1 h1).1.symm.trans ((hB.small d r hd hr).1 h2).1

/-- A small bucket `[c, ss]`, `c ≠ ss`, shares no place with the big bucket `ss`. -/
theorem Bounds.small_big (hB : Bounds w p ss B0 B1 lo hi) {c r : Nat} (hc : c < 256)
    (hcs : c ≠ ss) (h1 : lo c ≤ r ∧ r < hi c) (h2 : B0 ≤ r ∧ r < B1) : False := by
  have hr : r < w.size := Nat.lt_of_lt_of_le h1.2 (hB.hiN c hc)
  exact hcs (((hB.small c r hc hr).1 h1).1.symm.trans ((hB.big r hr).1 h2))

/-- Where the forward scan keeps its lists: the stream from `B0` on, the out list of `c` from
`lo c` on. -/
def fwdLayout (hB : Bounds w p ss B0 B1 lo hi) :
    Layout ss (hi ss - B0) (fun c => hi c - lo c) where
  bound := w.size
  rpos i := B0 + i
  wpos c i := lo c + i
  rpos_lt i h := by have := hB.le3; have := hB.le4; omega
  wpos_lt c i hc _ h := by have := hB.hiN c hc; omega
  rpos_inj i j _ _ h := by omega
  wpos_inj c d i j hc hd _ _ h1 h2 h := by
    have e := hB.small_eq hc hd (r := lo c + i) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    subst e
    exact ⟨rfl, by omega⟩
  disj c i j hc hcs h1 h2 h := by
    have := hB.le1; have := hB.le2; have := hB.le3
    exact hB.small_big hc hcs (r := lo c + j) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

/-- Where the backward scan keeps its lists, after a forward scan that filled `m` places of the
big bucket and `mo c` places of the small bucket `[c, ss]`: the stream from `B1 - 1` down, the
out list of `c` from `hi c - 1` down. -/
def bwdLayout (hB : Bounds w p ss B0 B1 lo hi) (m : Nat) (mo : Nat → Nat) :
    Layout ss (B1 - B0 - m) (fun c => hi c - lo c - mo c) where
  bound := w.size
  rpos i := B1 - 1 - i
  wpos c i := hi c - 1 - i
  rpos_lt i h := by have := hB.le4; omega
  wpos_lt c i hc _ h := by have := hB.hiN c hc; omega
  rpos_inj i j h1 h2 h := by omega
  wpos_inj c d i j hc hd _ _ h1 h2 h := by
    have e := hB.small_eq hc hd (r := hi c - 1 - i) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    subst e
    exact ⟨rfl, by omega⟩
  disj c i j hc hcs h1 h2 h := by
    exact hB.small_big hc hcs (r := hi c - 1 - j) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

/-- The entries of the forward scan's first stream, by place. -/
theorem fwdStart_get {S0 i : Nat} (h : i < S0 - B0) : (fwdStart p B0 S0)[i]! = p[B0 + i]! := by
  simp [fwdStart, h]

/-- The entries of the backward scan's first stream, by place. -/
theorem bwdStart_get {S1 i : Nat} (h : i < B1 - S1) : (bwdStart p S1 B1)[i]! = p[B1 - 1 - i]! := by
  simp [bwdStart, h]

/-- The length of the forward scan's first stream. -/
theorem fwdStart_length {S0 : Nat} : (fwdStart p B0 S0).length = S0 - B0 := by
  simp [fwdStart]

/-- The length of the backward scan's first stream. -/
theorem bwdStart_length {S1 : Nat} : (bwdStart p S1 B1).length = B1 - S1 := by
  simp [bwdStart]

/-- The forward scan ends, in a scan state reached from the small buckets `[ss, j]`, `j < ss`,
with every entry of its stream read. -/
theorem fwd_run (hw : 0 < w.size) (hp : KeySorted w p) (hss : ss < 256)
    (hB : Bounds w p ss B0 B1 lo hi) (hlow : SortedIn w p B0 (lo ss)) {cs0 : Array Nat}
    (hcs : cs0.size = 256) (hcs0 : ∀ c, c < 256 → cs0[c]! = lo c) :
    ∃ st, FwdRel w bigDone ss B0 cs0 (fwdStart p B0 (lo ss)) (fwdLayout hB) p
      (Model.fwdScan w w.size bigDone ss p cs0 B0) st ∧ st.t = st.stream.length := by
  have hlen : (fwdStart p B0 (lo ss)).length = lo ss - B0 := by simp [fwdStart]
  refine fwdScan_spec (ly := fwdLayout hB) hw (fun i => rfl)
    (fun c i hc _ => by rw [hcs0 c hc]; rfl) (fun st hst => fwd_within hw hp hB hlow hst)
    (p, cs0, B0) ⟨fwdStart p B0 (lo ss), fun _ => [], 0⟩ ?_
  refine ⟨Relation.ReflTransGen.refl, Nat.zero_le _, le_rfl, ⟨fun i h => ?_, fun c _ _ i h => ?_⟩,
    fun r _ _ => rfl, hp.1, hcs, fun c hc _ => ?_, ?_, rfl⟩
  · dsimp only at h ⊢
    rw [hlen] at h
    rw [fwdStart_get h]
    rfl
  · simp at h
  · show cs0[c]! = cs0[c]! + 0
    rfl
  · show cs0[ss]! = B0 + (fwdStart p B0 (lo ss)).length
    rw [hcs0 ss hss, hlen]
    have := hB.le1
    omega

/-- The backward scan ends, in a scan state reached from the small buckets `[ss, j]`, `ss < j`,
with every entry of its stream read; it starts after a forward scan that left the stream `SF`,
the out lists `OF` and the rotation map `pF`, which is still `p` on those small buckets. -/
theorem bwd_run (hw : 0 < w.size) (hp : KeySorted w p) (hss : ss < 256)
    (hB : Bounds w p ss B0 B1 lo hi) (hhigh : SortedIn w p (hi ss) B1) {SF : List Nat}
    {OF : Nat → List Nat} (hSF : SF.Nodup) (hSFe : ∀ a ∈ SF, FwdElem w ss a)
    (hOF : ∀ c, c < 256 → c ≠ ss → (OF c).Nodup ∧ ∀ x ∈ OF c,
      byte w x = c ∧ byte w (x + 1) = ss ∧ ∃ a, FwdElem w ss a ∧ pred w.size a = x)
    {pF : Array Nat} (hpF : pF.size = w.size) (hpFh : ∀ r, hi ss ≤ r → r < B1 → pF[r]! = p[r]!)
    {ce0 : Array Int} (hce : ce0.size = 256) (hce0 : ∀ c, c < 256 → ce0[c]! = (hi c : Int) - 1) :
    ∃ st, BwdRel w bigDone ss B1 hi (bwdStart p (hi ss) B1)
      (bwdLayout hB SF.length fun c => (OF c).length) pF
      (Model.bwdScan w w.size bigDone ss pF ce0 ((B1 : Int) - 1)) st ∧
      st.t = st.stream.length := by
  have hlen : (bwdStart p (hi ss) B1).length = B1 - hi ss := by simp [bwdStart]
  refine bwdScan_spec (ly := bwdLayout hB SF.length fun c => (OF c).length) hw (by omega)
    (fun c _ _ => by omega) (fun i _ => rfl) (fun c i _ _ _ => rfl)
    (fun st hst => bwd_within hw hp hB hhigh hSF hSFe hOF hst) (pF, ce0, (B1 : Int) - 1)
    ⟨bwdStart p (hi ss) B1, fun _ => [], 0⟩ ?_
  refine ⟨Relation.ReflTransGen.refl, Nat.zero_le _, le_rfl, ⟨fun i h => ?_, fun c _ _ i h => ?_⟩,
    fun r _ _ => rfl, hpF, hce, fun c hc _ => ?_, ?_, ?_⟩
  · dsimp only at h ⊢
    rw [hlen] at h
    rw [bwdStart_get h]
    exact hpFh (B1 - 1 - i) (by omega) (by omega)
  · simp at h
  · show ce0[c]! = (hi c : Int) - 1 - (([] : List Nat).length : Int)
    rw [hce0 c hc]
    simp
  · show ce0[ss]! = (B1 : Int) - 1 - ((bwdStart p (hi ss) B1).length : Int)
    rw [hce0 ss hss, hlen]
    have := hB.le3
    omega
  · show (B1 : Int) - 1 = (B1 : Int) - 1 - ((0 : Nat) : Int)
    simp

/-! ### What the two scans leave -/

/-- What the two scans leave in the rotation map `q`, as lists: the stream `SF` of the forward
scan from `B0` up, the stream `SB` of the backward scan from `B1 - 1` down, the out lists `OF c`
from `lo c` up and `OB c` from `hi c - 1` down, and `p` at every other place; the lists fit their
places and are what `ListScan.scan_spec` says of them. -/
structure Scanned (w : ByteArray) (p q : Array Nat) (bigDone : Array Bool) (ss B0 B1 : Nat)
    (lo hi : Nat → Nat) (SF SB : List Nat) (OF OB : Nat → List Nat) : Prop where
  /-- the rotation map has its size -/
  size : q.size = w.size
  /-- the forward stream, from `B0` up -/
  atF : ∀ i, i < SF.length → q[B0 + i]! = SF[i]!
  /-- the backward stream, from `B1 - 1` down -/
  atB : ∀ i, i < SB.length → q[B1 - 1 - i]! = SB[i]!
  /-- the forward out lists, from `lo c` up -/
  atOF : ∀ c, c < 256 → c ≠ ss → ∀ j, j < (OF c).length → q[lo c + j]! = (OF c)[j]!
  /-- the backward out lists, from `hi c - 1` down -/
  atOB : ∀ c, c < 256 → c ≠ ss → ∀ j, j < (OB c).length → q[hi c - 1 - j]! = (OB c)[j]!
  /-- every place not written is as it was -/
  rest : ∀ r, (∀ i, lo ss - B0 ≤ i → i < SF.length → r ≠ B0 + i) →
    (∀ i, B1 - hi ss ≤ i → i < SB.length → r ≠ B1 - 1 - i) →
    (∀ c, c < 256 → c ≠ ss → ∀ j, j < (OF c).length → r ≠ lo c + j) →
    (∀ c, c < 256 → c ≠ ss → ∀ j, j < (OB c).length → r ≠ hi c - 1 - j) → q[r]! = p[r]!
  /-- the forward stream fits -/
  capF : SF.length ≤ hi ss - B0
  /-- the backward stream fits -/
  capB : SB.length ≤ B1 - B0 - SF.length
  /-- the forward out lists fit -/
  capOF : ∀ c, c < 256 → c ≠ ss → (OF c).length ≤ hi c - lo c
  /-- the backward out lists fit -/
  capOB : ∀ c, c < 256 → c ≠ ss → (OB c).length ≤ hi c - lo c - (OF c).length
  /-- the forward stream is in order -/
  sortF : SF.Pairwise fun a b => rot w a ≤ rot w b
  /-- the entries of the forward stream -/
  elemF : ∀ a ∈ SF, FwdElem w ss a
  /-- the forward stream has no repeats -/
  nodupF : SF.Nodup
  /-- the forward stream is its start and what it put in itself -/
  eqF : SF = fwdStart p B0 (lo ss) ++ SF.filterMap fun a =>
    if bigDone[col w a]! = false ∧ col w a = ss then some (pred w.size a) else none
  /-- what the forward scan put in the out lists -/
  outF : ∀ c, c ≠ ss → OF c = SF.filterMap fun a =>
    if bigDone[col w a]! = false ∧ col w a = c then some (pred w.size a) else none
  /-- the forward out lists are in order -/
  sortOF : ∀ c, (OF c).Pairwise fun a b => rot w a ≤ rot w b
  /-- the backward stream is in the reverse order -/
  sortB : SB.Pairwise fun a b => rot w b ≤ rot w a
  /-- the entries of the backward stream -/
  elemB : ∀ a ∈ SB, BwdElem w ss a
  /-- the backward stream has no repeats -/
  nodupB : SB.Nodup
  /-- the backward stream is its start and what it put in itself -/
  eqB : SB = bwdStart p (hi ss) B1 ++ SB.filterMap fun a =>
    if bigDone[col w a]! = false ∧ col w a = ss then some (pred w.size a) else none
  /-- what the backward scan put in the out lists -/
  outB : ∀ c, c ≠ ss → OB c = SB.filterMap fun a =>
    if bigDone[col w a]! = false ∧ col w a = c then some (pred w.size a) else none
  /-- the backward out lists are in the reverse order -/
  sortOB : ∀ c, (OB c).Pairwise fun a b => rot w b ≤ rot w a

/-- The two scans of step 2 leave `Scanned` lists. -/
theorem scanned (hw : 0 < w.size) (hp : KeySorted w p) (hss : ss < 256)
    (hB : Bounds w p ss B0 B1 lo hi) (hlow : SortedIn w p B0 (lo ss))
    (hhigh : SortedIn w p (hi ss) B1) {cs0 : Array Nat} (hcs : cs0.size = 256)
    (hcs0 : ∀ c, c < 256 → cs0[c]! = lo c) {ce0 : Array Int} (hce : ce0.size = 256)
    (hce0 : ∀ c, c < 256 → ce0[c]! = (hi c : Int) - 1) :
    ∃ SF SB OF OB, Scanned w p (Model.bwdScan w w.size bigDone ss
      (Model.fwdScan w w.size bigDone ss p cs0 B0).1 ce0 ((B1 : Int) - 1)).1
      bigDone ss B0 B1 lo hi SF SB OF OB := by
  have hl1 := hB.le1
  have hl2 := hB.le2
  have hl3 := hB.le3
  have hl4 := hB.le4
  obtain ⟨⟨SF, OF, tF⟩, hF, htF⟩ := fwd_run (bigDone := bigDone) hw hp hss hB hlow hcs hcs0
  dsimp only at htF
  subst htF
  obtain ⟨-, sortF, elemF, nodupF, eqF, outF, sortOF, -⟩ := fwd_facts hw hp hB hlow hF.reach
  dsimp only at sortF elemF nodupF eqF outF sortOF
  rw [List.take_length] at eqF outF
  obtain ⟨wF, wOF⟩ := fwd_within hw hp hB hlow hF.reach
  dsimp only at wF wOF
  have hOF : ∀ c, c < 256 → c ≠ ss → (OF c).Nodup ∧ ∀ x ∈ OF c,
      byte w x = c ∧ byte w (x + 1) = ss ∧ ∃ a, FwdElem w ss a ∧ pred w.size a = x := by
    intro c hc hcs
    rw [outF c hcs]
    obtain ⟨h1, h2⟩ := out_facts (c := c) (done := fun c => bigDone[c]!) hw nodupF
      fun a ha => ⟨(elemF a ha).1, (elemF a ha).2.1⟩
    refine ⟨h1, fun x hx => ?_⟩
    obtain ⟨_, b1, b2, a, ha, _, _, e⟩ := h2 x hx
    exact ⟨b1, b2, a, elemF a ha, e⟩
  have hlenF : (fwdStart p B0 (lo ss)).length = lo ss - B0 := by simp [fwdStart]
  have hlenB : (bwdStart p (hi ss) B1).length = B1 - hi ss := by simp [bwdStart]
  have hpFh : ∀ r, hi ss ≤ r → r < B1 →
      (Model.fwdScan w w.size bigDone ss p cs0 B0).1[r]! = p[r]! := by
    intro r h1 h2
    refine hF.untouched r (fun i _ hi2 e => ?_) (fun c hc hcs j hj e => ?_)
    · have e' : r = B0 + i := e
      dsimp only at hi2
      omega
    · have e' : r = lo c + j := e
      have := wOF c hc hcs
      dsimp only at hj
      exact hB.small_big hc hcs (r := r) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  obtain ⟨⟨SB, OB, tB⟩, hBw, htB⟩ := bwd_run hw hp hss hB hhigh nodupF elemF hOF hF.size hpFh
    hce hce0
  dsimp only at htB
  subst htB
  obtain ⟨-, sortB, elemB, nodupB, eqB, outB, sortOB, -⟩ := bwd_facts hw hp hB hhigh hBw.reach
  dsimp only at sortB elemB nodupB eqB outB sortOB
  rw [List.take_length] at eqB outB
  obtain ⟨wB, wOB⟩ := bwd_within hw hp hB hhigh nodupF elemF hOF hBw.reach
  dsimp only at wB wOB
  refine ⟨SF, SB, OF, OB, hBw.size, fun i h => ?_, fun i h => hBw.arr.1 i h,
    fun c hc hcs j h => ?_, fun c hc hcs j h => hBw.arr.2 c hc hcs j h, fun r h1 h2 h3 h4 => ?_,
    wF, wB, wOF, wOB, sortF, elemF, nodupF, eqF, outF, sortOF, sortB, elemB, nodupB, eqB, outB,
    sortOB⟩
  · rw [hBw.untouched (B0 + i) (fun i' _ hi2 e => ?_) (fun c hc hcs j hj e => ?_)]
    · exact hF.arr.1 i h
    · have e' : B0 + i = B1 - 1 - i' := e
      dsimp only at hi2
      omega
    · have e' : B0 + i = hi c - 1 - j := e
      have := wOB c hc hcs
      have := wOF c hc hcs
      dsimp only at hj
      exact hB.small_big hc hcs (r := B0 + i) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  · have hj1 := wOF c hc hcs
    rw [hBw.untouched (lo c + j) (fun i' _ hi2 e => ?_) (fun d hd hds j' hj e => ?_)]
    · exact hF.arr.2 c hc hcs j h
    · have e' : lo c + j = B1 - 1 - i' := e
      dsimp only at hi2
      exact hB.small_big hc hcs (r := lo c + j) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    · have e' : lo c + j = hi d - 1 - j' := e
      have hj2 := wOB d hd hds
      dsimp only at hj
      by_cases hdc : d = c
      · subst hdc
        omega
      · have := wOF d hd hds
        exact hdc (hB.small_eq hd hc (r := lo c + j) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
  · rw [hBw.untouched r (fun i hi1 hi2 => ?_) (fun c hc hcs j hj => ?_)]
    · refine hF.untouched r (fun i hi1 hi2 => ?_) (fun c hc hcs j hj => ?_)
      · rw [hlenF] at hi1
        exact h1 i hi1 hi2
      · exact h3 c hc hcs j hj
    · rw [hlenB] at hi1
      exact h2 i hi1 hi2
    · exact h4 c hc hcs j hj

/-! ### Reading the lists back -/

/-- An entry of a list, read with `getElem!` at a place inside it, is in the list. -/
theorem get!_mem {l : List Nat} {i : Nat} (h : i < l.length) : l[i]! ∈ l := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

/-- An entry of a list is at some place inside it. -/
theorem exists_get!_of_mem {l : List Nat} {x : Nat} (h : x ∈ l) :
    ∃ i, i < l.length ∧ l[i]! = x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact ⟨i, hi, by rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some]⟩

/-- Two entries of a list in order `R`, read with `getElem!`. -/
theorem pairwise_get! {R : Nat → Nat → Prop} {l : List Nat} (h : l.Pairwise R) {i j : Nat}
    (hij : i < j) (hj : j < l.length) : R l[i]! l[j]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hj, Option.getD_some,
    Option.getD_some]
  exact List.pairwise_iff_getElem.1 h i j (by omega) hj hij

/-- The entries of a stream after its start are what the scan put in it. -/
theorem mem_tail_of_eq {S L0 : List Nat} {f : Nat → Option Nat} (h : S = L0 ++ S.filterMap f)
    {i : Nat} (h1 : L0.length ≤ i) (h2 : i < S.length) : S[i]! ∈ S.filterMap f := by
  have hl : S.length = L0.length + (S.filterMap f).length := by
    conv_lhs => rw [h]
    exact List.length_append
  have e : S[i]? = (S.filterMap f)[i - L0.length]? := by
    conv_lhs => rw [h]
    exact List.getElem?_append_right h1
  rw [List.getElem!_eq_getElem?_getD, e, List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact List.getElem_mem _

/-- What an out list holds: rotations before entries of the stream whose big bucket is not
done. -/
theorem done_of_mem_out {S : List Nat} {c x : Nat}
    (hx : x ∈ S.filterMap fun a =>
      if bigDone[col w a]! = false ∧ col w a = c then some (pred w.size a) else none) :
    bigDone[c]! = false ∧ ∃ a ∈ S, col w a = c ∧ pred w.size a = x := by
  obtain ⟨a, ha, hf⟩ := List.mem_filterMap.1 hx
  split at hf
  · rename_i hcnd
    simp only [Option.some.injEq] at hf
    exact ⟨hcnd.2 ▸ hcnd.1, a, ha, hcnd.2, hf⟩
  · cases hf

variable {q : Array Nat} {SF SB : List Nat} {OF OB : Nat → List Nat}

/-- The forward stream holds at least its start. -/
theorem Scanned.lenF (hS : Scanned w p q bigDone ss B0 B1 lo hi SF SB OF OB) :
    lo ss - B0 ≤ SF.length := by
  have := congrArg List.length hS.eqF
  rw [List.length_append] at this
  have hl : (fwdStart p B0 (lo ss)).length = lo ss - B0 := by simp [fwdStart]
  omega

/-- The backward stream holds at least its start. -/
theorem Scanned.lenB (hS : Scanned w p q bigDone ss B0 B1 lo hi SF SB OF OB) :
    B1 - hi ss ≤ SB.length := by
  have := congrArg List.length hS.eqB
  rw [List.length_append] at this
  have hl : (bwdStart p (hi ss) B1).length = B1 - hi ss := by simp [bwdStart]
  omega

/-- The out list of a big bucket that is done is empty. -/
theorem Scanned.doneF (hS : Scanned w p q bigDone ss B0 B1 lo hi SF SB OF OB) {c : Nat}
    (hcs : c ≠ ss) {x : Nat} (hx : x ∈ OF c) : bigDone[c]! = false := by
  rw [hS.outF c hcs] at hx
  exact (done_of_mem_out hx).1

/-- The out list of a big bucket that is done is empty. -/
theorem Scanned.doneB (hS : Scanned w p q bigDone ss B0 B1 lo hi SF SB OF OB) {c : Nat}
    (hcs : c ≠ ss) {x : Nat} (hx : x ∈ OB c) : bigDone[c]! = false := by
  rw [hS.outB c hcs] at hx
  exact (done_of_mem_out hx).1

/-- The scans write only to the small buckets `[c, ss]` of the big buckets that are not done. -/
theorem Scanned.frame (hS : Scanned w p q bigDone ss B0 B1 lo hi SF SB OF OB)
    (hB : Bounds w p ss B0 B1 lo hi) (hss : ss < 256) (hnd : bigDone[ss]! = false) {r : Nat}
    (h : ∀ c, c < 256 → bigDone[c]! = false → ¬ (lo c ≤ r ∧ r < hi c)) : q[r]! = p[r]! := by
  have hss' := h ss hss hnd
  have hl1 := hB.le1
  have hl3 := hB.le3
  have hF := hS.lenF
  have hcF := hS.capF
  have hcB := hS.capB
  refine hS.rest r (fun i h1 h2 e => hss' ⟨by omega, by omega⟩)
    (fun i h1 h2 e => hss' ⟨by omega, by omega⟩) (fun c hc hcs j hj e => ?_)
    (fun c hc hcs j hj e => ?_)
  · have := hS.capOF c hc hcs
    exact h c hc (hS.doneF hcs (get!_mem hj)) ⟨by omega, by omega⟩
  · have := hS.capOB c hc hcs
    exact h c hc (hS.doneB hcs (get!_mem hj)) ⟨by omega, by omega⟩

/-! ### A block of one byte -/

/-- A `LowM` place is followed by a byte below `ss`. -/
theorem lowM_exists_lt {k : Nat} (h : LowM w ss k) : ∃ m, byte w m < ss := by
  induction h with
  | base _ _ h2 => exact ⟨_, h2⟩
  | step _ _ _ _ ih => exact ih

/-- A `HighM` place is followed by a byte above `ss`. -/
theorem highM_exists_gt {k : Nat} (h : HighM w ss k) : ∃ m, ss < byte w m := by
  induction h with
  | base _ _ h2 => exact ⟨_, h2⟩
  | step _ _ _ _ ih => exact ih

/-- If every byte is `ss`, the scans write nothing: the rotation map is as it was. -/
theorem Scanned.const (hS : Scanned w p q bigDone ss B0 B1 lo hi SF SB OF OB)
    (hall : ∀ x, byte w x = ss) (r : Nat) : q[r]! = p[r]! := by
  have hF : SF = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha => by
    rcases (hS.elemF a ha).2.2 with h | h
    · rw [hall] at h
      exact Nat.lt_irrefl _ h
    · obtain ⟨m, hm⟩ := lowM_exists_lt h
      rw [hall] at hm
      exact Nat.lt_irrefl _ hm
  have hB : SB = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha => by
    rcases (hS.elemB a ha).2.2 with h | h
    · rw [hall] at h
      exact Nat.lt_irrefl _ h
    · obtain ⟨m, hm⟩ := highM_exists_gt h
      rw [hall] at hm
      exact Nat.lt_irrefl _ hm
  have hOF : ∀ c, c ≠ ss → OF c = [] := fun c hcs => by rw [hS.outF c hcs, hF]; rfl
  have hOB : ∀ c, c ≠ ss → OB c = [] := fun c hcs => by rw [hS.outB c hcs, hB]; rfl
  refine hS.rest r (fun i _ h2 => ?_) (fun i _ h2 => ?_) (fun c _ hcs j hj => ?_)
    (fun c _ hcs j hj => ?_)
  · rw [hF] at h2
    exact absurd h2 (Nat.not_lt_zero _)
  · rw [hB] at h2
    exact absurd h2 (Nat.not_lt_zero _)
  · rw [hOF c hcs] at hj
    exact absurd hj (Nat.not_lt_zero _)
  · rw [hOB c hcs] at hj
    exact absurd hj (Nat.not_lt_zero _)

/-! ### Every rotation of the bucket is read -/

/-- The rotation before the one after `k` is `k`. -/
theorem pred_succ_mod (hw : 0 < w.size) (k : Nat) :
    pred w.size ((k + 1) % w.size) = k % w.size := by
  unfold pred
  have e : (k + 1) % w.size + w.size - 1 = (k + 1) % w.size + (w.size - 1) := by omega
  rw [e, Nat.mod_add_mod, show k + 1 + (w.size - 1) = k + w.size by omega, Nat.add_mod_right]

/-- The byte before the rotation after `k` is the byte of `k`. -/
theorem col_succ_mod (hw : 0 < w.size) (k : Nat) : col w ((k + 1) % w.size) = byte w k := by
  unfold col
  rw [pred_succ_mod hw, byte_mod]

/-- The forward stream takes in the rotation before each of its entries whose `c1` is `ss`. -/
theorem Scanned.closedF (hS : Scanned w p q bigDone ss B0 B1 lo hi SF SB OF OB)
    (hnd : bigDone[ss]! = false) {a : Nat} (ha : a ∈ SF) (hc : col w a = ss) :
    pred w.size a ∈ SF := by
  rw [hS.eqF]
  refine List.mem_append_right _ (List.mem_filterMap.2 ⟨a, ha, ?_⟩)
  rw [Huffman.Loops.ite_of_true ⟨by rw [hc]; exact hnd, hc⟩]

/-- The backward stream takes in the rotation before each of its entries whose `c1` is `ss`. -/
theorem Scanned.closedB (hS : Scanned w p q bigDone ss B0 B1 lo hi SF SB OF OB)
    (hnd : bigDone[ss]! = false) {a : Nat} (ha : a ∈ SB) (hc : col w a = ss) :
    pred w.size a ∈ SB := by
  rw [hS.eqB]
  refine List.mem_append_right _ (List.mem_filterMap.2 ⟨a, ha, ?_⟩)
  rw [Huffman.Loops.ite_of_true ⟨by rw [hc]; exact hnd, hc⟩]

/-- The rotations of the small buckets `[ss, j]`, `j < ss`, are in the forward stream. -/
theorem Scanned.mem_low (hp : KeySorted w p) (hB : Bounds w p ss B0 B1 lo hi)
    (hS : Scanned w p q bigDone ss B0 B1 lo hi SF SB OF OB) {x : Nat} (hx : x < w.size)
    (h0 : byte w x = ss) (h1 : byte w (x + 1) < ss) : x ∈ SF := by
  obtain ⟨r, hr, rfl⟩ := keySorted_surj hp hx
  have hr' := (hB.low r hr).2 ⟨h0, h1⟩
  rw [hS.eqF]
  refine List.mem_append_left _ (List.mem_map.2 ⟨r - B0, List.mem_range.2 (by omega), ?_⟩)
  rw [show B0 + (r - B0) = r by omega]

/-- The rotations of the small buckets `[ss, j]`, `ss < j`, are in the backward stream. -/
theorem Scanned.mem_high (hp : KeySorted w p) (hB : Bounds w p ss B0 B1 lo hi)
    (hS : Scanned w p q bigDone ss B0 B1 lo hi SF SB OF OB) {x : Nat} (hx : x < w.size)
    (h0 : byte w x = ss) (h1 : ss < byte w (x + 1)) : x ∈ SB := by
  obtain ⟨r, hr, rfl⟩ := keySorted_surj hp hx
  have hr' := (hB.high r hr).2 ⟨h0, h1⟩
  rw [hS.eqB]
  refine List.mem_append_left _ (List.mem_map.2 ⟨B1 - 1 - r, List.mem_range.2 (by omega), ?_⟩)
  rw [show B1 - 1 - (B1 - 1 - r) = r by omega]

/-- The rotations of `[ss, ss]` that reach a byte below `ss` are in the forward stream. -/
theorem Scanned.lowM_mem (hw : 0 < w.size) (hp : KeySorted w p)
    (hB : Bounds w p ss B0 B1 lo hi) (hS : Scanned w p q bigDone ss B0 B1 lo hi SF SB OF OB)
    (hnd : bigDone[ss]! = false) {k : Nat} (h : LowM w ss k) : k % w.size ∈ SF := by
  induction h with
  | @base k h0 h1 h2 =>
    have hm : (k + 1) % w.size ∈ SF := by
      refine hS.mem_low hp hB (Nat.mod_lt _ hw) (by rw [byte_mod]; exact h1) ?_
      rw [byte_congr (mod_add_congr (Nat.mod_mod _ _) 1)]
      exact h2
    have := hS.closedF hnd hm (by rw [col_succ_mod hw]; exact h0)
    rwa [pred_succ_mod hw] at this
  | @step k h0 _ _ _ ih =>
    have := hS.closedF hnd ih (by rw [col_succ_mod hw]; exact h0)
    rwa [pred_succ_mod hw] at this

/-- The rotations of `[ss, ss]` that reach a byte above `ss` are in the backward stream. -/
theorem Scanned.highM_mem (hw : 0 < w.size) (hp : KeySorted w p)
    (hB : Bounds w p ss B0 B1 lo hi) (hS : Scanned w p q bigDone ss B0 B1 lo hi SF SB OF OB)
    (hnd : bigDone[ss]! = false) {k : Nat} (h : HighM w ss k) : k % w.size ∈ SB := by
  induction h with
  | @base k h0 h1 h2 =>
    have hm : (k + 1) % w.size ∈ SB := by
      refine hS.mem_high hp hB (Nat.mod_lt _ hw) (by rw [byte_mod]; exact h1) ?_
      rw [byte_congr (mod_add_congr (Nat.mod_mod _ _) 1)]
      exact h2
    have := hS.closedB hnd hm (by rw [col_succ_mod hw]; exact h0)
    rwa [pred_succ_mod hw] at this
  | @step k h0 _ _ _ ih =>
    have := hS.closedB hnd ih (by rw [col_succ_mod hw]; exact h0)
    rwa [pred_succ_mod hw] at this

/-- If not every byte is `ss`, every rotation of the big bucket `ss` is in one of the two
streams. -/
theorem Scanned.complete (hw : 0 < w.size) (hp : KeySorted w p)
    (hB : Bounds w p ss B0 B1 lo hi) (hS : Scanned w p q bigDone ss B0 B1 lo hi SF SB OF OB)
    (hnd : bigDone[ss]! = false) (hex : ∃ x, byte w x ≠ ss) {x : Nat} (hx : x < w.size)
    (h0 : byte w x = ss) : x ∈ SF ∨ x ∈ SB := by
  rcases Nat.lt_trichotomy (byte w (x + 1)) ss with h1 | h1 | h1
  · exact Or.inl (hS.mem_low hp hB hx h0 h1)
  · rcases lowM_or_highM hw hex h0 h1 with h | h
    · have := hS.lowM_mem hw hp hB hnd h
      rw [Nat.mod_eq_of_lt hx] at this
      exact Or.inl this
    · have := hS.highM_mem hw hp hB hnd h
      rw [Nat.mod_eq_of_lt hx] at this
      exact Or.inr this
  · exact Or.inr (hS.mem_high hp hB hx h0 h1)

/-- What the forward out lists hold. -/
theorem Scanned.factsOF (hw : 0 < w.size) (hS : Scanned w p q bigDone ss B0 B1 lo hi SF SB OF OB)
    {c : Nat} (hcs : c ≠ ss) :
    (OF c).Nodup ∧ ∀ x ∈ OF c, x < w.size ∧ byte w x = c ∧ byte w (x + 1) = ss ∧
      ∃ a ∈ SF, bigDone[col w a]! = false ∧ col w a = c ∧ pred w.size a = x := by
  rw [hS.outF c hcs]
  exact out_facts (done := fun c => bigDone[c]!) hw hS.nodupF
    fun a ha => ⟨(hS.elemF a ha).1, (hS.elemF a ha).2.1⟩

/-- What the backward out lists hold. -/
theorem Scanned.factsOB (hw : 0 < w.size) (hS : Scanned w p q bigDone ss B0 B1 lo hi SF SB OF OB)
    {c : Nat} (hcs : c ≠ ss) :
    (OB c).Nodup ∧ ∀ x ∈ OB c, x < w.size ∧ byte w x = c ∧ byte w (x + 1) = ss ∧
      ∃ a ∈ SB, bigDone[col w a]! = false ∧ col w a = c ∧ pred w.size a = x := by
  rw [hS.outB c hcs]
  exact out_facts (done := fun c => bigDone[c]!) hw hS.nodupB
    fun a ha => ⟨(hS.elemB a ha).1, (hS.elemB a ha).2.1⟩

/-- If not every byte is `ss`, every rotation of a small bucket `[c, ss]` whose big bucket is
not done is in one of the two out lists of `c`. -/
theorem Scanned.complete_small (hw : 0 < w.size) (hp : KeySorted w p)
    (hB : Bounds w p ss B0 B1 lo hi) (hS : Scanned w p q bigDone ss B0 B1 lo hi SF SB OF OB)
    (hnd : bigDone[ss]! = false) (hex : ∃ x, byte w x ≠ ss) {x : Nat} (hx : x < w.size)
    (h1 : byte w (x + 1) = ss) (hcs : byte w x ≠ ss) (hd : bigDone[byte w x]! = false) :
    x ∈ OF (byte w x) ∨ x ∈ OB (byte w x) := by
  have ha : (x + 1) % w.size < w.size := Nat.mod_lt _ hw
  have hb : byte w ((x + 1) % w.size) = ss := by rw [byte_mod]; exact h1
  have hcol := col_succ_mod (w := w) hw x
  have hpred : pred w.size ((x + 1) % w.size) = x := by
    rw [pred_succ_mod hw, Nat.mod_eq_of_lt hx]
  have hcnd : bigDone[col w ((x + 1) % w.size)]! = false ∧ col w ((x + 1) % w.size) = byte w x :=
    ⟨by rw [hcol]; exact hd, hcol⟩
  rcases hS.complete hw hp hB hnd hex ha hb with h | h
  · left
    rw [hS.outF _ hcs]
    exact List.mem_filterMap.2 ⟨_, h, by rw [Huffman.Loops.ite_of_true hcnd, hpred]⟩
  · right
    rw [hS.outB _ hcs]
    exact List.mem_filterMap.2 ⟨_, h, by rw [Huffman.Loops.ite_of_true hcnd, hpred]⟩

/-- If not every byte is `ss`, the two streams fill the big bucket. -/
theorem Scanned.len_big (hw : 0 < w.size) (hp : KeySorted w p)
    (hB : Bounds w p ss B0 B1 lo hi) (hS : Scanned w p q bigDone ss B0 B1 lo hi SF SB OF OB)
    (hnd : bigDone[ss]! = false) (hex : ∃ x, byte w x ≠ ss) :
    SF.length + SB.length = B1 - B0 := by
  have hnd' : (SF ++ SB).Nodup := List.nodup_append.2 ⟨hS.nodupF, hS.nodupB, fun a ha b hb e => by
    subst e
    exact List.lt_irrefl _ (rot_lt_of_fwd_bwd hw (hS.elemF a ha) (hS.elemB a hb))⟩
  have := length_eq_countP (n := w.size) (Q := fun x => byte w x = ss) hnd' (fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact ⟨(hS.elemF x hx).1, (hS.elemF x hx).2.1⟩
      · exact ⟨(hS.elemB x hx).1, (hS.elemB x hx).2.1⟩)
    (fun x hx h0 => List.mem_append.2 (hS.complete hw hp hB hnd hex hx h0))
  rw [List.length_append, hB.cardBig] at this
  exact this

/-- If not every byte is `ss`, the two out lists of `c` fill the small bucket `[c, ss]` when
the big bucket of `c` is not done. -/
theorem Scanned.len_small (hw : 0 < w.size) (hp : KeySorted w p)
    (hB : Bounds w p ss B0 B1 lo hi) (hS : Scanned w p q bigDone ss B0 B1 lo hi SF SB OF OB)
    (hnd : bigDone[ss]! = false) (hex : ∃ x, byte w x ≠ ss) {c : Nat} (hc : c < 256)
    (hcs : c ≠ ss) (hd : bigDone[c]! = false) :
    (OF c).length + (OB c).length = hi c - lo c := by
  obtain ⟨hnF, hxF⟩ := hS.factsOF hw hcs
  obtain ⟨hnB, hxB⟩ := hS.factsOB hw hcs
  have hnd' : (OF c ++ OB c).Nodup := List.nodup_append.2 ⟨hnF, hnB, fun x hx y hy e => by
    subst e
    obtain ⟨-, -, -, a, ha, -, -, ea⟩ := hxF x hx
    obtain ⟨-, -, -, b, hb, -, -, eb⟩ := hxB x hy
    have hab := pred_inj (hS.elemF a ha).1 (hS.elemB b hb).1 (ea.trans eb.symm)
    subst hab
    exact List.lt_irrefl _ (rot_lt_of_fwd_bwd hw (hS.elemF a ha) (hS.elemB a hb))⟩
  have := length_eq_countP (n := w.size) (Q := fun x => byte w x = c ∧ byte w (x + 1) = ss) hnd'
    (fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact ⟨(hxF x hx).1, (hxF x hx).2.1, (hxF x hx).2.2.1⟩
      · exact ⟨(hxB x hx).1, (hxB x hx).2.1, (hxB x hx).2.2.1⟩)
    (fun x hx ⟨h0, h1⟩ => by
      subst h0
      exact List.mem_append.2 (hS.complete_small hw hp hB hnd hex hx h1 hcs hd))
  rw [List.length_append, hB.cardSmall c hc] at this
  exact this

/-! ### The rotation map afterwards -/

/-- Every place of the rotation map afterwards holds a start of a rotation with the bucket of
the one that was there. -/
theorem Scanned.keys (hw : 0 < w.size) (hp : KeySorted w p) (hss : ss < 256)
    (hB : Bounds w p ss B0 B1 lo hi) (hS : Scanned w p q bigDone ss B0 B1 lo hi SF SB OF OB)
    {r : Nat} (hr : r < w.size) : q[r]! < w.size ∧ key2 w q[r]! = key2 w p[r]! := by
  have hl1 := hB.le1
  have hl2 := hB.le2
  have hl3 := hB.le3
  have hcF := hS.capF
  have hcB := hS.capB
  have hF := hS.lenF
  have hsF : ∀ a ∈ SF, a < w.size ∧ byte w a = ss := fun a ha =>
    ⟨(hS.elemF a ha).1, (hS.elemF a ha).2.1⟩
  have hsB : ∀ a ∈ SB, a < w.size ∧ byte w a = ss := fun a ha =>
    ⟨(hS.elemB a ha).1, (hS.elemB a ha).2.1⟩
  by_cases h1 : ∃ i, lo ss - B0 ≤ i ∧ i < SF.length ∧ r = B0 + i
  · obtain ⟨i, h1, h2, rfl⟩ := h1
    rw [hS.atF i h2]
    have hm := mem_tail_of_eq hS.eqF (by rw [fwdStart_length]; exact h1) h2
    obtain ⟨hlt, b0, b1, -⟩ :=
      (out_facts (c := ss) (done := fun c => bigDone[c]!) hw hS.nodupF hsF).2 _ hm
    have hpr := (hB.small ss (B0 + i) hss hr).1 ⟨by omega, by omega⟩
    exact ⟨hlt, by unfold key2; rw [b0, b1, hpr.1, hpr.2]⟩
  by_cases h2 : ∃ i, B1 - hi ss ≤ i ∧ i < SB.length ∧ r = B1 - 1 - i
  · obtain ⟨i, h1', h2', rfl⟩ := h2
    rw [hS.atB i h2']
    have hm := mem_tail_of_eq hS.eqB (by rw [bwdStart_length]; exact h1') h2'
    obtain ⟨hlt, b0, b1, -⟩ :=
      (out_facts (c := ss) (done := fun c => bigDone[c]!) hw hS.nodupB hsB).2 _ hm
    have hpr := (hB.small ss (B1 - 1 - i) hss hr).1 ⟨by omega, by omega⟩
    exact ⟨hlt, by unfold key2; rw [b0, b1, hpr.1, hpr.2]⟩
  by_cases h3 : ∃ c j, c < 256 ∧ c ≠ ss ∧ j < (OF c).length ∧ r = lo c + j
  · obtain ⟨c, j, hc, hcs, hj, rfl⟩ := h3
    rw [hS.atOF c hc hcs j hj]
    obtain ⟨hlt, b0, b1, -⟩ := (hS.factsOF hw hcs).2 _ (get!_mem hj)
    have := hS.capOF c hc hcs
    have hpr := (hB.small c (lo c + j) hc hr).1 ⟨by omega, by omega⟩
    exact ⟨hlt, by unfold key2; rw [b0, b1, hpr.1, hpr.2]⟩
  by_cases h4 : ∃ c j, c < 256 ∧ c ≠ ss ∧ j < (OB c).length ∧ r = hi c - 1 - j
  · obtain ⟨c, j, hc, hcs, hj, rfl⟩ := h4
    rw [hS.atOB c hc hcs j hj]
    obtain ⟨hlt, b0, b1, -⟩ := (hS.factsOB hw hcs).2 _ (get!_mem hj)
    have := hS.capOB c hc hcs
    have hpr := (hB.small c (hi c - 1 - j) hc hr).1 ⟨by omega, by omega⟩
    exact ⟨hlt, by unfold key2; rw [b0, b1, hpr.1, hpr.2]⟩
  rw [hS.rest r (fun i a b e => h1 ⟨i, a, b, e⟩) (fun i a b e => h2 ⟨i, a, b, e⟩)
    (fun c hc hcs j hj e => h3 ⟨c, j, hc, hcs, hj, e⟩)
    (fun c hc hcs j hj e => h4 ⟨c, j, hc, hcs, hj, e⟩)]
  exact ⟨keySorted_lt hp hr, rfl⟩

/-- If not every byte is `ss`, every start of a rotation is somewhere in the rotation map
afterwards. -/
theorem Scanned.surj (hw : 0 < w.size) (hp : KeySorted w p) (hss : ss < 256)
    (hB : Bounds w p ss B0 B1 lo hi) (hS : Scanned w p q bigDone ss B0 B1 lo hi SF SB OF OB)
    (hnd : bigDone[ss]! = false) (hex : ∃ x, byte w x ≠ ss) {x : Nat} (hx : x < w.size) :
    ∃ r, r < w.size ∧ q[r]! = x := by
  have hl3 := hB.le3
  have hl4 := hB.le4
  have hcF := hS.capF
  have hcB := hS.capB
  by_cases h0 : byte w x = ss
  · rcases hS.complete hw hp hB hnd hex hx h0 with h | h
    · obtain ⟨i, hlt, e⟩ := exists_get!_of_mem h
      exact ⟨B0 + i, by omega, by rw [hS.atF i hlt, e]⟩
    · obtain ⟨i, hlt, e⟩ := exists_get!_of_mem h
      exact ⟨B1 - 1 - i, by omega, by rw [hS.atB i hlt, e]⟩
  by_cases h1 : byte w (x + 1) = ss ∧ bigDone[byte w x]! = false
  · have hc := byte_lt w hw x
    have := hB.hiN _ hc
    rcases hS.complete_small hw hp hB hnd hex hx h1.1 h0 h1.2 with h | h
    · obtain ⟨j, hj, e⟩ := exists_get!_of_mem h
      have := hS.capOF _ hc h0
      exact ⟨lo (byte w x) + j, by omega, by rw [hS.atOF _ hc h0 j hj, e]⟩
    · obtain ⟨j, hj, e⟩ := exists_get!_of_mem h
      have := hS.capOB _ hc h0
      exact ⟨hi (byte w x) - 1 - j, by omega, by rw [hS.atOB _ hc h0 j hj, e]⟩
  · obtain ⟨r, hr, rfl⟩ := keySorted_surj hp hx
    refine ⟨r, hr, hS.frame hB hss hnd fun c hc hd hm => ?_⟩
    obtain ⟨b0, b1⟩ := (hB.small c r hc hr).1 hm
    by_cases hcs : c = ss
    · exact h0 (b0.trans hcs)
    · exact h1 ⟨b1, by rw [b0]; exact hd⟩

/-- A function on the places `r < n` with values `< n` that reaches every value is a
permutation. -/
theorem isPerm_of_surj {n : Nat} {f : Nat → Nat} (hb : ∀ r, r < n → f r < n)
    (hs : ∀ a, a < n → ∃ r, r < n ∧ f r = a) : IsPerm n f := by
  refine ⟨hb, fun r s hr hs' e => ?_⟩
  let g : Fin n → Fin n := fun r => ⟨f r.val, hb r.val r.isLt⟩
  have hsurj : Function.Surjective g := fun a => by
    obtain ⟨r, hr, e⟩ := hs a.val a.isLt
    exact ⟨⟨r, hr⟩, Fin.ext e⟩
  have := Finite.injective_iff_surjective.2 hsurj (a₁ := ⟨r, hr⟩) (a₂ := ⟨s, hs'⟩) (Fin.ext e)
  exact congrArg Fin.val this

/-- The rotation map afterwards is `KeySorted`. -/
theorem Scanned.keySorted (hw : 0 < w.size) (hp : KeySorted w p) (hss : ss < 256)
    (hB : Bounds w p ss B0 B1 lo hi) (hS : Scanned w p q bigDone ss B0 B1 lo hi SF SB OF OB)
    (hnd : bigDone[ss]! = false) : KeySorted w q := by
  have hperm : IsPerm w.size (fun r => q[r]!) := by
    by_cases hex : ∃ x, byte w x ≠ ss
    · exact isPerm_of_surj (fun r hr => (hS.keys hw hp hss hB hr).1)
        fun x hx => hS.surj hw hp hss hB hnd hex hx
    · have hall : ∀ x, byte w x = ss := fun x => Classical.byContradiction fun h => hex ⟨x, h⟩
      have e : (fun r => q[r]!) = (fun r => p[r]!) := funext (hS.const hall)
      rw [e]
      exact keySorted_isPerm hp
  exact keySorted_of_key2_eq hp hS.size (Fallback.Marks.toList_perm_range hS.size hperm)
    fun r hr => (hS.keys hw hp hss hB hr).2

/-- Places `a ≤ r < b` that hold a list `F` in order from `a` up and then a list `B` in the
reverse order from `b - 1` down, every entry of `F` below every entry of `B`, are in order. -/
theorem sortedIn_two {a b : Nat} {F B : List Nat} (hlen : a + F.length + B.length = b)
    (hF : ∀ i, i < F.length → q[a + i]! = F[i]!)
    (hB : ∀ i, i < B.length → q[b - 1 - i]! = B[i]!)
    (hFs : F.Pairwise fun x y => rot w x ≤ rot w y)
    (hBs : B.Pairwise fun x y => rot w y ≤ rot w x)
    (hFB : ∀ x ∈ F, ∀ y ∈ B, rot w x ≤ rot w y) : SortedIn w q a b := by
  intro r s hr hrs hs
  by_cases h1 : s < a + F.length
  · have er : r = a + (r - a) := by omega
    have es : s = a + (s - a) := by omega
    rw [er, es, hF _ (by omega), hF _ (by omega)]
    rcases Nat.lt_or_eq_of_le (show r - a ≤ s - a by omega) with h | h
    · exact pairwise_get! hFs h (by omega)
    · rw [h]
  · have es : s = b - 1 - (b - 1 - s) := by omega
    by_cases h2 : r < a + F.length
    · have er : r = a + (r - a) := by omega
      rw [er, es, hF _ (by omega), hB _ (by omega)]
      exact hFB _ (get!_mem (by omega)) _ (get!_mem (by omega))
    · have er : r = b - 1 - (b - 1 - r) := by omega
      rw [er, es, hB _ (by omega), hB _ (by omega)]
      rcases Nat.lt_or_eq_of_le (show b - 1 - s ≤ b - 1 - r by omega) with h | h
      · exact pairwise_get! hBs h (by omega)
      · rw [h]

/-- If every byte is `ss`, all rotations are the same, so any places are in order. -/
theorem sortedIn_const (hw : 0 < w.size) (hall : ∀ x, byte w x = ss) (q : Array Nat)
    (a b : Nat) : SortedIn w q a b :=
  fun _ _ _ _ _ => le_of_eq (rot_eq_of_all hw hall _ _)

/-- The rotation map afterwards is `KeySorted`, the big bucket `ss` is in order, and so is
every small bucket `[c, ss]` whose big bucket is not done. -/
theorem Scanned.result (hw : 0 < w.size) (hp : KeySorted w p) (hss : ss < 256)
    (hB : Bounds w p ss B0 B1 lo hi) (hS : Scanned w p q bigDone ss B0 B1 lo hi SF SB OF OB)
    (hnd : bigDone[ss]! = false) :
    KeySorted w q ∧ SortedIn w q B0 B1 ∧
      ∀ c, c < 256 → c ≠ ss → bigDone[c]! = false → SortedIn w q (lo c) (hi c) := by
  refine ⟨hS.keySorted hw hp hss hB hnd, ?_⟩
  by_cases hex : ∃ x, byte w x ≠ ss
  · refine ⟨?_, fun c hc hcs hd => ?_⟩
    · have := hS.len_big hw hp hB hnd hex
      have := hB.le1
      have := hB.le2
      have := hB.le3
      exact sortedIn_two (by omega) hS.atF hS.atB hS.sortF hS.sortB fun x hx y hy =>
        le_of_lt (rot_lt_of_fwd_bwd hw (hS.elemF x hx) (hS.elemB y hy))
    · have := hS.len_small hw hp hB hnd hex hc hcs hd
      have := hB.loHi c hc
      obtain ⟨-, hxF⟩ := hS.factsOF hw hcs
      obtain ⟨-, hxB⟩ := hS.factsOB hw hcs
      refine sortedIn_two (by omega) (hS.atOF c hc hcs) (hS.atOB c hc hcs) (hS.sortOF c)
        (hS.sortOB c) fun x hx y hy => ?_
      obtain ⟨-, -, -, a, ha, -, hca, rfl⟩ := hxF x hx
      obtain ⟨-, -, -, b, hb, -, hcb, rfl⟩ := hxB y hy
      have e : byte w ((a + w.size - 1) % w.size) = byte w ((b + w.size - 1) % w.size) :=
        hca.trans hcb.symm
      exact (rot_pred_le_iff hw e).2
        (le_of_lt (rot_lt_of_fwd_bwd hw (hS.elemF a ha) (hS.elemB b hb)))
  · have hall : ∀ x, byte w x = ss := fun x => Classical.byContradiction fun h => hex ⟨x, h⟩
    exact ⟨sortedIn_const hw hall _ _ _, fun _ _ _ _ => sortedIn_const hw hall _ _ _⟩

/-! ### Step 2 -/

/-- Places inside places in order are in order. -/
theorem sortedIn_sub {a b a' b' : Nat} (h : SortedIn w q a b) (h1 : a ≤ a') (h2 : b' ≤ b) :
    SortedIn w q a' b' :=
  fun r s hr hrs hs => h r s (Nat.le_trans h1 hr) hrs (Nat.lt_of_lt_of_le hs h2)

/-- Places in order stay in order if what they hold stays the same. -/
theorem sortedIn_congr {a b : Nat} (h : SortedIn w p a b)
    (hq : ∀ x, a ≤ x → x < b → q[x]! = p[x]!) : SortedIn w q a b := by
  intro r s hr hrs hs
  rw [hq r hr (by omega), hq s (by omega) hs]
  exact h r s hr hrs hs

/-- Step 2 for the big bucket `ss` (`blocksort.c:918-935`) does what `Basic.Step2Spec` says. -/
theorem step2_spec : Step2Spec := by
  intro w count p bigDone ss hw hcnt hp hss _ hnd hbig hsm p'
  have hB := bounds_of_counts hw hcnt hp hss
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := bounds_arith hss
  have hlow : SortedIn w p count[ss * 256]! count[ss * 256 + ss]! :=
    sortedIn_of_buckets hcnt hp a5 a2 fun ce h1 h2 => by
      clear a1 a2 a3 a4 a5 a6 a7 a8 a9
      obtain ⟨j, rfl⟩ : ∃ j, ce = ss * 256 + j := ⟨ce - ss * 256, by omega⟩
      exact hsm j (by omega) (by omega)
  have hhigh : SortedIn w p count[ss * 256 + ss + 1]! count[(ss + 1) * 256]! :=
    sortedIn_of_buckets hcnt hp a7 a4 fun ce h1 h2 => by
      clear a1 a2 a3 a4 a5 a6 a7 a8 a9
      obtain ⟨j, rfl⟩ : ∃ j, ce = ss * 256 + j := ⟨ce - ss * 256, by omega⟩
      exact hsm j (by omega) (by omega)
  obtain ⟨hcs1, hcs2, hcs3⟩ := copyInit_get count ss
  obtain ⟨SF, SB, OF, OB, hS⟩ := scanned (bigDone := bigDone) hw hp hss hB hlow hhigh hcs1
    (fun c hc => (hcs3 c hc).1) hcs2 (fun c hc => (hcs3 c hc).2)
  obtain ⟨hK, hBig, hSmall⟩ := hS.result hw hp hss hB hnd
  refine ⟨hK, hBig, fun c hc => ?_, fun r _ h => hS.frame hB hss hnd h⟩
  by_cases hcs : c = ss
  · subst hcs
    exact sortedIn_sub hBig hB.le1 hB.le3
  by_cases hd : bigDone[c]! = false
  · exact hSmall c hc hcs hd
  · have hdt : bigDone[c]! = true := by simpa using hd
    have l1 := (counts_big_le hcnt hc (e := ss) (by omega)).1
    have l2 : count[c * 256 + ss + 1]! ≤ count[(c + 1) * 256]! := by
      have := (counts_big_le hcnt hc (e := ss + 1) (by omega)).2
      rwa [← Nat.add_assoc] at this
    refine sortedIn_congr (sortedIn_sub (hbig c hc hdt) l1 l2) fun x h1 h2 =>
      hS.frame hB hss hnd fun c' hc' hd' hm => ?_
    have e := hB.small_eq hc hc' ⟨h1, h2⟩ hm
    subst e
    rw [hd'] at hdt
    exact Bool.false_ne_true hdt

end Bzip2.Proofs.Compress.MainSort.Step2
