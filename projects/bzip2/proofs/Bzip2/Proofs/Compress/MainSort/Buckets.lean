import Bzip2.Proofs.Bwt.CountingSort
import Bzip2.Proofs.Bwt.Prefixes
import Bzip2.Proofs.Compress.Fallback.Marks
import Bzip2.Proofs.Compress.MainSort.Basic

/-!
# The main sort's buckets: what the counts and the radix order say

After the radix pass of the main sort (`blocksort.c:770-830`) the table `ftab` (`count` here)
and the rotation map `ptr` (`p` here) are related as `Basic.Counts` and `Basic.KeySorted` say:
`count[b]` is the number of rotations whose two-byte bucket (`key2`, the first two bytes as
`byte * 256 + byte`, `blocksort.c:772-792`) is below `b`, and `p` lists every rotation once, in
the order of the buckets. "Now ftab contains the first loc of every small bucket"
(`blocksort.c:832-836`). The rest of the sort reads the table only through bounds:

* the small bucket `[ss, j]` is the places `count[ss * 256 + j] ≤ r < count[ss * 256 + j + 1]`
  (`blocksort.c:888-891`), and `[c, ss]` the places `count[c * 256 + ss] ≤ r <
  count[c * 256 + ss + 1]` (`blocksort.c:920-921`);
* the big bucket `c` is the places `count[c * 256] ≤ r < count[(c + 1) * 256]`
  (`blocksort.c:746`).

This module proves what the other modules need about those bounds, from `Counts` and
`KeySorted` alone.

* `byte_lt`, `key2_lt`, `key2_div`, `key2_mod`: a bucket is a number below 65536 whose quotient
  and remainder by 256 are the two bytes. (`byte_lt` holds for every block; it takes the
  hypothesis `0 < w.size` that its companions need so that the four are used alike.)
* `counts_mono`, `counts_zero`, `counts_last`, `counts_le`, `counts_big_le`: the bounds do not
  decrease, start at `0` and end at the number of rotations; those of the small buckets of a big
  bucket lie between those of the big bucket.
* `keySorted_isPerm`, `keySorted_lt`, `keySorted_inj`, `keySorted_surj`: the rotation map holds
  only starts of rotations, every one once.
* `lt_count_iff`: the places before `count[b]` hold exactly the rotations of the buckets below
  `b`.
* `mem_bucket`, `mem_bigBucket`: a place is inside the bounds of a (big) bucket exactly if the
  rotation it holds starts with that (byte) bucket; `bucket_card` says how many rotations a
  bucket has, `agree_bucket` that the rotations of a bucket agree on their first two bytes
  (what sorting a small bucket from the depth `BZ_N_RADIX = 2` needs, `blocksort.c:897-900`,
  `bzlib_private.h:186`).
* `keySorted_of_key2_eq`, `keySorted_of_buckets`, `keySorted_of_perm_outside`: when a rearranged
  rotation map is still `KeySorted`: if it is a permutation and each place holds a rotation of the
  bucket of the place, in particular if it only rearranges the places of one bucket.
-/

namespace Bzip2.Proofs.Compress.MainSort.Buckets

open Bzip2.Proofs.Compress.MainSort.Basic
open Bzip2.Proofs.Bwt.Prefixes (pre pre_two)
open Bzip2.Proofs.Bwt.CountingSort (IsPerm countP_range_eq countP_lt_add_countP_eq)
open Bzip2.Proofs.Compress.Fallback.Marks (isPerm_of_toList_perm)

variable {w : ByteArray} {count p : Array Nat}

/-! ### Bytes and buckets -/

/-- Every byte of the block is below 256. -/
theorem byte_lt (w : ByteArray) (_hw : 0 < w.size) (x : Nat) : byte w x < 256 := by
  unfold byte
  exact (w.get! (x % w.size)).toNat_lt

/-- Every bucket is below 65536. -/
theorem key2_lt (w : ByteArray) (hw : 0 < w.size) (x : Nat) : key2 w x < 65536 := by
  have h1 := byte_lt w hw x
  have h2 := byte_lt w hw (x + 1)
  unfold key2
  omega

/-- The quotient of a bucket by 256 is the first byte. -/
theorem key2_div (w : ByteArray) (hw : 0 < w.size) (x : Nat) :
    key2 w x / 256 = byte w x := by
  have h := byte_lt w hw (x + 1)
  unfold key2
  omega

/-- The remainder of a bucket by 256 is the second byte. -/
theorem key2_mod (w : ByteArray) (hw : 0 < w.size) (x : Nat) :
    key2 w x % 256 = byte w (x + 1) := by
  have h := byte_lt w hw (x + 1)
  unfold key2
  omega

/-- Two rotations in one bucket agree on their first two bytes. -/
theorem pre_two_eq_of_key2_eq (w : ByteArray) (hw : 0 < w.size) {x y : Nat}
    (h : key2 w x = key2 w y) : pre w 2 x = pre w 2 y := by
  have h1 := key2_div w hw x
  have h2 := key2_mod w hw x
  have h3 := key2_div w hw y
  have h4 := key2_mod w hw y
  have e : ∀ a, pre w 2 a = [byte w a, byte w (a + 1)] := fun a => pre_two w a
  have hb1 : byte w x = byte w y := by omega
  have hb2 : byte w (x + 1) = byte w (y + 1) := by omega
  rw [e, e, hb1, hb2]

/-! ### The counts -/

/-- The bounds do not decrease. -/
theorem counts_mono (hc : Counts w count) {a b : Nat} (hab : a ≤ b) (hb : b ≤ 65536) :
    count[a]! ≤ count[b]! := by
  rw [hc.2 a (by omega), hc.2 b hb]
  apply List.countP_mono_left
  intro x _ hx
  simp only [decide_eq_true_eq] at hx ⊢
  omega

/-- The first bound is `0`. -/
theorem counts_zero (hc : Counts w count) : count[0]! = 0 := by
  rw [hc.2 0 (by omega)]
  exact List.countP_eq_zero.2 fun x _ => by simp

/-- The last bound is the number of rotations. -/
theorem counts_last (hc : Counts w count) : count[65536]! = w.size := by
  rw [hc.2 65536 (Nat.le_refl _)]
  have h : (List.range w.size).countP (fun x => decide (key2 w x < 65536)) =
      (List.range w.size).length := by
    rw [List.countP_eq_length]
    intro x hx
    have hx' := List.mem_range.1 hx
    exact decide_eq_true (key2_lt w (by omega) x)
  rw [h, List.length_range]

/-- Every bound up to the last is at most the number of rotations. -/
theorem counts_le (hc : Counts w count) {b : Nat} (hb : b ≤ 65536) : count[b]! ≤ w.size := by
  have h := counts_mono hc hb (Nat.le_refl 65536)
  rw [counts_last hc] at h
  exact h

/-- The bounds of the small buckets `[c, e]` of a big bucket `c` lie between the bounds of the
big bucket. -/
theorem counts_big_le (hc : Counts w count) {c e : Nat} (hc256 : c < 256) (he : e ≤ 256) :
    count[c * 256]! ≤ count[c * 256 + e]! ∧ count[c * 256 + e]! ≤ count[(c + 1) * 256]! :=
  ⟨counts_mono hc (by omega) (by omega), counts_mono hc (by omega) (by omega)⟩

/-- The number of rotations in the bucket `ce` is the distance between its bounds. -/
theorem bucket_card (hc : Counts w count) {ce : Nat} (hce : ce < 65536) :
    count[ce + 1]! - count[ce]! = (List.range w.size).countP fun x => decide (key2 w x = ce) := by
  rw [hc.2 (ce + 1) (by omega), hc.2 ce (by omega)]
  have h := countP_lt_add_countP_eq (key2 w) ce (List.range w.size)
  have h2 : (List.range w.size).countP (fun x => decide (key2 w x < ce + 1)) =
      (List.range w.size).countP (fun x => decide (key2 w x ≤ ce)) := by
    apply List.countP_congr
    intro x _
    simp only [decide_eq_true_eq]
    omega
  omega

/-! ### The rotation map -/

/-- The entries of a `KeySorted` rotation map are every start of a rotation once, as a function
on the places. -/
theorem keySorted_isPerm (hp : KeySorted w p) : IsPerm w.size (fun r => p[r]!) :=
  isPerm_of_toList_perm hp.1 hp.2.1

/-- The entries of a `KeySorted` rotation map are starts of rotations. -/
theorem keySorted_lt (hp : KeySorted w p) {r : Nat} (hr : r < w.size) : p[r]! < w.size :=
  (keySorted_isPerm hp).1 r hr

/-- The entries of a `KeySorted` rotation map are all different. -/
theorem keySorted_inj (hp : KeySorted w p) {r s : Nat} (hr : r < w.size) (hs : s < w.size)
    (h : p[r]! = p[s]!) : r = s :=
  (keySorted_isPerm hp).2 r s hr hs h

/-- Every start of a rotation is an entry of a `KeySorted` rotation map. -/
theorem keySorted_surj (hp : KeySorted w p) {x : Nat} (hx : x < w.size) :
    ∃ r, r < w.size ∧ p[r]! = x :=
  (keySorted_isPerm hp).surj x hx

/-! ### Which places a bucket takes -/

/-- In a list that does not decrease, the places below the number of entries below `v` are the
entries below `v`. -/
theorem lt_countP_iff (f : Nat → Nat) (n v : Nat) (hf : ∀ r s, r ≤ s → s < n → f r ≤ f s)
    {r : Nat} (hr : r < n) :
    r < (List.range n).countP (fun s => decide (f s < v)) ↔ f r < v := by
  have hlt : ∀ m, m ≤ n → (List.range n).countP (fun s => decide (s < m)) = m :=
    fun m hm => countP_range_eq _ n m hm fun s _ => by simp
  constructor
  · intro h
    by_contra hv
    have hle : (List.range n).countP (fun s => decide (f s < v)) ≤
        (List.range n).countP (fun s => decide (s < r)) := by
      apply List.countP_mono_left
      intro s hs hfs
      have hs' := List.mem_range.1 hs
      simp only [decide_eq_true_eq] at hfs ⊢
      by_contra hsr
      have := hf r s (by omega) hs'
      omega
    rw [hlt r (by omega)] at hle
    omega
  · intro h
    by_contra hc
    have hle : (List.range n).countP (fun s => decide (s < r + 1)) ≤
        (List.range n).countP (fun s => decide (f s < v)) := by
      apply List.countP_mono_left
      intro s _ hsr
      simp only [decide_eq_true_eq] at hsr ⊢
      have := hf s r (by omega) hr
      omega
    rw [hlt (r + 1) (by omega)] at hle
    omega

/-- The places before `count[b]` hold exactly the rotations of the buckets below `b`. -/
theorem lt_count_iff (hc : Counts w count) (hp : KeySorted w p) {b r : Nat} (hb : b ≤ 65536)
    (hr : r < w.size) : r < count[b]! ↔ key2 w p[r]! < b := by
  have h := lt_countP_iff (fun r => key2 w p[r]!) w.size b hp.2.2 hr
  have h2 := (keySorted_isPerm hp).countP_eq (fun x => decide (key2 w x < b))
  rw [hc.2 b hb, ← h2]
  exact h

/-- A place is inside the bounds of the bucket `ce` exactly if the rotation it holds is in the
bucket. -/
theorem mem_bucket (hc : Counts w count) (hp : KeySorted w p) {ce r : Nat} (hce : ce < 65536)
    (hr : r < w.size) : (count[ce]! ≤ r ∧ r < count[ce + 1]!) ↔ key2 w p[r]! = ce := by
  have h1 := lt_count_iff hc hp (b := ce) (by omega) hr
  have h2 := lt_count_iff hc hp (b := ce + 1) (by omega) hr
  omega

/-- A place is inside the bounds of the big bucket `c` exactly if the rotation it holds starts
with the byte `c`. -/
theorem mem_bigBucket (hc : Counts w count) (hp : KeySorted w p) {c r : Nat} (hc256 : c < 256)
    (hr : r < w.size) :
    (count[c * 256]! ≤ r ∧ r < count[(c + 1) * 256]!) ↔ byte w p[r]! = c := by
  have h1 := lt_count_iff hc hp (b := c * 256) (by omega) hr
  have h2 := lt_count_iff hc hp (b := (c + 1) * 256) (by omega) hr
  have h3 := key2_div w (by omega) p[r]!
  omega

/-- The rotations of a bucket agree on their first two bytes. -/
theorem agree_bucket (hc : Counts w count) (hp : KeySorted w p) {ce : Nat} (hce : ce < 65536) :
    Agree w p count[ce]! count[ce + 1]! 2 := by
  have hle : count[ce + 1]! ≤ w.size := counts_le hc (by omega)
  refine ⟨fun r _ hr => keySorted_lt hp (by omega), fun r s hra hrb hsa hsb => ?_⟩
  have hr := (mem_bucket hc hp hce (r := r) (by omega)).1 ⟨hra, hrb⟩
  have hs := (mem_bucket hc hp hce (r := s) (by omega)).1 ⟨hsa, hsb⟩
  exact pre_two_eq_of_key2_eq w (by omega) (hr.trans hs.symm)

/-! ### Rearranging the rotation map -/

/-- A rotation map that lists every rotation once, and holds at every place a rotation of the
same bucket as a `KeySorted` one, is `KeySorted`. -/
theorem keySorted_of_key2_eq (hp : KeySorted w p) {q : Array Nat} (hsz : q.size = w.size)
    (hperm : q.toList.Perm (List.range w.size))
    (hk : ∀ r, r < w.size → key2 w q[r]! = key2 w p[r]!) : KeySorted w q := by
  refine ⟨hsz, hperm, fun r s hrs hs => ?_⟩
  rw [hk r (by omega), hk s hs]
  exact hp.2.2 r s hrs hs

/-- A rotation map that lists every rotation once, and holds at every place inside the bounds of
a bucket a rotation of the bucket, is `KeySorted`. -/
theorem keySorted_of_buckets (hc : Counts w count) (hp : KeySorted w p) {q : Array Nat}
    (hsz : q.size = w.size) (hperm : q.toList.Perm (List.range w.size))
    (hq : ∀ ce r, ce < 65536 → count[ce]! ≤ r → r < count[ce + 1]! → key2 w q[r]! = ce) :
    KeySorted w q := by
  refine keySorted_of_key2_eq hp hsz hperm fun r hr => ?_
  have hce := key2_lt w (by omega) p[r]!
  have hin := (mem_bucket hc hp hce hr).2 rfl
  exact hq _ r hce hin.1 hin.2

/-- A rearrangement of a `KeySorted` rotation map that leaves the places outside the bounds of
one bucket as they are is `KeySorted`: the places of the bucket still hold its rotations. -/
theorem keySorted_of_perm_outside (hc : Counts w count) (hp : KeySorted w p) {ce : Nat}
    (hce : ce < 65536) {q : Array Nat} (hqp : q.Perm p)
    (hout : ∀ x, x < count[ce]! ∨ count[ce + 1]! ≤ x → q[x]! = p[x]!) : KeySorted w q := by
  have hsz : q.size = w.size := hqp.size_eq.trans hp.1
  have hperm : q.toList.Perm (List.range w.size) := hqp.toList.trans hp.2.1
  have hqperm := isPerm_of_toList_perm hsz hperm
  refine keySorted_of_key2_eq hp hsz hperm fun r hr => ?_
  by_cases hin : count[ce]! ≤ r ∧ r < count[ce + 1]!
  · have hpr : key2 w p[r]! = ce := (mem_bucket hc hp hce hr).1 hin
    rw [hpr]
    by_contra hne
    have hy : q[r]! < w.size := hqperm.1 r hr
    obtain ⟨r', hr', hpr'⟩ := keySorted_surj hp hy
    have hout' : r' < count[ce]! ∨ count[ce + 1]! ≤ r' := by
      by_contra h
      have h' : count[ce]! ≤ r' ∧ r' < count[ce + 1]! := by omega
      exact hne (by rw [← hpr']; exact (mem_bucket hc hp hce hr').1 h')
    have hqq : q[r']! = q[r]! := by rw [hout r' hout', hpr']
    have hrr := hqperm.2 r' r hr' hr hqq
    omega
  · rw [hout r (by omega)]

end Bzip2.Proofs.Compress.MainSort.Buckets
