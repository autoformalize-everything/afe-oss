import fn.BZ2_hbMakeCodeLengths.Init
import fn.BZ2_hbMakeCodeLengths.Loop

/-!
# `BZ2_hbMakeCodeLengths` refines the Oracle (L2), and makes a complete prefix code (L4)

`BZ2_hbMakeCodeLengths (len, freq, alphaSize, maxLen)` (`huffman.c:63-148`) computes Huffman code
lengths for the `alphaSize` counts at `freq`, at most `maxLen` long, into the bytes at `len`.

* `hbMakeCodeLengths_refines` (L2): with at least `fuelBound` blocks of fuel the lifted function
  returns, with no UB, and leaves `after`: `len`'s bytes `0 ..< alphaSize` hold the Oracle's
  `makeCodeLengths F maxLen` (`F` the counts at `freq`), every other byte of every object of the
  caller as it was, and the three local arrays pushed after them, dead, at the addresses the
  stack placement gave them. Both theorems need room for the three arrays, `StackRoom E m 5216`
  (`Stack.lean`: 5216 bytes, as the layout reserves them).
* `hbMakeCodeLengths_spec` (L4): with `maxLen = 17`, as `sendMTFValues` calls it
  (`compress.c:450-451`), and the project's `Oracle ⊑ Spec` theorem
  `Bzip2.Proofs.Huffman.Tables.table_lengths`, the lengths are `alphaSize` numbers in `1 ..= 17`
  that make a complete prefix code (the Spec's `Huffman.Complete`).

The proof composes the block lemmas: the entry block (`blk_entry`), the weights loop
(`init_loop`), the outer loop (`outer_loop`, `Loop.lean`, by induction on the Oracle's measure),
and `frame`'s `killStack` (`killStack_St`). The one call in the code, `BZ2_bz__AssertH__fail`
(blocks `bb82` and `bb267`, the `AssertH`s of `huffman.c:98` and `huffman.c:112`), is never reached
on these inputs: `E` is any environment.
-/

namespace Bzip2.Bridge.Fn.BZ2_hbMakeCodeLengths

open Bzip2.Bridge
open Bzip2.Oracle.Compress.Huffman (makeCodeLengths maxCodeLen)
open Bzip2.Proofs.Huffman.Pass (initWeight makeCodeLengths_eq)
open Bzip2.Proofs.Huffman.Outer (mu outer_eq inv_init)

/-- The preconditions on the memory `m` and the counts `F` (`alphaSize = F.size`), for `len` at
byte `lo` of object `lb` (`ol` in `m`) and `freq` at byte `fo` of object `fb` (`ofr` in `m`).
`sendMTFValues` passes two rows of its `EState` (`compress.c:450-451`), so the two may be in one
object, even overlapping: `freq` is read only before the first write to `len`. -/
structure Hyps (m : Mem) (lb lo fb fo : Nat) (ol ofr : Obj) (F : Array Nat) : Prop where
  /-- `len` points into the live, writable object `ol`, ... -/
  len_obj : m[lb]? = some ol
  len_live : ol.live = true
  len_writable : ol.writable = true
  /-- ... with room for `alphaSize` bytes. -/
  len_size : lo + F.size ≤ ol.bytes.size
  /-- `freq` points into the live object `ofr`, ... -/
  freq_obj : m[fb]? = some ofr
  freq_live : ofr.live = true
  /-- ... at a multiple of 4 (an `Int32`'s alignment), ... -/
  freq_align : fo % 4 = 0
  /-- ... whose `alphaSize` 32-bit words from there are the counts `F`. -/
  freq_size : fo + 4 * F.size ≤ ofr.bytes.size
  freq : FreqAt ofr fo F
  /-- `2 ≤ alphaSize ≤ BZ_MAX_ALPHA_SIZE`. -/
  alpha_ge : 2 ≤ F.size
  alpha_le : F.size ≤ 258
  /-- The counts add up to at most `2 ^ 22`: every weight (`huffman.c:80`) and every sum of
  `ADDWEIGHTS` (`huffman.c:29-31`) then stays below `2 ^ 31`. -/
  sum_le : ∑ i ∈ Finset.range F.size, F[i]! ≤ 2 ^ 22

/-- Enough fuel for every call that meets `Hyps`: the entry block, the weights loop (at most
`4 * 258 + 1` blocks), and the outer loop (at most `1500600` blocks a trip, and at most
`mu + 1 ≤ 2 ^ 22 + 259` trips, `Loop.lean`). -/
def fuelBound : Nat := 1034 + 1500600 * (4194304 + 259)

/-- The weights loop's `leafW` is the Oracle's `initWeight`. -/
theorem leafW_eq (F : Array Nat) (j : Nat) (h1 : 1 ≤ j) (h2 : j ≤ F.size) :
    leafW F j = (initWeight F)[j]! := by
  unfold leafW
  rw [initWeight_get, ite_pos (show 1 ≤ j ∧ j ≤ F.size from ⟨h1, h2⟩), Nat.shiftLeft_eq]
  by_cases hz : F[j - 1]! = 0 <;> simp [hz]

/-- **L2.** Called with `len` at byte `lo` of object `lb`, `freq` at byte `fo` of object `fb`,
`alphaSize = F.size` and `15 ≤ maxLen < 2 ^ 31`, on a memory that meets `Hyps`, the lifted
function returns with no UB, given `fuelBound` blocks of fuel or more, and leaves `after`: `len`'s
bytes `lo ..< lo + alphaSize` hold the Oracle's lengths `makeCodeLengths F maxLen` (as `UChar`s:
`BitVec.ofNat 8`), every other byte of the caller's objects is as it was, and the three local
arrays are dead (their last words `H`, `W`, `P`), at the addresses the placement `E` gave them
(`aH`, `aW`, `aP`: whatever a placement that meets C's guarantees chose, a dead frame's
included). -/
theorem hbMakeCodeLengths_refines (E : Env) {m : Mem} {lb lo fb fo : Nat} {ol ofr : Obj}
    {F : Array Nat} {mx : Nat} (h : Hyps m lb lo fb fo ol ofr F) (hs : StackRoom E m 5216)
    (hmx15 : 15 ≤ mx) (hmx : mx < 2 ^ 31) :
    ∃ k ≤ fuelBound, ∃ H W P : Nat → Option Nat, ∀ fuel,
      (lifted E (fuel + k) (.mem lb lo) (.mem fb fo) (BitVec.ofNat 32 F.size)
          (BitVec.ofNat 32 mx)).run m =
        .ok ((), after E m lb ol (putLens ol.bytes lo (makeCodeLengths F mx) F.size) H W P) := by
  have hlb : lb < m.size := by
    rcases Nat.lt_or_ge lb m.size with h' | h'
    · exact h'
    · have := h.len_obj; simp [Array.getElem?_eq_none h'] at this
  have hsum := h.sum_le
  have hα := h.alpha_le
  have hF : ∀ k < F.size, F[k]! < 2 ^ 23 := fun k hk => by
    have := freq_le_sum F hk; omega
  obtain ⟨n, hn, hinit⟩ := init_loop E m lb lo fb fo ol ofr F mx (fun _ => none)
    (fun _ => none) h.len_obj h.freq_obj h.freq_live h.freq_align h.freq_size h.freq
    hF h.alpha_le F.size 0 (fun _ => none) (by omega)
  have hmu := mu_init_le F
  obtain ⟨ko, hko, H', W', P', hout⟩ := outer_loop (E := E) (m := m) (lb := lb) (ol := ol)
    lo F.size mx h.alpha_ge h.alpha_le hmx hmx15 hlb h.len_live h.len_writable
    (mu F.size (initWeight F, Array.replicate F.size 0)) (initWeight F, Array.replicate F.size 0)
    ol.bytes (fun _ => none)
    (fun j => if 0 + 1 ≤ j ∧ j ≤ F.size then some (leafW F j) else none)
    (fun _ => none) le_rfl (inv_init F) (initWeight_lt F hsum) (by omega)
    h.len_size (fun j hj1 hj2 => by
      rw [ite_pos (show 0 + 1 ≤ j ∧ j ≤ F.size from ⟨hj1, hj2⟩), leafW_eq F j hj1 hj2])
  refine ⟨1 + n + ko, ?_, H', W', P', fun fuel => ?_⟩
  · unfold fuelBound
    omega
  · unfold lifted
    rw [run_frame _ m () _ ?_]
    · rw [killStack_St, makeCodeLengths_eq, outer_eq]
    · rw [show fuel + (1 + n + ko) = fuel + ko + n + 1 by omega,
        blk_entry E m lb ol h.len_obj hs, hinit, hout]

/-- **L4.** Called as `sendMTFValues` calls it, with `maxLen = 17` (`compress.c:450-451`), on a
memory that meets `Hyps`: the lifted function returns with no UB, given `fuelBound` blocks of fuel
or more, and leaves in `len`'s bytes `lo ..< lo + alphaSize` the Oracle's lengths
`makeCodeLengths F 17`, every other byte of the caller's objects as it was; and those are
`alphaSize` lengths, each in `1 ..= 17`, that make a complete prefix code (the Spec's
`Huffman.Complete`, by `Bzip2.Proofs.Huffman.Tables.table_lengths`), so each byte is the length
itself. -/
theorem hbMakeCodeLengths_spec (E : Env) {m : Mem} {lb lo fb fo : Nat} {ol ofr : Obj}
    {F : Array Nat} (h : Hyps m lb lo fb fo ol ofr F) (hs : StackRoom E m 5216) :
    (∃ k ≤ fuelBound, ∃ H W P : Nat → Option Nat, ∀ fuel,
      (lifted E (fuel + k) (.mem lb lo) (.mem fb fo) (BitVec.ofNat 32 F.size)
          (BitVec.ofNat 32 17)).run m =
        .ok ((), after E m lb ol (putLens ol.bytes lo (makeCodeLengths F maxCodeLen) F.size)
          H W P)) ∧
    (makeCodeLengths F maxCodeLen).size = F.size ∧
    (∀ l ∈ makeCodeLengths F maxCodeLen, 1 ≤ l ∧ l ≤ 17) ∧
    Bzip2.Spec.Huffman.Complete (makeCodeLengths F maxCodeLen).toList :=
  ⟨hbMakeCodeLengths_refines E h hs (by decide) (by decide),
    Bzip2.Proofs.Huffman.Tables.table_lengths F h.alpha_ge h.alpha_le⟩

end Bzip2.Bridge.Fn.BZ2_hbMakeCodeLengths
