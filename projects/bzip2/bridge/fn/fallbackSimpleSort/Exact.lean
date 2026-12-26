import fn.fallbackSimpleSort.Pass
import fn.fallbackSimpleSort.Words

/-!
# Relating word stores to the Oracle's insertions

Only the window has to be represented in the array. In particular, no word of
`fmap` below `lo` needs to be defined. We quantify over all such representations
in the loop postconditions.
-/

namespace Bzip2.Bridge.Fn.fallbackSimpleSort

open Bzip2.Bridge
open Bzip2.Proofs.Compress.Fallback.Insertion

/-- Each word in the range is exactly the corresponding natural number, with
no truncation. The array can extend past the end of the range. -/
def Holds (bs : Array Byte) (lo hi : Int) (p : Array Nat) : Prop :=
  hi < p.size ∧ ∀ i : Nat, lo ≤ i → i ≤ hi →
    ∃ w : BitVec 32, readBytes bs (4 * i) 4 = encode 32 w ∧ p[i]! = w.toNat

/-- Defined words always have an array representation. -/
theorem holds_exists {bs : Array Byte} {lo hi : Int}
    (hw : ∀ i : Nat, lo ≤ i → i ≤ hi → ∃ w : BitVec 32, readBytes bs (4 * i) 4 = encode 32 w) :
    ∃ p, Holds bs lo hi p := by
  let p := Array.ofFn fun i : Fin (hi + 1).toNat =>
    ((decode 32 (readBytes bs (4 * i.val) 4)).getD 0).toNat
  have hs : p.size = (hi + 1).toNat := by simp [p]
  refine ⟨p, by omega, fun i hl hh => ?_⟩
  obtain ⟨w, he⟩ := hw i hl hh
  refine ⟨w, he, ?_⟩
  rw [getElem!_pos p i (by omega)]
  simp [p, he, decode_encode32]

/-- The existing memory hypotheses provide both Oracle inputs. -/
theorem input_arrays {m : Mem} {bf be : Nat} {of oe : Obj} {lo hi : Int} {N : Nat}
    (h : Hyps m bf be of oe hi N) (hw : Win of.bytes lo hi N) :
    ∃ p eclass, Holds of.bytes lo hi p ∧ Holds oe.bytes 0 (N - 1 : Int) eclass := by
  obtain ⟨p, hp⟩ := holds_exists (bs := of.bytes) (lo := lo) (hi := hi) (by
    intro i hl hh
    obtain ⟨w, he, _⟩ := hw i hl hh
    exact ⟨w, he⟩)
  obtain ⟨eclass, hk⟩ := holds_exists (bs := oe.bytes) (lo := 0) (hi := (N - 1 : Int))
    (fun i _ hh => h.e_words i (by omega))
  exact ⟨p, eclass, hp, hk⟩

section
variable {bs bs' keys : Array Byte} {lo hi i j j' : Int} {N g : Nat}
  {p eclass : Array Nat} {w e ec : BitVec 32}

theorem Holds.get (hp : Holds bs lo hi p) (hl : lo ≤ i) (hh : i ≤ hi) (h0 : 0 ≤ i)
    (hw : readBytes bs (4 * i.toNat) 4 = encode 32 w) : p[i.toNat]! = w.toNat := by
  obtain ⟨v, hv, he⟩ := hp.2 i.toNat (by omega) (by omega)
  rw [hw] at hv
  have h := congrArg (decode 32) hv
  rw [decode_encode32, decode_encode32, Option.some.injEq] at h
  rw [he, h]

theorem Holds.key (hp : Holds bs lo hi p) (hk : Holds keys 0 (N - 1 : Int) eclass)
    (hl : lo ≤ i) (hh : i ≤ hi) (h0 : 0 ≤ i)
    (hw : readBytes bs (4 * i.toNat) 4 = encode 32 w) (hwN : w.toNat < N)
    (he : readBytes keys (4 * w.toNat) 4 = encode 32 e) : eclass[p[i.toNat]!]! = e.toNat := by
  rw [hp.get hl hh h0 hw]
  exact hk.get (i := w.toNat) (by omega) (by omega) (by omega) he

theorem Holds.store (hp : Holds bs lo hi p) (hs : 4 * (hi + 1) ≤ (bs.size : Int))
    (j : Int) (w : BitVec 32) :
    Holds (writeBytes bs (4 * j.toNat) (encode 32 w)) lo hi (p.set! j.toNat w.toNat) := by
  have := hp.1
  refine ⟨by simpa using hp.1, fun k hk0 hk1 => ?_⟩
  by_cases h : j.toNat = k
  · subst k
    refine ⟨w, readBytes_writeBytes_four _ _ _ (by omega), ?_⟩
    rw [get!_set! _ _ _ _ (by omega), ite_pos rfl]
  · obtain ⟨v, hv, he⟩ := hp.2 k hk0 hk1
    refine ⟨v, ?_, ?_⟩
    · rw [readBytes_four_ne _ _ _ _ (by omega) (by omega), hv]
    · rw [get!_set! _ _ _ _ (by omega), ite_neg h, he]

/-- The inner loop leaves both the words and the stopping index of `shiftLoop`. -/
def Shifted (bs bs' keys : Array Byte) (lo hi : Int) (N g : Nat) (ec : BitVec 32)
    (j j' : Int) : Prop :=
  ∀ p eclass, Holds bs lo hi p → Holds keys 0 (N - 1 : Int) eclass →
    let r := shiftLoop p eclass hi.toNat g ec.toNat j.toNat
    Holds bs' lo hi r.1 ∧ r.2 = j'.toNat

theorem Shifted.past (hh : 0 ≤ hi) (hj : hi < j) :
    Shifted bs bs keys lo hi N g ec j j := by
  intro p eclass hp _
  dsimp only
  rw [shiftLoop_step, ite_neg (by omega)]
  exact ⟨hp, rfl⟩

theorem Shifted.stop (hl : lo ≤ j) (hh : j ≤ hi) (h0 : 0 ≤ j)
    (hw : readBytes bs (4 * j.toNat) 4 = encode 32 w) (hwN : w.toNat < N)
    (he : readBytes keys (4 * w.toNat) 4 = encode 32 e) (hc : e.ult ec = false) :
    Shifted bs bs keys lo hi N g ec j j := by
  intro p eclass hp hk
  have hkey := hp.key hk hl hh h0 hw hwN he
  have hle : ¬e.toNat < ec.toNat := of_decide_eq_false hc
  dsimp only
  rw [shiftLoop_step, ite_neg (by omega)]
  exact ⟨hp, rfl⟩

theorem Shifted.next (hs : 4 * (hi + 1) ≤ (bs.size : Int))
    (h0 : 0 ≤ lo) (hl : lo ≤ j - g) (hh : j ≤ hi)
    (hw : readBytes bs (4 * j.toNat) 4 = encode 32 w) (hwN : w.toNat < N)
    (he : readBytes keys (4 * w.toNat) 4 = encode 32 e) (hc : e.ult ec = true)
    (ih : Shifted (writeBytes bs (4 * (j - g).toNat) (encode 32 w)) bs' keys lo hi N g ec
      (j + g) j') :
    Shifted bs bs' keys lo hi N g ec j j' := by
  intro p eclass hp hk
  have hkey := hp.key hk (by omega) hh (by omega) hw hwN he
  have hlt : e.toNat < ec.toNat := of_decide_eq_true hc
  dsimp only
  rw [shiftLoop_step, ite_pos (by omega), hp.get (by omega) hh (by omega) hw,
    show j.toNat - g = (j - g).toNat by omega, show j.toNat + g = (j + g).toNat by omega]
  exact ih _ _ (hp.store hs (j - g) w) hk

/-- Put the saved word in the final hole (`blocksort.c:48`, `blocksort.c:57`). -/
theorem Shifted.insert (h : Shifted bs bs' keys lo hi N g ec (i + g) j')
    (hs : 4 * (hi + 1) ≤ (bs'.size : Int)) (h0 : 0 ≤ lo) (hl : lo ≤ i) (hh : i ≤ hi)
    (hw : readBytes bs (4 * i.toNat) 4 = encode 32 w) (hwN : w.toNat < N)
    (he : readBytes keys (4 * w.toNat) 4 = encode 32 ec)
    (hp : Holds bs lo hi p) (hk : Holds keys 0 (N - 1 : Int) eclass) :
    Holds (writeBytes bs' (4 * (j' - g).toNat) (encode 32 w)) lo hi
      (shift p eclass hi.toNat g i.toNat) := by
  obtain ⟨hp', hjr⟩ := h p eclass hp hk
  dsimp only [shift]
  rw [hp.key hk hl hh (by omega) hw hwN he, hp.get hl hh (by omega) hw,
    show i.toNat + g = (i + g).toNat by omega, hjr, show j'.toNat - g = (j' - g).toNat by omega]
  exact hp'.store hs (j' - g) w

end

end Bzip2.Bridge.Fn.fallbackSimpleSort
