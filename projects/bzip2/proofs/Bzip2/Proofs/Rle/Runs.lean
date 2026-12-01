import Bzip2.Spec.Rle1

/-!
# RLE1: the specification's decoder, run by run

Facts about `Bzip2.Spec.Rle1` that the proofs about the oracle's RLE1 use, and the roundtrip of
the specification itself: `decodeRle1 (encodeRle1 x) = x`, with no block that ends after four
equal bytes (`Rle1.Truncated`).

The decoder (`decStep`) only appends to its output, and what it appends depends on the open run
only, so a fold splits at any point (`foldl_out`, `foldl_run`). A byte other than the open run's
byte starts a new run just as it does in the empty state (`decStep_ne`): that is why a run
written by `add_pair_to_block` (`bzlib.c:216-247`) decodes to its bytes whenever the decoder is
not in the middle of a run of the same byte, or right after four equal bytes (`Compat`,
`foldl_pair`). The encoder keeps that condition: a run shorter than 255 is cut only by a
different byte (`bzlib.c:275-276`), and a run of 4 bytes or more ends with a count byte, after
which the decoder starts afresh (`bzlib.c:658-660`).
-/

namespace Bzip2.Proofs.Rle.Runs

open Bzip2.Spec.Rle1

/-- The decoder state with nothing written yet and the run `run` open. -/
abbrev fresh (run : Option (UInt8 × Nat)) : DecState := { run }

theorem decStep_out (s : DecState) (x : UInt8) :
    (decStep s x).out = s.out ++ (decStep (fresh s.run) x).out := by
  rcases s with ⟨out, _ | ⟨c, n⟩⟩
  · simp [decStep]
  · by_cases hn : n = 4
    · subst hn; simp [decStep]
    · by_cases hx : x = c <;> simp [decStep, hx]

theorem decStep_run (s : DecState) (x : UInt8) :
    (decStep s x).run = (decStep (fresh s.run) x).run := by
  rcases s with ⟨out, _ | ⟨c, n⟩⟩
  · simp [decStep]
  · by_cases hn : n = 4
    · subst hn; simp [decStep]
    · by_cases hx : x = c <;> simp [decStep, hx]

/-- The output of a fold is the output before it followed by what the fold appends, which
depends on the open run only. -/
theorem foldl_out (xs : List UInt8) (s : DecState) :
    (xs.foldl decStep s).out = s.out ++ (xs.foldl decStep (fresh s.run)).out := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (decStep (fresh s.run) x), decStep_out, decStep_run]
    simp

/-- The open run after a fold depends on the open run before it only. -/
theorem foldl_run (xs : List UInt8) (s : DecState) :
    (xs.foldl decStep s).run = (xs.foldl decStep (fresh s.run)).run := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (decStep (fresh s.run) x), decStep_run]

/-- The state after a fold, from the output and run of the state before it. -/
theorem foldl_eq (xs : List UInt8) (s : DecState) :
    xs.foldl decStep s =
      { out := s.out ++ (xs.foldl decStep (fresh s.run)).out,
        run := (xs.foldl decStep (fresh s.run)).run } := by
  rw [← foldl_out, ← foldl_run]

/-- A byte read while a run of fewer or more than four bytes is open. -/
theorem decStep_some (out : List UInt8) (c x : UInt8) (n : Nat) (hn : n ≠ 4) :
    decStep { out, run := some (c, n) } x =
      if x = c then { out := out ++ [x], run := some (c, n + 1) }
      else { out := out ++ [x], run := some (x, 1) } := by
  unfold decStep
  split
  · rename_i h; simp at h; omega
  · rename_i h; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  · simp at *

/-- A byte other than the open run's byte starts a new run, as in the empty state. -/
theorem decStep_ne (out : List UInt8) (c x : UInt8) (n : Nat) (hn : n ≠ 4) (hx : x ≠ c) :
    decStep { out, run := some (c, n) } x = decStep { out, run := none } x := by
  rw [decStep_some out c x n hn]
  simp [decStep, hx]

/-- The decoder may take a run of the byte `c` next: no run is open, or one of fewer than four
bytes of another byte. -/
def Compat (run : Option (UInt8 × Nat)) (c : UInt8) : Prop :=
  match run with
  | none => True
  | some (c', m) => m < 4 ∧ c' ≠ c

/-- Up to four equal bytes, from the empty state. -/
theorem foldl_replicate (o : List UInt8) (c : UInt8) (k : Nat) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    (List.replicate k c).foldl decStep { out := o, run := none } =
      { out := o ++ List.replicate k c, run := some (c, k) } := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [decStep]
    · rw [List.replicate_succ', List.foldl_append, ih hk (by omega), List.foldl_cons,
        List.foldl_nil, decStep_some _ c c k (by omega)]
      simp

/-- What `add_pair_to_block` writes for a run of `n` copies of `c` (`Rle1.pair`) decodes to the
run, from any state that may take it. Afterwards a run of `n` is open if `n < 4`; a longer run
ends with its count byte, and none is open. -/
theorem foldl_pair (o : List UInt8) (r : Option (UInt8 × Nat)) (c : UInt8) (n : Nat)
    (hr : Compat r c) (hn1 : 1 ≤ n) (hn : n ≤ 255) :
    (pair c n).foldl decStep { out := o, run := r } =
      { out := o ++ List.replicate n c, run := if n < 4 then some (c, n) else none } := by
  -- The first byte, `c`, starts a new run whatever `r` is.
  have hfirst : decStep { out := o, run := r } c = decStep { out := o, run := none } c := by
    rcases r with _ | ⟨c', m⟩
    · rfl
    · obtain ⟨hm, hc'⟩ := hr
      exact decStep_ne o c' c m (by omega) (fun h => hc' h.symm)
  have hpair : pair c n = c :: (pair c n).tail := by
    unfold pair
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    split <;> simp [List.replicate_succ]
  rw [hpair, List.foldl_cons, hfirst, ← List.foldl_cons, ← hpair]
  unfold pair
  split
  · exact foldl_replicate o c n hn1 (by omega)
  · rename_i h4
    rw [List.foldl_append, foldl_replicate o c 4 (by omega) (by omega)]
    have hcount : (UInt8.ofNat (n - 4)).toNat = n - 4 :=
      UInt8.toNat_ofNat_of_lt' (by change n - 4 < 256; omega)
    simp only [List.foldl_cons, List.foldl_nil, decStep, hcount, List.append_assoc,
      ← List.replicate_add]
    rw [show 4 + (n - 4) = n by omega]

/-! ### The specification's roundtrip -/

/-- The bytes of the pending run of the encoder. -/
def pending (run : Option (UInt8 × Nat)) : List UInt8 :=
  match run with
  | none => []
  | some (c, n) => List.replicate n c

/-- What the encoder keeps after reading the input `p`: what it wrote decodes to `p` without the
pending run, and the decoder, after what was written, may take the pending run. -/
def EncInv (e : EncState) (p : List UInt8) : Prop :=
  (decState e.out).out ++ pending e.run = p ∧
    match e.run with
    | none => (decState e.out).run = none
    | some (c, n) => Compat (decState e.out).run c ∧ 1 ≤ n ∧ n ≤ 255

theorem decState_append (xs ys : List UInt8) :
    decState (xs ++ ys) = ys.foldl decStep (decState xs) := by
  simp [decState, List.foldl_append]

theorem encInv_step (e : EncState) (p : List UInt8) (x : UInt8) (h : EncInv e p) :
    EncInv (encStep e x) (p ++ [x]) := by
  obtain ⟨hout, hrun⟩ := h
  rcases e with ⟨out, _ | ⟨c, n⟩⟩
  · simp only [pending, List.append_nil] at hout hrun
    refine ⟨?_, ?_⟩
    · simp [encStep, pending, hout]
    · simp [encStep, hrun, Compat]
  · simp only [pending] at hout hrun
    obtain ⟨hc, hn1, hn⟩ := hrun
    by_cases hext : x = c ∧ n < 255
    · obtain ⟨rfl, hlt⟩ := hext
      refine ⟨?_, ?_⟩
      · simp [encStep, hlt, pending, ← hout, List.replicate_succ']
      · simp only [encStep, hlt, and_self, ↓reduceIte]
        exact ⟨hc, by omega, by omega⟩
    · have hstep : encStep { out, run := some (c, n) } x =
          { out := out ++ pair c n, run := some (x, 1) } := by
        simp [encStep, hext]
      have hdec : decState (out ++ pair c n) =
          { out := (decState out).out ++ List.replicate n c,
            run := if n < 4 then some (c, n) else none } := by
        rw [decState_append]
        exact foldl_pair _ _ c n hc hn1 hn
      rw [hstep]
      refine ⟨?_, ?_⟩
      · simp [hdec, pending, ← hout]
      · simp only [hdec]
        refine ⟨?_, Nat.le_refl _, by omega⟩
        split
        · rename_i h4
          refine ⟨h4, fun h => hext ⟨h.symm, by omega⟩⟩
        · trivial

theorem encInv_foldl' (xs : List UInt8) (e : EncState) (p : List UInt8) (h : EncInv e p) :
    EncInv (xs.foldl encStep e) (p ++ xs) := by
  induction xs generalizing e p with
  | nil => simpa using h
  | cons x xs ih =>
    rw [List.foldl_cons, ← List.singleton_append, ← List.append_assoc]
    exact ih _ _ (encInv_step e p x h)

theorem encInv_foldl (xs : List UInt8) : EncInv (xs.foldl encStep {}) xs := by
  simpa using encInv_foldl' xs {} [] (by simp [EncInv, decState, pending])

/-- The state of the decoder after the whole of what the encoder wrote: the input is decoded,
and no run of four bytes is left without its count. -/
theorem decState_encodeRle1 (x : List UInt8) :
    (decState (encodeRle1 x)).out = x ∧
      ∀ c, (decState (encodeRle1 x)).run ≠ some (c, 4) := by
  obtain ⟨hout, hrun⟩ := encInv_foldl x
  unfold encodeRle1 encFlush
  revert hout hrun
  generalize x.foldl encStep {} = e
  rcases e with ⟨out, _ | ⟨c, n⟩⟩
  · intro hout hrun
    simp only [pending, List.append_nil] at hout hrun
    exact ⟨hout, fun c h => by simp [hrun] at h⟩
  · intro hout hrun
    obtain ⟨hc, hn1, hn⟩ := hrun
    simp only [pending] at hout
    have hdec := foldl_pair (decState out).out (decState out).run c n hc hn1 hn
    simp only [decState_append]
    refine ⟨by rw [hdec]; exact hout, fun c' h => ?_⟩
    rw [hdec] at h
    split at h
    · simp at h; omega
    · simp at h

/-- Decoding what the encoder wrote gives the input back. -/
theorem decodeRle1_encodeRle1 (x : List UInt8) : decodeRle1 (encodeRle1 x) = x :=
  (decState_encodeRle1 x).1

/-- `Rle1.Rle1Roundtrip`, the statement the specification leaves to this proof. -/
theorem rle1Roundtrip : Rle1Roundtrip := decodeRle1_encodeRle1

/-- What the encoder writes never ends right after four equal bytes. -/
theorem not_truncated_encodeRle1 (x : List UInt8) : ¬ Truncated (encodeRle1 x) := by
  rintro ⟨c, h⟩
  exact (decState_encodeRle1 x).2 c h

end Bzip2.Proofs.Rle.Runs
