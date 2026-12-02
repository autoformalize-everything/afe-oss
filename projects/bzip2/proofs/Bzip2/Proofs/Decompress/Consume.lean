import Bzip2.Proofs.Decompress.Block

/-!
# Decompression proofs: the specification's parsers only take bits

`Consumes p` says that a parser of the specification, run on some bits, leaves no more bits than
it started with when it succeeds. `consumes_readBlock` and `consumes_readBlocks` show it for the
specification's block and stream parsers with `Quirks.upstream`, the quirks the oracle has, by
following their structure (`consumes_bind`,
`consumes_mapM`, `consumes_forIn`) down to the reads, which take bits (`consumes_readBit`,
`consumes_readNat`), and the Huffman decoder, which leaves the bits after the symbol it takes
(`consumes_readSymbol`).

`sim_consumes` carries it over to the oracle: where the oracle agrees (`Sim`) with a parser that
only takes bits, its reader has no more bits left than the parser started with. The proofs about
a stream (`Stream.sim_blocks`, `Stream.sim_decode`) use this to count the bits a block takes, so
that the oracle's fuel for the blocks of a stream is enough, and that a stream is at least as
long as its header.

This is about the specification, not about the C code, so it cites none.
-/

namespace Bzip2.Proofs.Decompress.Consume

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Proofs.Huffman.Bits Bzip2.Proofs.Decompress.Read

/-- The parser `p` only takes bits: when it succeeds, no more bits are left than it started
with. -/
def Consumes {α : Type} (p : Spec.Format.Parser α) : Prop :=
  ∀ bs x rest, p bs = .ok (x, rest) → rest.length ≤ bs.length

theorem consumes_pure {α : Type} (a : α) : Consumes (pure a : Spec.Format.Parser α) := by
  intro bs x rest h
  have h' : (pure a : Spec.Format.Parser α) bs = .ok (a, bs) := rfl
  rw [h'] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2]

theorem consumes_throw {α : Type} (e : Spec.Format.Error) :
    Consumes (throw e : Spec.Format.Parser α) := by
  intro bs x rest h
  cases h

/-- A parser followed by another, run on the bits `bs`. -/
theorem bind_apply {α β : Type} (p : Spec.Format.Parser α) (f : α → Spec.Format.Parser β)
    (bs : List Bool) :
    (p >>= f) bs = match p bs with
      | .ok (a, rest) => f a rest
      | .error e => .error e := by
  show (Except.bind (p bs) fun x => f x.1 x.2) = _
  cases p bs with
  | ok x => rfl
  | error e => rfl

theorem consumes_bind {α β : Type} {p : Spec.Format.Parser α} {f : α → Spec.Format.Parser β}
    (hp : Consumes p) (hf : ∀ a, Consumes (f a)) : Consumes (p >>= f) := by
  intro bs x rest h
  rw [bind_apply] at h
  split at h
  · rename_i a s heq
    exact Nat.le_trans (hf a s x rest h) (hp bs a s heq)
  · cases h

theorem consumes_get_bind {β : Type} {f : List Bool → Spec.Format.Parser β}
    (hf : ∀ s, Consumes (f s)) : Consumes (get >>= f) :=
  fun bs x rest h => hf bs bs x rest h

theorem consumes_readBit : Consumes Spec.Format.readBit := by
  intro bs x rest h
  rw [spec_readBit] at h
  cases bs with
  | nil => cases h
  | cons b bs =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    simp

theorem consumes_readNat (n : Nat) : Consumes (Spec.Format.readNat n) := by
  intro bs x rest h
  rw [spec_readNat] at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    simp
  · cases h

theorem consumes_require (p : Bool) (err : Spec.Format.Error) :
    Consumes (Spec.Format.require p err) := by
  unfold Spec.Format.require
  split
  · exact consumes_pure _
  · exact consumes_throw _

theorem consumes_mapM {γ β : Type} (f : γ → Spec.Format.Parser β) (hf : ∀ a, Consumes (f a)) :
    ∀ l : List γ, Consumes (l.mapM f)
  | [] => by
    rw [List.mapM_nil]
    exact consumes_pure _
  | a :: l => by
    rw [List.mapM_cons]
    exact consumes_bind (hf a) fun _ => consumes_bind (consumes_mapM f hf l) fun _ =>
      consumes_pure _

theorem consumes_forIn {γ σ : Type} (f : γ → σ → Spec.Format.Parser (ForInStep σ))
    (hf : ∀ a s, Consumes (f a s)) : ∀ (l : List γ) (init : σ), Consumes (forIn l init f)
  | [], init => by
    rw [List.forIn_nil]
    exact consumes_pure _
  | a :: l, init => by
    rw [List.forIn_cons]
    refine consumes_bind (hf a init) fun st => ?_
    cases st with
    | done s => exact consumes_pure _
    | yield s => exact consumes_forIn f hf l s

theorem consumes_forIn_range {σ : Type} (f : Nat → σ → Spec.Format.Parser (ForInStep σ))
    (hf : ∀ a s, Consumes (f a s)) (n : Nat) (init : σ) : Consumes (forIn [:n] init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact consumes_forIn f hf _ init

theorem consumes_readMap : Consumes Spec.Format.readMap := by
  unfold Spec.Format.readMap
  refine consumes_bind (consumes_mapM _ (fun _ => consumes_readBit) _) fun flags => ?_
  refine consumes_bind (consumes_mapM _ (fun i => ?_) _) fun groups => ?_
  · split
    · exact consumes_bind (consumes_mapM _ (fun _ => consumes_bind consumes_readBit fun _ =>
        consumes_pure _) _) fun _ => consumes_pure _
    · exact consumes_pure _
  · exact consumes_bind (consumes_require _ _) fun _ => consumes_pure _

theorem consumes_readUnary (groups fuel : Nat) :
    ∀ index, Consumes (Spec.Format.readUnary groups fuel index) := by
  induction fuel with
  | zero =>
    intro index
    rw [Spec.Format.readUnary]
    exact consumes_throw _
  | succ fuel ih =>
    intro index
    rw [Spec.Format.readUnary]
    refine consumes_bind consumes_readBit fun b => ?_
    split
    · split
      · exact consumes_throw _
      · exact ih _
    · exact consumes_pure _

theorem consumes_readSelectors : Consumes (Spec.Format.readSelectors .upstream) := by
  unfold Spec.Format.readSelectors
  refine consumes_bind (consumes_readNat 3) fun groups => ?_
  refine consumes_bind (consumes_require _ _) fun _ => ?_
  refine consumes_bind (consumes_readNat 15) fun count => ?_
  refine consumes_bind (consumes_require _ _) fun _ => ?_
  refine consumes_bind (consumes_require _ _) fun _ => ?_
  exact consumes_bind (consumes_mapM _ (fun _ => consumes_readUnary _ _ _) _) fun _ =>
    consumes_pure _

theorem consumes_readDelta (fuel : Nat) :
    ∀ curr, Consumes (Spec.Format.readDelta fuel curr) := by
  induction fuel with
  | zero =>
    intro curr
    rw [Spec.Format.readDelta]
    refine consumes_bind (consumes_require _ _) fun _ => ?_
    refine consumes_bind consumes_readBit fun b => ?_
    split
    · exact consumes_pure _
    · exact consumes_bind consumes_readBit fun _ => consumes_throw _
  | succ fuel ih =>
    intro curr
    rw [Spec.Format.readDelta]
    refine consumes_bind (consumes_require _ _) fun _ => ?_
    refine consumes_bind consumes_readBit fun b => ?_
    split
    · exact consumes_pure _
    · exact consumes_bind consumes_readBit fun _ => ih _

theorem consumes_readLengths (size : Nat) : Consumes (Spec.Format.readLengths size) := by
  unfold Spec.Format.readLengths
  refine consumes_bind (consumes_readNat 5) fun curr => ?_
  refine consumes_bind (consumes_forIn_range _ (fun _ _ => ?_) _ _) fun _ => consumes_pure _
  exact consumes_get_bind fun _ => consumes_bind (consumes_readDelta _ _) fun _ =>
    consumes_pure _

theorem consumes_readTables (groups size : Nat) :
    Consumes (Spec.Format.readTables .upstream groups size) := by
  unfold Spec.Format.readTables
  refine consumes_mapM _ (fun _ => ?_) _
  refine consumes_bind (consumes_readLengths size) fun _ => ?_
  refine consumes_bind (consumes_require _ _) fun _ => ?_
  exact consumes_bind (consumes_require _ _) fun _ => consumes_pure _

theorem decodeSym_rest (lens : Spec.Huffman.Lens) (bs : List Bool) (s : Nat) (rest : List Bool)
    (h : Spec.Huffman.decodeSym lens bs = .sym s rest) : rest.length ≤ bs.length := by
  unfold Spec.Huffman.decodeSym at h
  dsimp only at h
  split at h
  · cases h
  · have := (Symbols.loop_sym lens _ _ _ _ s rest h).2
    simp only [List.length_drop] at this
    omega

theorem consumes_readSymbol (lens : Spec.Huffman.Lens) :
    Consumes (Spec.Format.readSymbol lens) := by
  intro bs x rest h
  unfold Spec.Format.readSymbol at h
  rw [spec_get_bind] at h
  cases hds : Spec.Huffman.decodeSym lens bs with
  | sym s r =>
    rw [hds] at h
    have h' : (Except.ok (s, r) : Except Spec.Format.Error (Nat × List Bool)) =
        .ok (x, rest) := h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h'
    rw [← h'.2]
    exact decodeSym_rest lens bs s r hds
  | needMoreInput => rw [hds] at h; cases h
  | dataError => rw [hds] at h; cases h
  | staleEntry => rw [hds] at h; cases h

theorem consumes_readSymbols (level : Nat) (used : List UInt8) (selectors : List Nat)
    (tables : List Spec.Huffman.Lens) (fuel : Nat) :
    ∀ index syms,
      Consumes (Spec.Format.readSymbols level used selectors tables fuel index syms) := by
  induction fuel with
  | zero =>
    intro index syms
    rw [Spec.Format.readSymbols]
    split
    · split
      · refine consumes_bind (consumes_readSymbol _) fun sym => ?_
        dsimp only
        split
        · exact consumes_pure _
        · exact consumes_throw _
        · exact consumes_throw _
      · exact consumes_throw _
    · exact consumes_throw _
  | succ fuel ih =>
    intro index syms
    rw [Spec.Format.readSymbols]
    split
    · split
      · refine consumes_bind (consumes_readSymbol _) fun sym => ?_
        dsimp only
        split
        · exact consumes_pure _
        · exact consumes_throw _
        · exact ih _ _
      · exact consumes_throw _
    · exact consumes_throw _

theorem consumes_readBlock (level : Nat) :
    Consumes (Spec.Format.readBlock .upstream level) := by
  unfold Spec.Format.readBlock
  refine consumes_bind (consumes_readNat 32) fun _ => ?_
  refine consumes_bind consumes_readBit fun _ => ?_
  refine consumes_bind (consumes_readNat 24) fun _ => ?_
  refine consumes_bind (consumes_require _ _) fun _ => ?_
  refine consumes_bind consumes_readMap fun _ => ?_
  refine consumes_bind consumes_readSelectors fun gs => ?_
  refine consumes_bind (consumes_readTables _ _) fun _ => ?_
  refine consumes_get_bind fun _ => ?_
  refine consumes_bind (consumes_readSymbols _ _ _ _ _ _ _) fun _ => ?_
  refine consumes_bind (consumes_require _ _) fun _ => ?_
  refine consumes_bind (consumes_require _ _) fun _ => ?_
  refine consumes_bind (consumes_require _ _) fun _ => ?_
  exact consumes_bind (consumes_require _ _) fun _ => consumes_pure _

theorem consumes_discardPadding : Consumes (Spec.Format.discardPadding .upstream) := by
  unfold Spec.Format.discardPadding
  exact consumes_get_bind fun _ => consumes_bind (consumes_readNat _) fun _ =>
    consumes_require _ _

theorem consumes_readBlocks (level fuel : Nat) :
    ∀ output combined,
      Consumes (Spec.Format.readBlocks .upstream level fuel output combined) := by
  induction fuel with
  | zero =>
    intro output combined
    rw [Spec.Format.readBlocks]
    exact consumes_throw _
  | succ fuel ih =>
    intro output combined
    rw [Spec.Format.readBlocks]
    refine consumes_bind (consumes_readNat 8) fun first => ?_
    split
    · refine consumes_bind (consumes_forIn _ (fun _ _ => ?_) _ _) fun _ => ?_
      · exact consumes_bind (consumes_readNat 8) fun _ => consumes_bind (consumes_require _ _)
          fun _ => consumes_pure _
      · refine consumes_bind (consumes_readNat 32) fun _ => ?_
        refine consumes_bind (consumes_require _ _) fun _ => ?_
        exact consumes_bind consumes_discardPadding fun _ => consumes_pure _
    · refine consumes_bind (consumes_require _ _) fun _ => ?_
      refine consumes_bind (consumes_forIn _ (fun _ _ => ?_) _ _) fun _ => ?_
      · exact consumes_bind (consumes_readNat 8) fun _ => consumes_bind (consumes_require _ _)
          fun _ => consumes_pure _
      · exact consumes_bind (consumes_readBlock level) fun _ => ih _ _

/-- Agreement with a parser that only takes bits: the oracle's reader has no more bits left than
the specification started with. -/
theorem sim_consumes {σ β : Type} {rd : σ → BitReader} {R : σ → β → Prop} {data : ByteArray}
    {o : Except Oracle.Error σ} {p : Spec.Format.Parser β} {bs : List Bool}
    (h : Sim rd R data o (p bs)) (hc : Consumes p) :
    Sim rd (fun s b => R s b ∧ (bits (rd s)).length ≤ bs.length) data o (p bs) := by
  cases o with
  | error e =>
    cases hq : p bs with
    | ok x => rw [hq] at h; exact h.elim
    | error e' => rw [hq] at h; exact h
  | ok s =>
    cases hq : p bs with
    | error e' => rw [hq] at h; exact h.elim
    | ok x =>
      obtain ⟨b, rest⟩ := x
      rw [hq] at h
      obtain ⟨hR, hd, hb⟩ := h
      exact ⟨⟨hR, by rw [hb]; exact hc bs b rest hq⟩, hd, hb⟩

end Bzip2.Proofs.Decompress.Consume
