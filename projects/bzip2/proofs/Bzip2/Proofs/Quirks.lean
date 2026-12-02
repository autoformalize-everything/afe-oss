import Bzip2.Spec.Format

/-!
# Quirks proofs: a leniency only widens what is accepted

`Bzip2.Spec.Format.decode` takes a `Bzip2.Spec.Quirks`; each field is a switch that, when off,
adds one `require (rule || q.field)` to a parser and changes nothing else in the parse
(`Bzip2.Spec.Format`, "The quirks"). This module proves what follows:

* `decode_mono`: if `q ≤ q'` and `decode input q = .ok output` then `decode input q' = .ok
  output`;
* `decode_upstream_of_strict`: what `Quirks.strict` accepts, `bzip2 -d` (`Quirks.upstream`)
  decodes the same way (`Format.Decodes`).

Method. `Le p p'` says that the parser `p'` succeeds with whatever `p` succeeds with, from the
same bits, and that `p'` fails with `Error.magic` when `p` does. `Le` is closed under `>>=`
(`le_bind`) and `List.mapM` (`le_mapM`), and `require b e` is below `require b' e` when `b`
implies `b'` and `e` is not `Error.magic` (`le_require`). One lemma per parser that takes the
quirks (`readSelectors_le`, `readTables_le`, `readBlock_le`, `discardPadding_le`,
`readBlocks_le`, `readStream_le`, `decodeAll_le`) follows its definition step by step; the
steps that do not mention the quirks are `Le` of a parser to itself (`le_refl`). The second
conjunct of `Le` is needed in one place only: `decodeAll` turns a failed `readStream` into a
success when it failed with `Error.magic` after a complete stream (`bzip2.c:533-543`), so the
widened `readStream` must fail the same way, and every strict check is a data error, so it does.
-/

namespace Bzip2.Proofs.Quirks

open Bzip2.Spec Bzip2.Spec.Format

/-- The parser `p'` succeeds with whatever `p` succeeds with on the same bits, and fails with
`Error.magic` where `p` does. -/
def Le {α : Type} (p p' : Parser α) : Prop :=
  ∀ bs, (∀ r, p bs = .ok r → p' bs = .ok r) ∧
    (p bs = .error .magic → p' bs = .error .magic)

theorem le_refl {α : Type} (p : Parser α) : Le p p := fun _ => ⟨fun _ h => h, fun h => h⟩

theorem le_bind {α β : Type} {p p' : Parser α} {f f' : α → Parser β} (hp : Le p p')
    (hf : ∀ a, Le (f a) (f' a)) : Le (p >>= f) (p' >>= f') := by
  intro bs
  have e : ∀ (p : Parser α) (f : α → Parser β), (p >>= f) bs =
      match p bs with | .ok (a, s) => f a s | .error e => .error e := by
    intro p f
    show Except.bind (p bs) _ = _
    cases p bs with
    | ok x => rfl
    | error e => rfl
  rw [e, e]
  obtain ⟨h1, h2⟩ := hp bs
  cases hq : p bs with
  | error err =>
    rw [hq] at h2
    refine ⟨fun r h => ?_, fun h => ?_⟩
    · cases h
    · cases h
      rw [h2 rfl]
  | ok x =>
    obtain ⟨a, s⟩ := x
    rw [h1 _ hq]
    exact hf a s

theorem le_mapM {α β : Type} {f f' : α → Parser β} (hf : ∀ a, Le (f a) (f' a))
    (xs : List α) : Le (xs.mapM f) (xs.mapM f') := by
  induction xs with
  | nil => exact le_refl _
  | cons x xs ih =>
    simp only [List.mapM_cons]
    exact le_bind (hf x) fun b => le_bind ih fun bs => le_refl _

theorem le_require {b b' : Bool} {e : Error} (h : b = true → b' = true) (he : e ≠ .magic) :
    Le (require b e) (require b' e) := by
  have eq : ∀ (b : Bool) (bs : List Bool), require b e bs =
      if b = true then .ok ((), bs) else .error e := by
    intro b bs
    unfold require
    cases b <;> rfl
  intro bs
  rw [eq, eq]
  cases hb : b with
  | false =>
    cases hb' : b' with
    | false => simp
    | true => simpa using he
  | true => simp [h hb]

/-- The shape of every strict check: `require (rule || q.field)`, a data error. -/
theorem le_require_or {a a' : Bool} (c : Bool) (h : a = true → a' = true) :
    Le (require (c || a)) (require (c || a')) :=
  le_require (by intro hc; cases c <;> simp_all) (by decide)

/-- Close a goal `Le p p'` whose two sides differ only in the quirks, from `h : q ≤ q'`. -/
local macro "le_steps" h:term : tactic =>
  `(tactic| (
    obtain ⟨_, _, _, _, _, _⟩ := $h
    repeat' first
      | exact le_refl _
      | exact le_require_or _ (by assumption)
      | refine le_mapM (fun _ => ?_) _
      | refine le_bind (le_refl _) fun _ => ?_
      | refine le_bind ?_ fun _ => ?_))

theorem readSelectors_le {q q' : Quirks} (h : q ≤ q') :
    Le (readSelectors q) (readSelectors q') := by
  unfold readSelectors
  le_steps h

theorem readTables_le {q q' : Quirks} (h : q ≤ q') (groups size : Nat) :
    Le (readTables q groups size) (readTables q' groups size) := by
  unfold readTables
  le_steps h

theorem readBlock_le {q q' : Quirks} (h : q ≤ q') (level : Nat) :
    Le (readBlock q level) (readBlock q' level) := by
  have ⟨_, _, _, h4, _, _⟩ := h
  unfold readBlock
  refine le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ =>
    le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (readSelectors_le h) ?_
  rintro ⟨groups, selectors⟩
  refine le_bind (readTables_le h _ _) fun _ => le_bind (le_refl _) fun _ => ?_
  exact le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ =>
    le_bind (le_require_or _ h4) fun _ => le_refl _

theorem discardPadding_le {q q' : Quirks} (h : q ≤ q') :
    Le (discardPadding q) (discardPadding q') := by
  unfold discardPadding
  le_steps h

theorem readBlocks_le {q q' : Quirks} (h : q ≤ q') (level : Nat) (fuel : Nat) :
    ∀ output combined, Le (readBlocks q level fuel output combined)
      (readBlocks q' level fuel output combined) := by
  induction fuel with
  | zero => intro output combined; exact le_refl _
  | succ fuel ih =>
    intro output combined
    unfold readBlocks
    refine le_bind (le_refl _) fun first => ?_
    by_cases hf : first = 0x17
    · simp only [hf, ite_true]
      refine le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ =>
        le_bind (le_refl _) fun _ => le_bind (discardPadding_le h) fun _ => le_refl _
    · simp only [hf, ite_false]
      refine le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => ?_
      refine le_bind (readBlock_le h level) ?_
      rintro ⟨block, crc⟩
      exact ih _ _

theorem readStream_le {q q' : Quirks} (h : q ≤ q') : Le (readStream q) (readStream q') := by
  unfold readStream
  refine le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ =>
    le_bind (le_refl _) fun _ => le_bind (readBlocks_le h _ _ _ _) fun _ => le_refl _

theorem decodeAll_le {q q' : Quirks} {r : List UInt8} (h : q ≤ q') (fuel : Nat) :
    ∀ input output completed, decodeAll q fuel input output completed = .ok r →
      decodeAll q' fuel input output completed = .ok r := by
  induction fuel with
  | zero => intro input output completed hd; cases hd
  | succ fuel ih =>
    intro input output completed hd
    unfold decodeAll at hd ⊢
    obtain ⟨ok, magic⟩ := readStream_le h input
    cases hs : readStream q input with
    | error e =>
      rw [hs] at hd
      cases e with
      | magic =>
        rw [magic hs]
        simp only at hd ⊢
        have ⟨_, _, _, _, _, h6⟩ := h
        by_cases hc : (completed && q.allowTrailingGarbage) = true
        · have hc' : (completed && q'.allowTrailingGarbage) = true := by
            simp only [Bool.and_eq_true] at hc ⊢
            exact ⟨hc.1, h6 hc.2⟩
          simp only [hc, hc', ↓reduceIte] at hd ⊢
          exact hd
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hd
          cases hd
      | data => cases hd
      | eof => cases hd
    | ok x =>
      obtain ⟨⟨level, block⟩, rest⟩ := x
      rw [hs] at hd
      rw [ok _ hs]
      by_cases hr : rest.isEmpty = true
      · simp only [hr, ↓reduceIte] at hd ⊢
        exact hd
      · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hd ⊢
        exact ih _ _ _ hd

/-- `decode_mono`: more leniency, the same result on every accepted stream. -/
theorem decode_mono (q q' : Quirks) (input output : List UInt8) (h : q ≤ q') :
    Format.decode input q = .ok output → Format.decode input q' = .ok output :=
  decodeAll_le h _ _ _ _

/-- `decode_upstream_of_strict`: the strict decoder is a refinement of `bzip2 -d`. -/
theorem decode_upstream_of_strict (input output : List UInt8) :
    Format.decode input .strict = .ok output → Format.Decodes input output :=
  decode_mono .strict .upstream input output (by decide)

end Bzip2.Proofs.Quirks
