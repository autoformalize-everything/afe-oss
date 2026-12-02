import Bzip2.Spec.Format
import Bzip2.Proofs.Huffman.Bits

/-!
# Decompression proofs: the oracle's reads and the specification's parsers

The specification (`Bzip2.Spec.Format`) parses a `List Bool` with `Parser`, a state monad over
the bits left; the oracle reads a `BitReader` and threads it by hand. `Sim rd R data o p` says
that an oracle result `o` and a parser result `p` agree: both fail, with the same class of
error (`errorOf`), or both succeed, with values related by `R`, and the reader `rd s` of the
oracle's state `s` reads the same `data` and has left exactly the bits the parser has left
(`Huffman.Bits.bits`). `sim_bind` composes such steps, so that a parser written with `do` and
the oracle code that follows the same steps can be compared one read at a time.

The reads themselves: `readBit` is `BitReader.readBit`, `readNat n` is `BitReader.readBits n`
for `0 < n ≤ 32`, `readByte` is `BitReader.readByte` (`decompress.c:43-68`: `GET_BITS` takes the
bits most significant first, and `GET_UCHAR` is eight of them). A read that runs out of input is
`Error.eof` on both sides.

Choices. `errorOf` gives the oracle's `Error.magic`, `Error.data` and `Error.eof` their
specification classes and the others (`Error.param`, `Error.unimplemented`) none, so a `Sim`
whose oracle side fails with those cannot hold: the proofs show the oracle never reports them.
-/

namespace Bzip2.Proofs.Decompress.Read

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Proofs.Huffman.Bits

/-- The specification's failure class of an oracle error: `Error.magic`, `Error.data` and
`Error.eof` are the classes of the same name; `Error.param` and `Error.unimplemented` have
none. -/
def errorOf : Oracle.Error → Option Spec.Format.Error
  | .magic => some .magic
  | .data _ => some .data
  | .eof => some .eof
  | .param _ => none
  | .unimplemented _ => none

/-- The oracle's result `o` and the parser's result `p` agree: both fail with the same class of
error, or both succeed with values related by `R`, the reader `rd s` of the oracle's state
reading `data` and having left the bits the parser has left. -/
def Sim {σ β : Type} (rd : σ → BitReader) (R : σ → β → Prop) (data : ByteArray) :
    Except Oracle.Error σ → Except Spec.Format.Error (β × List Bool) → Prop
  | .ok s, .ok (b, rest) => R s b ∧ (rd s).data = data ∧ bits (rd s) = rest
  | .error e, .error e' => errorOf e = some e'
  | _, _ => False

variable {σ σ' β β' : Type}

theorem sim_ok {rd : σ → BitReader} {R : σ → β → Prop} {data : ByteArray} {s : σ} {b : β}
    {rest : List Bool} :
    Sim rd R data (.ok s) (.ok (b, rest)) ↔ R s b ∧ (rd s).data = data ∧ bits (rd s) = rest :=
  Iff.rfl

theorem sim_error {rd : σ → BitReader} {R : σ → β → Prop} {data : ByteArray} {e : Oracle.Error}
    {e' : Spec.Format.Error} (h : errorOf e = some e') :
    Sim rd R data (.error e) (.error e') := h

/-- Composition: when the first steps agree, and the rest agree from every pair of states the
first steps can end in, the whole agrees. -/
theorem sim_bind {rd : σ → BitReader} {R : σ → β → Prop} {rd' : σ' → BitReader}
    {R' : σ' → β' → Prop} {data : ByteArray} {o : Except Oracle.Error σ}
    {p : Spec.Format.Parser β} {bs : List Bool} {f : σ → Except Oracle.Error σ'}
    {g : β → Spec.Format.Parser β'} (h : Sim rd R data o (p bs))
    (hfg : ∀ s b, R s b → (rd s).data = data → Sim rd' R' data (f s) (g b (bits (rd s)))) :
    Sim rd' R' data (o >>= f) ((p >>= g) bs) := by
  have hp : (p >>= g) bs = match p bs with
      | .ok (b, rest) => g b rest
      | .error e => .error e := by
    show (Except.bind (p bs) fun x => g x.1 x.2) = _
    cases p bs with
    | ok x => rfl
    | error e => rfl
  rw [hp]
  cases o with
  | error e =>
    cases hq : p bs with
    | ok x => rw [hq] at h; exact h.elim
    | error e' => rw [hq] at h; exact h
  | ok s =>
    cases hq : p bs with
    | error e' => rw [hq] at h; exact h.elim
    | ok x =>
      rw [hq] at h
      obtain ⟨b, rest⟩ := x
      obtain ⟨hR, hd, hb⟩ := h
      subst hb
      exact hfg s b hR hd

/-- A change of the relation that the agreement keeps. -/
theorem sim_mono {rd : σ → BitReader} {R R' : σ → β → Prop} {data : ByteArray}
    {o : Except Oracle.Error σ} {p : Except Spec.Format.Error (β × List Bool)}
    (h : Sim rd R data o p) (hR : ∀ s b, R s b → (rd s).data = data → R' s b) :
    Sim rd R' data o p := by
  cases o with
  | error e => cases p with
    | ok x => exact h.elim
    | error e' => exact h
  | ok s => cases p with
    | error e' => exact h.elim
    | ok x => exact ⟨hR s x.1 h.1 h.2.1, h.2.1, h.2.2⟩

/-! ### The specification's reads, on a list of bits -/

theorem spec_readBit (bs : List Bool) :
    Spec.Format.readBit bs = match bs with
      | [] => .error .eof
      | b :: rest => .ok (b, rest) := by
  cases bs <;> rfl

theorem spec_require (p : Bool) (err : Spec.Format.Error) (bs : List Bool) :
    Spec.Format.require p err bs = if p then .ok ((), bs) else .error err := by
  unfold Spec.Format.require
  cases p <;> rfl

/-- The indices of a `for` loop over `[:n]`. -/
theorem range_eq (n : Nat) : List.range' [:n].start [:n].size [:n].step = List.range' 0 n := by
  simp [Std.Legacy.Range.size]

theorem spec_require_true (err : Spec.Format.Error) :
    Spec.Format.require true err = pure () := rfl

theorem spec_require_false (err : Spec.Format.Error) :
    Spec.Format.require false err = throw err := rfl

/-- A parser that has failed stays failed. -/
theorem spec_throw_bind (err : Spec.Format.Error) (f : β → Spec.Format.Parser β')
    (bs : List Bool) : (throw err >>= f : Spec.Format.Parser β') bs = .error err := rfl

/-- `get` reads the bits left without taking them. -/
theorem spec_get_bind (f : List Bool → Spec.Format.Parser β) (bs : List Bool) :
    (get >>= f : Spec.Format.Parser β) bs = f bs bs := rfl

/-- The loop of `readNat` from the value `v`, over the list `l` (one bit per element). -/
theorem spec_readNat_loop (l : List Nat) (v : Nat) (bs : List Bool) :
    (forIn (m := Spec.Format.Parser) l v fun _ value => do
        let b ← Spec.Format.readBit
        pure (ForInStep.yield (2 * value + if b = true then 1 else 0))) bs =
      if l.length ≤ bs.length then
        .ok ((bs.take l.length).foldl (fun a b => 2 * a + if b then 1 else 0) v,
          bs.drop l.length)
      else .error .eof := by
  induction l generalizing v bs with
  | nil => simp; rfl
  | cons x l ih =>
    rw [List.forIn_cons]
    cases bs with
    | nil => simp; rfl
    | cons b bs =>
      have h := ih (2 * v + if b = true then 1 else 0) bs
      simp only [List.length_cons, Nat.add_le_add_iff_right, List.take_succ_cons,
        List.foldl_cons, List.drop_succ_cons] at h ⊢
      rw [← h]
      rfl

/-- `readNat n` takes the first `n` bits as a number, most significant first, or fails with
`Error.eof` when fewer are left. -/
theorem spec_readNat (n : Nat) (bs : List Bool) :
    Spec.Format.readNat n bs =
      if n ≤ bs.length then .ok (val (bs.take n), bs.drop n) else .error .eof := by
  unfold Spec.Format.readNat
  have h := spec_readNat_loop (List.range' 0 n) 0 bs
  simp only [List.length_range'] at h
  rw [show val (bs.take n) = (bs.take n).foldl (fun a b => 2 * a + if b then 1 else 0) 0 from rfl,
    ← h]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', bind_pure, range_eq]

theorem spec_readByte (bs : List Bool) :
    Spec.Format.readByte bs =
      if 8 ≤ bs.length then .ok (val (bs.take 8), bs.drop 8) else .error .eof :=
  spec_readNat 8 bs

/-! ### The oracle's reads agree with them -/

/-- `BitReader.readBit` is the specification's `readBit` on the bits the reader has left. -/
theorem sim_readBit {data : ByteArray} (r : BitReader) (hd : r.data = data) :
    Sim Prod.snd (fun s b => s.1 = b) data r.readBit (Spec.Format.readBit (bits r)) := by
  subst hd
  cases h : r.atEnd with
  | true =>
    rw [readBit_eof r h, (bits_eq_nil_iff r).2 h]
    rfl
  | false =>
    rw [readBit_eq r h, bits_cons r h]
    exact ⟨rfl, rfl, rfl⟩

/-- `BitReader.readBits n` is the specification's `readNat n`, for `0 < n ≤ 32`. -/
theorem sim_readBits {data : ByteArray} (r : BitReader) (hd : r.data = data) (n : Nat)
    (h0 : 0 < n) (h32 : n ≤ 32) :
    Sim Prod.snd (fun s m => s.1.toNat = m) data (r.readBits n)
      (Spec.Format.readNat n (bits r)) := by
  subst hd
  rw [spec_readNat, bits_length]
  by_cases hn : n ≤ r.remaining
  · obtain ⟨v, hv, hval⟩ := readBits_ok r n h0 h32 hn
    rw [hv]
    simp only [hn, ↓reduceIte]
    exact ⟨hval, rfl, (drop_bits r n hn).symm⟩
  · rw [readBits_eof r n h32 (by omega)]
    simp only [hn, ↓reduceIte]
    rfl

/-- `BitReader.readByte` is the specification's `readByte`. -/
theorem sim_readByte {data : ByteArray} (r : BitReader) (hd : r.data = data) :
    Sim Prod.snd (fun s m => s.1.toNat = m) data r.readByte
      (Spec.Format.readByte (bits r)) := by
  subst hd
  have h := sim_readBits r rfl 8 (by decide) (by decide)
  have hs : Spec.Format.readByte (bits r) = Spec.Format.readNat 8 (bits r) := rfl
  rw [hs]
  unfold BitReader.readByte
  revert h
  cases hq : Spec.Format.readNat 8 (bits r) with
  | error e' =>
    cases r.readBits 8 with
    | error e => intro h; exact h
    | ok x => intro h; exact h.elim
  | ok y =>
    cases r.readBits 8 with
    | error e => intro h; exact h.elim
    | ok x =>
      obtain ⟨v, r'⟩ := x
      intro h
      obtain ⟨hv, hd, hb⟩ := h
      refine ⟨?_, hd, hb⟩
      have hlt : v.toNat < 256 := by
        rw [spec_readNat] at hq
        split at hq
        · cases hq
          rw [hv]
          have := val_lt ((bits r).take 8)
          have hl : ((bits r).take 8).length = 8 := by simp; omega
          rw [hl] at this
          exact this
        · cases hq
      show v.toUInt8.toNat = y.1
      rw [← hv, UInt32.toNat_toUInt8, Nat.mod_eq_of_lt hlt]

/-- `sim_readBit`, also saying that one bit was taken. -/
theorem sim_readBit_len {data : ByteArray} (r : BitReader) (hd : r.data = data) :
    Sim Prod.snd (fun s b => s.1 = b ∧ (bits s.2).length + 1 = (bits r).length) data
      r.readBit (Spec.Format.readBit (bits r)) := by
  subst hd
  cases h : r.atEnd with
  | true =>
    rw [readBit_eof r h, (bits_eq_nil_iff r).2 h]
    rfl
  | false =>
    rw [readBit_eq r h]
    have hc := bits_cons r h
    rw [hc]
    exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- `sim_readBits`, also saying that `n` bits were taken. -/
theorem sim_readBits_len {data : ByteArray} (r : BitReader) (hd : r.data = data) (n : Nat)
    (h0 : 0 < n) (h32 : n ≤ 32) :
    Sim Prod.snd (fun s m => s.1.toNat = m ∧ (bits s.2).length + n = (bits r).length) data
      (r.readBits n) (Spec.Format.readNat n (bits r)) := by
  subst hd
  rw [spec_readNat, bits_length]
  by_cases hn : n ≤ r.remaining
  · obtain ⟨v, hv, hval⟩ := readBits_ok r n h0 h32 hn
    rw [hv]
    simp only [hn, ↓reduceIte]
    refine ⟨⟨hval, ?_⟩, rfl, (drop_bits r n hn).symm⟩
    rw [← drop_bits r n hn, List.length_drop, bits_length]
    omega
  · rw [readBits_eof r n h32 (by omega)]
    simp only [hn, ↓reduceIte]
    rfl

/-! ### Loops -/

/-- A step of a loop whose results agree with a parser's, the loop going on. -/
theorem sim_pure {rd : σ → BitReader} {R : σ → β → Prop} {data : ByteArray} {s : σ} {b : β}
    {bs : List Bool} (hR : R s b) (hd : (rd s).data = data) (hb : bits (rd s) = bs) :
    Sim rd R data (pure s) ((pure b : Spec.Format.Parser β) bs) :=
  ⟨hR, hd, hb⟩

/-- The oracle's result agrees with a parser's result mapped by `f`. -/
theorem sim_map {rd : σ → BitReader} {R : σ → β' → Prop} {data : ByteArray}
    {o : Except Oracle.Error σ} {p : Spec.Format.Parser β} {bs : List Bool} (f : β → β')
    (h : Sim rd (fun s b => R s (f b)) data o (p bs)) :
    Sim rd R data o ((p >>= fun b => pure (f b)) bs) := by
  rw [← bind_pure o]
  exact sim_bind h fun s b hR hd => sim_pure hR hd rfl

/-- The oracle's result, mapped by `f`, agrees with the parser's result. -/
theorem sim_omap {σ'' : Type} {rd : σ → BitReader} {R : σ → β → Prop} {rd' : σ'' → BitReader}
    {R' : σ'' → β → Prop} {data : ByteArray} {o : Except Oracle.Error σ}
    {p : Except Spec.Format.Error (β × List Bool)} (f : σ → σ'') (h : Sim rd R data o p)
    (hf : ∀ s b, R s b → (rd s).data = data → R' (f s) b ∧ rd' (f s) = rd s) :
    Sim rd' R' data (o >>= fun s => pure (f s)) p := by
  cases o with
  | error e => cases p with
    | ok x => exact h.elim
    | error e' => exact h
  | ok s => cases p with
    | error e' => exact h.elim
    | ok x =>
      obtain ⟨hR, hd, hb⟩ := h
      obtain ⟨hR', hrd⟩ := hf s x.1 hR hd
      exact ⟨hR', hrd ▸ hd, hrd ▸ hb⟩

/-- An oracle `for` loop over the indices `j, ..., j + k - 1` (all below `N`) against a `mapM`
of the specification over the same indices: if each iteration agrees with the parser for its
index, going on with the invariant `I` (index, the parser's results so far, the loop state),
the loops agree, the parser returning the results of all iterations. -/
theorem sim_forIn_mapM (rd : σ → BitReader) (data : ByteArray) (N : Nat)
    (I : Nat → List β → σ → Prop)
    (body : Nat → σ → Except Oracle.Error (ForInStep σ)) (g : Nat → Spec.Format.Parser β)
    (hstep : ∀ i acc s, i < N → I i acc s → (rd s).data = data →
      Sim (fun st : ForInStep σ => rd st.value)
        (fun st b => ∃ s', st = .yield s' ∧ I (i + 1) (acc ++ [b]) s') data
        (body i s) (g i (bits (rd s)))) :
    ∀ k j acc s, j + k ≤ N → I j acc s → (rd s).data = data →
      Sim rd (fun s' bs => I (j + k) (acc ++ bs) s') data
        (forIn (List.range' j k) s body) ((List.range' j k).mapM g (bits (rd s))) := by
  intro k
  induction k with
  | zero =>
    intro j acc s _ hI hd
    simp only [List.range'_zero, List.forIn_nil, List.mapM_nil, Nat.add_zero]
    exact sim_pure (by simpa using hI) hd rfl
  | succ k ih =>
    intro j acc s hN hI hd
    rw [List.range'_succ, List.forIn_cons, List.mapM_cons]
    refine sim_bind (hstep j acc s (by omega) hI hd) ?_
    rintro st b ⟨s', rfl, hI'⟩ hd'
    refine sim_map (fun bs => b :: bs) ?_
    have h := ih (j + 1) (acc ++ [b]) s' (by omega) hI' hd'
    refine sim_mono h ?_
    intro s'' bs hR _
    rw [show j + (k + 1) = j + 1 + k by omega, show acc ++ b :: bs = acc ++ [b] ++ bs by simp]
    exact hR

/-- An oracle `for` loop over the indices `j, ..., j + k - 1` (all below `N`) against a `for`
loop of the specification over the same indices, their states related by `I` (index, oracle
state, parser state) at the start of every iteration. -/
theorem sim_forIn_forIn {τ : Type} (rd : σ → BitReader) (data : ByteArray) (N : Nat)
    (I : Nat → σ → τ → Prop) (body : Nat → σ → Except Oracle.Error (ForInStep σ))
    (gbody : Nat → τ → Spec.Format.Parser (ForInStep τ))
    (hstep : ∀ i s t, i < N → I i s t → (rd s).data = data →
      Sim (fun st : ForInStep σ => rd st.value)
        (fun st st' => ∃ s' t', st = .yield s' ∧ st' = .yield t' ∧ I (i + 1) s' t') data
        (body i s) (gbody i t (bits (rd s)))) :
    ∀ k j s t, j + k ≤ N → I j s t → (rd s).data = data →
      Sim rd (I (j + k)) data (forIn (List.range' j k) s body)
        (forIn (List.range' j k) t gbody (bits (rd s))) := by
  intro k
  induction k with
  | zero =>
    intro j s t _ hI hd
    simp only [List.range'_zero, List.forIn_nil, Nat.add_zero]
    exact sim_pure hI hd rfl
  | succ k ih =>
    intro j s t hN hI hd
    rw [List.range'_succ, List.forIn_cons, List.forIn_cons]
    refine sim_bind (hstep j s t (by omega) hI hd) ?_
    rintro st st' ⟨s', t', rfl, rfl, hI'⟩ hd'
    have h := ih (j + 1) s' t' (by omega) hI' hd'
    rw [show j + (k + 1) = j + 1 + k by omega]
    exact h

/-- One unfolding of a `while` loop in `Except` (`Lean.Loop.forIn_eq_of_monadTail`). -/
theorem forIn_loop {ε : Type} (b : σ) (f : Unit → σ → Except ε (ForInStep σ)) :
    forIn Lean.Loop.mk b f = (f () b >>= fun st => match st with
      | .done v => pure v
      | .yield v => forIn Lean.Loop.mk v f) :=
  Lean.Loop.forIn_eq_of_monadTail

/-- An oracle failure after which nothing more runs. -/
theorem throw_bind {ε α γ : Type} (e : ε) (f : α → Except ε γ) :
    (throw e >>= f : Except ε γ) = throw e := rfl

end Bzip2.Proofs.Decompress.Read
