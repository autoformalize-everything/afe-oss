import Bzip2.Proofs.StreamInvariance.Header.Block.Defs
import Bzip2.Proofs.StreamInvariance.Header.Step
import Bzip2.Proofs.StreamInvariance.Header.Bits
import Bzip2.Proofs.Huffman.Loops

/-!
# Stream invariance, block header: the symbol map

The arms `mapping1` and `mapping2` (`decompress.c:265-284`) read the symbol map as the two loops
of `Header.parse` do: the 16 group flags, and then 16 bits for each flagged group
(`flags_loop`, `group_loop`, `map_loop`). The parser keeps the flags in `inUse16`, and goes from
one flagged group to the next with `firstSet`, where `Header.parse` goes through all 16 groups and
skips the others.
-/

namespace Bzip2.Proofs.StreamInvariance.Header.Block.Map

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Stream.Decompress
  Bzip2.Oracle.Stream.Decompress.Machine Bzip2.Proofs.StreamInvariance.Machine
  Bzip2.Proofs.StreamInvariance.Header.Arms Bzip2.Proofs.StreamInvariance.Header.Step
  Bzip2.Proofs.StreamInvariance.Header.Bits Bzip2.Proofs.StreamInvariance.Header.Block.Defs

/-! ### The group flags -/

/-- One more flag: the loop over `range' k (n + 1)` reads a flag and goes on from `k + 1`. -/
theorem forIn_flag {k n : Nat} {r r' : BitReader} {a : Array Bool} {b : Bool}
    (h : r.readBit = .ok (b, r')) :
    forIn (List.range' k (n + 1)) (r, a) flagBody =
      forIn (List.range' (k + 1) n) (r', a.set! k b) flagBody := by
  rw [List.range'_succ, List.forIn_cons]
  simp only [flagBody, h, bind, Except.bind, pure, Except.pure]

/-- After the 16 flags, the parser's array is the loop's. -/
theorem flags_array {m a : Array Bool} {k : Nat} {b : Bool} (hk : k < 16) (hm : m.size = 16)
    (ha : a.size = 16) (hag : ∀ j, j < k → m[j]! = a[j]!) :
    ∀ j, j < k + 1 → (m.set! k b)[j]! = (a.set! k b)[j]! := by
  intro j hj
  rw [Huffman.Loops.getElem!_set!, Huffman.Loops.getElem!_set!]
  by_cases hjk : j = k
  · subst hjk
    simp [hm, ha, hk]
  · have hjk' : j < k := by omega
    have hkj : ¬ k = j := fun h => hjk h.symm
    simp only [hkj, false_and, ↓reduceIte]
    exact hag j hjk'

/-- The 16 group flags (`decompress.c:267-272`): from the arm of the flag `k`, the arms read the
flags as the loop of `Header.parse` over `range' k (n + 1)` does, from the array `a` of the flags
read so far (the parser's array agrees with it below `k`, and is 16 long), and go on at the first
group in use. -/
theorem flags_loop {m₁ : State} :
    ∀ (n k : Nat), k + n + 1 = 16 → ∀ (m : State) (r : BitReader) (a : Array Bool),
      Reads m r → m.i = k → m.inUse16.size = 16 → a.size = 16 →
      (∀ j, j < k → m.inUse16[j]! = a[j]!) → HS .mapping1 m .mtf1 m₁ →
      ∃ (mx : State) (rx : BitReader) (ax : Array Bool),
        forIn (List.range' k (n + 1)) (r, a) flagBody = .ok (rx, ax) ∧ Reads mx rx ∧
        HS .mapping2 mx .mtf1 m₁ ∧ mx.inUse16 = ax ∧ ax.size = 16 ∧
        mx.i = Parser.firstSet ax 0 ∧ mx.j = 0 ∧ mx.usedBytes = #[] ∧
        Parser.firstSet ax 0 < 16 ∧ Fr1 m mx := by
  intro n
  induction n with
  | zero =>
    intro k hk m r a hR hi hsz hasz hag hs
    subst hi
    obtain ⟨pc₁, m', ha, hs'⟩ := hs_step hs (by intro h; cases h)
    obtain ⟨v, r', bb, bl, p, hr, hR', hcase⟩ := arm_mapping1 hR ha
    rcases hcase with ⟨h1, -, -⟩ | ⟨h1, rfl, hf, hm'⟩
    · omega
    obtain ⟨hrb, -⟩ := readBit_of_readBits hr
    have hax : m.inUse16.set! m.i (v == 1) = a.set! m.i (v == 1) :=
      array_ext (by simp [hsz, hasz]) (fun j hj => flags_array (b := v == 1) (by omega) hsz hasz
        hag j (by simp [hsz] at hj; omega))
    subst hm'
    refine ⟨_, r', a.set! m.i (v == 1), ?_, hR', hs', hax, by simp [hasz], ?_, rfl, rfl, ?_,
      ⟨rfl, rfl, rfl, rfl⟩⟩
    · rw [forIn_flag hrb, show m.i + 1 = 16 by omega, List.range'_zero, List.forIn_nil]
      rfl
    · show Parser.firstSet (m.inUse16.set! m.i (v == 1)) 0 =
        Parser.firstSet (a.set! m.i (v == 1)) 0
      rw [hax]
    · rw [← hax]
      exact hf
  | succ n ih =>
    intro k hk m r a hR hi hsz hasz hag hs
    subst hi
    obtain ⟨pc₁, m', ha, hs'⟩ := hs_step hs (by intro h; cases h)
    obtain ⟨v, r', bb, bl, p, hr, hR', hcase⟩ := arm_mapping1 hR ha
    rcases hcase with ⟨h1, rfl, hm'⟩ | ⟨h1, -, -, -⟩
    swap
    · omega
    obtain ⟨hrb, -⟩ := readBit_of_readBits hr
    have hag' := flags_array (b := v == 1) (by omega) hsz hasz hag
    subst hm'
    obtain ⟨mx, rx, ax, hloop, hRx, hsx, h1', h2', h3', h4', h5', h6', hfr⟩ :=
      ih (m.i + 1) (by omega) _ r' (a.set! m.i (v == 1)) hR' rfl (by simp [hsz])
        (by simp [hasz]) hag' hs'
    refine ⟨mx, rx, ax, ?_, hRx, hsx, h1', h2', h3', h4', h5', h6',
      Fr1.trans (by exact ⟨rfl, rfl, rfl, rfl⟩) hfr⟩
    rw [forIn_flag hrb]
    exact hloop

/-! ### The bytes of the groups in use -/

/-- One more bit of a group: the loop over `range' j (n + 1)` reads it, and the byte `i * 16 + j`
is in use if it is set. -/
theorem forIn_group {i j n : Nat} {r r' : BitReader} {u : Array UInt8} {b : Bool}
    (h : r.readBit = .ok (b, r')) :
    forIn (List.range' j (n + 1)) (r, u) (groupBody i) =
      forIn (List.range' (j + 1) n) (r', if b = true then u.push (i * 16 + j).toUInt8 else u)
        (groupBody i) := by
  rw [List.range'_succ, List.forIn_cons]
  cases b <;> simp only [groupBody, h, bind, Except.bind, pure, Except.pure, Bool.false_eq_true,
    ↓reduceIte]

/-- At most one byte is added by a bit. -/
theorem size_push_le (c : Prop) [Decidable c] (u : Array UInt8) (x : UInt8) :
    (if c then u.push x else u).size ≤ u.size + 1 := by
  split <;> simp

/-- The 16 bits of a group in use (`decompress.c:276-281`): from the arm of the bit `j`, the arms
read them as the loop of `Header.parse` over `range' j (n + 1)` does, and go on at the next group
in use (at the number of tables, when there is none). -/
theorem group_loop {m₁ : State} :
    ∀ (n j : Nat), j + n + 1 = 16 → ∀ (m : State) (r : BitReader),
      Reads m r → m.j = j → m.i < 16 → HS .mapping2 m .mtf1 m₁ →
      ∃ (mx : State) (rx : BitReader) (ux : Array UInt8),
        forIn (List.range' j (n + 1)) (r, m.usedBytes) (groupBody m.i) = .ok (rx, ux) ∧
        Reads mx rx ∧ mx.usedBytes = ux ∧ mx.i = Parser.firstSet m.inUse16 (m.i + 1) ∧
        mx.j = 0 ∧ mx.inUse16 = m.inUse16 ∧
        HS (if mx.i < 16 then .mapping2 else .selector1) mx .mtf1 m₁ ∧
        ux.size ≤ m.usedBytes.size + (n + 1) ∧ (16 ≤ mx.i → mx.usedBytes ≠ #[]) ∧ Fr1 m mx := by
  intro n
  induction n with
  | zero =>
    intro j hj m r hR hjm hi hs
    have hmj : m.j + 1 = 16 := by omega
    obtain ⟨pc₁, m', ha, hs'⟩ := hs_step hs (by intro h; cases h)
    obtain ⟨v, r', bb, bl, p, hr, hm', hR', hpc, hne⟩ := arm_mapping2 hR ha
    obtain ⟨hrb, -⟩ := readBit_of_readBits hr
    have hmi : m'.i = Parser.firstSet m.inUse16 (m.i + 1) := by rw [hm']; simp [hmj]
    have hmj' : m'.j = 0 := by rw [hm']; simp [hmj]
    have hin : m'.inUse16 = m.inUse16 := by rw [hm']
    have hub : m'.usedBytes =
        if v = 1 then m.usedBytes.push (m.i * 16 + m.j).toUInt8 else m.usedBytes := by
      rw [hm']
    have hfr : Fr1 m m' := by rw [hm']; exact ⟨rfl, rfl, rfl, rfl⟩
    subst hpc
    refine ⟨m', r', m'.usedBytes, ?_, hR', rfl, hmi, hmj', hin, hs', ?_, hne, hfr⟩
    · rw [forIn_group hrb, show j + 1 = 16 by omega, List.range'_zero, List.forIn_nil, hub,
        ← hjm]
      simp only [beq_iff_eq]
      rfl
    · rw [hub]
      have := size_push_le (v = 1) m.usedBytes (m.i * 16 + m.j).toUInt8
      omega
  | succ n ih =>
    intro j hj m r hR hjm hi hs
    have hmj : ¬ m.j + 1 = 16 := by omega
    obtain ⟨pc₁, m', ha, hs'⟩ := hs_step hs (by intro h; cases h)
    obtain ⟨v, r', bb, bl, p, hr, hm', hR', hpc, hne⟩ := arm_mapping2 hR ha
    obtain ⟨hrb, -⟩ := readBit_of_readBits hr
    have hmi : m'.i = m.i := by rw [hm']; simp [hmj]
    have hmj' : m'.j = j + 1 := by
      rw [hm']
      show (if m.j + 1 = 16 then 0 else m.j + 1) = j + 1
      simp only [hmj, ↓reduceIte]
      rw [hjm]
    have hin : m'.inUse16 = m.inUse16 := by rw [hm']
    have hub : m'.usedBytes =
        if v = 1 then m.usedBytes.push (m.i * 16 + m.j).toUInt8 else m.usedBytes := by
      rw [hm']
    have hfr : Fr1 m m' := by rw [hm']; exact ⟨rfl, rfl, rfl, rfl⟩
    have hpc' : pc₁ = .mapping2 := by rw [hpc, hmi]; simp [hi]
    subst hpc'
    obtain ⟨mx, rx, ux, hloop, hRx, hu, hmi', hmjx, hinx, hsx, hsz, hne', hfr'⟩ :=
      ih (j + 1) (by omega) m' r' hR' hmj' (by rw [hmi]; exact hi) hs'
    refine ⟨mx, rx, ux, ?_, hRx, hu, ?_, hmjx, hinx.trans hin, hsx, ?_, hne',
      Fr1.trans hfr hfr'⟩
    · rw [forIn_group hrb]
      rw [hub, hmi, hjm] at hloop
      simp only [beq_iff_eq]
      exact hloop
    · rw [hmi', hin, hmi]
    · rw [hub] at hsz
      have := size_push_le (v = 1) m.usedBytes (m.i * 16 + m.j).toUInt8
      omega

/-! ### The groups in use -/

/-- No group is in use from the 16th on. -/
theorem firstSet_end {a : Array Bool} {k : Nat} (hk : 16 ≤ k) : Parser.firstSet a k = 16 := by
  rw [Parser.firstSet]
  simp [show ¬ k < 16 by omega]

/-- The first group in use from a group in use on is that group. -/
theorem firstSet_true {a : Array Bool} {k : Nat} (hk : k < 16) (h : a[k]! = true) :
    Parser.firstSet a k = k := by
  rw [Parser.firstSet]
  simp [hk, h]

/-- The first group in use from a group not in use on is the first one from the next on. -/
theorem firstSet_false {a : Array Bool} {k : Nat} (hk : k < 16) (h : a[k]! = false) :
    Parser.firstSet a k = Parser.firstSet a (k + 1) := by
  rw [Parser.firstSet]
  simp [hk, h]

/-- The loop over the groups (`decompress.c:276-281`): from the arm of the first group in use
from `k` on, with the flags `ax`, the arms read the bytes of the groups in use as the loop of
`Header.parse` over `range' k d` does (it goes through the groups not in use without reading),
and go on at the number of tables, with the bytes read. -/
theorem map_loop {m₁ : State} (ax : Array Bool) :
    ∀ (d k : Nat), k + d = 16 → ∀ (m : State) (r : BitReader) (u : Array UInt8),
      Reads m r → m.i = Parser.firstSet ax k → m.j = 0 → m.inUse16 = ax → m.usedBytes = u →
      (m.i < 16 ∨ u ≠ #[]) → HS (if m.i < 16 then .mapping2 else .selector1) m .mtf1 m₁ →
      ∃ (mx : State) (rx : BitReader) (ux : Array UInt8),
        forIn (List.range' k d) (r, u) (mapBody ax) = .ok (rx, ux) ∧ Reads mx rx ∧
        HS .selector1 mx .mtf1 m₁ ∧ mx.usedBytes = ux ∧ ux ≠ #[] ∧
        ux.size ≤ u.size + 16 * d ∧ mx.inUse16 = ax ∧ Fr1 m mx := by
  intro d
  induction d with
  | zero =>
    intro k hk m r u hR hi hj hin hu hne hs
    have hk16 : k = 16 := by omega
    subst hk16
    have hi16 : m.i = 16 := by rw [hi, firstSet_end (le_refl 16)]
    have hlt : ¬ m.i < 16 := by omega
    refine ⟨m, r, u, ?_, hR, ?_, hu, ?_, by simp, hin, Fr1.refl m⟩
    · rw [List.range'_zero, List.forIn_nil]
      rfl
    · simp only [hlt, ↓reduceIte] at hs
      exact hs
    · rcases hne with h | h
      · exact absurd h hlt
      · exact h
  | succ d ih =>
    intro k hk m r u hR hi hj hin hu hne hs
    by_cases hf : ax[k]! = true
    · have hik : m.i = k := by rw [hi, firstSet_true (by omega) hf]
      have hlt : m.i < 16 := by omega
      simp only [hlt, ↓reduceIte] at hs
      obtain ⟨mx, rx, ux, hloop, hRx, hu', hmi, hmj, hinx, hsx, hsz, hne', hfr⟩ :=
        group_loop 15 0 (by omega) m r hR hj hlt hs
      obtain ⟨mx₂, rx₂, ux₂, hloop₂, hRx₂, hsx₂, hu₂, hne₂, hsz₂, hin₂, hfr₂⟩ :=
        ih (k + 1) (by omega) mx rx ux hRx (by rw [hmi, hin, hik]) hmj (hinx.trans hin) hu'
          (by
            by_cases h : mx.i < 16
            · exact Or.inl h
            · exact Or.inr (by rw [← hu']; exact hne' (by omega))) hsx
      refine ⟨mx₂, rx₂, ux₂, ?_, hRx₂, hsx₂, hu₂, hne₂, ?_, hin₂, Fr1.trans hfr hfr₂⟩
      · rw [List.range'_succ, List.forIn_cons]
        have hmb : mapBody ax k (r, u) = .ok (ForInStep.yield (rx, ux)) := by
          unfold mapBody
          simp only [hf, ↓reduceIte]
          refine ok_bind (a := (rx, ux)) ?_ rfl
          rw [forIn_range]
          rw [hu, hik] at hloop
          exact hloop
        rw [hmb]
        exact hloop₂
      · rw [hu] at hsz
        omega
    · have hf' : ax[k]! = false := by simpa using hf
      have hik : m.i = Parser.firstSet ax (k + 1) := by
        rw [hi, firstSet_false (by omega) hf']
      obtain ⟨mx, rx, ux, hloop, hRx, hsx, hu', hne', hsz, hin', hfr⟩ :=
        ih (k + 1) (by omega) m r u hR hik hj hin hu hne hs
      refine ⟨mx, rx, ux, ?_, hRx, hsx, hu', hne', ?_, hin', hfr⟩
      · rw [List.range'_succ, List.forIn_cons]
        have hmb : mapBody ax k (r, u) = .ok (ForInStep.yield (r, u)) := by
          simp only [mapBody, hf]
          rfl
        rw [hmb]
        exact hloop
      · omega

/-- The symbol map (`decompress.c:265-284`): from the arm of the first flag, the arms read the
flags and the bytes of the groups in use as the loops of `Header.parse` do, and go on at the
number of tables, with the bytes in use read, at least one and at most 256 of them. -/
theorem map_stage {m m₁ : State} {r : BitReader} (hR : Reads m r) (hi : m.i = 0)
    (hI : m.inUse16.size = 16) (hs : HS .mapping1 m .mtf1 m₁) :
    ∃ (mx : State) (r₁ r₂ : BitReader) (ax : Array Bool) (ux : Array UInt8),
      forIn [:16] (r, Array.replicate 16 false) flagBody = .ok (r₁, ax) ∧
      forIn [:16] (r₁, (#[] : Array UInt8)) (mapBody ax) = .ok (r₂, ux) ∧
      Reads mx r₂ ∧ HS .selector1 mx .mtf1 m₁ ∧ mx.usedBytes = ux ∧ ux ≠ #[] ∧
      ux.size ≤ 256 ∧ Fr1 m mx := by
  obtain ⟨mf, rf, af, hloop, hRf, hsf, hinf, hasz, hfi, hfj, hfu, hlt, hfr⟩ :=
    flags_loop 15 0 (by omega) m r (Array.replicate 16 false) hR hi hI (by simp)
      (fun j hj => absurd hj (Nat.not_lt_zero j)) hs
  have hlt' : mf.i < 16 := by rw [hfi]; exact hlt
  obtain ⟨mx, rx, ux, hloop₂, hRx, hsx, hux, hne, hsz, hinx, hfr₂⟩ :=
    map_loop af 16 0 (by omega) mf rf #[] hRf hfi hfj hinf hfu (Or.inl hlt')
      (by simp only [hlt', ↓reduceIte]; exact hsf)
  refine ⟨mx, rf, rx, af, ux, ?_, ?_, hRx, hsx, hux, hne, ?_, Fr1.trans hfr hfr₂⟩
  · rw [forIn_range]
    exact hloop
  · rw [forIn_range]
    exact hloop₂
  · simpa using hsz

end Bzip2.Proofs.StreamInvariance.Header.Block.Map
