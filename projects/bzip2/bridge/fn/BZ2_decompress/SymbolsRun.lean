import fn.BZ2_decompress.SymbolsMem

/-!
# The end of a run (`decompress.c:404-423`)

`bb3100` counts the run in `unzftab`, then `bb3122` to `bb3127` store it in `s->ll16`, or
`bb3137` to `bb3142` in `s->tt`, one entry at a time, and `bb3151` goes back to the top. The C
stores until `nblock` reaches `nblockMAX` and only then returns the error.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)
open Bzip2.Oracle.Stream.Decompress.Machine (Pc Ret)

namespace Sym

theorem st16 {m : Mem} {b o n k : Nat} (h : Reg m b o n) {v : BitVec 16} {a : Nat}
    (h0 : o ≤ k) (h1 : k + 2 ≤ o + n) (ha : k % a = 0) :
    (store (Bits.ofBitVec v) (.mem b (k : Int)) a).run m = .ok ((), putBytes m b k (encode 16 v)) := by
  unfold store
  rw [bytes_ofBitVec]
  exact run_storeBytes' h rfl h0 (by simpa [encode] using h1) ha

theorem enc16_length (v : BitVec 16) : (encode 16 v).length = 2 := by simp [encode]

/-- What the fill loop reads: the array, its pointer in the `DState`, and the bound. -/
structure Arr (L : Layout) (m : Mem) (small : Bool) (cap : Nat) : Prop where
  D : Reg m L.db L.d 64144
  dal : L.d % 8 = 0
  tal : L.t % 8 = 0
  cap_le : cap ≤ 900000
  reg : Reg m L.tb L.t ((if small then 2 else 4) * cap)
  apart : Disj L.tb L.t ((if small then 2 else 4) * cap) L.db L.d 64144
  ptr : At m L.db (L.d + (if small then 3160 else 3152)) (encodePtr (.mem L.tb L.t))

/-- The entry that holds the byte `u`. -/
def entry (small : Bool) (u : Nat) : List Byte :=
  if small then encode 16 (BitVec.ofNat 16 u) else encode 32 (BitVec.ofNat 32 u)

theorem entry_length (small : Bool) (u : Nat) : (entry small u).length = if small then 2 else 4 := by
  cases small
  · exact enc32_length _
  · exact enc16_length _

/-- The bytes of the block array. -/
def ArrW (L : Layout) (small : Bool) (cap : Nat) : Nat → Nat → Prop :=
  Bytes L.tb L.t ((if small then 2 else 4) * cap)

theorem Arr.frame {L m m' small cap} (h : Arr L m small cap) (F : Frame (ArrW L small cap) m m') :
    Arr L m' small cap := by
  refine ⟨F.reg h.D, h.dal, h.tal, h.cap_le, F.reg h.reg, h.apart, F.at_ h.ptr ?_⟩
  intro k h1 h2 c
  obtain ⟨c1, c2, c3⟩ := c
  rw [encodePtr_length] at h2
  have := h.apart
  unfold Disj at this
  revert h1 h2
  cases small <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> intro h1 h2 <;> omega

/-- The head of the loop. -/
def fillHead (L : Layout) (x : Locals) (small : Bool) (u : Nat) : Label :=
  if small then b3122 L x (Bits.ofBitVec (BitVec.ofNat 8 u))
  else b3137 L x (Bits.ofBitVec (BitVec.ofNat 8 u))

/-- The locals with `es` and `nblock` as the loop leaves them. -/
def filled (x : Locals) (es nb : Nat) : Locals := { x with es := n32 es, nblock := n32 nb }

theorem gt_zero (n : Nat) (h : n < 2147483648) :
    Bits.slt (Bits.ofBitVec (0 : BitVec 32)) (n32 n) = Bits.ofBool (decide (0 < n)) := by
  rw [show (Bits.ofBitVec (0 : BitVec 32)) = n32 0 from rfl, slt_n32 _ _ (by omega) h]

/-- One entry: `bb3122`, `bb3124`, `bb3127`, or `bb3137`, `bb3139`, `bb3142`. -/
theorem fill_one (E : Env) (L : Layout) (x : Locals) (m : Mem) (small : Bool) (cap u n nb : Nat)
    (hA : Arr L m small cap) (hu : u < 256) (hmax : x.nblockMAX = n32 cap) (hnb : nb < cap)
    (hn : 0 < n) (hn' : n < 2147483648) :
    Steps E 3 (fillHead L (filled x n nb) small u) m
      (fillHead L (filled x (n - 1) (nb + 1)) small u)
      (putBytes m L.tb (L.t + (if small then 2 else 4) * nb) (entry small u)) := by
  have hD := hA.D
  have hcap := hA.cap_le
  have dal := hA.dal
  have tal := hA.tal
  have z8 : (BitVec.ofNat 8 u).toNat = u := by rw [BitVec.toNat_ofNat]; omega
  have inc : ∀ m' : Mem, (add true false (n32 nb) (Bits.ofBitVec (1 : BitVec 32))).run m' =
      .ok (n32 (nb + 1), m') := fun m' => add_n32 nb 1 m' (by omega) true
  have dec : ∀ m' : Mem,
      (add true false (n32 n) (Bits.ofBitVec (BitVec.ofInt 32 (-1)))).run m' =
      .ok (n32 (n - 1), m') := fun m' => add_neg_one n m' hn hn' true
  have full : Bits.sle (n32 cap) (n32 nb) = Bits.ofBool false := by
    rw [sle_n32 _ _ (by omega) (by omega), decide_eq_false (by omega)]
  cases small
  · simp only [Bool.false_eq_true, ↓reduceIte, fillHead, entry]
    have s1 : Steps E 1 (b3137 L (filled x n nb) (Bits.ofBitVec (BitVec.ofNat 8 u))) m
        (b3139 L (filled x n nb) (Bits.ofBitVec (BitVec.ofNat 8 u))) m := by
      refine Steps.one ?_
      unfold b3137; dsimp only [step, step1, filled]; unfold bb3137
      simp only [run_bind, gt_zero n hn', decide_eq_true hn, Bits.run_branch, ↓reduceIte, run_pure,
        ok_bind]
      rfl
    have s2 : Steps E 1 (b3139 L (filled x n nb) (Bits.ofBitVec (BitVec.ofNat 8 u))) m
        (b3142 L (filled x n nb) (Bits.ofBitVec (BitVec.ofNat 8 u))) m := by
      refine Steps.one ?_
      unfold b3139; dsimp only [step, step1, filled]; unfold bb3139
      rw [hmax]
      simp only [run_bind, full, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure,
        ok_bind]
      rfl
    have s3 : Steps E 1 (b3142 L (filled x n nb) (Bits.ofBitVec (BitVec.ofNat 8 u))) m
        (b3137 L (filled x (n - 1) (nb + 1)) (Bits.ofBitVec (BitVec.ofNat 8 u)))
        (putBytes m L.tb (L.t + 4 * nb) (encode 32 (BitVec.ofNat 32 u))) := by
      refine Steps.one ?_
      unfold b3142; dsimp only [step, step1, filled]; unfold bb3142
      have z : (Bits.ofBitVec (BitVec.ofNat 8 u)).setWidth 32 = n32 u := by
        rw [zext_byte32, z8]
      have g1 : (gep L.dp [3152]).run m = .ok (.mem L.db (L.d + 3152 : Nat), m) :=
        gepN hD 3152 (by omega) (by omega) (by omega)
      have l1 : (loadPtr (.mem L.db (L.d + 3152 : Nat)) 8).run m = .ok (.mem L.tb L.t, m) :=
        run_loadPtr' hD rfl hA.ptr (by omega)
      have hreg : Reg m L.tb L.t (4 * cap) := hA.reg
      have g2 : (gep (.mem L.tb (L.t : Int)) [(nb : Int) * 4]).run m =
          .ok (.mem L.tb (L.t + 4 * nb : Nat), m) :=
        gepN hreg _ (by omega) (by omega) (by omega)
      have s : (store (n32 u) (.mem L.tb (L.t + 4 * nb : Nat)) 4).run m =
          .ok ((), putBytes m L.tb (L.t + 4 * nb) (encode 32 (BitVec.ofNat 32 u))) :=
        st32 hreg (by omega) (by omega) (by omega)
      simp only [run_bind, z, g1, l1, index_n32 nb (by omega), g2, s, inc, dec, run_pure, ok_bind]
      rfl
    exact (s1.trans s2).trans s3
  · simp only [↓reduceIte, fillHead, entry]
    have s1 : Steps E 1 (b3122 L (filled x n nb) (Bits.ofBitVec (BitVec.ofNat 8 u))) m
        (b3124 L (filled x n nb) (Bits.ofBitVec (BitVec.ofNat 8 u))) m := by
      refine Steps.one ?_
      unfold b3122; dsimp only [step, step1, filled]; unfold bb3122
      simp only [run_bind, gt_zero n hn', decide_eq_true hn, Bits.run_branch, ↓reduceIte, run_pure,
        ok_bind]
      rfl
    have s2 : Steps E 1 (b3124 L (filled x n nb) (Bits.ofBitVec (BitVec.ofNat 8 u))) m
        (b3127 L (filled x n nb) (Bits.ofBitVec (BitVec.ofNat 8 u))) m := by
      refine Steps.one ?_
      unfold b3124; dsimp only [step, step1, filled]; unfold bb3124
      rw [hmax]
      simp only [run_bind, full, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure,
        ok_bind]
      rfl
    have s3 : Steps E 1 (b3127 L (filled x n nb) (Bits.ofBitVec (BitVec.ofNat 8 u))) m
        (b3122 L (filled x (n - 1) (nb + 1)) (Bits.ofBitVec (BitVec.ofNat 8 u)))
        (putBytes m L.tb (L.t + 2 * nb) (encode 16 (BitVec.ofNat 16 u))) := by
      refine Steps.one ?_
      unfold b3127; dsimp only [step, step1, filled]; unfold bb3127
      have z : (Bits.ofBitVec (BitVec.ofNat 8 u)).setWidth 16 =
          Bits.ofBitVec (BitVec.ofNat 16 u) := by
        rw [Bits.setWidth_ofBitVec]
        congr 1
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, z8, BitVec.toNat_ofNat]
      have g1 : (gep L.dp [3160]).run m = .ok (.mem L.db (L.d + 3160 : Nat), m) :=
        gepN hD 3160 (by omega) (by omega) (by omega)
      have l1 : (loadPtr (.mem L.db (L.d + 3160 : Nat)) 8).run m = .ok (.mem L.tb L.t, m) :=
        run_loadPtr' hD rfl hA.ptr (by omega)
      have hreg : Reg m L.tb L.t (2 * cap) := hA.reg
      have g2 : (gep (.mem L.tb (L.t : Int)) [(nb : Int) * 2]).run m =
          .ok (.mem L.tb (L.t + 2 * nb : Nat), m) :=
        gepN hreg _ (by omega) (by omega) (by omega)
      have s : (store (Bits.ofBitVec (BitVec.ofNat 16 u)) (.mem L.tb (L.t + 2 * nb : Nat)) 2).run m =
          .ok ((), putBytes m L.tb (L.t + 2 * nb) (encode 16 (BitVec.ofNat 16 u))) :=
        st16 hreg (by omega) (by omega) (by omega)
      simp only [run_bind, z, g1, l1, index_n32 nb (by omega), g2, s, inc, dec, run_pure, ok_bind]
      rfl
    exact (s1.trans s2).trans s3

/-- The write of one entry, inside the array. -/
theorem entry_frame (L : Layout) (m : Mem) (small : Bool) (cap u nb : Nat) (h : nb < cap) :
    Frame (ArrW L small cap) m
      (putBytes m L.tb (L.t + (if small then 2 else 4) * nb) (entry small u)) := by
  refine (Frame.refl _ _).put fun k h1 h2 => ⟨rfl, ?_, ?_⟩
  all_goals
    rw [entry_length] at h2
    revert h1 h2
    cases small <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> intro h1 h2 <;> omega

/-- The run fits: `n` entries from `nb` hold `u`, and the run is back at the top. -/
theorem fill_fits (E : Env) (L : Layout) (x : Locals) (small : Bool) (cap u : Nat) (hu : u < 256)
    (hmax : x.nblockMAX = n32 cap) :
    ∀ (n nb : Nat) (m : Mem), Arr L m small cap → nb + n ≤ cap →
    ∃ m', Steps E (3 * n + 2) (fillHead L (filled x n nb) small u) m
        (b2871 L (filled x 0 (nb + n))) m' ∧
      Frame (ArrW L small cap) m m' ∧
      (∀ j < n, At m' L.tb (L.t + (if small then 2 else 4) * (nb + j)) (entry small u)) ∧
      (∀ j < nb, ∀ bs, bs.length = (if small then 2 else 4) →
        At m L.tb (L.t + (if small then 2 else 4) * j) bs →
        At m' L.tb (L.t + (if small then 2 else 4) * j) bs) := by
  intro n
  induction n with
  | zero =>
    intro nb m hA h
    refine ⟨m, ?_, Frame.refl _ _, fun j hj => by omega, fun _ _ _ _ a => a⟩
    have hn : (0 : Nat) < 2147483648 := by omega
    have s1 : Steps E 1 (fillHead L (filled x 0 nb) small u) m
        (b3151 L (filled x 0 nb)) m := by
      refine Steps.one ?_
      cases small
      · simp only [Bool.false_eq_true, ↓reduceIte, fillHead]
        unfold b3137; dsimp only [step, step1, filled]; unfold bb3137
        simp only [run_bind, gt_zero 0 hn, Nat.lt_irrefl, decide_false, Bits.run_branch,
          Bool.false_eq_true, ↓reduceIte, run_pure, ok_bind]
        rfl
      · simp only [↓reduceIte, fillHead]
        unfold b3122; dsimp only [step, step1, filled]; unfold bb3122
        simp only [run_bind, gt_zero 0 hn, Nat.lt_irrefl, decide_false, Bits.run_branch,
          Bool.false_eq_true, ↓reduceIte, run_pure, ok_bind]
        rfl
    have s2 : Steps E 1 (b3151 L (filled x 0 nb)) m (b2871 L (filled x 0 (nb + 0))) m := by
      refine Steps.one ?_
      unfold b3151; dsimp only [step, step1, filled]; unfold bb3151
      rfl
    exact s1.trans s2
  | succ n ih =>
    intro nb m hA h
    have hcap := hA.cap_le
    have s1 := fill_one E L x m small cap u (n + 1) nb hA hu hmax (by omega) (by omega)
      (by omega)
    rw [Nat.add_sub_cancel] at s1
    have F1 := entry_frame L m small cap u nb (by omega)
    obtain ⟨m', s2, F2, new, old⟩ := ih (nb + 1) _ (hA.frame F1) (by omega)
    have here : At (putBytes m L.tb (L.t + (if small then 2 else 4) * nb) (entry small u)) L.tb
        (L.t + (if small then 2 else 4) * nb) (entry small u) := by
      refine at_put (hA.reg.sub (o' := L.t + (if small then 2 else 4) * nb)
        (n' := (entry small u).length) (by omega) ?_) (le_refl _)
      rw [entry_length]
      cases small <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    refine ⟨m', ?_, F1.trans F2, fun j hj => ?_, fun j hj bs len a => ?_⟩
    · rw [show nb + (n + 1) = nb + 1 + n by omega]
      exact (s1.trans s2).mono (by omega)
    · rcases Nat.eq_zero_or_pos j with rfl | pos
      · rw [Nat.add_zero]
        exact old nb (by omega) _ (entry_length _ _) here
      · rw [show nb + j = nb + 1 + (j - 1) by omega]
        exact new (j - 1) (by omega)
    · refine old j (by omega) bs len (a.put ?_)
      rw [len, entry_length]
      refine Or.inr (Or.inl ?_)
      cases small <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- The run overruns the block: the C stores up to `nblockMAX` and then returns the error. -/
theorem fill_over (E : Env) (L : Layout) (x : Locals) (small : Bool) (cap u : Nat) (hu : u < 256)
    (hmax : x.nblockMAX = n32 cap) :
    ∀ (k n nb : Nat) (m : Mem), Arr L m small cap → nb + k = cap → k < n → n < 2147483648 →
    ∃ x' m', Steps E (3 * k + 2) (fillHead L (filled x n nb) small u) m
        (exitBlock L x' (retCode .dataError)) m' ∧
      Frame (ArrW L small cap) m m' := by
  intro k
  induction k with
  | zero =>
    intro n nb m hA h hk hn
    have hcap := hA.cap_le
    have full : Bits.sle (n32 cap) (n32 nb) = Bits.ofBool true := by
      rw [sle_n32 _ _ (by omega) (by omega), decide_eq_true (by omega)]
    refine ⟨filled x n nb, m, ?_, Frame.refl _ _⟩
    cases small
    · simp only [Bool.false_eq_true, ↓reduceIte, fillHead]
      have s1 : Steps E 1 (b3137 L (filled x n nb) (Bits.ofBitVec (BitVec.ofNat 8 u))) m
          (b3139 L (filled x n nb) (Bits.ofBitVec (BitVec.ofNat 8 u))) m := by
        refine Steps.one ?_
        unfold b3137; dsimp only [step, step1, filled]; unfold bb3137
        simp only [run_bind, gt_zero n hn, decide_eq_true (show 0 < n by omega), Bits.run_branch,
          ↓reduceIte, run_pure, ok_bind]
        rfl
      have s2 : Steps E 1 (b3139 L (filled x n nb) (Bits.ofBitVec (BitVec.ofNat 8 u))) m
          (exitBlock L (filled x n nb) (retCode .dataError)) m := by
        refine Steps.one ?_
        unfold b3139; dsimp only [step, step1, filled]; unfold bb3139
        rw [hmax]
        simp only [run_bind, full, Bits.run_branch, ↓reduceIte, run_pure, ok_bind]
        rfl
      exact s1.trans s2
    · simp only [↓reduceIte, fillHead]
      have s1 : Steps E 1 (b3122 L (filled x n nb) (Bits.ofBitVec (BitVec.ofNat 8 u))) m
          (b3124 L (filled x n nb) (Bits.ofBitVec (BitVec.ofNat 8 u))) m := by
        refine Steps.one ?_
        unfold b3122; dsimp only [step, step1, filled]; unfold bb3122
        simp only [run_bind, gt_zero n hn, decide_eq_true (show 0 < n by omega), Bits.run_branch,
          ↓reduceIte, run_pure, ok_bind]
        rfl
      have s2 : Steps E 1 (b3124 L (filled x n nb) (Bits.ofBitVec (BitVec.ofNat 8 u))) m
          (exitBlock L (filled x n nb) (retCode .dataError)) m := by
        refine Steps.one ?_
        unfold b3124; dsimp only [step, step1, filled]; unfold bb3124
        rw [hmax]
        simp only [run_bind, full, Bits.run_branch, ↓reduceIte, run_pure, ok_bind]
        rfl
      exact s1.trans s2
  | succ k ih =>
    intro n nb m hA h hk hn
    have s1 := fill_one E L x m small cap u n nb hA hu hmax (by omega) (by omega) hn
    have F1 := entry_frame L m small cap u nb (by omega)
    obtain ⟨x', m', s2, F2⟩ := ih (n - 1) (nb + 1) _ (hA.frame F1) (by omega) (by omega)
      (by omega)
    exact ⟨x', m', (s1.trans s2).mono (by omega), F1.trans F2⟩

end Sym

end Bzip2.Bridge.Fn.BZ2_decompress
