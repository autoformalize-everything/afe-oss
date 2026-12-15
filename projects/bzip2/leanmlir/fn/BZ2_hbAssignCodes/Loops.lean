import BZ2_hbAssignCodes.Steps
import BZ2_hbAssignCodes.RoundZero.OracleLoops

/-!
# `BZ2_hbAssignCodes`: the two loops of the imported program

`huffman.c:161-165`, as the imported `fn` runs them (nodes 1 to 6, `Steps.lean`):
```c
   for (n = minLen; n <= maxLen; n++) {
      for (i = 0; i < alphaSize; i++)
         if (length[i] == n) { code[i] = vec; vec++; };
      vec <<= 1;
   }
```
The inner loop from node 2 is `innerFold`, the outer loop from node 1 is `outerFold`: the Oracle's
loops as folds (`RoundZero/Folds.lean`, pure functions; `RoundZero/OracleLoops.lean` proves they
compute `Bzip2.Oracle.Compress.Huffman.assignCodes`). Nothing here uses round 0's hand-written
program: only those two pure modules.

`code` and `length` are pointers anywhere in live blocks, possibly the same block (in
`sendMTFValues`, `compress.c:490`, they are `s->code[t]` and `s->len[t]`, two fields of one
`EState`), as long as the `alphaSize` words and the `alphaSize` bytes do not overlap.
-/

namespace Bzip2LeanMLIR.Fn.BZ2_hbAssignCodes

open LeanMLIR Bzip2LeanMLIR.CFG

/-! ### The slots no node writes -/

/-- Slots 0, 1, 3 and 4 hold the arguments `code`, `length`, `maxLen` and `alphaSize`. -/
structure Frame (st : St) (code len : Pointer) (mx a : Nat) : Prop where
  code : st 0 = (PoisonOr.value code : SLLVM.Ptr)
  len : st 1 = (PoisonOr.value len : SLLVM.Ptr)
  mx : st 3 = (PoisonOr.value (BitVec.ofNat 32 mx) : LLVM.IntW 32)
  a : st 4 = (PoisonOr.value (BitVec.ofNat 32 a) : LLVM.IntW 32)

theorem Frame.update {st : St} {code len : Pointer} {mx a : Nat} (h : Frame st code len mx a)
    {k : Nat} (hk : 4 < k) (x : TyDenote.toType (slotTy fn.tys k)) :
    Frame (Function.update st k x) code len mx a :=
  ⟨by rw [Function.update_of_ne (by omega)]; exact h.code,
   by rw [Function.update_of_ne (by omega)]; exact h.len,
   by rw [Function.update_of_ne (by omega)]; exact h.mx,
   by rw [Function.update_of_ne (by omega)]; exact h.a⟩

/-! ### The memory -/

/-- A store changes no bit outside its own. -/
theorem getLsbD_storeBits_out {n w : Nat} (B : BitVec n) (off : Nat) (x : BitVec w) (k : Nat)
    (h : k < off ∨ off + w ≤ k) : (storeBits B off x).getLsbD k = B.getLsbD k := by
  by_cases hn : k < n
  · rw [getLsbD_storeBits _ _ _ _ hn, ite_eq_right (by omega)]
  · simp [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hn)]

/-- The memory during the loops, against the memory `s0` the function was called on: the same
allocator; every block but `code`'s as in `s0`; in `code`'s block, the `a` 32-bit words from
`code` on hold the numbers `c`, and every other bit is as in `s0` (`C`). -/
structure Inv (s0 s : GlobalState) (code : Pointer) (ncb : Nat) (C : BitVec (8 * ncb)) (a : Nat)
    (c : Array Nat) : Prop where
  alloc : s.alloc = s0.alloc
  other : ∀ id, id ≠ code.id → s.mem.mem[id]? = s0.mem.mem[id]?
  block : ∃ B : BitVec (8 * ncb), s.mem.mem[code.id]? = some (.live ⟨ncb, B⟩) ∧
    (∀ i < a, (B.extractLsb' (8 * (code.offset.toNat + 4 * i)) 32).toNat = c[i]!) ∧
    (∀ k, (k < 8 * code.offset.toNat ∨ 8 * (code.offset.toNat + 4 * a) ≤ k) →
      B.getLsbD k = C.getLsbD k)

theorem getElem!_set!_self (c : Array Nat) (j v : Nat) (hj : j < c.size) :
    (c.set! j v)[j]! = v := by
  simp [Array.set!, hj]

theorem getElem!_set!_ne (c : Array Nat) (i j v : Nat) (h : i ≠ j) :
    (c.set! j v)[i]! = c[i]! := by
  simp only [Array.set!, getElem!_def, Array.getElem?_setIfInBounds_ne h.symm]

/-- `code[j] = v` (node 4) keeps the invariant, with `c[j] = v`. -/
theorem Inv.store {s0 s : GlobalState} {code : Pointer} {ncb : Nat} {C : BitVec (8 * ncb)}
    {a : Nat} {c : Array Nat} (hI : Inv s0 s code ncb C a c) (hac : a ≤ c.size)
    (hcb : code.offset.toNat + 4 * a ≤ ncb) (j v : Nat) (hj : j < a) (hv : v < 2 ^ 32)
    (B : BitVec (8 * ncb)) (hB : s.mem.mem[code.id]? = some (.live ⟨ncb, B⟩)) :
    Inv s0 { s with mem := { mem := (s.mem.mem.insert code.id (.live ⟨ncb,
        storeBits B (8 * (code.offset.toNat + 4 * j)) (BitVec.ofNat 32 v)⟩)) } }
      code ncb C a (c.set! j v) := by
  obtain ⟨B', hB', hw, hh⟩ := hI.block
  rw [hB] at hB'
  cases hB'
  refine ⟨hI.alloc, fun id hid => ?_, ⟨storeBits B (8 * (code.offset.toNat + 4 * j))
    (BitVec.ofNat 32 v), by simp, fun i hi => ?_, fun k hk => ?_⟩⟩
  · simp only [Std.HashMap.getElem?_insert, beq_iff_eq, hid.symm, ite_false]
    exact hI.other id hid
  · by_cases hij : i = j
    · subst hij
      rw [extract_storeBits_same _ _ _ (by omega), getElem!_set!_self _ _ _ (by omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
    · rw [extract_storeBits_other _ _ _ _ (by omega), getElem!_set!_ne _ _ _ _ hij]
      exact hw i hi
  · rw [getLsbD_storeBits_out _ _ _ _ (by omega)]
    exact hh k hk

/-- `length[i]` reads in `s` what it read in `s0`: its block is not `code`'s, or the byte is
outside the `code` words. -/
theorem Inv.len {s0 s : GlobalState} {code len : Pointer} {ncb nlb : Nat}
    {C : BitVec (8 * ncb)} {Lb : BitVec (8 * nlb)} {a : Nat} {c : Array Nat}
    (hI : Inv s0 s code ncb C a c) (hc : s0.mem.mem[code.id]? = some (.live ⟨ncb, C⟩))
    (hl : s0.mem.mem[len.id]? = some (.live ⟨nlb, Lb⟩))
    (hdisj : len.id ≠ code.id ∨ len.offset.toNat + a ≤ code.offset.toNat ∨
      code.offset.toNat + 4 * a ≤ len.offset.toNat)
    (i : Nat) (hi : i < a) :
    ∃ B : BitVec (8 * nlb), s.mem.mem[len.id]? = some (.live ⟨nlb, B⟩) ∧
      B.extractLsb' (8 * (len.offset.toNat + i)) 8 =
        Lb.extractLsb' (8 * (len.offset.toNat + i)) 8 := by
  by_cases hid : len.id = code.id
  · obtain ⟨B, hB, -, hh⟩ := hI.block
    rw [hid] at hl ⊢
    rw [hc] at hl
    simp only [Option.some.injEq, Block.live.injEq, LiveBlock.mk.injEq] at hl
    obtain ⟨rfl, hCL⟩ := hl
    cases hCL
    refine ⟨B, hB, ?_⟩
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
    simp only [hj, decide_true, Bool.true_and]
    apply hh
    rcases hdisj with h | h | h
    · exact absurd hid h
    · left; omega
    · right; omega
  · exact ⟨Lb, by rw [hI.other _ hid, hl], rfl⟩

/-! ### What the loops assume -/

/-- The call's memory: `code` and `length` point into live blocks (`C`, `Lb` in `s0`), each with
its `a` elements inside its block and below `2^64`, the two regions disjoint, and `L` the `a`
lengths `length` points to. `a ≤ 258` keeps `vec` and `i` within `Int32`. -/
structure Call (s0 : GlobalState) (code len : Pointer) (ncb nlb : Nat) (C : BitVec (8 * ncb))
    (Lb : BitVec (8 * nlb)) (a : Nat) (L : Array Nat) : Prop where
  hc : s0.mem.mem[code.id]? = some (.live ⟨ncb, C⟩)
  hl : s0.mem.mem[len.id]? = some (.live ⟨nlb, Lb⟩)
  hcb : code.offset.toNat + 4 * a ≤ ncb
  hc64 : code.offset.toNat + 4 * a ≤ 2 ^ 64
  hlb : len.offset.toNat + a ≤ nlb
  hl64 : len.offset.toNat + a ≤ 2 ^ 64
  hdisj : len.id ≠ code.id ∨ len.offset.toNat + a ≤ code.offset.toNat ∨
    code.offset.toNat + 4 * a ≤ len.offset.toNat
  hL : ∀ i < a, (Lb.extractLsb' (8 * (len.offset.toNat + i)) 8).toNat = L[i]!
  ha : a ≤ 258

theorem assignStep_size (L : Array Nat) (n : Nat) (b : Array Nat × Nat) (j : Nat) :
    (assignStep L n b j).1.size = b.1.size := by
  unfold assignStep; split <;> simp

theorem assignStep_vec (L : Array Nat) (n : Nat) (b : Array Nat × Nat) (j : Nat) :
    (assignStep L n b j).2 ≤ b.2 + 1 := by
  unfold assignStep; split <;> simp

section
variable (env : Env) {s0 : GlobalState} {code len : Pointer} {ncb nlb : Nat}
  {C : BitVec (8 * ncb)} {Lb : BitVec (8 * nlb)} {a mx : Nat} {L : Array Nat}

/-- One iteration of the inner loop, node 2 back to node 2, is one `assignStep`. -/
theorem inner_step (K : Call s0 code len ncb nlb C Lb a L) (n : Nat) (hn : n < 2 ^ 31)
    (i : Nat) (hi : i < a) (c : Array Nat) (hac : a ≤ c.size) (v : Nat) (hv : v + 1 < 2 ^ 31)
    (s : GlobalState) (hI : Inv s0 s code ncb C a c) (st : St) (hF : Frame st code len mx a)
    (h5 : st 5 = (PoisonOr.value (BitVec.ofNat 32 n) : LLVM.IntW 32))
    (h7 : st 7 = (PoisonOr.value (BitVec.ofNat 32 v) : LLVM.IntW 32))
    (h8 : st 8 = (PoisonOr.value (BitVec.ofNat 32 i) : LLVM.IntW 32)) :
    ∃ st' s', Reach env 2 st s 2 st' s' ∧ Inv s0 s' code ncb C a (assignStep L n (c, v) i).1 ∧
      Frame st' code len mx a ∧
      st' 5 = (PoisonOr.value (BitVec.ofNat 32 n) : LLVM.IntW 32) ∧
      st' 7 = (PoisonOr.value (BitVec.ofNat 32 (assignStep L n (c, v) i).2) : LLVM.IntW 32) ∧
      st' 8 = (PoisonOr.value (BitVec.ofNat 32 (i + 1)) : LLVM.IntW 32) := by
  have ha := K.ha
  have hR1 := Reach.step env (step2_lt env st s a i (by omega) (by omega) hF.a h8 hi)
  obtain ⟨B, hB, hbyte⟩ := hI.len K.hc K.hl K.hdisj i hi
  have hLi : (B.extractLsb' (8 * (len.offset.toNat + i)) 8).toNat = L[i]! := by
    rw [hbyte]; exact K.hL i hi
  have h64 : len.offset.toNat + i < 2 ^ 64 := by have := K.hl64; omega
  have hlb : len.offset.toNat + i + 1 ≤ nlb := by have := K.hlb; omega
  by_cases heq : L[i]! = n
  · have hs : assignStep L n (c, v) i = (c.set! i v, v + 1) := by simp [assignStep, heq]
    rw [hs]
    have hR2 := Reach.step env
      (step3_eq env st s i n len (by omega) hn h8 hF.len h5 hB h64 hlb (by rw [hLi]; exact heq))
    obtain ⟨Bc, hBc, -, -⟩ := hI.block
    have hR3 := Reach.step env (step4 env (Function.update st 9 (st 9)) s i v code (by omega) hv
      (by rw [Function.update_of_ne (by omega)]; exact h8)
      (by rw [Function.update_of_ne (by omega)]; exact hF.code)
      (by rw [Function.update_of_ne (by omega)]; exact h7) hBc
      (by have := K.hc64; omega) (by have := K.hcb; omega))
    have hR4 := Reach.step env (step5 env (Function.update (Function.update st 9 (st 9)) 9
        (PoisonOr.value (BitVec.ofNat 32 (v + 1)) : LLVM.IntW 32))
      { s with mem := { mem := (s.mem.mem.insert code.id (.live ⟨ncb,
        storeBits Bc (8 * (code.offset.toNat + 4 * i)) (BitVec.ofNat 32 v)⟩)) } } i (by omega)
      (by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h8))
    refine ⟨_, _, hR1.trans env (hR2.trans env (hR3.trans env hR4)),
      hI.store hac K.hcb i v hi (by omega) Bc hBc,
      ((((hF.update (by omega) _).update (by omega) _).update (by omega) _).update (by omega) _),
      ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact h5
    · rw [Function.update_of_ne (by omega), Function.update_self, Function.update_self]
    · rw [Function.update_self]
  · have hs : assignStep L n (c, v) i = (c, v) := by simp [assignStep, heq]
    rw [hs]
    have hR2 := Reach.step env
      (step3_ne env st s i n v len (by omega) hn h8 hF.len h5 h7 hB h64 hlb
        (by rw [hLi]; exact heq))
    have hR3 := Reach.step env (step5 env (Function.update st 9
        (PoisonOr.value (BitVec.ofNat 32 v) : LLVM.IntW 32)) s i (by omega)
      (by rw [Function.update_of_ne (by omega)]; exact h8))
    refine ⟨_, _, hR1.trans env (hR2.trans env hR3), hI,
      (((hF.update (by omega) _).update (by omega) _).update (by omega) _), ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact h5
    · rw [Function.update_of_ne (by omega), Function.update_self, Function.update_self]
    · rw [Function.update_self]

/-- The inner loop: `r` iterations from symbol `i` (node 2 back to node 2, with `i = a` at the
end) are `innerFold`. -/
theorem inner_loop (K : Call s0 code len ncb nlb C Lb a L) (n : Nat) (hn : n < 2 ^ 31) :
    ∀ r i (c : Array Nat) (v : Nat) (s : GlobalState) (st : St), i + r = a → a ≤ c.size →
      v + r < 2 ^ 31 → Inv s0 s code ncb C a c → Frame st code len mx a →
      st 5 = (PoisonOr.value (BitVec.ofNat 32 n) : LLVM.IntW 32) →
      st 7 = (PoisonOr.value (BitVec.ofNat 32 v) : LLVM.IntW 32) →
      st 8 = (PoisonOr.value (BitVec.ofNat 32 i) : LLVM.IntW 32) →
      ∃ st' s', Reach env 2 st s 2 st' s' ∧
        Inv s0 s' code ncb C a (innerFold L n i r (c, v)).1 ∧ Frame st' code len mx a ∧
        st' 5 = (PoisonOr.value (BitVec.ofNat 32 n) : LLVM.IntW 32) ∧
        st' 7 = (PoisonOr.value (BitVec.ofNat 32 (innerFold L n i r (c, v)).2) : LLVM.IntW 32) ∧
        st' 8 = (PoisonOr.value (BitVec.ofNat 32 a) : LLVM.IntW 32) := by
  intro r
  induction r with
  | zero =>
    intro i c v s st hir _ _ hI hF h5 h7 h8
    refine ⟨st, s, Reach.refl env 2 st s, hI, hF, h5, h7, ?_⟩
    rw [h8, show i = a by omega]
  | succ r ih =>
    intro i c v s st hir hac hv hI hF h5 h7 h8
    obtain ⟨st1, s1, hR1, hI1, hF1, h51, h71, h81⟩ :=
      inner_step env K n hn i (by omega) c hac v (by omega) s hI st hF h5 h7 h8
    have hsz := assignStep_size L n (c, v) i
    have hv1 := assignStep_vec L n (c, v) i
    obtain ⟨st2, s2, hR2, hI2, hF2, h52, h72, h82⟩ :=
      ih (i + 1) _ _ s1 st1 (by omega) (by simp only at hsz; omega) (by simp only at hv1; omega)
        hI1 hF1 h51 h71 h81
    refine ⟨st2, s2, hR1.trans env hR2, ?_, hF2, h52, ?_, h82⟩
    · rw [innerFold_succ]; exact hI2
    · rw [innerFold_succ]; exact h72

/-- The outer loop: `t` lengths from `n` (node 1 back to node 1, with `n = maxLen + 1` at the
end) are `outerFold`. The bound on `vec` is round 0's (PR #62's). -/
theorem outer_loop (K : Call s0 code len ncb nlb C Lb a L) (hmx : mx ≤ 20) :
    ∀ t n (c : Array Nat) (v : Nat) (s : GlobalState) (st : St), n + t = mx + 1 →
      a ≤ c.size → (v + 2 * a) * 2 ^ t ≤ a * 2 ^ 22 → Inv s0 s code ncb C a c →
      Frame st code len mx a →
      st 5 = (PoisonOr.value (BitVec.ofNat 32 n) : LLVM.IntW 32) →
      st 6 = (PoisonOr.value (BitVec.ofNat 32 v) : LLVM.IntW 32) →
      ∃ st' s', Reach env 1 st s 1 st' s' ∧
        Inv s0 s' code ncb C a (outerFold L a n t (c, v)).1 ∧ Frame st' code len mx a ∧
        st' 5 = (PoisonOr.value (BitVec.ofNat 32 (mx + 1)) : LLVM.IntW 32) := by
  have ha := K.ha
  have h22 : a * 2 ^ 22 < 2 ^ 31 := by
    have : a * 2 ^ 22 ≤ 258 * 2 ^ 22 := Nat.mul_le_mul_right _ ha
    omega
  intro t
  induction t with
  | zero =>
    intro n c v s st hn _ _ hI hF h5 _
    refine ⟨st, s, Reach.refl env 1 st s, hI, hF, ?_⟩
    rw [h5, show n = mx + 1 by omega]
  | succ t ih =>
    intro n c v s st hn hac hb hI hF h5 h6
    have hvb : v + 2 * a ≤ a * 2 ^ 22 :=
      le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) hb
    have hR1 := Reach.step env (step1_le env st s mx n v (by omega) (by omega) hF.mx h5 h6
      (by omega))
    obtain ⟨st2, s2, hR2, hI2, hF2, h52, h72, h82⟩ :=
      inner_loop env K n (by omega) a 0 c v s
        (Function.update (Function.update st 7 (PoisonOr.value (BitVec.ofNat 32 v) : LLVM.IntW 32))
          8 (PoisonOr.value (BitVec.ofNat 32 0) : LLVM.IntW 32))
        (by omega) hac (by omega) hI ((hF.update (by omega) _).update (by omega) _)
        (by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h5)
        (by rw [Function.update_of_ne (by omega), Function.update_self])
        (by rw [Function.update_self])
    have hR3 := Reach.step env (step2_ge env st2 s2 a a (by omega) (by omega) hF2.a h82 le_rfl)
    have hR4 := Reach.step env (step6 env st2 s2 n _ (by omega) h72 h52)
    have hv1 := innerFold_vec L n a 0 (c, v)
    have hs1 := innerFold_size L n a 0 (c, v)
    simp only at hv1 hs1
    have hb' : ((innerFold L n 0 a (c, v)).2 <<< 1 + 2 * a) * 2 ^ t ≤ a * 2 ^ 22 := by
      rw [Nat.shiftLeft_eq, pow_one]
      rw [pow_succ] at hb
      nlinarith [Nat.two_pow_pos t]
    obtain ⟨st4, s4, hR5, hI4, hF4, h54⟩ :=
      ih (n + 1) (innerFold L n 0 a (c, v)).1 ((innerFold L n 0 a (c, v)).2 <<< 1) s2
        (Function.update (Function.update st2 5
          (PoisonOr.value (BitVec.ofNat 32 (n + 1)) : LLVM.IntW 32)) 6
          (PoisonOr.value (BitVec.ofNat 32 ((innerFold L n 0 a (c, v)).2 <<< 1)) : LLVM.IntW 32))
        (by omega) (by omega) hb' hI2 ((hF2.update (by omega) _).update (by omega) _)
        (by rw [Function.update_of_ne (by omega), Function.update_self])
        (by rw [Function.update_self])
    refine ⟨st4, s4, hR1.trans env (hR2.trans env (hR3.trans env (hR4.trans env hR5))), ?_, hF4,
      h54⟩
    rw [outerFold_succ]; exact hI4

end

end Bzip2LeanMLIR.Fn.BZ2_hbAssignCodes
