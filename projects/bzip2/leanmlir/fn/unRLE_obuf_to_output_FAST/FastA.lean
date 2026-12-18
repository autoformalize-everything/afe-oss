import unRLE_obuf_to_output_FAST.Loads

/-!
# `unRLE_obuf_to_output_FAST`: the plain loop's slots, and its nodes 41 to 46

The plain loop (`bzlib.c:589-680`, nodes 40 to 66) keeps its variables in slots: the phis of
`bb489` (the top of `while (True)`, node 41), `bb492` (the inner loop writing the run, node 42),
`bb511` (`s_state_out_len_eq_one`, node 45), `bb525` (after the run, node 47) and `bb615`
(`return_notr`, node 64). `P41` … `P64` say which slots hold which of the Oracle's registers
(`Output.Regs`): `c_tPos`, `cs_next_out` (as the output pointer `outp c (r.out.size)`), `c_k0`,
`c_nblock_used`, `c_state_out_len`, `c_state_out_ch`, `c_calculatedBlockCRC` and
`cs_avail_out`. `FK` holds the slots node 40 sets once: `s` (0), `s_save_nblockPP` (44),
`ro_blockSize100k` (45), `c_tt` (46), `avail_out_INIT` (58), and the CRC table's address (62).

Each step lemma `eN` reduces `Ends env N st s Q` to the `Ends` of the node(s) it goes to, for
every state with the slots it writes (`Keeps`).

Nodes here: 41 `bb489` (`if (c_state_out_len > 0)`, `bzlib.c:611`), 42 `bb492`
(`if (cs_avail_out == 0) goto return_notr`, `bzlib.c:613`), 43 `bb495`
(`if (c_state_out_len == 1) break`, `bzlib.c:614`), 44 `bb498` (one byte of the run,
`bzlib.c:615-619`), 45 `bb511` (`bzlib.c:623-625`), 46 `bb514` (the run's last byte,
`bzlib.c:626-629`).
-/

namespace Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST

open LeanMLIR Bzip2LeanMLIR.CFG
open Bzip2.Oracle.Stream.Decompress.Output (Regs)

set_option linter.unusedSimpArgs false

/-- The plain loop's constants (`bzlib.c:592-605`). -/
structure FK (c : Ctx) (st : St) : Prop where
  s0 : st 0 = PoisonOr.value c.ps
  nb1 : st 44 = PoisonOr.value (BitVec.ofNat 32 (c.nb + 1))
  bs : st 45 = PoisonOr.value (BitVec.ofNat 32 c.bs)
  tt : st 46 = PoisonOr.value c.pt
  av : st 58 = PoisonOr.value (BitVec.ofNat 32 c.av)
  tbl : st 62 = PoisonOr.value c.pc

theorem FK.keep {c : Ctx} {st st' : St} {l : List Nat} (h : FK c st) (hk : Keeps st st' l)
    (hl : 0 ∉ l ∧ 44 ∉ l ∧ 45 ∉ l ∧ 46 ∉ l ∧ 58 ∉ l ∧ 62 ∉ l) : FK c st' :=
  ⟨(hk.get hl.1).trans h.s0, (hk.get hl.2.1).trans h.nb1, (hk.get hl.2.2.1).trans h.bs,
    (hk.get hl.2.2.2.1).trans h.tt, (hk.get hl.2.2.2.2.1).trans h.av,
    (hk.get hl.2.2.2.2.2).trans h.tbl⟩

/-- `bb489`'s phis (node 41): the registers at the top of `while (True)`. -/
structure P41 (c : Ctx) (st : St) (r : Regs) : Prop where
  tp : st 1 = PoisonOr.value (BitVec.ofNat 32 r.walk.tPos)
  nx : st 2 = PoisonOr.value (outp c r.out.size)
  k0 : st 3 = PoisonOr.value (BitVec.ofNat 32 r.k0.toNat)
  us : st 4 = PoisonOr.value (BitVec.ofNat 32 r.walk.used)
  len : st 5 = PoisonOr.value (BitVec.ofNat 32 r.len)
  ch : st 6 = PoisonOr.value r.ch.toBitVec
  cr : st 7 = PoisonOr.value r.crc.toBitVec
  av : st 8 = PoisonOr.value (BitVec.ofNat 32 r.avail)

/-- `bb492`'s phis (node 42), and the registers the inner loop does not change (`bb489`'s). -/
structure P42 (c : Ctx) (st : St) (r : Regs) : Prop where
  nx : st 9 = PoisonOr.value (outp c r.out.size)
  len : st 10 = PoisonOr.value (BitVec.ofNat 32 r.len)
  cr : st 11 = PoisonOr.value r.crc.toBitVec
  av : st 12 = PoisonOr.value (BitVec.ofNat 32 r.avail)
  tp : st 1 = PoisonOr.value (BitVec.ofNat 32 r.walk.tPos)
  k0 : st 3 = PoisonOr.value (BitVec.ofNat 32 r.k0.toNat)
  us : st 4 = PoisonOr.value (BitVec.ofNat 32 r.walk.used)
  ch : st 6 = PoisonOr.value r.ch.toBitVec

/-- `bb511`'s phis (node 45, `s_state_out_len_eq_one`). The length is not a phi here: it is
not read again before it is set. -/
structure P45 (c : Ctx) (st : St) (r : Regs) : Prop where
  tp : st 13 = PoisonOr.value (BitVec.ofNat 32 r.walk.tPos)
  nx : st 14 = PoisonOr.value (outp c r.out.size)
  k0 : st 15 = PoisonOr.value (BitVec.ofNat 32 r.k0.toNat)
  us : st 16 = PoisonOr.value (BitVec.ofNat 32 r.walk.used)
  ch : st 17 = PoisonOr.value r.ch.toBitVec
  cr : st 18 = PoisonOr.value r.crc.toBitVec
  av : st 19 = PoisonOr.value (BitVec.ofNat 32 r.avail)

/-- `bb525`'s phis (node 47, after the run is written). -/
structure P47 (c : Ctx) (st : St) (r : Regs) : Prop where
  tp : st 20 = PoisonOr.value (BitVec.ofNat 32 r.walk.tPos)
  nx : st 21 = PoisonOr.value (outp c r.out.size)
  k0 : st 22 = PoisonOr.value (BitVec.ofNat 32 r.k0.toNat)
  us : st 23 = PoisonOr.value (BitVec.ofNat 32 r.walk.used)
  ch : st 24 = PoisonOr.value r.ch.toBitVec
  cr : st 25 = PoisonOr.value r.crc.toBitVec
  av : st 26 = PoisonOr.value (BitVec.ofNat 32 r.avail)

/-- `bb615`'s phis (node 64, `return_notr`). -/
structure P64 (c : Ctx) (st : St) (r : Regs) : Prop where
  tp : st 27 = PoisonOr.value (BitVec.ofNat 32 r.walk.tPos)
  nx : st 28 = PoisonOr.value (outp c r.out.size)
  k0 : st 29 = PoisonOr.value (BitVec.ofNat 32 r.k0.toNat)
  us : st 30 = PoisonOr.value (BitVec.ofNat 32 r.walk.used)
  len : st 31 = PoisonOr.value (BitVec.ofNat 32 r.len)
  ch : st 32 = PoisonOr.value r.ch.toBitVec
  cr : st 33 = PoisonOr.value r.crc.toBitVec
  av : st 34 = PoisonOr.value (BitVec.ofNat 32 r.avail)

theorem ofBool_true_xor : BitVec.ofBool true ^^^ BitVec.ofInt 1 1 = BitVec.ofBool false := by
  decide
theorem ofBool_false_xor : BitVec.ofBool false ^^^ BitVec.ofInt 1 1 = BitVec.ofBool true := by
  decide
theorem ofBool_true_eq : (BitVec.ofBool true = 1#1) = True := eq_true (by decide)
theorem ofBool_false_eq : (BitVec.ofBool false = 1#1) = False := eq_false (by decide)

/-- Comparisons of 32-bit values of natural numbers, in the two forms the nodes use: the `Prop`
of an `if` and the `Bool` of a `select`'s condition. -/
theorem eq32 (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a = BitVec.ofNat 32 b) = (a = b) := propext (eq_ofNat32 a b ha hb)
theorem beq32 (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a == BitVec.ofNat 32 b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 32 a ≠ BitVec.ofNat 32 b := fun e => h ((eq_ofNat32 a b ha hb).1 e)
    simp [h, this]
theorem eq32_lit (a : Nat) (k : Nat) (ha : a < 2 ^ 32) (hk : k < 2 ^ 31) :
    (BitVec.ofNat 32 a = BitVec.ofInt 32 (k : Int)) = (a = k) := by
  rw [ofInt32_lit k hk]; exact eq32 a k ha (by omega)
theorem beq32_lit (a : Nat) (k : Nat) (ha : a < 2 ^ 32) (hk : k < 2 ^ 31) :
    (BitVec.ofNat 32 a == BitVec.ofInt 32 (k : Int)) = decide (a = k) := by
  rw [ofInt32_lit k hk]; exact beq32 a k ha (by omega)
theorem eq32_0 (a : Nat) (ha : a < 2 ^ 32) : (BitVec.ofNat 32 a = BitVec.ofInt 32 0) = (a = 0) :=
  eq32_lit a 0 ha (by omega)
theorem beq32_0 (a : Nat) (ha : a < 2 ^ 32) :
    (BitVec.ofNat 32 a == BitVec.ofInt 32 0) = decide (a = 0) := beq32_lit a 0 ha (by omega)
theorem eq32_1 (a : Nat) (ha : a < 2 ^ 32) : (BitVec.ofNat 32 a = BitVec.ofInt 32 1) = (a = 1) :=
  eq32_lit a 1 ha (by omega)
theorem beq32_1 (a : Nat) (ha : a < 2 ^ 32) :
    (BitVec.ofNat 32 a == BitVec.ofInt 32 1) = decide (a = 1) := beq32_lit a 1 ha (by omega)

/-- Resolve a branch: rewrite the condition with `hs` (comparison lemmas and the case's fact),
then the `if`s, the `select`s and the node number. -/
syntax "un_br " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| un_br [$hs,*]) => `(tactic|
    simp only [$hs,*, ↓reduceIte, decide_true, decide_false, ite_true, ite_false, decide_eq_true_eq,
      decide_eq_false_iff_not, Bool.true_eq_false, Bool.false_eq_true, not_true_eq_false,
      not_false_eq_true, ofBool_true_xor, ofBool_false_xor, ofBool_true_eq, ofBool_false_eq,
      selectPtr_true, selectPtr_false, BitVec.toNat_ofInt, Int.reducePow, Int.reduceMod,
      Int.reduceToNat, Nat.cast_ofNat])

/-- The registers after writing one byte of the run (`Regs.write 1`). -/
theorem Regs.write_one (r : Regs) :
    r.write 1 = { r with
      out := r.out.push r.ch
      crc := Bzip2.Oracle.Crc.updateByte r.crc r.ch
      len := r.len - 1
      avail := r.avail - 1 } := rfl

section
variable {env : Env} {c : Ctx} {rb : BitVec 8} {s0 s : GlobalState} {f : Fl} {st : St}
  {Q : Ret → GlobalState → Prop} {r : Regs}

/-- Node 41, `bb489`: `if (c_state_out_len > 0)` (`bzlib.c:611`). -/
theorem e41 (hF : FK c st) (hP : P41 c st r) (hlen : r.len < 2 ^ 31)
    (k42 : 0 < r.len → ∀ st', FK c st' → P42 c st' r → Ends env 42 st' s Q)
    (k47 : r.len = 0 → ∀ st', FK c st' → P47 c st' r → Ends env 47 st' s Q) :
    Ends env 41 st s Q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hP
  un_step 41 [h5, h2, h7, h8, h1, h3, h4, h6]
  by_cases h : 0 < r.len
  · un_br [slt0_ofNat32 _ hlen, eq_true h]
    refine k42 h _ (hF.keep (keeps_write _ _ _) (by decide)) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      un_slot <;> first | rfl | assumption
  · have h0 : r.len = 0 := by omega
    un_br [slt0_ofNat32 _ hlen, eq_false h]
    refine k47 h0 _ (hF.keep (keeps_write _ _ _) (by decide)) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      un_slot <;> first | rfl | assumption

/-- Node 42, `bb492`: `if (cs_avail_out == 0) goto return_notr` (`bzlib.c:613`). -/
theorem e42 (hF : FK c st) (hP : P42 c st r) (hav : r.avail < 2 ^ 32)
    (k64 : r.avail = 0 → ∀ st', FK c st' → P64 c st' r → Ends env 64 st' s Q)
    (k43 : r.avail ≠ 0 → ∀ st', FK c st' → P42 c st' r → Ends env 43 st' s Q) :
    Ends env 42 st s Q := by
  obtain ⟨h9, h10, h11, h12, h1, h3, h4, h6⟩ := hP
  un_step 42 [h12, h1, h9, h3, h4, h10, h6, h11]
  by_cases h : r.avail = 0
  · un_br [eq32_0 _ hav, beq32_0 _ hav, eq_true h]
    refine k64 h _ (hF.keep (keeps_write _ _ _) (by decide)) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      un_slot <;> first | rfl | assumption
  · un_br [eq32_0 _ hav, beq32_0 _ hav, eq_false h]
    refine k43 h _ (hF.keep (keeps_write _ _ _) (by decide)) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      un_slot <;> first | rfl | assumption

/-- Node 43, `bb495`: `if (c_state_out_len == 1) break` (`bzlib.c:614`). -/
theorem e43 (hF : FK c st) (hP : P42 c st r) (hlen : r.len < 2 ^ 31)
    (k45 : r.len = 1 → ∀ st', FK c st' → P45 c st' r → Ends env 45 st' s Q)
    (k44 : r.len ≠ 1 → ∀ st', FK c st' → P42 c st' r → Ends env 44 st' s Q) :
    Ends env 43 st s Q := by
  obtain ⟨h9, h10, h11, h12, h1, h3, h4, h6⟩ := hP
  un_step 43 [h10, h1, h9, h3, h4, h6, h11, h12]
  by_cases h : r.len = 1
  · un_br [eq32_1 r.len (by omega), beq32_1 r.len (by omega), eq_true h]
    refine k45 h _ (hF.keep (keeps_write _ _ _) (by decide)) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      un_slot <;> first | rfl | assumption
  · un_br [eq32_1 r.len (by omega), beq32_1 r.len (by omega), eq_false h]
    refine k44 h _ (hF.keep (keeps_write _ _ _) (by decide)) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      un_slot <;> first | rfl | assumption

/-- The pointer one byte on (`cs_next_out++`, `getelementptr i8, ptr, 1`). -/
theorem outp_succ' {c : Ctx} (n : Nat) :
    ({ id := (outp c n).id, offset := (outp c n).offset + BitVec.ofInt 64 1 } : Pointer) =
      outp c (n + 1) := by
  have := outp_succ (c := c) n
  rw [ptradd_val] at this
  exact PoisonOr.value_inj.mp this

/-- Node 44, `bb498`: one byte of the run, `*cs_next_out = c_state_out_ch;
BZ_UPDATE_CRC(…); c_state_out_len--; cs_next_out++; cs_avail_out--` (`bzlib.c:615-619`). -/
theorem e44 {f0 : Fl} (hc : c.Ok) (hF : FK c st) (hP : P42 c st r)
    (hM : M c rb s0 s { f0 with out := r.out }) (hroom : r.out.size + r.avail ≤ c.av)
    (hav : 0 < r.avail) (hlen : 1 < r.len) (hlen' : r.len < 2 ^ 31) (hav' : r.avail < 2 ^ 32)
    (k : ∀ st' s', FK c st' → P42 c st' (r.write 1) →
      M c rb s0 s' { f0 with out := (r.write 1).out } → Ends env 42 st' s' Q) :
    Ends env 44 st s Q := by
  obtain ⟨h9, h10, h11, h12, h1, h3, h4, h6⟩ := hP
  have hn : r.out.size < c.av := by omega
  have hM' := hM.wr_out hc r.ch hn
  un_step 44 [h6, h9, h11, hF.tbl, h10, h12]
  simp only [stO hc hM.k _ hn, PoisonOr.value_bind, ge32_24, ite_false, 
    ld_crc hc hM'.k r.crc r.ch, ge32_8, crc_bits, saddOverflow_m1 r.len (by omega) hlen',
    sub_one32 r.len (by omega) (by omega), sub_one32 r.avail (by omega) (by omega), outp_succ',
    outp_succ,
    Bool.false_eq_true, ↓reduceIte]
  un_br [ite_true]
  refine k _ _ (hF.keep (keeps_write _ _ _) (by decide)) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ hM' <;>
    un_slot <;> simp only [Regs.write_one, ByteArray.size_push] <;> first | rfl | assumption

/-- Node 45, `bb511` (`s_state_out_len_eq_one`): `if (cs_avail_out == 0)
{ c_state_out_len = 1; goto return_notr; }` (`bzlib.c:623-625`). -/
theorem e45 (hF : FK c st) (hP : P45 c st r) (hav : r.avail < 2 ^ 32)
    (k64 : r.avail = 0 → ∀ st', FK c st' → P64 c st' { r with len := 1 } → Ends env 64 st' s Q)
    (k46 : r.avail ≠ 0 → ∀ st', FK c st' → P45 c st' r → Ends env 46 st' s Q) :
    Ends env 45 st s Q := by
  obtain ⟨h13, h14, h15, h16, h17, h18, h19⟩ := hP
  un_step 45 [h19, h13, h14, h15, h16, h17, h18]
  by_cases h : r.avail = 0
  · un_br [eq32_0 _ hav, beq32_0 _ hav, eq_true h]
    refine k64 h _ (hF.keep (keeps_write _ _ _) (by decide)) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      un_slot <;> first | rfl | assumption
  · un_br [eq32_0 _ hav, beq32_0 _ hav, eq_false h]
    refine k46 h _ (hF.keep (keeps_write _ _ _) (by decide)) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      un_slot <;> first | rfl | assumption

/-- Node 46, `bb514`: the run's last byte, `*cs_next_out = c_state_out_ch; BZ_UPDATE_CRC(…);
cs_next_out++; cs_avail_out--` (`bzlib.c:626-629`); `c_state_out_len` is not changed. -/
theorem e46 {f0 : Fl} (hc : c.Ok) (hF : FK c st) (hP : P45 c st r)
    (hM : M c rb s0 s { f0 with out := r.out }) (hroom : r.out.size + r.avail ≤ c.av)
    (hav : 0 < r.avail) (hav' : r.avail < 2 ^ 32)
    (k : ∀ st' s', FK c st' →
      P47 c st' { r with out := r.out.push r.ch, crc := Bzip2.Oracle.Crc.updateByte r.crc r.ch, avail := r.avail - 1 } →
      M c rb s0 s' { f0 with out := r.out.push r.ch } → Ends env 47 st' s' Q) :
    Ends env 46 st s Q := by
  obtain ⟨h13, h14, h15, h16, h17, h18, h19⟩ := hP
  have hn : r.out.size < c.av := by omega
  have hM' := hM.wr_out hc r.ch hn
  un_step 46 [h17, h14, h18, hF.tbl, h19, h13, h15, h16]
  simp only [stO hc hM.k _ hn, PoisonOr.value_bind, ge32_24, ite_false, 
    ld_crc hc hM'.k r.crc r.ch, ge32_8, crc_bits, outp_succ', outp_succ, Bool.false_eq_true,
    ↓reduceIte]
  un_br [sub_one32 r.avail (by omega) (by omega)]
  refine k _ _ (hF.keep (keeps_write _ _ _) (by decide)) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ hM' <;>
    un_slot <;> simp only [ByteArray.size_push] <;> first | rfl | assumption

/-- Node 67, `bb652`: the return value's phi. -/
theorem e67 {v : BitVec 8} (h35 : st 35 = PoisonOr.value v)
    (k : ∀ st', st' 61 = PoisonOr.value v → Ends env 68 st' s Q) : Ends env 67 st s Q := by
  un_step 67 [h35]
  exact k _ (by un_slot)

/-- Node 68: `ret`. -/
theorem e68 {v : BitVec 8} (h61 : st 61 = PoisonOr.value v)
    (hQ : Q (.cons (PoisonOr.value v) .nil) s) : Ends env 68 st s Q :=
  Ends.ret (by simp only [pick_cons, pick_nil, h61]; exact hQ)

end

end Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST
