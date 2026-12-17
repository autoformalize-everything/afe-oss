import unRLE_obuf_to_output_FAST.FastA

/-!
# `unRLE_obuf_to_output_FAST`: the plain loop's nodes 47 to 63, a new run

After the run is written (node 47, `bb525`) the plain loop checks the end of the block
(`bzlib.c:632-639`) and reads the next run: up to three bytes equal to `c_k0`, then a count
(`bzlib.c:640-660`). Each read is `BZ_GET_FAST_C` (`bzlib_private.h:451-456`): a bound check of
`c_tPos` against `100000 * ro_blockSize100k` (nodes 49, 53, 57, 61, 62) and the load of
`c_tt[c_tPos]` (nodes 50, 54, 58, 62, 63).

`Ctx.Good` is what keeps the walk inside `tt` and the arithmetic inside 31 bits: the links of `tt`
point into it, `tt` fits in `100000 * blockSize100k` words, `blockSize100k ≤ 9`. Under it, no bound
check fails (`e49`, …), so those lemmas have one way on.

Each lemma takes the slots its node reads, as values, and gives its continuation the slots it
writes and `Keeps` for the others.
-/

namespace Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST

open LeanMLIR Bzip2LeanMLIR.CFG
open Bzip2.Oracle.Stream.Decompress.Output (Regs)

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-- The facts about the block that keep the walk inside `tt` and the counts in 31 bits. -/
structure Ctx.Good (c : Ctx) : Prop where
  /-- `blockSize100k ≤ 9` (`decompress.c:207-209` keeps it in `1..9`). -/
  bs : c.bs ≤ 9
  /-- `tt` has room for the block: `tt` is `blockSize100k * 100000` words (`decompress.c:218`),
  and the Oracle's `tt` is its first `nblock` words. -/
  size : c.tt.size ≤ 100000 * c.bs
  /-- Every link points into `tt` (`decompress.c:566-570` writes links `i < nblock`). -/
  links : ∀ i < c.tt.size, (c.tt[i]! >>> 8).toNat < c.tt.size
  /-- `save_nblock + 3` is below `2 ^ 31` (`nblock ≤ 900000`). -/
  nb : c.nb + 3 < 2 ^ 31
  /-- `avail_out` is an `unsigned int`. -/
  av : c.av < 2 ^ 32

theorem ule32 (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a ≤ᵤ BitVec.ofNat 32 b) = decide (a ≤ b) := by
  simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- The bound check of `BZ_GET_FAST_C` (`bzlib_private.h:453`) does not fire. -/
theorem bound_ok {c : Ctx} (G : c.Good) {t : Nat} (ht : t < c.tt.size) :
    (BitVec.ofInt 32 100000 * BitVec.ofNat 32 c.bs ≤ᵤ BitVec.ofNat 32 t) = false := by
  have := G.size; have := G.bs
  rw [mul_bs _ G.bs, ule32 _ _ (by omega) (by omega)]
  simp only [decide_eq_false_iff_not, Nat.not_le]
  omega

/-- `zext k1 != c_k0`, on bytes. -/
theorem zext_eq (b k : UInt8) :
    (BitVec.zeroExtend 32 b.toBitVec = BitVec.ofNat 32 k.toNat) = (b = k) := by
  rw [zext_byte, eq32 _ _ (by have := b.toNat_lt; omega) (by have := k.toNat_lt; omega)]
  exact propext ⟨fun h => UInt8.toNat_inj.mp h, fun h => by rw [h]⟩

/-- A word of `tt` and the walk's step on it (`BZ_GET_FAST_C`, `bzlib_private.h:454-456`). -/
theorem link_lt {c : Ctx} (G : c.Good) {t : Nat} (ht : t < c.tt.size) :
    (c.tt[t]! >>> 8).toNat < c.tt.size := G.links t ht

section
variable {env : Env} {c : Ctx} {rb : BitVec 8} {s0 s : GlobalState} {f : Fl} {st : St}
  {Q : Ret → GlobalState → Prop} {r : Regs}

/-- Node 47, `bb525`: `if (c_nblock_used > s_save_nblockPP) return True;` (`bzlib.c:633-634`). -/
theorem e47 {u : Nat} (hF : FK c st) (h23 : st 23 = PoisonOr.value (BitVec.ofNat 32 u))
    (hu : u < 2 ^ 31) (hnb : c.nb + 1 < 2 ^ 31)
    (k67 : c.nb + 1 < u → ∀ st', st' 35 = PoisonOr.value (BitVec.ofInt 8 1) →
      Keeps st st' [35] → Ends env 67 st' s Q)
    (k48 : ¬ c.nb + 1 < u → ∀ st', Keeps st st' [35] → Ends env 48 st' s Q) :
    Ends env 47 st s Q := by
  un_step 47 [hF.nb1, h23]
  by_cases h : c.nb + 1 < u
  · un_br [slt_ofNat32 _ _ hnb hu, eq_true h]
    exact k67 h _ (by un_slot) (keeps_write _ _ _)
  · un_br [slt_ofNat32 _ _ hnb hu, eq_false h]
    exact k48 h _ (keeps_write _ _ _)

/-- Node 48, `bb528`: `if (c_nblock_used == s_save_nblockPP) { c_state_out_len = 0;
goto return_notr; }` (`bzlib.c:637-639`). -/
theorem e48 (hF : FK c st) (hP : P47 c st r) (hu : r.walk.used < 2 ^ 31)
    (hnb : c.nb + 1 < 2 ^ 31)
    (k64 : r.walk.used = c.nb + 1 → ∀ st', FK c st' → P64 c st' { r with len := 0 } →
      Ends env 64 st' s Q)
    (k49 : r.walk.used ≠ c.nb + 1 → ∀ st', Keeps st st' [27, 28, 29, 30, 31, 32, 33, 34] →
      Ends env 49 st' s Q) :
    Ends env 48 st s Q := by
  obtain ⟨h20, h21, h22, h23, h24, h25, h26⟩ := hP
  un_step 48 [hF.nb1, h23, h20, h21, h22, h24, h25, h26]
  by_cases h : r.walk.used = c.nb + 1
  · un_br [eq32 r.walk.used (c.nb + 1) (by omega) (by omega),
      beq32 r.walk.used (c.nb + 1) (by omega) (by omega), eq_true h]
    refine k64 h _ (hF.keep (keeps_write _ _ _) (by decide)) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      un_slot <;> first | rfl | assumption
  · un_br [eq32 r.walk.used (c.nb + 1) (by omega) (by omega),
      beq32 r.walk.used (c.nb + 1) (by omega) (by omega), eq_false h]
    exact k49 h _ (keeps_write _ _ _)

/-- Node 49, `bb531`: `c_state_out_ch = c_k0;` and the bound check of `BZ_GET_FAST_C(k1)`
(`bzlib.c:640-641`), which does not fire. -/
theorem e49 {t : Nat} {k : UInt8} (G : c.Good) (hF : FK c st)
    (h22 : st 22 = PoisonOr.value (BitVec.ofNat 32 k.toNat))
    (h20 : st 20 = PoisonOr.value (BitVec.ofNat 32 t)) (ht : t < c.tt.size)
    (k50 : ∀ st', st' 60 = PoisonOr.value k.toBitVec → Keeps st st' [35, 60] →
      Ends env 50 st' s Q) :
    Ends env 49 st s Q := by
  un_step 49 [h22, hF.bs, h20]
  un_br [bound_ok G ht, trunc_byte]
  exact k50 _ (by un_slot) (keeps_write _ _ _)

/-- The read of `BZ_GET_FAST_C` at `t` (`bzlib_private.h:454-456`): the byte and the link. -/
theorem get_tt {c : Ctx} {rb : BitVec 8} {s0 s : GlobalState} {f : Fl} (hc : c.Ok)
    (hM : M c rb s0 s f) (G : c.Good) {t : Nat} (ht : t < c.tt.size) :
    (liftM (SLLVM.load (SLLVM.ptradd (PoisonOr.value c.pt)
      (PoisonOr.value (BitVec.zeroExtend 64 (BitVec.ofNat 32 t) * BitVec.ofInt 64 4))) 32) :
      EffectM (LLVM.IntW 32)) s = .value (.value (c.tt[t]!).toBitVec, s) :=
  ld_tt hc hM.k t ht (by have := G.size; have := G.bs; omega)

/-- Node 50, `bb536`: `c_tPos = c_tt[c_tPos]; k1 = (UChar)(c_tPos & 0xff); c_tPos >>= 8;
c_nblock_used++; if (k1 != c_k0)` (`bzlib.c:641-642`). -/
theorem e50 {t u : Nat} {k : UInt8} (hc : c.Ok) (hM : M c rb s0 s f) (G : c.Good) (hF : FK c st)
    (h20 : st 20 = PoisonOr.value (BitVec.ofNat 32 t))
    (h23 : st 23 = PoisonOr.value (BitVec.ofNat 32 u))
    (h22 : st 22 = PoisonOr.value (BitVec.ofNat 32 k.toNat)) (ht : t < c.tt.size)
    (hu : u + 1 < 2 ^ 31)
    (k51 : (c.tt[t]! &&& 0xff).toUInt8 ≠ k → ∀ st',
      st' 47 = PoisonOr.value (c.tt[t]! &&& 0xff).toUInt8.toBitVec →
      st' 49 = PoisonOr.value (BitVec.ofNat 32 (c.tt[t]! >>> 8).toNat) →
      st' 48 = PoisonOr.value (BitVec.ofNat 32 (u + 1)) → Keeps st st' [47, 49, 48] →
      Ends env 51 st' s Q)
    (k52 : (c.tt[t]! &&& 0xff).toUInt8 = k → ∀ st',
      st' 47 = PoisonOr.value (c.tt[t]! &&& 0xff).toUInt8.toBitVec →
      st' 49 = PoisonOr.value (BitVec.ofNat 32 (c.tt[t]! >>> 8).toNat) →
      st' 48 = PoisonOr.value (BitVec.ofNat 32 (u + 1)) → Keeps st st' [47, 49, 48] →
      Ends env 52 st' s Q) :
    Ends env 50 st s Q := by
  un_step 50 [h20, hF.tt, h23, h22]
  simp only [get_tt hc hM G ht, PoisonOr.value_bind, low_byte, ge32_8, link_bits,
    saddOverflow_one u hu, add_one32, Bool.false_eq_true, ↓reduceIte]
  by_cases h : (c.tt[t]! &&& 0xff).toUInt8 = k
  · un_br [zext_eq, eq_true h]
    exact k52 h _ (by un_slot) (by un_slot) (by un_slot) (keeps_write _ _ _)
  · un_br [zext_eq, eq_false h]
    exact k51 h _ (by un_slot) (by un_slot) (by un_slot) (keeps_write _ _ _)

theorem i32_2 : BitVec.ofInt 32 2 = BitVec.ofNat 32 2 := by decide
theorem i32_3 : BitVec.ofInt 32 3 = BitVec.ofNat 32 3 := by decide

/-- Node 51, `bb546`: `c_k0 = k1; goto s_state_out_len_eq_one;` (`bzlib.c:643`). -/
theorem e51 {r' : Regs} (hF : FK c st)
    (h47 : st 47 = PoisonOr.value r'.k0.toBitVec)
    (h49 : st 49 = PoisonOr.value (BitVec.ofNat 32 r'.walk.tPos))
    (h21 : st 21 = PoisonOr.value (outp c r'.out.size))
    (h48 : st 48 = PoisonOr.value (BitVec.ofNat 32 r'.walk.used))
    (h60 : st 60 = PoisonOr.value r'.ch.toBitVec)
    (h25 : st 25 = PoisonOr.value r'.crc.toBitVec)
    (h26 : st 26 = PoisonOr.value (BitVec.ofNat 32 r'.avail))
    (k : ∀ st', FK c st' → P45 c st' r' → Ends env 45 st' s Q) :
    Ends env 51 st s Q := by
  un_step 51 [h47, h49, h21, h48, h60, h25, h26]
  un_br [zext_byte]
  refine k _ (hF.keep (keeps_write _ _ _) (by decide)) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    un_slot <;> first | rfl | assumption

/-- Node 52, `bb548`: `if (c_nblock_used == s_save_nblockPP) goto s_state_out_len_eq_one;`
(`bzlib.c:645-646`). -/
theorem e52 {r' : Regs} (hF : FK c st) (hu : r'.walk.used < 2 ^ 31) (hnb : c.nb + 1 < 2 ^ 31)
    (h48 : st 48 = PoisonOr.value (BitVec.ofNat 32 r'.walk.used))
    (h49 : st 49 = PoisonOr.value (BitVec.ofNat 32 r'.walk.tPos))
    (h21 : st 21 = PoisonOr.value (outp c r'.out.size))
    (h22 : st 22 = PoisonOr.value (BitVec.ofNat 32 r'.k0.toNat))
    (h60 : st 60 = PoisonOr.value r'.ch.toBitVec)
    (h25 : st 25 = PoisonOr.value r'.crc.toBitVec)
    (h26 : st 26 = PoisonOr.value (BitVec.ofNat 32 r'.avail))
    (k45 : r'.walk.used = c.nb + 1 → ∀ st', FK c st' → P45 c st' r' → Ends env 45 st' s Q)
    (k53 : r'.walk.used ≠ c.nb + 1 → ∀ st', Keeps st st' [13, 14, 15, 16, 17, 18, 19] →
      Ends env 53 st' s Q) :
    Ends env 52 st s Q := by
  un_step 52 [hF.nb1, h48, h49, h21, h22, h60, h25, h26]
  by_cases h : r'.walk.used = c.nb + 1
  · un_br [eq32 r'.walk.used (c.nb + 1) (by omega) (by omega),
      beq32 r'.walk.used (c.nb + 1) (by omega) (by omega), eq_true h]
    refine k45 h _ (hF.keep (keeps_write _ _ _) (by decide)) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      un_slot <;> first | rfl | assumption
  · un_br [eq32 r'.walk.used (c.nb + 1) (by omega) (by omega),
      beq32 r'.walk.used (c.nb + 1) (by omega) (by omega), eq_false h]
    exact k53 h _ (keeps_write _ _ _)

/-- Node 53, `bb551`: the bound check of `BZ_GET_FAST_C(k1)` (`bzlib.c:648`), which does not
fire. -/
theorem e53 {t : Nat} (G : c.Good) (hF : FK c st)
    (h49 : st 49 = PoisonOr.value (BitVec.ofNat 32 t)) (ht : t < c.tt.size)
    (k : ∀ st', Keeps st st' [35] → Ends env 54 st' s Q) :
    Ends env 53 st s Q := by
  un_step 53 [hF.bs, h49]
  un_br [bound_ok G ht]
  exact k _ (keeps_write _ _ _)

/-- Node 54, `bb555`: `BZ_GET_FAST_C(k1); c_nblock_used++;
if (c_nblock_used == s_save_nblockPP) continue;` (`bzlib.c:648-649`). -/
theorem e54 {t u : Nat} {r' : Regs} (hc : c.Ok) (hM : M c rb s0 s f) (G : c.Good)
    (hF : FK c st) (h49 : st 49 = PoisonOr.value (BitVec.ofNat 32 t))
    (h48 : st 48 = PoisonOr.value (BitVec.ofNat 32 u)) (ht : t < c.tt.size)
    (hu : u + 1 < 2 ^ 31) (hnb : c.nb + 1 < 2 ^ 31)
    (h21 : st 21 = PoisonOr.value (outp c r'.out.size))
    (h22 : st 22 = PoisonOr.value (BitVec.ofNat 32 r'.k0.toNat))
    (h60 : st 60 = PoisonOr.value r'.ch.toBitVec)
    (h25 : st 25 = PoisonOr.value r'.crc.toBitVec)
    (h26 : st 26 = PoisonOr.value (BitVec.ofNat 32 r'.avail))
    (htp : r'.walk.tPos = (c.tt[t]! >>> 8).toNat) (hus : r'.walk.used = u + 1)
    (hl : r'.len = 2)
    (k41 : u + 1 = c.nb + 1 → ∀ st', FK c st' → P41 c st' r' → Ends env 41 st' s Q)
    (k55 : u + 1 ≠ c.nb + 1 → ∀ st',
      st' 51 = PoisonOr.value (c.tt[t]! &&& 0xff).toUInt8.toBitVec →
      st' 52 = PoisonOr.value (BitVec.ofNat 32 (c.tt[t]! >>> 8).toNat) →
      st' 50 = PoisonOr.value (BitVec.ofNat 32 (u + 1)) →
      Keeps st st' [1, 2, 3, 4, 5, 6, 7, 8, 51, 52, 50] → Ends env 55 st' s Q) :
    Ends env 54 st s Q := by
  un_step 54 [h49, hF.tt, h48, hF.nb1, h21, h22, h60, h25, h26]
  simp only [get_tt hc hM G ht, PoisonOr.value_bind, low_byte, ge32_8, link_bits,
    saddOverflow_one u hu, add_one32, Bool.false_eq_true, ↓reduceIte]
  by_cases h : u + 1 = c.nb + 1
  · un_br [eq32 (u + 1) (c.nb + 1) (by omega) (by omega),
      beq32 (u + 1) (c.nb + 1) (by omega) (by omega), eq_true h]
    refine k41 h _ (hF.keep (keeps_write _ _ _) (by decide)) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      un_slot <;> simp only [htp, hus, hl, i32_2] <;> first | rfl | assumption
  · un_br [eq32 (u + 1) (c.nb + 1) (by omega) (by omega),
      beq32 (u + 1) (c.nb + 1) (by omega) (by omega), eq_false h]
    exact k55 h _ (by un_slot) (by un_slot) (by un_slot) (keeps_write _ _ _)

/-- Node 55, `bb565`: `if (k1 != c_k0) { c_k0 = k1; continue; };` (`bzlib.c:650`). -/
theorem e55 {b k : UInt8} (h51 : st 51 = PoisonOr.value b.toBitVec)
    (h22 : st 22 = PoisonOr.value (BitVec.ofNat 32 k.toNat))
    (k56 : b ≠ k → Ends env 56 st s Q) (k57 : b = k → Ends env 57 st s Q) :
    Ends env 55 st s Q := by
  un_step 55 [h51, h22]
  by_cases h : b = k
  · un_br [zext_eq, eq_true h, write_nil]
    exact k57 h
  · un_br [zext_eq, eq_false h, write_nil]
    exact k56 h

/-- Node 56, `bb568`: `c_k0 = k1; continue;` with `c_state_out_len = 2` (`bzlib.c:650`). -/
theorem e56 {r' : Regs} (hF : FK c st)
    (h51 : st 51 = PoisonOr.value r'.k0.toBitVec)
    (h52 : st 52 = PoisonOr.value (BitVec.ofNat 32 r'.walk.tPos))
    (h21 : st 21 = PoisonOr.value (outp c r'.out.size))
    (h50 : st 50 = PoisonOr.value (BitVec.ofNat 32 r'.walk.used))
    (h60 : st 60 = PoisonOr.value r'.ch.toBitVec)
    (h25 : st 25 = PoisonOr.value r'.crc.toBitVec)
    (h26 : st 26 = PoisonOr.value (BitVec.ofNat 32 r'.avail)) (hl : r'.len = 2)
    (k : ∀ st', FK c st' → P41 c st' r' → Ends env 41 st' s Q) :
    Ends env 56 st s Q := by
  un_step 56 [h51, h52, h21, h50, h60, h25, h26]
  un_br [zext_byte]
  refine k _ (hF.keep (keeps_write _ _ _) (by decide)) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    un_slot <;> (try simp only [hl, i32_2]) <;> first | rfl | assumption

/-- Node 57, `bb570`: the bound check of `BZ_GET_FAST_C(k1)` (`bzlib.c:652`). -/
theorem e57 {t : Nat} (G : c.Good) (hF : FK c st)
    (h52 : st 52 = PoisonOr.value (BitVec.ofNat 32 t)) (ht : t < c.tt.size)
    (k : ∀ st', Keeps st st' [35] → Ends env 58 st' s Q) :
    Ends env 57 st s Q := by
  un_step 57 [hF.bs, h52]
  un_br [bound_ok G ht]
  exact k _ (keeps_write _ _ _)

/-- Node 58, `bb574`: `BZ_GET_FAST_C(k1); c_nblock_used++;
if (c_nblock_used == s_save_nblockPP) continue;` (`bzlib.c:652-653`). -/
theorem e58 {t u : Nat} {r' : Regs} (hc : c.Ok) (hM : M c rb s0 s f) (G : c.Good)
    (hF : FK c st) (h52 : st 52 = PoisonOr.value (BitVec.ofNat 32 t))
    (h50 : st 50 = PoisonOr.value (BitVec.ofNat 32 u)) (ht : t < c.tt.size)
    (hu : u + 1 < 2 ^ 31) (hnb : c.nb + 1 < 2 ^ 31)
    (h21 : st 21 = PoisonOr.value (outp c r'.out.size))
    (h22 : st 22 = PoisonOr.value (BitVec.ofNat 32 r'.k0.toNat))
    (h60 : st 60 = PoisonOr.value r'.ch.toBitVec)
    (h25 : st 25 = PoisonOr.value r'.crc.toBitVec)
    (h26 : st 26 = PoisonOr.value (BitVec.ofNat 32 r'.avail))
    (htp : r'.walk.tPos = (c.tt[t]! >>> 8).toNat) (hus : r'.walk.used = u + 1)
    (hl : r'.len = 3)
    (k41 : u + 1 = c.nb + 1 → ∀ st', FK c st' → P41 c st' r' → Ends env 41 st' s Q)
    (k59 : u + 1 ≠ c.nb + 1 → ∀ st',
      st' 54 = PoisonOr.value (c.tt[t]! &&& 0xff).toUInt8.toBitVec →
      st' 55 = PoisonOr.value (BitVec.ofNat 32 (c.tt[t]! >>> 8).toNat) →
      st' 53 = PoisonOr.value (BitVec.ofNat 32 (u + 1)) →
      Keeps st st' [1, 2, 3, 4, 5, 6, 7, 8, 54, 55, 53] → Ends env 59 st' s Q) :
    Ends env 58 st s Q := by
  un_step 58 [h52, hF.tt, h50, hF.nb1, h21, h22, h60, h25, h26]
  simp only [get_tt hc hM G ht, PoisonOr.value_bind, low_byte, ge32_8, link_bits,
    saddOverflow_one u hu, add_one32, Bool.false_eq_true, ↓reduceIte]
  by_cases h : u + 1 = c.nb + 1
  · un_br [eq32 (u + 1) (c.nb + 1) (by omega) (by omega),
      beq32 (u + 1) (c.nb + 1) (by omega) (by omega), eq_true h]
    refine k41 h _ (hF.keep (keeps_write _ _ _) (by decide)) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      un_slot <;> simp only [htp, hus, hl, i32_3] <;> first | rfl | assumption
  · un_br [eq32 (u + 1) (c.nb + 1) (by omega) (by omega),
      beq32 (u + 1) (c.nb + 1) (by omega) (by omega), eq_false h]
    exact k59 h _ (by un_slot) (by un_slot) (by un_slot) (keeps_write _ _ _)

/-- Node 59, `bb584`: `if (k1 != c_k0) { c_k0 = k1; continue; };` (`bzlib.c:654`). -/
theorem e59 {b k : UInt8} (h54 : st 54 = PoisonOr.value b.toBitVec)
    (h22 : st 22 = PoisonOr.value (BitVec.ofNat 32 k.toNat))
    (k60 : b ≠ k → Ends env 60 st s Q) (k61 : b = k → Ends env 61 st s Q) :
    Ends env 59 st s Q := by
  un_step 59 [h54, h22]
  by_cases h : b = k
  · un_br [zext_eq, eq_true h, write_nil]
    exact k61 h
  · un_br [zext_eq, eq_false h, write_nil]
    exact k60 h

/-- Node 60, `bb587`: `c_k0 = k1; continue;` with `c_state_out_len = 3` (`bzlib.c:654`). -/
theorem e60 {r' : Regs} (hF : FK c st)
    (h54 : st 54 = PoisonOr.value r'.k0.toBitVec)
    (h55 : st 55 = PoisonOr.value (BitVec.ofNat 32 r'.walk.tPos))
    (h21 : st 21 = PoisonOr.value (outp c r'.out.size))
    (h53 : st 53 = PoisonOr.value (BitVec.ofNat 32 r'.walk.used))
    (h60 : st 60 = PoisonOr.value r'.ch.toBitVec)
    (h25 : st 25 = PoisonOr.value r'.crc.toBitVec)
    (h26 : st 26 = PoisonOr.value (BitVec.ofNat 32 r'.avail)) (hl : r'.len = 3)
    (k : ∀ st', FK c st' → P41 c st' r' → Ends env 41 st' s Q) :
    Ends env 60 st s Q := by
  un_step 60 [h54, h55, h21, h53, h60, h25, h26]
  un_br [zext_byte]
  refine k _ (hF.keep (keeps_write _ _ _) (by decide)) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    un_slot <;> (try simp only [hl, i32_3]) <;> first | rfl | assumption

/-- Node 61, `bb589`: the bound check of `BZ_GET_FAST_C(k1)` (`bzlib.c:656`). -/
theorem e61 {t : Nat} (G : c.Good) (hF : FK c st)
    (h55 : st 55 = PoisonOr.value (BitVec.ofNat 32 t)) (ht : t < c.tt.size)
    (k : ∀ st', Keeps st st' [35] → Ends env 62 st' s Q) :
    Ends env 61 st s Q := by
  un_step 61 [hF.bs, h55]
  un_br [bound_ok G ht]
  exact k _ (keeps_write _ _ _)

/-- Node 62, `bb593`: `BZ_GET_FAST_C(k1); c_nblock_used++; c_state_out_len = ((Int32)k1) + 4;`
and the bound check of `BZ_GET_FAST_C(c_k0)` (`bzlib.c:656-659`). -/
theorem e62 {t u : Nat} (hc : c.Ok) (hM : M c rb s0 s f) (G : c.Good) (hF : FK c st)
    (h55 : st 55 = PoisonOr.value (BitVec.ofNat 32 t))
    (h53 : st 53 = PoisonOr.value (BitVec.ofNat 32 u)) (ht : t < c.tt.size)
    (hu : u + 1 < 2 ^ 31)
    (k : ∀ st', st' 56 = PoisonOr.value (BitVec.ofNat 32 (c.tt[t]! >>> 8).toNat) →
      st' 57 = PoisonOr.value (BitVec.ofNat 32 (u + 1)) →
      st' 59 = PoisonOr.value (BitVec.ofNat 32 ((c.tt[t]! &&& 0xff).toUInt8.toNat + 4)) →
      Keeps st st' [35, 56, 57, 59] → Ends env 63 st' s Q) :
    Ends env 62 st s Q := by
  have hb := (c.tt[t]! &&& 0xff).toUInt8.toNat_lt
  un_step 62 [h55, hF.tt, h53, hF.bs]
  simp only [get_tt hc hM G ht, PoisonOr.value_bind, low_byte, ge32_8, link_bits,
    saddOverflow_one u hu, add_one32, zext_byte,
    saddOverflow_four _ (show (c.tt[t]! &&& 0xff).toUInt8.toNat + 4 < 2 ^ 31 by omega),
    add_four32, Bool.false_eq_true, ↓reduceIte]
  un_br [bound_ok G (G.links t ht)]
  exact k _ (by un_slot) (by un_slot) (by un_slot) (keeps_write _ _ _)

/-- Node 63, `bb606`: `BZ_GET_FAST_C(c_k0); c_nblock_used++;` (`bzlib.c:659-660`), back to the
top of the loop. -/
theorem e63 {t u : Nat} {r' : Regs} (hc : c.Ok) (hM : M c rb s0 s f) (G : c.Good)
    (hF : FK c st) (h56 : st 56 = PoisonOr.value (BitVec.ofNat 32 t))
    (h57 : st 57 = PoisonOr.value (BitVec.ofNat 32 u)) (ht : t < c.tt.size)
    (hu : u + 1 < 2 ^ 31)
    (h21 : st 21 = PoisonOr.value (outp c r'.out.size))
    (h59 : st 59 = PoisonOr.value (BitVec.ofNat 32 r'.len))
    (h60 : st 60 = PoisonOr.value r'.ch.toBitVec)
    (h25 : st 25 = PoisonOr.value r'.crc.toBitVec)
    (h26 : st 26 = PoisonOr.value (BitVec.ofNat 32 r'.avail))
    (htp : r'.walk.tPos = (c.tt[t]! >>> 8).toNat) (hus : r'.walk.used = u + 1)
    (hk0 : r'.k0 = (c.tt[t]! &&& 0xff).toUInt8)
    (k41 : ∀ st', FK c st' → P41 c st' r' → Ends env 41 st' s Q) :
    Ends env 63 st s Q := by
  un_step 63 [h56, hF.tt, h57, h21, h59, h60, h25, h26]
  simp only [get_tt hc hM G ht, PoisonOr.value_bind, low_byte, ge32_8, link_bits,
    saddOverflow_one u hu, add_one32, zext_byte, Bool.false_eq_true, ↓reduceIte]
  un_br [ite_true]
  refine k41 _ (hF.keep (keeps_write _ _ _) (by decide)) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    un_slot <;> (try simp only [htp, hus, hk0]) <;> first | rfl | assumption

end

end Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST
