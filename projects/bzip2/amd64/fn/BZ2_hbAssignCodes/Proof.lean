import Bzip2Amd64.Instructions
import fn.BZ2_hbAssignCodes.Code
import fn.BZ2_hbAssignCodes.Codes

/-!
# `BZ2_hbAssignCodes` (`huffman.c:152-166`) leaves the Oracle's codes

`correct` is the call contract. The machine code is clang's: the outer loop over the
lengths, and the inner loop over the symbols unrolled twice, with one more symbol
after it when `alphaSize` is odd and a direct way there when `alphaSize` is one.

* `element`: one symbol, for any of the three copies of its five instructions;
* `pass`, `advance`, `pairs`: the unrolled loop (0x40-0x6b), by induction on the
  pairs left;
* `inner`: one length, from the test at 0x2a to the latch at 0x20;
* `latch`: `vec <<= 1; n++` (0x20-0x28);
* `outer`: all the lengths, by induction on those left;
* `finish`: POP and RET.
-/

namespace Bzip2Amd64.Fn.BZ2_hbAssignCodes
open X86 X86.User X86.User.Linux X86.Insn Execution Instructions
open Bzip2.Oracle.Compress.Huffman

/-! ## The arguments and arrays on entry -/

/-- `Int32 *code`. -/
def codeBase (e : Entry) : Nat := (e.regs.gpr.get .rdi).toNat
/-- `UChar *length`. -/
def lengthBase (e : Entry) : Nat := (e.regs.gpr.get .rsi).toNat
def stackTop (e : Entry) : Nat := (e.regs.gpr.get .rsp).toNat
/-- `minLen`: the low half of its register. -/
def minLen (e : Entry) : Nat := ((e.regs.gpr.get .rdx).slice 0 32).toNat
def maxLen (e : Entry) : Nat := ((e.regs.gpr.get .rcx).slice 0 32).toNat
def alphaSize (e : Entry) : Nat := ((e.regs.gpr.get .r8).slice 0 32).toNat

/-- The byte the thread reads at a linear address. -/
def byteAt (space : AddressSpace) (m : Contents) (la : Nat) : Byte :=
  (space.lookup .read la).elim 0#8 m.get

/-- `length[0..alphaSize)` on entry. -/
def lengths (e : Entry) : Array Nat :=
  Array.ofFn (n := alphaSize e) fun i => (byteAt e.space e.mem (lengthBase e + i.val)).toNat

/-- An `Int32` holding `v` modulo `2 ^ 32`. -/
def le32 (v : Nat) : List Byte := Bits.toBytes (BitVec.ofNat 32 v)

/-- `Int32 code[]` in memory. -/
def codeBytes (codes : Array Nat) : List Byte := codes.toList.flatMap le32

/-- What a caller of `BZ2_hbAssignCodes` provides. -/
structure Pre (e : Entry) : Prop where
  /-- The three `Int32` arguments are not negative. -/
  minSmall : minLen e < 2 ^ 31
  maxSmall : maxLen e < 2 ^ 31
  sizeSmall : alphaSize e < 2 ^ 31
  /-- Every length is in `[minLen, maxLen]`, so every code is written. -/
  inRange : ∀ i < alphaSize e, minLen e ≤ (lengths e)[i]! ∧ (lengths e)[i]! ≤ maxLen e
  aligned : codeBase e % 4 = 0
  codeLow : codeBase e + 4 * alphaSize e ≤ 2 ^ 47
  lengthLow : lengthBase e + alphaSize e ≤ 2 ^ 47
  codeRead : Mapped e.space e.rights .read (codeBase e) (4 * alphaSize e)
  codeWrite : Mapped e.space e.rights .write (codeBase e) (4 * alphaSize e)
  lengthRead : Mapped e.space e.rights .read (lengthBase e) (alphaSize e)
  /-- Eight bytes of stack below the return address, for the saved RBX. -/
  stackRead : Mapped e.space e.rights .read (stackTop e - 8) 8
  stackWrite : Mapped e.space e.rights .write (stackTop e - 8) 8
  /-- The bytes written have no other linear address. -/
  codeSole : ∀ k < 4 * alphaSize e, Sole e.space (codeBase e + k)
  stackSole : ∀ k < 8, Sole e.space (stackTop e - 8 + k)
  code_lengths : codeBase e + 4 * alphaSize e ≤ lengthBase e ∨
    lengthBase e + alphaSize e ≤ codeBase e
  /-- `code` is apart from the saved RBX and the return address. -/
  code_stack : codeBase e + 4 * alphaSize e ≤ stackTop e - 8 ∨ stackTop e + 8 ≤ codeBase e
  lengths_stack : lengthBase e + alphaSize e ≤ stackTop e - 8 ∨ stackTop e ≤ lengthBase e
  /-- Neither write region overlaps the 136 bytes of the function. -/
  code_text : codeBase e + 4 * alphaSize e ≤ e.regs.rip.toNat ∨
    e.regs.rip.toNat + 136 ≤ codeBase e
  stack_text : e.regs.rip.toNat + 136 ≤ stackTop e - 8 ∨ stackTop e ≤ e.regs.rip.toNat

/-! ## Words -/

private theorem le32_length (v : Nat) : (le32 v).length = 4 := rfl

private theorem le32_ofBytes (b0 b1 b2 b3 : Byte) :
    le32 (Bits.ofBytes 32 [b0, b1, b2, b3]).toNat = [b0, b1, b2, b3] := by
  have h0 : BitVec.toNat b0 < 256 := b0.isLt
  have h1 : BitVec.toNat b1 < 256 := b1.isLt
  have h2 : BitVec.toNat b2 < 256 := b2.isLt
  have h3 : BitVec.toNat b3 < 256 := b3.isLt
  have value : BitVec.toNat (Bits.ofBytes 32 [b0, b1, b2, b3]) = BitVec.toNat b0 +
      256 * (BitVec.toNat b1 + 256 * (BitVec.toNat b2 + 256 * BitVec.toNat b3)) := by
    change (BitVec.toNat b0 + 2 ^ 8 * (BitVec.toNat b1 + 2 ^ 8 * (BitVec.toNat b2 + 2 ^ 8 *
      (BitVec.toNat b3 + 2 ^ 8 * 0)))) % 2 ^ 32 = _
    omega
  generalize Bits.ofBytes 32 [b0, b1, b2, b3] = v at value ⊢
  have again : BitVec.ofNat 32 v.toNat = v := by
    change BitVec.ofNat 32 (BitVec.toNat v) = v
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [le32, again]
  change [Bits.lane v 8 0, Bits.lane v 8 1, Bits.lane v 8 2, Bits.lane v 8 3] = _
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_toNat_eq
    simp only [Bits.lane, Bits.slice, Bits.zext, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, value]
    omega

/-- Consecutive words make an array. -/
private theorem words {space f m la} : ∀ (l : List Nat),
    (∀ i (h : i < l.length), PointsTo space f m .read (la + 4 * i) (le32 l[i])) →
    PointsTo space f m .read la (l.flatMap le32) := by
  intro l
  induction l generalizing la with
  | nil => exact fun _ => .nil
  | cons v l ih =>
    intro held
    rw [List.flatMap_cons]
    refine (held 0 (by simp)).append (ih fun i h => ?_)
    rw [le32_length, show la + 4 + 4 * i = la + 4 * (i + 1) by omega]
    exact held (i + 1) (by simpa using h)

private theorem guardedRead {space f F m la bytes} (h : PointsTo space f m .read la bytes) :
    PointsTo space (guarded f F) m .read la bytes := by
  refine ⟨fun k b found => ?_⟩
  obtain ⟨p, mapped, value, allowed⟩ := h.byte k b found
  exact ⟨p, mapped, value, by simpa [Footprint.allows, guarded] using allowed⟩

private theorem ofNat32_inj {i j : Nat} (hi : i < 2 ^ 32) (hj : j < 2 ^ 32) :
    BitVec.ofNat 32 i = BitVec.ofNat 32 j ↔ i = j := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi,
    Nat.mod_eq_of_lt hj]

private theorem ofNat32_toNat (v : Bits 32) : v = BitVec.ofNat 32 v.toNat := by
  change v = BitVec.ofNat 32 (BitVec.toNat v)
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The low half of a zero extension from 32 bits. -/
private theorem low_zext (v : Bits 32) : (Bits.zext 64 v).slice 0 32 = v := by
  apply BitVec.eq_of_toNat_eq
  have := v.isLt
  simp [Bits.slice, Bits.zext]

private theorem zext_ofNat (n : Nat) (h : n < 2 ^ 32) :
    Bits.zext 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [Bits.zext]
  omega

/-- `alphaSize & 0x7ffffffe`, the symbols the unrolled loop takes. -/
private theorem and_even (n : Nat) (h : n < 2 ^ 31) : n &&& 0x7ffffffe = 2 * (n / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have mask : (0x7ffffffe : Nat) = (2 ^ 30 - 1) <<< 1 := by decide
  rw [Nat.testBit_and, mask, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ i =>
    rw [Nat.testBit_succ (2 * (n / 2)), show 2 * (n / 2) / 2 = n / 2 by omega,
      ← Nat.testBit_succ]
    by_cases big : i < 30
    · simp [big]
    · have : n.testBit (i + 1) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [this]

/-! ## The call -/

private def post : Post :=
  ⟨fun e la => codeBase e ≤ la ∧ la < codeBase e + 4 * alphaSize e,
   fun e _ m => PointsTo e.space e.rights m .read (codeBase e)
     (codeBytes (assignCodes (lengths e) (minLen e) (maxLen e)))⟩

variable {c : Context} {a : IntRegs} {m0 : Contents} {ret_ : U64}

private abbrev entry (c : Context) (a : IntRegs) (m0 : Contents) : Entry :=
  ⟨a, c.k.space, c.f, m0⟩

local notation "E" => entry c a m0
local notation "L" => lengths (entry c a m0)
local notation "na" => alphaSize (entry c a m0)
local notation "mn" => minLen (entry c a m0)
local notation "mx" => maxLen (entry c a m0)
local notation "code" => codeBase (entry c a m0)
local notation "len" => lengthBase (entry c a m0)
local notation "tos" => stackTop (entry c a m0)

/-- The address of the instruction at offset `off`. -/
private abbrev pc (a : IntRegs) (off : Nat) : U64 := BitVec.ofNat 64 (a.rip.toNat + off)

private abbrev Go (c : Context) (a : IntRegs) (m0 : Contents) (ret_ : U64) :=
  Within c (Frame (entry c a m0) 8 post) (Returned (entry c a m0) ret_ post)

private theorem step {N b m} (call : Called c lines a m0 ret_) (pre : Pre E)
    (i : Nat) (hi : i < lines.length) (insn : lines[i].insn ≠ .move .nop)
    (frame : Frame E 8 post m) (ip : b.rip = pc a lines[i].offset)
    (run : ∀ (s : WpEnv) (saved : Regs) (d : Bool), Plain saved.user →
      s.Restarts ⟨saved, m, d⟩ → s.space = c.k.space →
      s.footprint = guarded c.f (Frame E 8 post) →
      s.Computes lines[i].insn
        { b with rip := pc a (lines[i].offset + lines[i].bytes.length) }
        ⟨saved, m, d⟩ (Go c a m0 ret_ N)) :
    Go c a m0 ret_ (N + 1) b m := by
  have inside : ∀ l ∈ lines, l.offset + l.bytes.length ≤ 136 := by decide
  refine Within.step (e := E) ok i hi insn call.loaded rfl ?_ frame ip ?_
  · intro l member k within
    have h := inside l member
    have text := pre.code_text
    have stack := pre.stack_text
    have eight : 8 ≤ tos := by
      have h : (a.gpr.get .rsp).toNat % 16 = 8 := call.aligned
      change 8 ≤ (a.gpr.get .rsp).toNat
      omega
    change ¬(code ≤ a.rip.toNat + l.offset + k ∧
        a.rip.toNat + l.offset + k < code + 4 * na) ∧
      ¬(a.rip.toNat + l.offset + k < tos ∧ tos ≤ a.rip.toNat + l.offset + k + 8)
    change code + 4 * na ≤ a.rip.toNat ∨ a.rip.toNat + 136 ≤ code at text
    change a.rip.toNat + 136 ≤ tos - 8 ∨ tos ≤ a.rip.toNat at stack
    omega
  · intro s saved d plain restarts space foot
    simp only [show ∀ x y, Bits.ofNat 64 (a.rip.toNat + x + y) = pc a (x + y) from
      fun x y => by rw [Nat.add_assoc]]
    exact run s saved d plain restarts space foot

/-! ### Jumps -/

private theorem pc_low (call : Called c lines a m0 ret_) (v : Nat) (hv : v ≤ 135) :
    (pc a v).toNat < 2 ^ 47 := by
  have last : a.rip.toNat + 135 + 1 ≤ 2 ^ 47 :=
    call.loaded.low _ (List.getElem_mem (l := lines) (n := 44) (by decide))
  change (BitVec.ofNat 64 (a.rip.toNat + v)).toNat < 2 ^ 47
  rw [BitVec.toNat_ofNat]
  omega

private theorem pc_add (u v : Nat) (off : U64) (h : BitVec.ofNat 64 u + off = BitVec.ofNat 64 v) :
    pc a u + off = pc a v := by
  rw [pc, BitVec.ofNat_add, BitVec.add_assoc, h, ← BitVec.ofNat_add]

private theorem branch {s : WpEnv} {x Q cond off} {b : IntRegs}
    (call : Called c lines a m0 ret_) (u v : Nat) (ip : b.rip = pc a u)
    (h : BitVec.ofNat 64 u + off = BitVec.ofNat 64 v) (hv : v ≤ 135)
    (taken : cond.holds b.flags = true → Q { b with rip := pc a v } x.mem)
    (skipped : cond.holds b.flags = false → Q b x.mem) :
    s.Computes (.branch (.jcc cond .b64 off)) b x Q := by
  have target : b.rip + off = pc a v := by rw [ip]; exact pc_add u v off h
  refine .jcc (target ▸ pc_low call v hv) (fun yes => ?_) skipped
  rw [target]
  exact taken yes

private theorem jump {s : WpEnv} {x Q off} {b : IntRegs}
    (call : Called c lines a m0 ret_) (u v : Nat) (ip : b.rip = pc a u)
    (h : BitVec.ofNat 64 u + off = BitVec.ofNat 64 v) (hv : v ≤ 135)
    (k : Q { b with rip := pc a v } x.mem) :
    s.Computes (.branch (.jmp .b64 off)) b x Q := by
  have target : b.rip + off = pc a v := by rw [ip]; exact pc_add u v off h
  refine jmp (target ▸ pc_low call v hv) ?_
  rw [target]
  exact k

/-! ### The registers and memory the loops keep -/

/-- Registers that neither loop changes. -/
private structure Keeps (c : Context) (a : IntRegs) (m0 : Contents) (b : IntRegs) : Prop where
  kept : ∀ g ∈ [Gpr.rdi, .rsi, .rbp, .r12, .r13, .r14, .r15, .rcx, .r8],
    b.gpr.get g = a.gpr.get g
  rsp : b.gpr.get .rsp = a.gpr.get .rsp - 8#64
  rax : b.gpr.get .rax = BitVec.ofNat 64 (alphaSize (entry c a m0))
  r9 : b.gpr.get .r9 = BitVec.ofNat 64 (2 * (alphaSize (entry c a m0) / 2))
  df : b.flags.df = false

/-- ... and `n` and `vec` in the low halves of EDX and R10D. -/
private structure At (c : Context) (a : IntRegs) (m0 : Contents) (b : IntRegs) (n vec : Nat) :
    Prop extends Keeps c a m0 b where
  rdx : (b.gpr.get .rdx).slice 0 32 = BitVec.ofNat 32 n
  r10 : (b.gpr.get .r10).slice 0 32 = BitVec.ofNat 32 vec

private theorem Keeps.set {b} (h : Keeps c a m0 b) (g : Gpr) (v : U64)
    (scratch : g ∈ [Gpr.rbx, .rdx, .r10, .r11]) : Keeps c a m0 (b.set g v) := by
  have other : ∀ g', g' ∉ [Gpr.rbx, .rdx, .r10, .r11] →
      (b.set g v).gpr.get g' = b.gpr.get g' := by
    intro g' no
    have ne : g' ≠ g := fun equal => no (equal ▸ scratch)
    simp [IntRegs.set, Table.get_set', ne]
  refine ⟨fun g' member => ?_, ?_, ?_, ?_, h.df⟩
  · rw [other g', h.kept g' member]
    revert member
    cases g' <;> decide
  · rw [other .rsp (by decide), h.rsp]
  · rw [other .rax (by decide), h.rax]
  · rw [other .r9 (by decide), h.r9]

private theorem Keeps.control {b} (h : Keeps c a m0 b) (ip : U64) (f : Flags) (df : f.df = false) :
    Keeps c a m0 { b with rip := ip, flags := f } :=
  ⟨h.kept, h.rsp, h.rax, h.r9, df⟩

private theorem Keeps.moved {b} (h : Keeps c a m0 b) (ip : U64) :
    Keeps c a m0 { b with rip := ip } :=
  ⟨h.kept, h.rsp, h.rax, h.r9, h.df⟩

private theorem At.moved {b n vec} (h : At c a m0 b n vec) (ip : U64) :
    At c a m0 { b with rip := ip } n vec :=
  ⟨h.toKeeps.moved ip, h.rdx, h.r10⟩

private theorem At.control {b n vec} (h : At c a m0 b n vec) (ip : U64) (f : Flags)
    (df : f.df = false) : At c a m0 { b with rip := ip, flags := f } n vec :=
  ⟨h.toKeeps.control ip f df, h.rdx, h.r10⟩

/-- RBX and R11 are free to change. -/
private theorem At.set {b n vec} (h : At c a m0 b n vec) (g : Gpr) (v : U64)
    (scratch : g = .rbx ∨ g = .r11) : At c a m0 (b.set g v) n vec := by
  refine ⟨h.toKeeps.set g v (by rcases scratch with rfl | rfl <;> decide), ?_, ?_⟩ <;>
    rcases scratch with rfl | rfl <;>
    simpa [IntRegs.set, Table.get_set'] using by first | exact h.rdx | exact h.r10

/-- Memory in the loops: the codes so far, and the saved RBX. -/
private structure Held (c : Context) (a : IntRegs) (m0 m : Contents) (codes : Array Nat) :
    Prop where
  frame : Frame (entry c a m0) 8 post m
  size : codes.size = alphaSize (entry c a m0)
  words : ∀ i < alphaSize (entry c a m0),
    PointsTo c.k.space c.f m .write (codeBase (entry c a m0) + 4 * i) (le32 codes[i]!)
  saved : PointsTo c.k.space c.f m .read (stackTop (entry c a m0) - 8) (a.gpr.get .rbx).toBytes

private theorem Held.store {m codes j} (pre : Pre E) (h : Held c a m0 m codes) (hj : j < na)
    (v : Nat) :
    Held c a m0 (c.k.space.store m (code + 4 * j) (le32 v)) (codes.set! j v) := by
  have mapped : ∀ k < (le32 v).length,
      ∃ p, c.k.space.lookup .write (code + 4 * j + k) = some p := by
    intro k hk
    rw [le32_length] at hk
    obtain ⟨p, found, _⟩ := pre.codeWrite (4 * j + k) (by change 4 * j + k < 4 * na; omega)
    exact ⟨p, by rw [Nat.add_assoc]; exact found⟩
  have sole : ∀ k < (le32 v).length, Sole c.k.space (code + 4 * j + k) := by
    intro k hk
    rw [le32_length] at hk
    rw [Nat.add_assoc]
    exact pre.codeSole (4 * j + k) (by change 4 * j + k < 4 * na; omega)
  refine ⟨?_, by simp [h.size], fun i hi => ?_, ?_⟩
  · refine Frame.store h.frame mapped sole fun k hk => .inl ?_
    rw [le32_length] at hk
    change code ≤ code + 4 * j + k ∧ code + 4 * j + k < code + 4 * na
    omega
  · have hic : i < codes.size := by rw [h.size]; exact hi
    by_cases same : j = i
    · subst same
      rw [Array.getElem!_set!_self _ _ _ hic]
      exact PointsTo.store_same (h.words j hi) (h.words j hi) sole rfl
    · rw [Array.getElem!_set!_ne _ _ _ _ same]
      refine PointsTo.store_apart (h.words i hi) mapped sole ?_
      simp only [le32_length]
      omega
  · refine PointsTo.store_apart h.saved mapped sole ?_
    have apart : code + 4 * na ≤ tos - 8 ∨ tos + 8 ≤ code := pre.code_stack
    rw [le32_length, show (a.gpr.get .rbx).toBytes.length = 8 from rfl]
    omega

/-- A length, read after any framed stores. -/
private theorem lengthByte {m j} (call : Called c lines a m0 ret_) (pre : Pre E)
    (frame : Frame E 8 post m) (hj : j < na) :
    PointsTo c.k.space c.f m .read (len + j) [byteAt c.k.space m0 (len + j)] ∧
      (byteAt c.k.space m0 (len + j)).toNat = L[j]! := by
  obtain ⟨p, found, allowed⟩ := pre.lengthRead j hj
  have mapped : c.k.space.lookup .read (len + j) = some p := found
  have held : m0.get p = byteAt c.k.space m0 (len + j) := by
    simp only [byteAt, mapped, Option.elim_some]
  have before : PointsTo c.k.space c.f m0 .read (len + j) [byteAt c.k.space m0 (len + j)] :=
    PointsTo.cons mapped held allowed .nil
  refine ⟨PointsTo.of_frame (e := E) before (fun k hk => ?_) frame, ?_⟩
  · have hk : k = 0 := by simpa using hk
    subst hk
    have eight : 8 ≤ tos := by
      have h : (a.gpr.get .rsp).toNat % 16 = 8 := call.aligned
      change 8 ≤ (a.gpr.get .rsp).toNat
      omega
    have codes : code + 4 * na ≤ len ∨ len + na ≤ code := pre.code_lengths
    have stack : len + na ≤ tos - 8 ∨ tos ≤ len := pre.lengths_stack
    change ¬(code ≤ len + j + 0 ∧ len + j + 0 < code + 4 * na) ∧
      ¬(len + j + 0 < tos ∧ tos ≤ len + j + 0 + 8)
    omega
  · rw [getElem!_pos _ j (by simpa [lengths] using hj)]
    simp only [lengths, Array.getElem_ofFn]

/-! ### One symbol -/

/-- The five instructions for symbol `j = r11 + d` of length `n`: MOVZX, CMP, JNE to
`target`, the store and INC. clang has three copies. -/
private theorem element {N b m codes n vec i j} (call : Called c lines a m0 ret_) (pre : Pre E)
    (k d target after : Nat) (off : U64)
    (hk : k + 4 < lines.length)
    (load : lines[k].insn = .move (.extend .unsigned .b32 .rbx .b8 (.mem
      ⟨.ds, .regs (some .rsi) (some ⟨.r11, .x1⟩), BitVec.ofNat 64 d, .b64⟩)))
    (compare : lines[k + 1].insn =
      .arithmetic (.cmp .b32 (.reg (.low .rdx) (.reg (.low .rbx)))))
    (skip : lines[k + 2].insn = .branch (.jcc .notEqual .b64 off))
    (store : lines[k + 3].insn = .move (.mov .b32 (.mem
      ⟨.ds, .regs (some .rdi) (some ⟨.r11, .x4⟩), BitVec.ofNat 64 (4 * d), .b64⟩
      (.reg (.low .r10)))))
    (count : lines[k + 4].insn =
      .arithmetic (.unary .inc .b32 (.inPlace (.reg (.low .r10))) .set))
    (next1 : lines[k].offset + lines[k].bytes.length = lines[k + 1].offset)
    (next2 : lines[k + 1].offset + lines[k + 1].bytes.length = lines[k + 2].offset)
    (next3 : lines[k + 2].offset + lines[k + 2].bytes.length = lines[k + 3].offset)
    (next4 : lines[k + 3].offset + lines[k + 3].bytes.length = lines[k + 4].offset)
    (next5 : lines[k + 4].offset + lines[k + 4].bytes.length = after)
    (jumps : BitVec.ofNat 64 lines[k + 3].offset + off = BitVec.ofNat 64 target)
    (small : target ≤ 135) (hd : d ≤ 1)
    (here : At c a m0 b n vec) (index : b.gpr.get .r11 = BitVec.ofNat 64 i)
    (symbol : i + d = j) (hj : j < na) (hn : n < 2 ^ 31)
    (held : Held c a m0 m codes) (ip : b.rip = pc a lines[k].offset)
    (stored : L[j]! = n → ∀ b' m', At c a m0 b' n (vec + 1) →
      b'.gpr.get .r11 = BitVec.ofNat 64 i → Held c a m0 m' (codes.set! j vec) →
      b'.rip = pc a after → Go c a m0 ret_ N b' m')
    (skipped : L[j]! ≠ n → ∀ b', At c a m0 b' n vec →
      b'.gpr.get .r11 = BitVec.ofNat 64 i → b'.rip = pc a target → Go c a m0 ret_ N b' m) :
    Go c a m0 ret_ (N + 5) b m := by
  have size : na < 2 ^ 31 := pre.sizeSmall
  have i64 : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat]; omega
  obtain ⟨read, value⟩ := lengthByte call pre held.frame hj
  have byteSmall : L[j]! < 256 := value ▸ (byteAt c.k.space m0 (len + j)).isLt
  -- MOVZX
  refine step call pre k (by omega) (by rw [load]; exact nofun) held.frame ip ?_
  intro s saved flag plain restarts space foot
  rw [load, next1]
  have source : (effectiveOffset { b with rip := pc a lines[k + 1].offset }
      ⟨.ds, .regs (some .rsi) (some ⟨.r11, .x1⟩), BitVec.ofNat 64 d, .b64⟩).toNat = len + j := by
    have rsi : b.gpr.get .rsi = a.gpr.get .rsi := here.kept .rsi (by decide)
    have low : len + na ≤ 2 ^ 47 := pre.lengthLow
    have base : (a.gpr.get .rsi).toNat = len := rfl
    have disp : (BitVec.ofNat 64 d).toNat = d := by rw [BitVec.toNat_ofNat]; omega
    rw [effectiveOffset_indexed]
    · simp only [rsi, index, i64, disp, base, Scale.shift]
      omega
    · simp only [rsi, index, i64, disp, base, Scale.shift]
      omega
  refine movzxByteMem (v := byteAt c.k.space m0 (len + j)) rfl ?_ plain restarts ?_ ?_
  · have low : len + na ≤ 2 ^ 47 := pre.lengthLow
    rw [source]; omega
  · rw [source, space, foot]
    exact guardedRead read
  -- CMP
  refine step call pre (k + 1) (by omega) (by rw [compare]; exact nofun) held.frame rfl ?_
  intro s saved flag plain restarts space foot
  rw [compare, next2]
  refine cmp32 ?_
  -- JNE
  refine step call pre (k + 2) (by omega) (by rw [skip]; exact nofun) held.frame rfl ?_
  intro s saved flag plain restarts space foot
  rw [skip, next3]
  have loaded := here.set .rbx
    (Bits.zext 64 (Bits.zext 32 (byteAt c.k.space m0 (len + j)))) (.inl rfl)
  have left : (b.gpr.get .rdx).slice 0 32 = BitVec.ofNat 32 n := here.rdx
  have right : (Bits.zext 64 (Bits.zext 32 (byteAt c.k.space m0 (len + j)))).slice 0 32 =
      BitVec.ofNat 32 L[j]! := by
    rw [low_zext, ← value]
    apply BitVec.eq_of_toNat_eq
    simp [Bits.zext]
  have compared : ∀ ip, At c a m0
      { rip := ip,
        gpr := (b.set .rbx (Bits.zext 64 (Bits.zext 32 (byteAt c.k.space m0 (len + j))))).gpr,
        flags := compareFlags ((b.gpr.get .rdx).slice 0 32)
          ((Bits.zext 64 (Bits.zext 32 (byteAt c.k.space m0 (len + j)))).slice 0 32) b.flags }
      n vec := fun ip => loaded.control ip _ here.df
  refine branch call _ target rfl jumps small (fun taken => ?_) (fun fallthrough => ?_)
  · have differs : L[j]! ≠ n := by
      intro equal
      simp only [IntRegs.set, Table.get_set', reduceCtorEq, ↓reduceIte, left, right, equal,
        notEqual_compare, decide_true, Bool.not_true, Bool.false_eq_true] at taken
    refine (skipped differs _ (compared _) ?_ rfl).mono (Nat.le_add_right N 2)
    simp [IntRegs.set, Table.get_set', index]
  have same : L[j]! = n := by
    simp only [IntRegs.set, Table.get_set', reduceCtorEq, ↓reduceIte, left, right,
      notEqual_compare, Bool.not_eq_false', decide_eq_true_eq] at fallthrough
    exact ((ofNat32_inj (by omega) (by omega)).1 fallthrough).symm
  -- MOV to code[j]
  refine step call pre (k + 3) (by omega) (by rw [store]; exact nofun) held.frame rfl ?_
  intro s saved flag plain restarts space foot
  rw [store, next4]
  have dest : ∀ regs : IntRegs, regs.gpr.get .rdi = a.gpr.get .rdi →
      regs.gpr.get .r11 = BitVec.ofNat 64 i → (effectiveOffset regs
      ⟨.ds, .regs (some .rdi) (some ⟨.r11, .x4⟩), BitVec.ofNat 64 (4 * d), .b64⟩).toNat =
      code + 4 * j := by
    intro regs rdi r11
    have low : code + 4 * na ≤ 2 ^ 47 := pre.codeLow
    have base : (a.gpr.get .rdi).toNat = code := rfl
    have disp : (BitVec.ofNat 64 (4 * d)).toNat = 4 * d := by rw [BitVec.toNat_ofNat]; omega
    rw [effectiveOffset_indexed]
    · simp only [rdi, r11, i64, disp, base, Scale.shift]
      omega
    · simp only [rdi, r11, i64, disp, base, Scale.shift]
      omega
  have rdi' : (b.set .rbx (Bits.zext 64 (Bits.zext 32
      (byteAt c.k.space m0 (len + j))))).gpr.get .rdi = a.gpr.get .rdi := by
    simpa [IntRegs.set, Table.get_set'] using here.kept .rdi (by decide)
  have r11' : (b.set .rbx (Bits.zext 64 (Bits.zext 32
      (byteAt c.k.space m0 (len + j))))).gpr.get .r11 = BitVec.ofNat 64 i := by
    simpa [IntRegs.set, Table.get_set'] using index
  have slot : PointsTo c.k.space (guarded c.f (Frame E 8 post)) m .write (code + 4 * j)
      (le32 codes[j]!) := by
    refine PointsTo.guarded_frame (e := E) (held.words j hj) (fun q hq => ?_) (fun q hq => .inl ?_)
    · rw [le32_length] at hq
      rw [Nat.add_assoc]
      exact pre.codeSole (4 * j + q) (by change 4 * j + q < 4 * na; omega)
    · rw [le32_length] at hq
      change code ≤ code + 4 * j + q ∧ code + 4 * j + q < code + 4 * na
      omega
  refine mov32Mem (old := le32 codes[j]!) rfl plain restarts ?_ (le32_length _) ?_ ?_ ?_
  · rw [dest _ (by exact rdi') (by exact r11'), space, foot]
    exact slot
  · have aligned : code % 4 = 0 := pre.aligned
    rw [dest _ (by exact rdi') (by exact r11')]; omega
  · have low : code + 4 * na ≤ 2 ^ 47 := pre.codeLow
    rw [dest _ (by exact rdi') (by exact r11')]; omega
  rw [dest _ (by exact rdi') (by exact r11'), space]
  have r10 : ∀ regs : IntRegs, regs.gpr.get .r10 = b.gpr.get .r10 →
      (regs.gpr.get .r10).slice 0 32 = BitVec.ofNat 32 vec :=
    fun regs same => same ▸ here.r10
  rw [r10 _ (by simp [IntRegs.set, Table.get_set'])]
  have written := held.store pre hj vec
  -- INC
  refine step call pre (k + 4) (by omega) (by rw [count]; exact nofun) written.frame rfl ?_
  intro s saved flag plain restarts space foot
  rw [count, next5]
  refine inc32 fun f df => ?_
  refine stored same _ _ ?_ ?_ written rfl
  · refine ⟨((compared (pc a lines[k + 3].offset)).toKeeps.control _ f
      (df.trans (compared (pc a lines[k + 3].offset)).df)).set .r10 _ (by decide), ?_, ?_⟩
    · simpa [IntRegs.set, Table.get_set'] using (compared (pc a lines[k + 3].offset)).rdx
    · simp only [IntRegs.set, Table.get_set', reduceCtorEq, ↓reduceIte, low_zext]
      rw [here.r10, BitVec.ofNat_add]
  · simp [IntRegs.set, Table.get_set', index]

/-! ### The unrolled inner loop -/

/-- `i += 2` and the loop test (0x40-0x47). -/
private theorem advance {N b m codes n vec i} (call : Called c lines a m0 ret_) (pre : Pre E)
    (here : At c a m0 b n vec) (index : b.gpr.get .r11 = BitVec.ofNat 64 i)
    (within : i + 2 ≤ 2 * (na / 2)) (held : Held c a m0 m codes) (ip : b.rip = pc a 0x40)
    (leave : i + 2 = 2 * (na / 2) → ∀ b', At c a m0 b' n vec →
      b'.gpr.get .r11 = BitVec.ofNat 64 (i + 2) → b'.rip = pc a 0x70 → Go c a m0 ret_ N b' m)
    (again : i + 2 ≠ 2 * (na / 2) → ∀ b', At c a m0 b' n vec →
      b'.gpr.get .r11 = BitVec.ofNat 64 (i + 2) → b'.rip = pc a 0x49 → Go c a m0 ret_ N b' m) :
    Go c a m0 ret_ (N + 3) b m := by
  have size : na < 2 ^ 31 := pre.sizeSmall
  -- ADD r11, 2
  refine step call pre 20 (by decide) (by decide) held.frame ip ?_
  intro s saved flag plain restarts space foot
  refine alu64Imm .add fun f df => ?_
  have sum : AluOp.apply (b.gpr.get .r11) 0x2#64 .add = BitVec.ofNat 64 (i + 2) := by
    rw [index, BitVec.ofNat_add]
    rfl
  rw [sum]
  have moved : ∀ ip, At c a m0
      { rip := ip, gpr := (b.set .r11 (BitVec.ofNat 64 (i + 2))).gpr, flags := f } n vec :=
    fun ip => (here.set .r11 _ (.inr rfl)).control ip f (df.trans here.df)
  have r11 : (b.set .r11 (BitVec.ofNat 64 (i + 2))).gpr.get .r11 = BitVec.ofNat 64 (i + 2) := by
    simp [IntRegs.set, Table.get_set']
  -- CMP r9, r11
  refine step call pre 21 (by decide) (by decide) held.frame rfl ?_
  intro s saved flag plain restarts space foot
  refine cmp64 ?_
  -- JE 0x70
  refine step call pre 22 (by decide) (by decide) held.frame rfl ?_
  intro s saved flag plain restarts space foot
  have r9 : ∀ regs : IntRegs, regs.gpr = (b.set .r11 (BitVec.ofNat 64 (i + 2))).gpr →
      regs.gpr.get .r9 = BitVec.ofNat 64 (2 * (na / 2)) ∧
      regs.gpr.get .r11 = BitVec.ofNat 64 (i + 2) := by
    intro regs same
    rw [same]
    exact ⟨(moved b.rip).r9, r11⟩
  have equal : (BitVec.ofNat 64 (2 * (na / 2)) = BitVec.ofNat 64 (i + 2)) ↔
      2 * (na / 2) = i + 2 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  refine branch call 0x49 0x70 rfl (by decide) (by decide) (fun taken => ?_) (fun more => ?_)
  · have last : i + 2 = 2 * (na / 2) := by
      dsimp only at taken
      rw [(r9 _ (by rfl)).1, (r9 _ (by rfl)).2, equal_compare, decide_eq_true_eq, equal] at taken
      omega
    exact leave last _ ((moved b.rip).control _ _ (df.trans here.df)) r11 rfl
  · have next : i + 2 ≠ 2 * (na / 2) := by
      dsimp only at more
      rw [(r9 _ (by rfl)).1, (r9 _ (by rfl)).2, equal_compare, decide_eq_false_iff_not, equal]
        at more
      omega
    exact again next _ ((moved b.rip).control _ _ (df.trans here.df)) r11 rfl

/-- One pass of the unrolled loop (0x49-0x6b): symbols `i` and `i + 1`. -/
private theorem pass {N b m codes n vec i} (call : Called c lines a m0 ret_) (pre : Pre E)
    (hn : n < 2 ^ 31) (within : i + 2 ≤ na)
    (here : At c a m0 b n vec) (index : b.gpr.get .r11 = BitVec.ofNat 64 i)
    (held : Held c a m0 m codes) (ip : b.rip = pc a 0x49)
    (after : ∀ b' m',
      At c a m0 b' n (assignStep L n (assignStep L n (codes, vec) i) (i + 1)).2 →
      b'.gpr.get .r11 = BitVec.ofNat 64 i →
      Held c a m0 m' (assignStep L n (assignStep L n (codes, vec) i) (i + 1)).1 →
      b'.rip = pc a 0x40 → Go c a m0 ret_ N b' m') :
    Go c a m0 ret_ (N + 11) b m := by
  have first : i < na := by omega
  have second : i + 1 < na := by omega
  -- symbol i + 1, at 0x59
  have rest : ∀ r, assignStep L n (codes, vec) i = r → ∀ b1 m1, At c a m0 b1 n r.2 →
      b1.gpr.get .r11 = BitVec.ofNat 64 i → Held c a m0 m1 r.1 → b1.rip = pc a 0x59 →
      Go c a m0 ret_ (N + 1 + 5) b1 m1 := by
    intro r eq b1 m1 here1 index1 held1 ip1
    rw [eq] at after
    refine element (N := N + 1) call pre 28 1 0x40 0x6b _ (by decide) rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl (by decide) (by decide) (by decide) here1 index1 rfl second hn held1 ip1
      ?_ ?_
    · intro same b2 m2 here2 index2 held2 ip2
      have stepped : assignStep L n r (i + 1) = (r.1.set! (i + 1) r.2, r.2 + 1) := by
        simp [assignStep, same]
      rw [stepped] at after
      -- JMP back to 0x40
      refine step (N := N) call pre 33 (by decide) (by decide) held2.frame ip2 ?_
      intro s saved flag plain restarts space foot
      refine jump call _ 0x40 rfl (by decide) (by decide) ?_
      exact after _ m2 (here2.moved _) index2 held2 rfl
    · intro differs b2 here2 index2 ip2
      have stepped : assignStep L n r (i + 1) = r := by
        simp [assignStep, differs]
      rw [stepped] at after
      exact (after b2 m1 here2 index2 held1 ip2).mono (Nat.le_succ N)
  refine element (N := N + 1 + 5) call pre 23 0 0x59 0x59 _ (by decide) rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) here index rfl first hn held ip
    ?_ ?_
  · intro same b1 m1 here1 index1 held1 ip1
    exact rest (codes.set! i vec, vec + 1) (by simp [assignStep, show L[i]! = n from same]) b1 m1 here1 index1
      held1 ip1
  · intro differs b1 here1 index1 ip1
    exact rest (codes, vec) (by simp [assignStep, show L[i]! ≠ n from differs]) b1 m here1 index1 held ip1

/-- The unrolled loop over the `p + 1` pairs of symbols from `i` on. -/
private theorem pairs {N n} (call : Called c lines a m0 ret_) (pre : Pre E) (hn : n < 2 ^ 31) :
    ∀ p i codes vec b m, i + 2 * p + 2 = 2 * (na / 2) → At c a m0 b n vec →
      b.gpr.get .r11 = BitVec.ofNat 64 i → Held c a m0 m codes → b.rip = pc a 0x49 →
      (∀ b' m', At c a m0 b' n (innerFold L n i (2 * p + 2) (codes, vec)).2 →
        Held c a m0 m' (innerFold L n i (2 * p + 2) (codes, vec)).1 → b'.rip = pc a 0x70 →
        b'.gpr.get .r11 = BitVec.ofNat 64 (2 * (na / 2)) → Go c a m0 ret_ N b' m') →
      Go c a m0 ret_ (N + 14 * p + 14) b m := by
  intro p
  induction p with
  | zero =>
    intro i codes vec b m total here index held ip exit
    refine pass (N := N + 3) call pre hn (by omega) here index held ip ?_
    intro b' m' here' index' held' ip'
    refine advance call pre here' index' (by omega) held' ip' ?_ (fun more => absurd total more)
    intro last b'' here'' index'' ip''
    refine exit b'' m' ?_ ?_ ip'' (last ▸ index'')
    · rw [Nat.mul_zero, Nat.zero_add, innerFold_succ, innerFold_succ]; exact here''
    · rw [Nat.mul_zero, Nat.zero_add, innerFold_succ, innerFold_succ]; exact held'
  | succ p ih =>
    intro i codes vec b m total here index held ip exit
    refine (pass (N := N + 14 * p + 14 + 3) call pre hn (by omega) here index held ip ?_).mono
      (by omega)
    intro b' m' here' index' held' ip'
    refine advance call pre here' index' (by omega) held' ip'
      (fun last => absurd last (by omega)) ?_
    intro _ b'' here'' index'' ip''
    refine ih (i + 2) _ _ b'' m' (by omega) here'' index'' held' ip'' ?_
    intro b3 m3 here3 held3 ip3 index3
    have two : innerFold L n i (2 * (p + 1) + 2) (codes, vec) = innerFold L n (i + 2) (2 * p + 2)
        (assignStep L n (assignStep L n (codes, vec) i) (i + 1)) := by
      rw [show 2 * (p + 1) + 2 = 2 * p + 2 + 1 + 1 by omega, innerFold_succ, innerFold_succ]
    rw [two] at exit
    exact exit b3 m3 here3 held3 ip3 index3

/-! ### One length -/

private theorem innerFold_last (n j r : Nat) (l : Array Nat) (s : Array Nat × Nat) :
    innerFold l n j (r + 1) s = assignStep l n (innerFold l n j r s) (j + r) := by
  simp [innerFold, List.range'_concat]

/-- The last symbol, alone (0x74-0x84). -/
private theorem tail {N b m codes n vec i} (call : Called c lines a m0 ret_) (pre : Pre E)
    (hn : n < 2 ^ 31) (last : i < na)
    (here : At c a m0 b n vec) (index : b.gpr.get .r11 = BitVec.ofNat 64 i)
    (held : Held c a m0 m codes) (ip : b.rip = pc a 0x74)
    (exit : ∀ b' m', At c a m0 b' n (assignStep L n (codes, vec) i).2 →
      Held c a m0 m' (assignStep L n (codes, vec) i).1 → b'.rip = pc a 0x20 →
      Go c a m0 ret_ N b' m') :
    Go c a m0 ret_ (N + 6) b m := by
  refine element (N := N + 1) call pre 37 0 0x20 0x84 _ (by decide) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl (by decide) (by decide) (by decide) here index rfl last hn held ip ?_ ?_
  · intro same b1 m1 here1 index1 held1 ip1
    have stepped : assignStep L n (codes, vec) i = (codes.set! i vec, vec + 1) := by
      simp [assignStep, show L[i]! = n from same]
    rw [stepped] at exit
    refine step (N := N) call pre 42 (by decide) (by decide) held1.frame ip1 ?_
    intro s saved flag plain restarts space foot
    refine jump call _ 0x20 rfl (by decide) (by decide) ?_
    exact exit _ m1 (here1.moved _) held1 rfl
  · intro differs b1 here1 index1 ip1
    have stepped : assignStep L n (codes, vec) i = (codes, vec) := by
      simp [assignStep, show L[i]! ≠ n from differs]
    rw [stepped] at exit
    exact (exit b1 m here1 held ip1).mono (Nat.le_succ N)

/-- The inner loop for length `n`, from the test at 0x2a to the latch at 0x20. -/
private theorem inner {N b m codes n vec} (call : Called c lines a m0 ret_) (pre : Pre E)
    (hn : n < 2 ^ 31) (here : At c a m0 b n vec) (held : Held c a m0 m codes)
    (ip : b.rip = pc a 0x2a)
    (exit : ∀ b' m', At c a m0 b' n (innerFold L n 0 na (codes, vec)).2 →
      Held c a m0 m' (innerFold L n 0 na (codes, vec)).1 → b'.rip = pc a 0x20 →
      Go c a m0 ret_ N b' m') :
    Go c a m0 ret_ (N + 7 * na + 20) b m := by
  have size : na < 2 ^ 31 := pre.sizeSmall
  have r8 : (b.gpr.get .r8).slice 0 32 = BitVec.ofNat 32 na := by
    rw [here.kept .r8 (by decide)]
    exact ofNat32_toNat _
  have msb : Bits.msb (BitVec.ofNat 32 na) = false := by
    refine (BitVec.msb_eq_getLsbD_last _).symm.trans ?_
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, decide_eq_false_iff_not]
    omega
  have zero : (BitVec.ofNat 32 na = 0#32) ↔ na = 0 := ofNat32_inj (by omega) (by omega)
  have one : (BitVec.ofNat 32 na = 1#32) ↔ na = 1 := ofNat32_inj (by omega) (by omega)
  refine (show Go c a m0 ret_ (N + 14 * (na / 2) + 13) b m from ?_).mono (by omega)
  -- TEST r8d, r8d
  refine step (N := N + 14 * (na / 2) + 12) call pre 13 (by decide) (by decide) held.frame ip ?_
  intro s saved flag plain restarts space foot
  refine test32Self fun f zf sf of df => ?_
  have tested := fun ip => here.control ip f (df.trans here.df)
  -- JLE: no symbols
  refine step (N := N + 14 * (na / 2) + 11) call pre 14 (by decide) (by decide) held.frame rfl ?_
  intro s saved flag plain restarts space foot
  have holds : Cond.lessOrEqual.holds f = decide (na = 0) := by
    change (f.zf || f.sf != f.of) = _
    rw [zf, sf, of, r8, msb]
    apply Bool.eq_iff_iff.mpr
    simp [zero]
  refine branch call 0x2f 0x20 rfl (by decide) (by decide) (fun taken => ?_) (fun some => ?_)
  · have empty : na = 0 := of_decide_eq_true (holds.symm.trans taken)
    have none : innerFold L n 0 na (codes, vec) = (codes, vec) := by rw [empty]; rfl
    rw [none] at exit
    exact (exit _ m (tested _) held rfl).mono (by omega)
  have positive : na ≠ 0 := of_decide_eq_false (holds.symm.trans some)
  -- XOR r11d, r11d
  refine step (N := N + 14 * (na / 2) + 10) call pre 15 (by decide) (by decide) held.frame rfl ?_
  intro s saved flag plain restarts space foot
  refine alu32 .xor fun f1 df1 => ?_
  have nought : ∀ v : Bits 32, Bits.zext 64 (AluOp.apply v v .xor) = BitVec.ofNat 64 0 := by
    intro v
    change Bits.zext 64 (v ^^^ v) = _
    rw [BitVec.xor_self]
    rfl
  rw [nought]
  have cleared : ∀ ip (f : Flags), f.df = false →
      At c a m0 { rip := ip, gpr := (b.set .r11 (BitVec.ofNat 64 0)).gpr, flags := f } n vec :=
    fun ip f df => (here.set .r11 _ (.inr rfl)).control ip f df
  have r11 : (b.set .r11 (BitVec.ofNat 64 0)).gpr.get .r11 = BitVec.ofNat 64 0 := by
    simp [IntRegs.set, Table.get_set']
  have df1' : f1.df = false := df1.trans (tested b.rip).df
  -- CMP r8d, 1
  refine step (N := N + 14 * (na / 2) + 9) call pre 16 (by decide) (by decide) held.frame rfl ?_
  intro s saved flag plain restarts space foot
  refine cmp32Imm ?_
  -- JNE: more than one symbol
  refine step (N := N + 14 * (na / 2) + 8) call pre 17 (by decide) (by decide) held.frame rfl ?_
  intro s saved flag plain restarts space foot
  have left : ∀ regs : IntRegs, regs.gpr = (b.set .r11 (BitVec.ofNat 64 0)).gpr →
      (regs.gpr.get .r8).slice 0 32 = BitVec.ofNat 32 na := by
    intro regs same
    rw [same]
    simpa [IntRegs.set, Table.get_set'] using r8
  refine branch call 0x38 0x49 rfl (by decide) (by decide) (fun taken => ?_) (fun single => ?_)
  · have several : na ≠ 1 := by
      dsimp only at taken
      rw [left _ (by rfl), notEqual_compare] at taken
      simpa [one] using taken
    have two : 2 ≤ na := by omega
    refine Within.mono (N := N + 8 + 14 * (na / 2 - 1) + 14)
      (pairs (N := N + 8) call pre hn (na / 2 - 1) 0 codes vec _ m (by omega)
        (cleared _ _ ?_) ?_ held rfl ?_) (by omega)
    · exact df1'
    · exact r11
    intro b1 m1 here1 held1 ip1 index1
    have count : 2 * (na / 2 - 1) + 2 = 2 * (na / 2) := by omega
    rw [count] at here1 held1
    -- TEST al, 1
    refine step (N := N + 7) call pre 35 (by decide) (by decide) held1.frame ip1 ?_
    intro s saved flag plain restarts space foot
    refine test8Imm fun f2 zf2 _ _ df2 => ?_
    have checked := fun ip => here1.control ip f2 (df2.trans here1.df)
    -- JE: an even number
    refine step (N := N + 6) call pre 36 (by decide) (by decide) held1.frame rfl ?_
    intro s saved flag plain restarts space foot
    have parity : Cond.equal.holds f2 = decide (na % 2 = 0) := by
      change f2.zf = _
      have low : (byte (b1.gpr.get .rax) &&& 0x1#8).toNat = na % 2 := by
        rw [here1.rax]
        change BitVec.toNat (_ &&& _) = _
        rw [BitVec.toNat_and]
        have : (byte (BitVec.ofNat 64 na)).toNat = na % 256 := by
          simp [byte, Bits.slice, Bits.zext]
        change (byte (BitVec.ofNat 64 na)).toNat &&& (0x1#8).toNat = _
        rw [this, show (0x1#8).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        omega
      refine zf2.trans ?_
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
      change BitVec.toNat (byte (b1.gpr.get .rax) &&& 0x1#8) = 0 ↔ _
      rw [show BitVec.toNat (byte (b1.gpr.get .rax) &&& 0x1#8) = na % 2 from low]
    refine branch call 0x74 0x20 rfl (by decide) (by decide) (fun even => ?_) (fun odd => ?_)
    · have h : na % 2 = 0 := of_decide_eq_true (parity.symm.trans even)
      have all : 2 * (na / 2) = na := by omega
      rw [all] at here1 held1
      exact (exit _ m1 (here1.control _ f2 (df2.trans here1.df)) held1 rfl).mono (by omega)
    · have h : na % 2 ≠ 0 := of_decide_eq_false (parity.symm.trans odd)
      have all : na = 2 * (na / 2) + 1 := by omega
      refine tail (N := N) call pre hn (i := 2 * (na / 2)) (by omega) (checked _) index1 held1
        rfl ?_
      intro b2 m2 here2 held2 ip2
      have split : innerFold L n 0 na (codes, vec) =
          assignStep L n (innerFold L n 0 (2 * (na / 2)) (codes, vec)) (2 * (na / 2)) := by
        have h := innerFold_last n 0 (2 * (na / 2)) L (codes, vec)
        rwa [Nat.zero_add, ← all] at h
      rw [split] at exit
      exact exit b2 m2 here2 held2 ip2
  · have only : na = 1 := by
      dsimp only at single
      rw [left _ (by rfl), notEqual_compare] at single
      simpa [one] using single
    -- JMP to the last symbol
    refine step (N := N + 14 * (na / 2) + 7) call pre 18 (by decide) (by decide) held.frame rfl ?_
    intro s saved flag plain restarts space foot
    refine jump call _ 0x74 rfl (by decide) (by decide) ?_
    refine Within.mono (N := N + 6)
      (tail (N := N) call pre hn (i := 0) (by omega) (cleared _ _ ?_) ?_ held rfl ?_) (by omega)
    · exact df1'
    · exact r11
    intro b2 m2 here2 held2 ip2
    have split : innerFold L n 0 na (codes, vec) = assignStep L n (codes, vec) 0 := by
      rw [only]; rfl
    rw [split] at exit
    exact exit b2 m2 here2 held2 ip2

/-! ### All the lengths -/

/-- `vec <<= 1; n++` (0x20-0x28), leaving after `n = maxLen`. -/
private theorem latch {N b m codes n vec} (call : Called c lines a m0 ret_) (pre : Pre E)
    (hn : n ≤ mx) (here : At c a m0 b n vec) (held : Held c a m0 m codes) (ip : b.rip = pc a 0x20)
    (leave : n = mx → ∀ b', Keeps c a m0 b' → b'.rip = pc a 0x86 → Go c a m0 ret_ N b' m)
    (again : n ≠ mx → ∀ b', At c a m0 b' (n + 1) (vec <<< 1) → b'.rip = pc a 0x2a →
      Go c a m0 ret_ N b' m) :
    Go c a m0 ret_ (N + 4) b m := by
  have top : mx < 2 ^ 31 := pre.maxSmall
  -- ADD r10d, r10d
  refine step call pre 9 (by decide) (by decide) held.frame ip ?_
  intro s saved flag plain restarts space foot
  refine alu32 .add fun f df => ?_
  have double : Bits.zext 64 (AluOp.apply ((b.gpr.get .r10).slice 0 32)
      ((b.gpr.get .r10).slice 0 32) .add) = Bits.zext 64 (BitVec.ofNat 32 (vec <<< 1)) := by
    change Bits.zext 64 ((b.gpr.get .r10).slice 0 32 + (b.gpr.get .r10).slice 0 32) = _
    rw [here.r10, ← BitVec.ofNat_add, show vec + vec = vec <<< 1 by
      rw [Nat.shiftLeft_eq]; omega]
  rw [double]
  -- CMP edx, ecx
  refine step call pre 10 (by decide) (by decide) held.frame rfl ?_
  intro s saved flag plain restarts space foot
  refine cmp32 ?_
  -- LEA edx, [rdx + 1]
  refine step call pre 11 (by decide) (by decide) held.frame rfl ?_
  intro s saved flag plain restarts space foot
  refine lea32 ?_
  -- JE
  refine step call pre 12 (by decide) (by decide) held.frame rfl ?_
  intro s saved flag plain restarts space foot
  have rcx : (b.gpr.get .rcx).slice 0 32 = BitVec.ofNat 32 mx := by
    rw [here.kept .rcx (by decide)]
    exact ofNat32_toNat _
  have next : ∀ (regs : IntRegs), regs.gpr.get .rdx = b.gpr.get .rdx →
      (Bits.zext 64 (Bits.zext 32 (effectiveOffset regs
        ⟨.ds, .regs (some .rdx) none, 0x1#64, .b64⟩))).slice 0 32 = BitVec.ofNat 32 (n + 1) := by
    intro regs same
    have address : effectiveOffset regs ⟨.ds, .regs (some .rdx) none, 0x1#64, .b64⟩ =
        b.gpr.get .rdx + 0x1#64 := by
      have whole : ∀ v : U64, Bits.zext 64 (Bits.zext 64 v) = v := fun v => by simp [Bits.zext]
      have h : (b.gpr.get .rdx + 0#64 + 0x1#64) = b.gpr.get .rdx + 0x1#64 := by
        rw [BitVec.add_zero]
      exact (whole _).trans (same ▸ h)
    have truncate : ∀ v : U64, Bits.zext 32 (v + 0x1#64) = v.slice 0 32 + 1#32 := by
      intro v
      apply BitVec.eq_of_toNat_eq
      simp [Bits.zext, Bits.slice]
    rw [low_zext, address, truncate, here.rdx, BitVec.ofNat_add]
  have r10 : (Bits.zext 64 (BitVec.ofNat 32 (vec <<< 1))).slice 0 32 =
      BitVec.ofNat 32 (vec <<< 1) := low_zext _
  have gprs : ∀ (v w : U64) (ip : U64) (f' : Flags), f'.df = false →
      Keeps c a m0 { rip := ip, gpr := ((b.set .r10 v).set .rdx w).gpr, flags := f' } :=
    fun v w ip f' df' =>
      ((here.toKeeps.set .r10 v (by decide)).set .rdx w (by decide)).control ip f' df'
  have compared : ∀ x y : Bits 32, (compareFlags x y f).df = false := fun _ _ => df.trans here.df
  refine branch call 0x2a 0x86 rfl (by decide) (by decide) (fun taken => ?_) (fun more => ?_)
  all_goals
    have flags : Cond.equal.holds (compareFlags (BitVec.ofNat 32 n) (BitVec.ofNat 32 mx) f) =
        decide (n = mx) := by
      rw [equal_compare]
      exact decide_eq_decide.2 (ofNat32_inj (by omega) (by omega))
    have rdx : ((b.set .r10 (Bits.zext 64 (BitVec.ofNat 32 (vec <<< 1)))).gpr.get
        .rdx).slice 0 32 = BitVec.ofNat 32 n := by
      simpa [IntRegs.set, Table.get_set'] using here.rdx
    have rcx' : ((b.set .r10 (Bits.zext 64 (BitVec.ofNat 32 (vec <<< 1)))).gpr.get
        .rcx).slice 0 32 = BitVec.ofNat 32 mx := by
      simpa [IntRegs.set, Table.get_set'] using rcx
  · have last : n = mx := by
      refine of_decide_eq_true (flags.symm.trans ?_)
      rw [← rdx, ← rcx']
      exact taken
    exact leave last _ (gprs _ _ _ _ (by exact compared _ _)) rfl
  · have rest : n ≠ mx := by
      refine of_decide_eq_false (flags.symm.trans ?_)
      rw [← rdx, ← rcx']
      exact more
    refine again rest _ ⟨gprs _ _ _ _ (by exact compared _ _), ?_, ?_⟩ rfl
    · dsimp only [IntRegs.set]
      rw [Table.get_set', ite_eq_left rfl]
      exact next _ (by simp [Table.get_set'])
    · simpa [IntRegs.set, Table.get_set'] using r10

private theorem outer {N} (call : Called c lines a m0 ret_) (pre : Pre E) :
    ∀ count n codes vec b m, n + count = mx → At c a m0 b n vec → Held c a m0 m codes →
      b.rip = pc a 0x2a →
      (∀ b' m', Keeps c a m0 b' → Held c a m0 m' (outerFold L na n (count + 1) (codes, vec)).1 →
        b'.rip = pc a 0x86 → Go c a m0 ret_ N b' m') →
      Go c a m0 ret_ (N + (count + 1) * (7 * na + 24)) b m := by
  intro count
  have top : mx < 2 ^ 31 := pre.maxSmall
  induction count with
  | zero =>
    intro n codes vec b m total here held ip exit
    refine (inner (N := N + 4) call pre (by omega) here held ip ?_).mono (by omega)
    intro b1 m1 here1 held1 ip1
    refine latch call pre (by omega) here1 held1 ip1 (fun _ b2 keeps ip2 => ?_)
      (fun more => absurd total more)
    refine exit b2 m1 keeps ?_ ip2
    rw [outerFold_succ]
    exact held1
  | succ count ih =>
    intro n codes vec b m total here held ip exit
    refine (inner (N := N + (count + 1) * (7 * na + 24) + 4) call pre (by omega) here held ip
      ?_).mono (by rw [Nat.succ_mul (count + 1)]; omega)
    intro b1 m1 here1 held1 ip1
    refine latch call pre (by omega) here1 held1 ip1 (fun last => absurd last (by omega))
      (fun _ b2 here2 ip2 => ?_)
    refine ih (n + 1) _ _ b2 m1 (by omega) here2 held1 ip2 ?_
    intro b3 m3 keeps held3 ip3
    rw [outerFold_succ] at exit
    exact exit b3 m3 keeps held3 ip3

/-! ### Entry and return -/

/-- RET at 0x87, once the registers are as the caller left them. -/
private theorem done {b m} (call : Called c lines a m0 ret_) (pre : Pre E)
    (frame : Frame E 8 post m) (ip : b.rip = pc a 0x87)
    (rsp : b.gpr.get .rsp = a.gpr.get .rsp)
    (saved : ∀ g ∈ [Gpr.rbx, .rbp, .r12, .r13, .r14, .r15], b.gpr.get g = a.gpr.get g)
    (df : b.flags.df = false)
    (result : PointsTo c.k.space c.f m .read code (codeBytes (assignCodes L mn mx))) :
    Go c a m0 ret_ 1 b m := by
  have slot : PointsTo c.k.space c.f m .read tos ret_.toBytes := by
    refine PointsTo.of_frame (e := E) call.slot (fun k hk => ?_) frame
    have apart : code + 4 * na ≤ tos - 8 ∨ tos + 8 ≤ code := pre.code_stack
    have eight : ret_.toBytes.length = 8 := rfl
    have aligned : tos % 16 = 8 := call.aligned
    change ¬(code ≤ tos + k ∧ tos + k < code + 4 * na) ∧ ¬(tos + k < tos ∧ tos ≤ tos + k + 8)
    omega
  refine step (N := 0) call pre 44 (by decide) (by decide) frame ip ?_
  intro s saved' flag plain restarts space foot
  have aligned : (a.gpr.get .rsp).toNat % 16 = 8 := call.aligned
  refine ret (target := ret_) plain restarts ?_ ?_ ?_ call.target ?_
  · change (b.gpr.get .rsp).toNat % 8 = 0
    rw [rsp]
    omega
  · change (b.gpr.get .rsp).toNat < 2 ^ 47
    rw [rsp]
    exact call.low
  · change PointsTo s.space s.footprint m .read (b.gpr.get .rsp).toNat ret_.toBytes
    rw [rsp, space, foot]
    exact guardedRead slot
  have other : ∀ g ∈ [Gpr.rbx, .rbp, .r12, .r13, .r14, .r15],
      (b.gpr.set .rsp (b.gpr.get .rsp + 8#64)).get g = a.gpr.get g := by
    intro g member
    have ne : g ≠ .rsp := by
      rintro rfl
      exact absurd member (by decide)
    rw [Table.get_set', ite_eq_right ne]
    exact saved g member
  refine Within.done frame ⟨rfl, ?_, other, ?_, result⟩
  · change (b.gpr.set .rsp (b.gpr.get .rsp + 8#64)).get .rsp = a.gpr.get .rsp + 8#64
    rw [Table.get_set', ite_eq_left rfl, rsp]
  · exact df.trans call.direction.symm

/-- The stack pointer after PUSH. -/
private theorem pushed (call : Called c lines a m0 ret_) :
    (a.gpr.get .rsp - 8#64).toNat = tos - 8 := by
  have aligned : (a.gpr.get .rsp).toNat % 16 = 8 := call.aligned
  change BitVec.toNat (a.gpr.get .rsp - 8#64) = BitVec.toNat (a.gpr.get .rsp) - 8
  rw [BitVec.toNat_sub_of_le]
  · rfl
  · rw [BitVec.le_def]
    change 8 ≤ (a.gpr.get .rsp).toNat
    omega

/-- POP and RET, with the codes written. -/
private theorem finish {b m codes} (call : Called c lines a m0 ret_) (pre : Pre E)
    (keeps : Keeps c a m0 b) (held : Held c a m0 m codes) (ip : b.rip = pc a 0x86)
    (oracle : codes = assignCodes L mn mx) : Go c a m0 ret_ 2 b m := by
  have result : PointsTo c.k.space c.f m .read code (codeBytes (assignCodes L mn mx)) := by
    rw [← oracle, codeBytes]
    refine words _ fun i hi => ?_
    have within : i < na := by simpa [held.size] using hi
    have at_i : codes.toList[i] = codes[i]! := by
      rw [getElem!_pos codes i (by simpa using hi), Array.getElem_toList]
    rw [at_i]
    refine PointsTo.read_of_write (held.words i within) fun k hk => ?_
    rw [le32_length] at hk
    obtain ⟨p, found, allowed⟩ := pre.codeRead (4 * i + k) (by
      change 4 * i + k < 4 * na; omega)
    exact ⟨p, by rw [Nat.add_assoc]; exact found, allowed⟩
  have at8 := pushed call
  have aligned : tos % 16 = 8 := call.aligned
  have low : tos < 2 ^ 47 := call.low
  refine step (N := 1) call pre 43 (by decide) (by decide) held.frame ip ?_
  intro s saved flag plain restarts space foot
  refine .pop (sp := a.gpr.get .rsp - 8#64) (v := a.gpr.get .rbx) plain restarts
    (by rw [at8]; omega) (by rw [at8]; omega) keeps.rsp ?_ ?_
  · rw [at8, space, foot]
    exact guardedRead held.saved
  rw [BitVec.sub_add_cancel]
  refine done call pre held.frame rfl ?_ ?_ keeps.df result
  · simp [IntRegs.set, Table.get_set']
  · intro g member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [IntRegs.set, Table.get_set', reduceCtorEq, ↓reduceIte]
    all_goals exact keeps.kept _ (by decide)

/-- Where the loops start: the codes as they are, and RBX just pushed. -/
private def initial (c : Context) (a : IntRegs) (m0 : Contents) : Array Nat :=
  Array.ofFn (n := alphaSize (entry c a m0)) fun i =>
    let la := codeBase (entry c a m0) + 4 * i.val
    (Bits.ofBytes 32 [byteAt c.k.space m0 la, byteAt c.k.space m0 (la + 1),
      byteAt c.k.space m0 (la + 2), byteAt c.k.space m0 (la + 3)]).toNat

private theorem push (call : Called c lines a m0 ret_) (pre : Pre E) :
    Held c a m0 (c.k.space.store m0 (tos - 8) (a.gpr.get .rbx).toBytes) (initial c a m0) ∧
    PointsTo c.k.space (guarded c.f (Frame E 8 post)) m0 .write (tos - 8)
      ((List.range 8).map fun k => byteAt c.k.space m0 (tos - 8 + k)) := by
  have aligned : tos % 16 = 8 := call.aligned
  have apart : code + 4 * na ≤ tos - 8 ∨ tos + 8 ≤ code := pre.code_stack
  -- bytes that may be read and written
  have both : ∀ la count, Mapped c.k.space c.f .read la count →
      Mapped c.k.space c.f .write la count →
      PointsTo c.k.space c.f m0 .write la
        ((List.range count).map fun k => byteAt c.k.space m0 (la + k)) := by
    intro la count read write
    refine ⟨fun k b found => ?_⟩
    obtain ⟨within, value⟩ := List.getElem?_eq_some_iff.1 found
    rw [List.length_map, List.length_range] at within
    obtain ⟨p, at_write, allowed⟩ := write k within
    obtain ⟨p', at_read, _⟩ := read k within
    obtain rfl := AddressSpace.address_unique at_read at_write
    refine ⟨_, at_write, ?_, allowed⟩
    rw [← value, List.getElem_map, List.getElem_range, byteAt, at_read, Option.elim_some]
  have old := both (tos - 8) 8 pre.stackRead pre.stackWrite
  have eight : (a.gpr.get .rbx).toBytes.length = 8 := rfl
  have mapped : ∀ k < (a.gpr.get .rbx).toBytes.length,
      ∃ p, c.k.space.lookup .write (tos - 8 + k) = some p := fun k hk =>
    have ⟨p, found, _⟩ := pre.stackWrite k (eight ▸ hk)
    ⟨p, found⟩
  have sole : ∀ k < (a.gpr.get .rbx).toBytes.length, Sole c.k.space (tos - 8 + k) :=
    fun k hk => pre.stackSole k (eight ▸ hk)
  have scratch : ∀ k < 8, tos - 8 + k < tos ∧ tos ≤ tos - 8 + k + 8 := fun k hk => by omega
  have start : Frame E 8 post m0 := fun _ _ _ _ _ _ => rfl
  refine ⟨⟨Frame.store start mapped sole fun k hk => .inr (scratch k (eight ▸ hk)),
    by simp [initial], fun i hi => ?_, ?_⟩, ?_⟩
  · have word : le32 (initial c a m0)[i]! = (List.range 4).map
        (fun k => byteAt c.k.space m0 (code + 4 * i + k)) := by
      rw [getElem!_pos _ i (by simpa [initial] using hi)]
      simp only [initial, Array.getElem_ofFn]
      rw [le32_ofBytes]
      rfl
    have piece : ∀ kind, Mapped c.k.space c.f kind code (4 * na) →
        Mapped c.k.space c.f kind (code + 4 * i) 4 := by
      intro kind all k hk
      obtain ⟨p, found, allowed⟩ := all (4 * i + k) (by omega)
      exact ⟨p, by rw [Nat.add_assoc]; exact found, allowed⟩
    rw [word]
    refine PointsTo.store_apart (both _ 4 (piece _ pre.codeRead) (piece _ pre.codeWrite))
      mapped sole ?_
    rw [List.length_map, List.length_range, eight]
    omega
  · have room : PointsTo c.k.space c.f m0 .read (tos - 8)
        ((List.range 8).map fun k => byteAt c.k.space m0 (tos - 8 + k)) :=
      PointsTo.read_of_write old (by simpa using pre.stackRead)
    exact PointsTo.store_same room old sole (by simp [eight])
  · refine PointsTo.guarded_frame (e := E) old (fun k hk => ?_) (fun k hk => .inr ?_)
    · exact pre.stackSole k (by simpa using hk)
    · exact scratch k (by simpa using hk)

/-- From entry to return. -/
private theorem execute (call : Called c lines a m0 ret_) (pre : Pre E) :
    Go c a m0 ret_ ((mx - mn + 1) * (7 * na + 24) + 10) a m0 := by
  have size : na < 2 ^ 31 := pre.sizeSmall
  have bottom : mn < 2 ^ 31 := pre.minSmall
  have top : mx < 2 ^ 31 := pre.maxSmall
  have start : Frame E 8 post m0 := fun _ _ _ _ _ _ => rfl
  have rdx : (a.gpr.get .rdx).slice 0 32 = BitVec.ofNat 32 mn := (ofNat32_toNat _)
  have rcx : (a.gpr.get .rcx).slice 0 32 = BitVec.ofNat 32 mx := (ofNat32_toNat _)
  have r8 : (a.gpr.get .r8).slice 0 32 = BitVec.ofNat 32 na := (ofNat32_toNat _)
  -- CMP edx, ecx
  refine step (N := (mx - mn + 1) * (7 * na + 24) + 9) call pre 0 (by decide) (by decide) start
    (by change a.rip = BitVec.ofNat 64 a.rip.toNat; simp) ?_
  intro s saved flag plain restarts space foot
  refine cmp32 ?_
  -- JG: minLen > maxLen
  refine step (N := (mx - mn + 1) * (7 * na + 24) + 8) call pre 1 (by decide) (by decide) start
    rfl ?_
  intro s saved flag plain restarts space foot
  have greater : ∀ f, Cond.greater.holds (compareFlags ((a.gpr.get .rdx).slice 0 32)
      ((a.gpr.get .rcx).slice 0 32) f) = decide (mx < mn) := by
    intro f
    rw [rdx, rcx]
    exact greater_compare32 mn mx f bottom top
  refine branch call 0x8 0x87 rfl (by decide) (by decide) (fun taken => ?_) (fun entered => ?_)
  · have reversed : mx < mn := of_decide_eq_true ((greater _).symm.trans taken)
    have empty : na = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro positive
      have h := pre.inRange 0 positive
      change mn ≤ L[0]! ∧ L[0]! ≤ mx at h
      omega
    have nothing : codeBytes (assignCodes L mn mx) = [] := by
      have h : (assignCodes L mn mx).size = 0 := by
        rw [assignCodes_eq_outerFold, outerFold_size]
        simpa [lengths] using empty
      rw [codeBytes, Array.eq_empty_of_size_eq_zero h]
      rfl
    refine Within.mono (N := 1) (done call pre start ?_ ?_ (fun _ _ => ?_) ?_ ?_) (by omega)
    · exact rfl
    · exact rfl
    · exact rfl
    · exact call.direction
    · rw [nothing]
      exact .nil
  have ordered : mn ≤ mx := by
    have h := of_decide_eq_false ((greater _).symm.trans entered)
    omega
  obtain ⟨held, room⟩ := push call pre
  have at8 := pushed call
  have aligned : tos % 16 = 8 := call.aligned
  have low : tos < 2 ^ 47 := call.low
  -- PUSH rbx
  refine step (N := (mx - mn + 1) * (7 * na + 24) + 7) call pre 2 (by decide) (by decide) start
    rfl ?_
  intro s saved flag plain restarts space foot
  refine .push (sp := a.gpr.get .rsp - 8#64)
    (old := (List.range 8).map fun k => byteAt c.k.space m0 (tos - 8 + k)) plain restarts
    (by rw [at8]; omega) (by rw [at8]; omega) (by exact (BitVec.sub_add_cancel _ _).symm) ?_
    (by simp) ?_
  · rw [at8, space, foot]
    exact room
  rw [at8, space]
  -- MOV eax, r8d
  refine step (N := (mx - mn + 1) * (7 * na + 24) + 6) call pre 3 (by decide) (by decide)
    held.frame rfl ?_
  intro s saved flag plain restarts space foot
  refine mov32 ?_
  -- MOV r9d, eax
  refine step (N := (mx - mn + 1) * (7 * na + 24) + 5) call pre 4 (by decide) (by decide)
    held.frame rfl ?_
  intro s saved flag plain restarts space foot
  refine mov32 ?_
  -- AND r9d, 0x7ffffffe
  refine step (N := (mx - mn + 1) * (7 * na + 24) + 4) call pre 5 (by decide) (by decide)
    held.frame rfl ?_
  intro s saved flag plain restarts space foot
  refine alu32Imm .and fun f df => ?_
  -- XOR r10d, r10d
  refine step (N := (mx - mn + 1) * (7 * na + 24) + 3) call pre 6 (by decide) (by decide)
    held.frame rfl ?_
  intro s saved flag plain restarts space foot
  refine alu32 .xor fun f1 df1 => ?_
  -- JMP to the first length
  refine step (N := (mx - mn + 1) * (7 * na + 24) + 2) call pre 7 (by decide) (by decide)
    held.frame rfl ?_
  intro s saved flag plain restarts space foot
  refine jump call _ 0x2a rfl (by decide) (by decide) ?_
  have eax : word (a.gpr.get .r8) = BitVec.ofNat 64 na := by
    rw [word, r8, zext_ofNat _ (by omega)]
  have again : word (BitVec.ofNat 64 na) = BitVec.ofNat 64 na := by
    rw [word]
    have h : Bits.slice (BitVec.ofNat 64 na) 0 32 = BitVec.ofNat 32 na := by
      apply BitVec.eq_of_toNat_eq
      simp [Bits.slice, Bits.zext]
    rw [h, zext_ofNat _ (by omega)]
  have masked : Bits.zext 64 (AluOp.apply (Bits.slice (BitVec.ofNat 64 na) 0 32) 0x7ffffffe#32 .and) =
      BitVec.ofNat 64 (2 * (na / 2)) := by
    change Bits.zext 64 (Bits.slice (BitVec.ofNat 64 na) 0 32 &&& 0x7ffffffe#32) = _
    have h : Bits.slice (BitVec.ofNat 64 na) 0 32 &&& 0x7ffffffe#32 =
        BitVec.ofNat 32 (2 * (na / 2)) := by
      apply BitVec.eq_of_toNat_eq
      have slice : (Bits.slice (BitVec.ofNat 64 na) 0 32).toNat = na := by
        change BitVec.toNat _ = _
        simp [Bits.slice, Bits.zext]
        omega
      change BitVec.toNat (Bits.slice (BitVec.ofNat 64 na) 0 32 &&& 0x7ffffffe#32) =
        BitVec.toNat (BitVec.ofNat 32 (2 * (na / 2)))
      have target : BitVec.toNat (BitVec.ofNat 32 (2 * (na / 2))) = 2 * (na / 2) := by
        rw [BitVec.toNat_ofNat]
        omega
      rw [BitVec.toNat_and, target]
      change BitVec.toNat (Bits.slice (BitVec.ofNat 64 na) 0 32) &&& 0x7ffffffe = _
      rw [show BitVec.toNat (Bits.slice (BitVec.ofNat 64 na) 0 32) = na from slice,
        and_even na size]
    rw [h, zext_ofNat _ (by omega)]
  have nought : ∀ v : Bits 32, Bits.zext 64 (AluOp.apply v v .xor) =
      Bits.zext 64 (BitVec.ofNat 32 0) := by
    intro v
    change Bits.zext 64 (v ^^^ v) = _
    rw [BitVec.xor_self]
  have entered_ : At c a m0
      { rip := pc a 0x2a,
        gpr := (((((a.set .rsp (a.gpr.get .rsp - 8#64)).set .rax (BitVec.ofNat 64 na)).set .r9
          (BitVec.ofNat 64 na)).set .r9 (BitVec.ofNat 64 (2 * (na / 2)))).set .r10
          (Bits.zext 64 (BitVec.ofNat 32 0))).gpr,
        flags := f1 } mn 0 := by
    refine ⟨⟨fun g member => ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · have ne : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .r9 ∧ g ≠ .r10 := by
        revert member
        cases g <;> decide
      simp [IntRegs.set, Table.get_set', ne]
    · simp [IntRegs.set, Table.get_set']
    · simp [IntRegs.set, Table.get_set']
    · simp [IntRegs.set, Table.get_set']
    · exact df1.trans (df.trans call.direction)
    · simpa [IntRegs.set, Table.get_set'] using rdx
    · simp [IntRegs.set, Table.get_set', low_zext]
  have loops := outer (N := 2) call pre (mx - mn) mn (initial c a m0) 0 _ _ (by omega) entered_
    held rfl (fun b' m' keeps held' ip' => by
      refine finish call pre keeps held' ip' ?_
      have all : (outerFold L (L).size mn (mx + 1 - mn) (initial c a m0, 0)).1 =
          assignCodes L mn mx :=
        outerFold_eq_assignCodes L _ mn mx (by simp [initial, lengths]) (fun i hi => by
          have h := pre.inRange i (by simpa [lengths] using hi)
          exact h)
      rw [show (L).size = na by simp [lengths], show mx + 1 - mn = mx - mn + 1 by omega] at all
      exact all)
  have final := loops.mono (M := (mx - mn + 1) * (7 * na + 24) + 2) (by omega)
  simpa [IntRegs.set, Table.get_set', eax, again, masked, nought] using final

/-- `BZ2_hbAssignCodes` returns, keeps what System V says, leaves in `code` the codes of the
Oracle's `assignCodes`, and changes no other byte but the eight below the return address. -/
theorem correct : CallOk lines 8 Pre
    ⟨fun e la => codeBase e ≤ la ∧ la < codeBase e + 4 * alphaSize e,
     fun e _ m => PointsTo e.space e.rights m .read (codeBase e)
       (codeBytes (assignCodes (lengths e) (minLen e) (maxLen e)))⟩ := by
  intro c a m0 ret_ call _ pre
  exact ⟨_, execute call pre _ (Nat.le_refl _)⟩

end Bzip2Amd64.Fn.BZ2_hbAssignCodes
