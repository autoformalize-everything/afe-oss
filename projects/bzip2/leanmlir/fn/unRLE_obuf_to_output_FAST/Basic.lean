import unRLE_obuf_to_output_FAST.View
import Bzip2.Oracle.Stream.Decompress.Output

/-!
# `unRLE_obuf_to_output_FAST`: the objects the function reads and writes

`unRLE_obuf_to_output_FAST (DState* s)` (`bzlib.c:535-682`) works on:
* the `DState` at `s` (`ps`), whose fields it reads and writes at the byte offsets of
  `%struct.DState` (`ir.ll:3`; the importer's `getelementptr` offsets in `Program.lean`):
  `strm` 0 (a pointer), `state_out_ch` 12, `state_out_len` 16, `blockRandomised` 20, `rNToGo` 24,
  `rTPos` 28, `blockSize100k` 40, `tPos` 60, `k0` 64, `nblock_used` 1092, `tt` 3152 (a pointer),
  `calculatedBlockCRC` 3184, `save_nblock` 64080;
* the `bz_stream` at `s->strm` (`pz`): `next_out` 24 (a pointer), `avail_out` 32,
  `total_out_lo32` 36, `total_out_hi32` 40 (`%struct.bz_stream`, `ir.ll:4`);
* the output buffer at `next_out` (`po`), `avail_out` (`av`) bytes;
* the block `tt` at `s->tt` (`pt`), `UInt32` words;
* the globals `BZ2_crc32Table` (`pc`, 256 words, `crctable.c`) and `BZ2_rNums` (`pr`, 512
  words, `randtable.c`).

`Ctx` holds these pointers and the values the call does not change; `Ctx.Ok` says the six ranges
do not overlap where one is written while another is read, and that the pointers the function
stores have SLLVM's encoding (patch 0004: block id below `2^24`, offset below `2^40`). `Const`
is what the memory holds that the call does not change, `Fl` the fields it changes, `M` the
memory with fields `Fl`, and the `ld_*`/`wr_*`/`M.*` lemmas are the loads and stores of each
field.
-/

namespace Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST

open LeanMLIR Bzip2LeanMLIR.CFG

/-- Unfold a node's denotation into `EffectM` code: `sllvm_denote`, plus `select` and `xor` (as
`mainGtU`'s `gtu_denote`) and `and`, which upstream are compositions like `icmp`. -/
macro "un_denote" : tactic => `(tactic|(
  simp -failIfUnchanged only [SLLVM.Op.icmp, InstCombine.LLVM.Op.icmp, SLLVM.Op.select,
    InstCombine.LLVM.Op.select, SLLVM.Op.xor, InstCombine.LLVM.Op.xor, SLLVM.Op.and,
    InstCombine.LLVM.Op.and, Function.comp_apply]
  simp_peephole
  simp -failIfUnchanged only [bind_map_left, map_bind, Ctxt.Valuation.ofHVector_cons,
    Ctxt.Valuation.ofHVector_nil]
  simp_sllvm))

/-- The slots of `fn`. -/
abbrev St := State fn.tys

/-! ### Pointers in memory -/

/-- A pointer as patch 0004 stores it: the block id in bits 40 to 63, the offset in bits 0 to 39. -/
def enc (p : Pointer) : BitVec 64 := BitVec.ofNat 64 (p.id.id * 2 ^ 40 + p.offset.toNat)

/-- A pointer that has that encoding. -/
def Enc (p : Pointer) : Prop := p.id.id < 2 ^ 24 ∧ p.offset.toNat < 2 ^ 40

theorem enc_toNat {p : Pointer} (h : Enc p) : (enc p).toNat = p.id.id * 2 ^ 40 + p.offset.toNat := by
  unfold enc
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := h.1; have := h.2
  omega

theorem intToPtr_enc {p : Pointer} (h : Enc p) :
    SLLVM.intToPtr (PoisonOr.value (enc p)) = PoisonOr.value p := by
  have h1 := enc_toNat h
  have h2 := h.2
  show PoisonOr.value _ = _
  rcases p with ⟨⟨i⟩, o⟩
  simp only [SLLVM.ptrOffsetBits] at h1 h2 ⊢
  congr 1
  congr 1
  · congr 1
    rw [h1]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [h1, BitVec.toNat_ofNat]
    omega

theorem ptrToInt_enc {p : Pointer} (h : Enc p) :
    SLLVM.ptrToInt (PoisonOr.value p) = PoisonOr.value (enc p) := by
  show (if p.id.id < 2 ^ (64 - SLLVM.ptrOffsetBits) ∧ p.offset.toNat < 2 ^ SLLVM.ptrOffsetBits then
    PoisonOr.value _ else PoisonOr.poison) = _
  simp only [SLLVM.ptrOffsetBits, show 64 - 40 = 24 from rfl]
  rw [if_pos (show p.id.id < 2 ^ 24 ∧ p.offset.toNat < 2 ^ 40 from h)]
  rfl

/-- `ptradd` of a value. -/
theorem ptradd_val (p : Pointer) (x : BitVec 64) :
    SLLVM.ptradd (PoisonOr.value p) (PoisonOr.value x) =
      PoisonOr.value ({ id := p.id, offset := p.offset + x } : Pointer) := rfl

theorem toNat_add_lit (o : BitVec 64) (k : Nat) (h : o.toNat + k < 2 ^ 64) :
    (o + BitVec.ofInt 64 (k : Int)).toNat = o.toNat + k := by
  rw [BitVec.toNat_add]
  have : (BitVec.ofInt 64 (k : Int)).toNat = k := by
    rw [BitVec.toNat_ofInt]
    have : (k : Int) % ((2 ^ 64 : Nat) : Int) = (k : Int) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [this]
    rfl
  rw [this]
  omega

theorem toNat_add_nat (o : BitVec 64) (k : Nat) (h : o.toNat + k < 2 ^ 64) :
    (o + BitVec.ofNat 64 k).toNat = o.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-! ### The call's objects -/

/-- What one call works on and does not change: the pointers (see the module doc), `tt`, the
`save_nblock` (`nb`) and `blockSize100k` (`bs`) of the block, and the room `av` on entry. -/
structure Ctx where
  ps : Pointer
  pz : Pointer
  po : Pointer
  pt : Pointer
  pc : Pointer
  pr : Pointer
  tt : Array UInt32
  nb : Nat
  bs : Nat
  av : Nat

/-- The facts about the pointers that the proof needs. -/
structure Ctx.Ok (c : Ctx) : Prop where
  /-- The `DState`'s first 64084 bytes, the `bz_stream`'s first 44, `tt` and the tables lie
  inside the 64-bit offsets. -/
  sD : c.ps.offset.toNat + 64084 < 2 ^ 64
  sC : c.pc.offset.toNat + 1024 < 2 ^ 64
  sR : c.pr.offset.toNat + 2048 < 2 ^ 64
  sT : c.pt.offset.toNat + 4 * c.tt.size < 2 ^ 64
  /-- `s->strm` and `s->tt` are pointers with an encoding (they are loaded from memory). -/
  ez : Enc c.pz
  et : Enc c.pt
  /-- The output buffer has an encoding up to its end: `next_out` is stored back after it moved
  by up to `avail_out` bytes. -/
  eo : c.po.id.id < 2 ^ 24
  oo : c.po.offset.toNat + c.av < 2 ^ 40
  /-- The ranges written (`DState`, `bz_stream`, output) do not overlap each other nor the ranges
  read (`tt`, the tables). -/
  dZ : Disj c.ps.id (8 * c.ps.offset.toNat) (8 * (c.ps.offset.toNat + 64084)) c.pz.id (8 * (c.pz.offset.toNat + 24)) (8 * (c.pz.offset.toNat + 44))
  dO : Disj c.ps.id (8 * c.ps.offset.toNat) (8 * (c.ps.offset.toNat + 64084)) c.po.id (8 * c.po.offset.toNat) (8 * (c.po.offset.toNat + c.av))
  dT : Disj c.ps.id (8 * c.ps.offset.toNat) (8 * (c.ps.offset.toNat + 64084)) c.pt.id (8 * c.pt.offset.toNat) (8 * (c.pt.offset.toNat + 4 * c.tt.size))
  dC : Disj c.ps.id (8 * c.ps.offset.toNat) (8 * (c.ps.offset.toNat + 64084)) c.pc.id (8 * c.pc.offset.toNat) (8 * (c.pc.offset.toNat + 1024))
  dR : Disj c.ps.id (8 * c.ps.offset.toNat) (8 * (c.ps.offset.toNat + 64084)) c.pr.id (8 * c.pr.offset.toNat) (8 * (c.pr.offset.toNat + 2048))
  zO : Disj c.pz.id (8 * (c.pz.offset.toNat + 24)) (8 * (c.pz.offset.toNat + 44)) c.po.id (8 * c.po.offset.toNat) (8 * (c.po.offset.toNat + c.av))
  zT : Disj c.pz.id (8 * (c.pz.offset.toNat + 24)) (8 * (c.pz.offset.toNat + 44)) c.pt.id (8 * c.pt.offset.toNat) (8 * (c.pt.offset.toNat + 4 * c.tt.size))
  zC : Disj c.pz.id (8 * (c.pz.offset.toNat + 24)) (8 * (c.pz.offset.toNat + 44)) c.pc.id (8 * c.pc.offset.toNat) (8 * (c.pc.offset.toNat + 1024))
  zR : Disj c.pz.id (8 * (c.pz.offset.toNat + 24)) (8 * (c.pz.offset.toNat + 44)) c.pr.id (8 * c.pr.offset.toNat) (8 * (c.pr.offset.toNat + 2048))
  oT : Disj c.po.id (8 * c.po.offset.toNat) (8 * (c.po.offset.toNat + c.av)) c.pt.id (8 * c.pt.offset.toNat) (8 * (c.pt.offset.toNat + 4 * c.tt.size))
  oC : Disj c.po.id (8 * c.po.offset.toNat) (8 * (c.po.offset.toNat + c.av)) c.pc.id (8 * c.pc.offset.toNat) (8 * (c.pc.offset.toNat + 1024))
  oR : Disj c.po.id (8 * c.po.offset.toNat) (8 * (c.po.offset.toNat + c.av)) c.pr.id (8 * c.pr.offset.toNat) (8 * (c.pr.offset.toNat + 2048))

/-- The bits the call may change once it has written `n` bytes of output: the `DState` fields
`state_out_ch` (12), `state_out_len` (16), `rNToGo` and `rTPos` (24 to 31), `tPos` and `k0` (60
to 67), `nblock_used` (1092), `tt` (3152, stored back unchanged) and `calculatedBlockCRC` (3184);
the `bz_stream`'s `next_out`, `avail_out`, `total_out_lo32` and `total_out_hi32` (24 to 43); the
first `n` bytes of the output buffer. The rest of the buffer is not among them: the C stores each
byte at `next_out` (in the plain loop at its copy `cs_next_out`, `bzlib.c:599`) and then moves
that pointer on by one (`bzlib.c:547-550`, `615-618`, `626-628`), so after `n` bytes only the
first `n` bytes from `next_out`'s value on entry have been written. -/
def W (c : Ctx) (n : Nat) (b : BlockId) (k : Nat) : Prop :=
  (b = c.ps.id ∧ (8 * (c.ps.offset.toNat + 12) ≤ k ∧ k < 8 * (c.ps.offset.toNat + 13) ∨
    8 * (c.ps.offset.toNat + 16) ≤ k ∧ k < 8 * (c.ps.offset.toNat + 20) ∨
    8 * (c.ps.offset.toNat + 24) ≤ k ∧ k < 8 * (c.ps.offset.toNat + 32) ∨
    8 * (c.ps.offset.toNat + 60) ≤ k ∧ k < 8 * (c.ps.offset.toNat + 68) ∨
    8 * (c.ps.offset.toNat + 1092) ≤ k ∧ k < 8 * (c.ps.offset.toNat + 1096) ∨
    8 * (c.ps.offset.toNat + 3152) ≤ k ∧ k < 8 * (c.ps.offset.toNat + 3160) ∨
    8 * (c.ps.offset.toNat + 3184) ≤ k ∧ k < 8 * (c.ps.offset.toNat + 3188))) ∨
  (b = c.pz.id ∧ (8 * (c.pz.offset.toNat + 24)) ≤ k ∧ k < (8 * (c.pz.offset.toNat + 44))) ∨
  (b = c.po.id ∧ (8 * c.po.offset.toNat) ≤ k ∧ k < (8 * (c.po.offset.toNat + n)))

/-- What the memory holds and the call does not change: the ranges are live, `s->strm`, `s->tt`,
`blockRandomised` (the byte `rb`), `blockSize100k`, `save_nblock`, `tt`'s words and the two
tables. -/
structure Const (c : Ctx) (rb : BitVec 8) (s : GlobalState) : Prop where
  inD : InB s c.ps.id (8 * c.ps.offset.toNat) (8 * 64084)
  inZ : InB s c.pz.id (8 * (c.pz.offset.toNat + 24)) (8 * 20)
  inO : InB s c.po.id (8 * c.po.offset.toNat) (8 * c.av)
  strm : rdB s c.ps.id (8 * c.ps.offset.toNat) 64 = enc c.pz
  ttp : rdB s c.ps.id (8 * (c.ps.offset.toNat + 3152)) 64 = enc c.pt
  rnd : rdB s c.ps.id (8 * (c.ps.offset.toNat + 20)) 8 = rb
  bs : rdB s c.ps.id (8 * (c.ps.offset.toNat + 40)) 32 = BitVec.ofNat 32 c.bs
  nb : rdB s c.ps.id (8 * (c.ps.offset.toNat + 64080)) 32 = BitVec.ofNat 32 c.nb
  tt : ∀ i < c.tt.size, InB s c.pt.id (8 * (c.pt.offset.toNat + 4 * i)) 32 ∧
    rdB s c.pt.id (8 * (c.pt.offset.toNat + 4 * i)) 32 = c.tt[i]!.toBitVec
  crc : ∀ i < 256, InB s c.pc.id (8 * (c.pc.offset.toNat + 4 * i)) 32 ∧
    rdB s c.pc.id (8 * (c.pc.offset.toNat + 4 * i)) 32 = (Bzip2.Oracle.Crc.table[i]!).toBitVec
  rn : ∀ i < 512, InB s c.pr.id (8 * (c.pr.offset.toNat + 4 * i)) 32 ∧
    rdB s c.pr.id (8 * (c.pr.offset.toNat + 4 * i)) 32 =
      BitVec.ofNat 32 Bzip2.Oracle.Decompress.Block.Rand.rNums[i]!

/-- The fields the call changes, as bits, and the bytes it has written to the output buffer. -/
structure Fl where
  ch : BitVec 8
  len : BitVec 32
  rn : BitVec 32
  rp : BitVec 32
  tp : BitVec 32
  k0 : BitVec 32
  used : BitVec 32
  crc : BitVec 32
  next : BitVec 64
  avail : BitVec 32
  lo : BitVec 32
  hi : BitVec 32
  out : ByteArray

/-- The memory `s`, reached from `s0`: `Const`, the fields `f`, the bytes `f.out` at the start of
the output buffer, and nothing changed outside `W c f.out.size`: in particular the output buffer
past the bytes `f.out` holds what it held in `s0` (`M.tail`). -/
structure M (c : Ctx) (rb : BitVec 8) (s0 s : GlobalState) (f : Fl) : Prop where
  k : Const c rb s
  ch : rdB s c.ps.id (8 * (c.ps.offset.toNat + 12)) 8 = f.ch
  len : rdB s c.ps.id (8 * (c.ps.offset.toNat + 16)) 32 = f.len
  rn : rdB s c.ps.id (8 * (c.ps.offset.toNat + 24)) 32 = f.rn
  rp : rdB s c.ps.id (8 * (c.ps.offset.toNat + 28)) 32 = f.rp
  tp : rdB s c.ps.id (8 * (c.ps.offset.toNat + 60)) 32 = f.tp
  k0 : rdB s c.ps.id (8 * (c.ps.offset.toNat + 64)) 32 = f.k0
  used : rdB s c.ps.id (8 * (c.ps.offset.toNat + 1092)) 32 = f.used
  crc : rdB s c.ps.id (8 * (c.ps.offset.toNat + 3184)) 32 = f.crc
  next : rdB s c.pz.id (8 * (c.pz.offset.toNat + 24)) 64 = f.next
  avail : rdB s c.pz.id (8 * (c.pz.offset.toNat + 32)) 32 = f.avail
  lo : rdB s c.pz.id (8 * (c.pz.offset.toNat + 36)) 32 = f.lo
  hi : rdB s c.pz.id (8 * (c.pz.offset.toNat + 40)) 32 = f.hi
  out : ∀ i < f.out.size, rdB s c.po.id (8 * (c.po.offset.toNat + i)) 8 = (f.out.get! i).toBitVec
  room : f.out.size ≤ c.av
  frame : Frame s0 s (W c f.out.size)

end Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST
