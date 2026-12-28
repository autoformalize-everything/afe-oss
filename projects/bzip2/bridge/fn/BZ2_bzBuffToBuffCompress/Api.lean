import fn.BZ2_bzBuffToBuffCompress.Frame
import fn.BZ2_bzBuffToBuffCompress.Oracle
import fn.BZ2_bzCompress.Spec

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress

open Bzip2.Bridge
open BZ2_bzCompressInit (Outcome layout owner)
open BZ2_bzBuffToBuffDecompress (nullCallbacks)
open BZ2_bzDecompressInit (Address)
open private gaps from Bzip2.Oracle.Compress.MainSort

structure Args where
  dest : Ptr
  len : Address
  src : Ptr
  input : ByteArray
  cap : Nat
  level : BitVec 32
  v : BitVec 32
  wf : BitVec 32
  buf : handle_compress.Buffers
  crc : Address

def Args.n (a : Args) := BitVec.ofNat 32 a.input.size
def Args.initial (a : Args) := start a.level.toNat a.wf.toNat
def Args.answer (a : Args) := finish a.level.toNat a.wf.toNat a.input a.cap
def Args.layout (a : Args) (m : Mem) :=
  BZ2_bzCompressInit.layout nullCallbacks a.v (base m.size) (stateAt m)
    (oneAt m) (twoAt m) (tabAt m) a.crc

/-- An aligned and writable unsigned int. -/
def Length (m : Mem) (p : Address) (n : Nat) : Prop :=
  p.offset % 4 = 0 ∧ ∃ o, m[p.block]? = some o ∧ o.live = true ∧ o.writable = true ∧
    p.offset + 4 ≤ o.bytes.size ∧ readBytes o.bytes p.offset 4 = encode 32 (BitVec.ofNat 32 n)

structure Api (E : Env) (m : Mem) (a : Args) : Prop where
  valid : bad a.dest a.len.ptr a.src a.level a.v a.wf = false
  quiet : a.v.toInt < 2
  dest : Usable m a.dest
  src : Usable m a.src
  length : Length m a.len a.cap
  in_lt : a.input.size < 2^32
  out_lt : a.cap < 2^32
  inp : 0 < a.input.size → a.src = a.buf.inp.ptr ∧ ∃ o, m[a.buf.inp.block]? = some o ∧
    o.live = true ∧ a.buf.inp.offset + a.input.size ≤ o.bytes.size ∧
    ∀ i < a.input.size, o.bytes[a.buf.inp.offset + i]! = .val (a.input[i]!).toBitVec
  out : 0 < a.cap → a.dest = a.buf.out.ptr ∧ ∃ o, m[a.buf.out.block]? = some o ∧
    o.live = true ∧ o.writable = true ∧ a.buf.out.offset + a.cap ≤ o.bytes.size
  apart : 0 < a.input.size → 0 < a.cap → a.buf.inp.block = a.buf.out.block →
    a.buf.inp.offset + a.input.size ≤ a.buf.out.offset ∨
      a.buf.out.offset + a.cap ≤ a.buf.inp.offset
  len_out : 0 < a.cap → a.len.block = a.buf.out.block →
    a.len.offset + 4 ≤ a.buf.out.offset ∨ a.buf.out.offset + a.cap ≤ a.len.offset
  crc : ∃ ot, add_pair_to_block.Table E.glob m (m.size + 1) a.crc.block a.crc.offset ot
  incs : ∃ b o, E.glob "blocksort.c:incs" = .mem b 0 ∧ m[b]? = some o ∧
    o.live = true ∧ 56 ≤ o.bytes.size ∧
    ∀ k < 14, readBytes o.bytes (4 * k) 4 = encode 32 (BitVec.ofNat 32 gaps[k]!)
  tables : 0 < a.cap → a.buf.out.block ≠ a.crc.block ∧
    ∀ g d, E.glob "blocksort.c:incs" = .mem g d → a.buf.out.block ≠ g
  number : (Bzip2.Proofs.StreamInvariance.Roundtrip.Step.callOf a.initial .finish a.input
    a.cap).2.2.2.blockNo < 2^31

variable {E : Env} {m : Mem} {a : Args}

theorem Api.params (h : Api E m a) : BZ2_bzCompressInit.badParams a.level a.wf = false := by
  have hv := h.valid
  simp only [bad, Bool.or_eq_false_iff] at hv
  simp only [BZ2_bzCompressInit.badParams, Bool.or_eq_false_iff]
  tauto

theorem Api.level (h : Api E m a) : 1 ≤ a.level.toNat ∧ a.level.toNat ≤ 9 :=
  let H := BZ2_bzCompressInit.level_range h.params
  ⟨H.1, H.2.1⟩

theorem Api.len_lt (h : Api E m a) : a.len.block < m.size := by
  obtain ⟨_, _, ho, _⟩ := h.length
  exact bsW.lt_size_of_get? ho

theorem Api.out_lt_size (h : Api E m a) (nz : 0 < a.cap) : a.buf.out.block < m.size := by
  obtain ⟨_, _, ho, _⟩ := h.out nz
  exact bsW.lt_size_of_get? ho

theorem Args.not_own (a : Args) {m : Mem} {b : Nat} (hb : b < m.size) :
    ¬ handle_compress.Own (a.layout m) b := by
  simp only [handle_compress.Own, Args.layout, BZ2_bzCompressInit.layout, owner]
  omega

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress
