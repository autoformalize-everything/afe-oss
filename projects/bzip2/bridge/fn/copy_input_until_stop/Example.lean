import fn.copy_input_until_stop.Spec
import fn.copy_input_until_stop.Stack
import fn.add_pair_to_block.CrcTable

/-!
# Both loops on a small input, with no stack at all

A level-1 stream with a run of three `'A'`s pending and an empty block, and the input `BCC`, which
is in the same object as the `bz_stream` (a caller's struct that holds both). `total_in` is
`2 ^ 32 - 1`, so that `total_in_lo32` wraps and `total_in_hi32` counts (`bzlib.c:306`).

* `hyps_running`, `hyps_finishing`, `hist`: the hypotheses of the theorems hold here, so they can
  be met.
* The `#guard`s run the lifted code, with the lifted `add_pair_to_block` as its callee, and compare
  the result with the theorem's: all three bytes in the running mode; two of them in the finishing
  mode with `avail_in_expect = 2`; none without input, `next_in` then being null; and all three
  again with the input in the block's own object (`input_in_block`).

Everything runs with `E.stack = 0`: the stack bound of 0 bytes is reached with nothing to spare.
-/

namespace Bzip2.Bridge.Fn.copy_input_until_stop.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.copy_input_until_stop
open Bzip2.Oracle Bzip2.Oracle.Compress.Blocks

set_option maxRecDepth 100000

/-- The Oracle's state: three `'A'`s pending. `e` is `avail_in_expect`. -/
def S (mode : Stream.Compress.Mode) (e : Nat) : Stream.Compress.State :=
  { level := 1, workFactor := 30, mode, availInExpect := e, rl := { ch := some 65, len := 3 } }

/-- `BCC`: `B` ends the run of `'A'`s (`bzlib.c:278`), the first `C` takes the fast track
(`bzlib.c:266-271`), and the second one lengthens the run (`bzlib.c:282`). -/
def input : ByteArray := ⟨#[66, 67, 67]⟩

/-- `BZ2_crc32Table`, object 0. -/
def table : Obj := Globals.BZ2_crc32Table.obj fun _ => .null

/-- The `EState`, object 1: `strm`, `mode`, `avail_in_expect`, `block`, `state_in_ch`,
`state_in_len`, `nblockMAX` and `blockCRC`; the other bytes are 0. -/
def os (mode : Stream.Compress.Mode) (e : Nat) : Obj where
  bytes :=
    let z : Array Byte := Array.replicate 652 (.val 0)
    let z := writeBytes z 0 (encodePtr (.mem 3 0))
    let z := writeBytes z 8 (encode 32 (BitVec.ofNat 32 (modeVal mode)))
    let z := writeBytes z 16 (encode 32 (BitVec.ofNat 32 e))
    let z := writeBytes z 64 (encodePtr (.mem 2 0))
    let z := writeBytes z 92 (encode 32 (65 : BitVec 32))
    let z := writeBytes z 96 (encode 32 (3 : BitVec 32))
    let z := writeBytes z 112 (encode 32 (99981 : BitVec 32))
    writeBytes z 648 (encode 32 Crc.init.toBitVec)
  kind := .heap

/-- The block, object 2: `nblockMAX + 4` bytes, none of them written yet. -/
def ob : Obj := { bytes := Array.replicate 99985 .undef, kind := .heap }

/-- The stream and the input, object 3: `next_in` points at byte 80, after the 80 bytes of the
`bz_stream`. -/
def oz : Obj where
  bytes :=
    let z : Array Byte := Array.replicate 83 (.val 0)
    let z := writeBytes z 0 (encodePtr (.mem 3 80))
    let z := writeBytes z 8 (encode 32 (3 : BitVec 32))
    let z := writeBytes z 12 (encode 32 (0xFFFFFFFF : BitVec 32))
    writeBytes z 80 [.val 66, .val 67, .val 67]
  kind := .heap

def mem (mode : Stream.Compress.Mode) (e : Nat) : Mem := #[table, os mode e, ob, oz]

def lay (mode : Stream.Compress.Mode) (e : Nat) : Lay :=
  { sb := 1, so := 0, os := os mode e, bk := 2, bo := 0, ob, zb := 3, zo := 0, oz, ib := 3,
    io := 80, n0 := 0 }

/-- The callee's environment: the table is object 0, and there is no stack. -/
def base : Env where
  glob _ := .mem 0 0
  call _ _ := ub "no call"
  arb _ := 0
  stack := 0

/-- `add_pair_to_block` is the lifted one. -/
def env : Env := { base with call := fun f args =>
  if f = "add_pair_to_block" then add_pair_to_block.entry base 1000 args else ub "no call" }

/-- The room is exactly the bound of 0 bytes. -/
theorem room (mode : Stream.Compress.Mode) (e : Nat) :
    StackRoom env (mem mode e) 0 ∧ Mem.stackUse (mem mode e) = env.stack :=
  ⟨Nat.le_of_eq rfl, rfl⟩

/-! ## The hypotheses hold -/

/-- The table is `BZ2_crc32Table`'s own object (`add_pair_to_block.crcTable_entries`). -/
theorem table_ok (M : Mem) (h : M[0]? = some table) :
    add_pair_to_block.Table env.glob M 1 0 0 table where
  glob_eq := rfl
  obj := h
  live := rfl
  ne := by decide
  align := rfl
  size := by rw [table, add_pair_to_block.crcTable_size]
  entries := fun i hi => by rw [Nat.zero_add]; exact add_pair_to_block.crcTable_entries _ i hi

/-- The input: the three bytes from byte 80 of the stream's object. -/
theorem input_ok (mode : Stream.Compress.Mode) (e : Nat) :
    Input (mem mode e) (lay mode e) (nblockMax 1) input 0 where
  next_ptr := (by decide : readBytes oz.bytes 0 8 = encodePtr (.mem 3 80))
  object := ⟨oz, rfl, rfl, (by decide : 80 + (input.size - 0) ≤ oz.bytes.size),
    (by decide : ∀ j < input.size - 0, oz.bytes[80 + j]! = .val (input[0 + j]!).toBitVec)⟩
  apart_b := fun e => False.elim ((by decide : 3 ≠ 2) e)
  apart_s := fun e => False.elim ((by decide : 3 ≠ 1) e)
  apart := fun _ => Or.inr (by decide : 0 + 20 ≤ 80)

/-- The hypotheses that do not depend on the bytes of the `EState`. -/
theorem hyps_of (mode : Stream.Compress.Mode) (e : Nat)
    (h0 : readBytes (os mode e).bytes 0 8 = encodePtr (.mem 3 0))
    (h1 : readBytes (os mode e).bytes 64 8 = encodePtr (.mem 2 0))
    (h2 : (os mode e).bytes.size = 652)
    (h3 : readBytes (os mode e).bytes 8 4 = encode 32 (BitVec.ofNat 32 (modeVal mode)))
    (h4 : readBytes (os mode e).bytes 112 4 = encode 32 (99981 : BitVec 32))
    (h5 : mode ≠ .running → e < 2 ^ 32 ∧
      readBytes (os mode e).bytes 16 4 = encode 32 (BitVec.ofNat 32 e))
    (h6 : readBytes (os mode e).bytes 92 4 = encode 32 (65 : BitVec 32))
    (h7 : readBytes (os mode e).bytes 96 4 = encode 32 (3 : BitVec 32))
    (h8 : readBytes (os mode e).bytes 108 4 = encode 32 (0 : BitVec 32))
    (h9 : readBytes (os mode e).bytes 648 4 = encode 32 Crc.init.toBitVec)
    (h10 : ∀ i < 256, (os mode e).bytes[128 + i]! = .val 0) :
    Hyps env.glob (mem mode e) (lay mode e) (S mode e) input 0 (2 ^ 32 - 1) where
  wf :=
    { s_obj := rfl, s_live := rfl, s_writable := rfl, s_align := rfl
      s_size := by simp only [lay, h2]; decide
      strm_ptr := h0
      z_obj := rfl, z_live := rfl, z_writable := rfl, z_align := rfl
      z_size := (by decide : 0 + 20 ≤ oz.bytes.size)
      block_ptr := h1
      b_obj := rfl, b_live := rfl, b_writable := rfl
      b_ne := (by decide : 2 ≠ 1), zs_ne := (by decide : 3 ≠ 1)
      zb_ne := (by decide : 3 ≠ 2)
      table := ⟨0, 0, table, table_ok _ rfl, (by decide : 0 ≠ 2), (by decide : 0 ≠ 3)⟩ }
  mode_bytes := h3
  limit_bytes := h4
  expect_bytes := h5
  ch_bytes := h6
  len_bytes := h7
  run := ⟨(fun h => nomatch h), fun _ _ => (by decide : 1 ≤ 3 ∧ 3 ≤ 255)⟩
  nblock_bytes := h8
  nblock_lt := (by decide : 0 < 2 ^ 31)
  crc_bytes := h9
  inUse_size := by simp [S]
  inUse_bytes := fun i hi => by
    have : (S mode e).rl.inUse[i]! = false := by simp [S, hi]
    rw [this]
    simpa [lay] using h10 i hi
  n0 := rfl
  room := ⟨by simp [lay, ob, S, nblockMax], by simp [S, nblockMax]⟩
  pos_le := by decide
  avail_lt := by decide
  avail_bytes := (by decide : readBytes oz.bytes 8 4 = encode 32 (3 : BitVec 32))
  lo_bytes := (by decide : readBytes oz.bytes 12 4 = encode 32 (0xFFFFFFFF : BitVec 32))
  hi_bytes := (by decide : readBytes oz.bytes 16 4 = encode 32 (0 : BitVec 32))
  input := fun _ => input_ok mode e

/-- The running stream; `avail_in_expect` plays no part. -/
theorem hyps_running : Hyps env.glob (mem .running 0) (lay .running 0) (S .running 0) input 0
    (2 ^ 32 - 1) :=
  hyps_of _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (fun h => absurd rfl h)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The stream while it finishes, with two bytes to come. -/
theorem hyps_finishing : Hyps env.glob (mem .finishing 2) (lay .finishing 2) (S .finishing 2)
    input 0 (2 ^ 32 - 1) :=
  hyps_of _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `RInv`, `copy_input_until_stop_spec`'s hypothesis on the state's history, holds with no closed
block and the input `AAA`. -/
theorem hist : Bzip2.Proofs.StreamInvariance.Roundtrip.Inv.RInv 1 [] (S .running 0).rl
    [65, 65, 65] := by
  refine ⟨⟨by decide, by simp, ?_⟩, ⟨by simp, by decide, by decide, ?_, by decide⟩, fun _ => rfl⟩
  · exact ⟨trivial, by decide, by decide⟩
  · intro x
    have hx := x.toNat_lt
    simp [S, hx]

/-! ## The runs -/

/-- What the theorem says of a run that starts from `mem mode e`. -/
def expected (mode : Stream.Compress.Mode) (e : Nat) : Bits 8 × Mem :=
  let (n, s') := (S mode e).copyInput input 0
  (Bits.ofBitVec (if 0 < n then 1 else 0), after (mem mode e) (lay mode e) 3 (2 ^ 32 - 1) s' n)

-- Running: `BCC` is taken. `AAA` and `B` go into the block, `CC` is pending.
#guard (lifted env 41 (.mem 1 0)).run (mem .running 0) == .ok (expected .running 0)
#guard ((S .running 0).copyInput input 0).1 == 3
#guard (match (lifted env 41 (.mem 1 0)).run (mem .running 0) with
  | .ok (r, m) => r == (1 : BitVec 8) &&
      (m[2]!).bytes.toList.take 5 == [.val 65, .val 65, .val 65, .val 66, .undef] &&
      readBytes (m[1]!).bytes 92 8 == encode 32 (67 : BitVec 32) ++ encode 32 (2 : BitVec 32) &&
      readBytes (m[1]!).bytes 108 4 == encode 32 (4 : BitVec 32) &&
      readBytes (m[3]!).bytes 0 8 == encodePtr (.mem 3 83) &&
      readBytes (m[3]!).bytes 8 12 ==
        encode 32 (0 : BitVec 32) ++ encode 32 (2 : BitVec 32) ++ encode 32 (1 : BitVec 32)
  | .error _ => false)
-- Finishing, with `avail_in_expect = 2`: two bytes are taken, and one is left in `avail_in`.
#guard (lifted env 41 (.mem 1 0)).run (mem .finishing 2) == .ok (expected .finishing 2)
#guard ((S .finishing 2).copyInput input 0).1 == 2

/-- No input, and `next_in` null: nothing is taken and the memory is unchanged. -/
def noInput : Mem := (mem .running 0).set! 3 { oz with bytes := Array.replicate 80 (.val 0) }

#guard (lifted env 5 (.mem 1 0)).run noInput == .ok (Bits.ofBitVec 0, noInput)

/-! ## Input in the block's own object

The block is at byte 3 of object 2, and `BCC` at bytes 0 to 2, just before it. -/

/-- The block's object with the input before the block. -/
def obIn : Obj :=
  { bytes := #[.val 66, .val 67, .val 67] ++ Array.replicate 99985 .undef, kind := .heap }

def osIn : Obj :=
  { os .running 0 with bytes := writeBytes (os .running 0).bytes 64 (encodePtr (.mem 2 3)) }

def ozIn : Obj := { oz with bytes := writeBytes oz.bytes 0 (encodePtr (.mem 2 0)) }

def memIn : Mem := #[table, osIn, obIn, ozIn]

def layIn : Lay :=
  { sb := 1, so := 0, os := osIn, bk := 2, bo := 3, ob := obIn, zb := 3, zo := 0, oz := ozIn,
    ib := 2, io := 0, n0 := 0 }

/-- `Input` allows it: no byte of the input is in `block[nblock .. nblockMAX - 1]`. -/
theorem input_in_block : Input memIn layIn (nblockMax 1) input 0 where
  next_ptr := (by decide : readBytes ozIn.bytes 0 8 = encodePtr (.mem 2 0))
  object := ⟨obIn, rfl, rfl, by simp [obIn, layIn, input, ByteArray.size], fun j hj => by
    have hj' : j < 3 := hj
    interval_cases j <;> simp [obIn, layIn, input] <;> rfl⟩
  apart_b := fun _ j hj => Or.inl (by
    have hj' : j < 3 := hj
    simp only [layIn]
    omega)
  apart_s := fun e => False.elim ((by decide : 2 ≠ 1) e)
  apart := fun e => False.elim ((by decide : 2 ≠ 3) e)

#guard (lifted env 41 (.mem 1 0)).run memIn ==
  let (n, s') := (S .running 0).copyInput input 0
  .ok (Bits.ofBitVec 1, after memIn layIn 3 (2 ^ 32 - 1) s' n)

/-- What `copy_input_until_stop_stack` says of any run, given that the callee fits. -/
theorem no_stop (hc : env.CallsFit [("add_pair_to_block", 0)]) (args : List Val) (fuel : Nat) :
    (entry env fuel args).run (mem .running 0) ≠ .error .stack :=
  (copy_input_until_stop_stack env hc _ args fuel (room _ _).1).1

end Bzip2.Bridge.Fn.copy_input_until_stop.Example
