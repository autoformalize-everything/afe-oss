import fn.BZ2_compressBlock.Writes

/-! # What a closing leaves

`Closed` says what `BZ2_compressBlock (s, is_last_block)` leaves in terms of the Oracle's
`closeBlock`, and `Frame` which of the caller's objects are as they were. `Scratch.lean` accounts
for the other bytes of the state and the workspaces. `closed_plain` reads `Closed` off
the writer the memory holds when no trailer is written (`compress.c:657`); `Trailer.lean` does it
for the other path. `After.lean` gives the caller its state relation back once it has set
`s->state` to `BZ_S_OUTPUT` (`bzlib.c:387`, `392`).
-/

namespace Bzip2.Bridge.Fn.BZ2_compressBlock

open Bzip2.Bridge
open Bzip2.Oracle.Stream.Compress (State)
open Bzip2.Oracle.Stream.Compress.Block (closeBlock)
open Bzip2.Oracle.BitIO (BitWriter)

/-- The bit buffer after the last block, when `zbits` has `n` bytes. The Oracle pads the writer to
whole bytes and empties its buffer (`BitWriter.finish`). `bsFinishWrite` moves whole bytes until
`bsLive <= 0` (`compress.c:48-53`), so it leaves `bsBuff = 0` and `bsLive = -pad`, where `pad` is
the number of zero bits the padding adds. The third equation fixes `pad`: the bits before the
trailer are those the Oracle has written when the block is not the last, and the trailer is 80
bits (`compress.c:659-662`). -/
def Drained (L : Layout) (s : State) (a : Array Byte) (n : Nat) : Prop :=
  ∃ pad : Nat, pad < 8 ∧ readBytes a (L.state.offset + 640) 4 = encode 32 (0 : BitVec 32) ∧
    readBytes a (L.state.offset + 644) 4 = encode 32 (BitVec.ofInt 32 (-(pad : Int))) ∧
    8 * n = 8 * (closeBlock s.level s.workFactor s.blockNo s.combinedCRC s.bits s.rl false).zbits.size
      + (closeBlock s.level s.workFactor s.blockNo s.combinedCRC s.bits s.rl false).bits.bitLen
      + 80 + pad

/-- `m'` holds the result `c` of the Oracle's `closeBlock` for the state `s`:
`zbits[0..numZ)` is its `zbits`, right after the block in `arr2`, `combinedCRC` its combined CRC,
and `bsBuff` and `bsLive` its bit buffer, which after the last block is empty (`Drained`).
`s->state` still says `BZ_S_INPUT`: the caller changes it. -/
structure Leaves (glob : String → Ptr) (L : Layout) (s : State) (last : Bool)
    (c : Bzip2.Oracle.Stream.Compress.Block.Closed) (m' : Mem) (os ob : Obj) : Prop where
  others : Others glob L s.level m'
  state : m'[L.state.block]? = some os
  block : m'[L.arr2.block]? = some ob
  sroom : Region L.state 8 55768 os
  broom : Region L.arr2 4 (capacity s.level) ob
  fixed : Fixed L { s with combinedCRC := c.combinedCRC } os.bytes
  nblock : readBytes os.bytes (L.state.offset + 108) 4 =
    encode 32 (BitVec.ofNat 32 s.rl.block.size)
  ptr : readBytes os.bytes (L.state.offset + 80) 8 = encodePtr (.mem L.arr2.block (L.z s))
  numZ : readBytes os.bytes (L.state.offset + 116) 4 = encode 32 (BitVec.ofNat 32 c.zbits.size)
  data : ∀ i < c.zbits.size,
    ob.bytes[L.z s + i]! = .val (c.zbits.data.toList[i]!).toBitVec
  bits : last = false → Pending L os.bytes c.bits
  drained : last = true → Drained L s os.bytes c.zbits.size

/-- `Leaves` for what `closeBlock` returns. -/
abbrev Closed (glob : String → Ptr) (L : Layout) (s : State) (last : Bool) (m' : Mem)
    (os ob : Obj) : Prop :=
  Leaves glob L s last
    (closeBlock s.level s.workFactor s.blockNo s.combinedCRC s.bits s.rl last) m' os ob

/-- What the call leaves of the caller's memory `m`: every object but the state and the three
workspaces, the live stack objects, and `ftab` free of pointer bytes, as the next closing
needs. -/
structure Frame (L : Layout) (m m' : Mem) : Prop where
  other : ∀ b < m.size, b ≠ L.state.block → b ≠ L.arr1.block → b ≠ L.arr2.block →
    b ≠ L.ftab.block → m'[b]? = m[b]?
  same : Mem.Same m m'
  clean : ∀ o, m'[L.ftab.block]? = some o → ∀ x : Nat, (o.bytes[x]!).bits ≠ none

/-- The state's `combinedCRC` after a closing (`compress.c:606-608`). -/
theorem closed_crc (s : State) (last : Bool) :
    (closeBlock s.level s.workFactor s.blockNo s.combinedCRC s.bits s.rl last).combinedCRC =
      combined s := by
  rw [closing_eq]
  dsimp only
  split_ifs <;> rfl

/-- The bytes and the buffer that `closeBlock` splits its writer into are the C's `zbits` and
`bsBuff`. -/
theorem release_writer (Z : List UInt8) (buff : BitVec 32) (live : Nat) :
    let w := bsW.writer Z buff live
    (w.buf.extract 0 Z.length).data.toList = Z ∧
      { w with buf := w.buf.extract Z.length w.buf.size } = bsW.writer [] buff live := by
  intro w
  have hb : w.buf.data.toList = Z ++ bsW.topBytes buff (live / 8) := bsW.toList_buf _ _ _
  have hsz : w.buf.size = Z.length + (bsW.topBytes buff (live / 8)).length := by
    have := congrArg List.length hb
    simpa using this
  constructor
  · rw [ByteArray.data_extract, Array.toList_extract, hb]
    simp
  · have e : w.buf.extract Z.length w.buf.size = (bsW.writer [] buff live).buf := by
      apply ByteArray.ext
      apply Array.toList_inj.mp
      rw [ByteArray.data_extract, Array.toList_extract, hb, bsW.toList_buf, hsz]
      simp
    rw [e]
    rfl

/-- The bits the Oracle has written before the trailer: those it releases when the block is not the
last, and those it keeps. -/
theorem plain_bits {s : State} (hw : Bzip2.Proofs.Compress.Writer.WF (body s).1) :
    8 * (closeBlock s.level s.workFactor s.blockNo s.combinedCRC s.bits s.rl false).zbits.size +
      (closeBlock s.level s.workFactor s.blockNo s.combinedCRC s.bits s.rl false).bits.bitLen =
      (body s).1.bitLen := by
  have hn := hw.1
  rw [closing_eq]
  simp only [Bool.false_eq_true, ↓reduceIte, closingWriter, beq_iff_eq]
  by_cases hk : (body s).2 = 0
  · rw [ite_pos hk]
    simp
  · rw [ite_neg hk]
    simp only [BitWriter.bitLen, ByteArray.size_extract]
    omega

section
variable {E : Env} {L : Layout} {s : State} {m : Mem}

/-- The path that writes no trailer. -/
theorem closed_plain (a : At E L s m (body s).1 (body s).2) :
    ∃ os ob, Closed E.glob L s false m os ob := by
  obtain ⟨-, os, ob, Z, buff, live, r, hz⟩ := a
  have x : Writing L s os.bytes ob.bytes (body s).1 Z buff live := r.contents
  have hc := closed_crc s false
  have key : (closeBlock s.level s.workFactor s.blockNo s.combinedCRC s.bits s.rl
        false).zbits.data.toList = Z ∧
      (closeBlock s.level s.workFactor s.blockNo s.combinedCRC s.bits s.rl false).bits =
        bsW.writer [] buff live := by
    rw [closing_eq]
    simp only [Bool.false_eq_true, ↓reduceIte, closingWriter, beq_iff_eq]
    by_cases hk : (body s).2 = 0
    · rw [ite_pos hk] at hz ⊢
      have hZ : Z = [] := List.length_eq_zero_iff.mp hz
      subst hZ
      exact ⟨rfl, x.writer.symm⟩
    · rw [ite_neg hk] at hz ⊢
      dsimp only
      rw [← hz, ← x.writer]
      exact release_writer Z buff live
  obtain ⟨h1, h2⟩ := key
  have hsz : (closeBlock s.level s.workFactor s.blockNo s.combinedCRC s.bits s.rl
      false).zbits.size = Z.length := by
    have := congrArg List.length h1
    simpa using this
  refine ⟨os, ob, r.others, r.state, r.block, r.sroom, r.broom, ?_, r.nblock, x.ptr, ?_, ?_, ?_,
    fun hl => absurd hl (by decide)⟩
  · rw [hc]; exact r.fixed
  · rw [hsz]; exact x.numZ
  · rw [hsz, h1]; exact x.data
  · intro _
    rw [h2]
    exact ⟨buff, live, x.buffer, rfl⟩

end

end Bzip2.Bridge.Fn.BZ2_compressBlock
