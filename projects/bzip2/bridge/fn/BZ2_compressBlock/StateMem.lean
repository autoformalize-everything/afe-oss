import fn.BZ2_compressBlock.StateRoom
import fn.BZ2_bzCompressEnd.Spec

/-! # The compressor's memory across calls

Offsets are bytes, as in the lifted Init and compressBlock. Workspaces have
arbitrary contents outside the currently meaningful slices. The two callees'
specs require different object indices for the state and arr2. We use separate
objects throughout, allowing a nonzero base offset in each.
-/

namespace Bzip2.Bridge.Fn.BZ2_compressBlock

open Bzip2.Oracle.Stream.Compress (State Mode)
open Bzip2.Oracle.BitIO (BitWriter)
open BZ2_bzCompressEnd (Address ReadsPtr)

/-- Allocation addresses and stream fields outside the Oracle state. -/
structure Layout where
  stream : Address
  state : Address
  arr1 : Address
  arr2 : Address
  ftab : Address
  table : Address
  free : String
  opaquePtr : Ptr
  verbosity : BitVec 32
  totalInLo : BitVec 32
  totalInHi : BitVec 32
  totalOutLo : BitVec 32
  totalOutHi : BitVec 32

def Layout.teardown (L : Layout) : BZ2_bzCompressEnd.Layout :=
  ⟨L.stream, L.state, some L.arr1, some L.arr2, some L.ftab⟩

def Layout.z (L : Layout) (s : State) := L.arr2.offset + s.rl.block.size

/-- Writable space for a structure or workspace. -/
structure Region (a : Address) (align size : Nat) (o : Obj) : Prop where
  live : o.live = true
  writable : o.writable = true
  aligned : a.offset % align = 0
  fits : a.offset + size ≤ o.bytes.size

/-- The four caller-owned window fields occupy bytes 0..11 and 24..35.
The totals and callback data survive window changes. -/
structure StreamFields (L : Layout) (o : Obj) : Prop where
  room : Region L.stream 8 80 o
  inLo : readBytes o.bytes (L.stream.offset + 12) 4 = encode 32 L.totalInLo
  inHi : readBytes o.bytes (L.stream.offset + 16) 4 = encode 32 L.totalInHi
  outLo : readBytes o.bytes (L.stream.offset + 36) 4 = encode 32 L.totalOutLo
  outHi : readBytes o.bytes (L.stream.offset + 40) 4 = encode 32 L.totalOutHi
  state : readBytes o.bytes (L.stream.offset + 48) 8 = encodePtr L.state.ptr
  free : readBytes o.bytes (L.stream.offset + 64) 8 = encodePtr (.fn L.free)
  opaquePtr : readBytes o.bytes (L.stream.offset + 72) 8 = encodePtr L.opaquePtr

/-- Objects neither call writes. -/
structure Others (glob : String → Ptr) (L : Layout) (level : Nat) (m : Mem) : Prop where
  stream : ∃ o, m[L.stream.block]? = some o ∧ StreamFields L o
  arr1 : ∃ o, m[L.arr1.block]? = some o ∧ Region L.arr1 4 (4 * (100000 * level)) o
  ftab : ∃ o, m[L.ftab.block]? = some o ∧ Region L.ftab 4 (4 * 65537) o
  table : ∃ o, add_pair_to_block.Table glob m L.state.block L.table.block L.table.offset o

/-- Separations used by updates, grouped by which objects can change. -/
structure Apart (L : Layout) : Prop where
  arrays : L.arr2.block ≠ L.state.block
  other : ∀ i ∈ [L.stream.block, L.arr1.block, L.ftab.block, L.table.block],
    i ≠ L.state.block ∧ i ≠ L.arr2.block
  distinct : [L.stream.block, L.arr1.block, L.ftab.block, L.table.block].Nodup

def modeCode : Mode → Nat
  | .idle => 1
  | .running => 2
  | .flushing => 3
  | .finishing => 4

def charCode (ch : Option UInt8) := (ch.map UInt8.toNat).getD 256

/-- Fields unchanged by both calls. Init sets the aliases at `bzlib.c:198-201`.
The expected input count becomes meaningful at `bzlib.c:429` or `bzlib.c:435`. -/
structure Fixed (L : Layout) (s : State) (a : Array Byte) : Prop where
  back : readBytes a (L.state.offset + 0) 8 = encodePtr L.stream.ptr
  mode : readBytes a (L.state.offset + 8) 4 = encode 32 (BitVec.ofNat 32 (modeCode s.mode))
  state : readBytes a (L.state.offset + 12) 4 =
    encode 32 (BitVec.ofNat 32 (if s.outputting then 1 else 2))
  expect : s.mode = .flushing ∨ s.mode = .finishing →
    readBytes a (L.state.offset + 16) 4 = encode 32 (BitVec.ofNat 32 s.availInExpect)
  arr1 : readBytes a (L.state.offset + 24) 8 = encodePtr L.arr1.ptr
  arr2 : readBytes a (L.state.offset + 32) 8 = encodePtr L.arr2.ptr
  ftab : readBytes a (L.state.offset + 40) 8 = encodePtr L.ftab.ptr
  ptr : readBytes a (L.state.offset + 56) 8 = encodePtr L.arr1.ptr
  block : readBytes a (L.state.offset + 64) 8 = encodePtr L.arr2.ptr
  mtfv : readBytes a (L.state.offset + 72) 8 = encodePtr L.arr1.ptr
  factor : readBytes a (L.state.offset + 88) 4 = encode 32 (BitVec.ofNat 32 s.workFactor)
  ch : readBytes a (L.state.offset + 92) 4 = encode 32 (BitVec.ofNat 32 (charCode s.rl.ch))
  len : readBytes a (L.state.offset + 96) 4 = encode 32 (BitVec.ofNat 32 s.rl.len)
  limit : readBytes a (L.state.offset + 112) 4 =
    encode 32 (BitVec.ofNat 32 (Bzip2.Oracle.Compress.Blocks.nblockMax s.level))
  pos : readBytes a (L.state.offset + 120) 4 = encode 32 (BitVec.ofNat 32 s.stateOutPos)
  combined : readBytes a (L.state.offset + 652) 4 = encode 32 s.combinedCRC.toBitVec
  verbosity : readBytes a (L.state.offset + 656) 4 = encode 32 L.verbosity
  number : readBytes a (L.state.offset + 660) 4 = encode 32 (BitVec.ofNat 32 s.blockNo)
  level : readBytes a (L.state.offset + 664) 4 = encode 32 (BitVec.ofNat 32 s.level)

/-- The buffer is left uninitialised until the header (`compress.c:622-627`).
After the final drain bsLive can be negative (`compress.c:48-52`). -/
structure Buffer (L : Layout) (a : Array Byte) (buff : BitVec 32) (live : Nat) : Prop where
  buff_bytes : readBytes a (L.state.offset + 640) 4 = encode 32 buff
  live_bytes : readBytes a (L.state.offset + 644) 4 = encode 32 (BitVec.ofNat 32 live)
  bound : live ≤ 32
  low : buff.toNat % 2 ^ (32 - live) = 0

def Pending (L : Layout) (a : Array Byte) (w : BitWriter) : Prop :=
  ∃ buff live, Buffer L a buff live ∧ bsW.writer [] buff live = w

structure Input (L : Layout) (s : State) (a b : Array Byte) : Prop where
  numZ : readBytes a (L.state.offset + 116) 4 = encode 32 (BitVec.ofNat 32 0)
  crc : readBytes a (L.state.offset + 648) 4 = encode 32 s.rl.crc.toBitVec
  flags : ∀ i < 256, a[L.state.offset + 128 + i]! = .val (if s.rl.inUse[i]! then 1 else 0)
  data : ∀ i < s.rl.block.size,
    b[L.arr2.offset + i]! = .val s.rl.block.data.toList[i]!.toBitVec
  bits : s.blockNo ≠ 1 → Pending L a s.bits

/-- Only the unread suffix is needed by `bzlib.c:344-348`. The buffer
is needed only if another block can follow (`bzlib.c:372-376`). -/
structure Output (L : Layout) (s : State) (a b : Array Byte) : Prop where
  ptr : readBytes a (L.state.offset + 80) 8 = encodePtr (.mem L.arr2.block (L.z s))
  numZ : readBytes a (L.state.offset + 116) 4 = encode 32 (BitVec.ofNat 32 s.zbits.size)
  fits : s.rl.block.size + s.zbits.size ≤ capacity s.level
  count : s.zbits.size < 2 ^ 31
  unread : ∀ i, s.stateOutPos ≤ i → i < s.zbits.size →
    b[L.z s + i]! = .val s.zbits.data.toList[i]!.toBitVec
  bits : s.mode ≠ .idle →
    ¬ (s.mode = .finishing ∧ s.availInExpect = 0 ∧ s.rlEmpty = true) → Pending L a s.bits

/-- While closing, w includes both the output so far and the retained bits.
The state parameter is the one before updating the combined CRC (`compress.c:606-608`). -/
structure Writing (L : Layout) (s : State) (a b : Array Byte)
    (w : BitWriter) (Z : List UInt8) (buff : BitVec 32) (live : Nat) : Prop where
  ptr : readBytes a (L.state.offset + 80) 8 = encodePtr (.mem L.arr2.block (L.z s))
  numZ : readBytes a (L.state.offset + 116) 4 = encode 32 (BitVec.ofNat 32 Z.length)
  data : ∀ i < Z.length, b[L.z s + i]! = .val Z[i]!.toBitVec
  buffer : Buffer L a buff live
  writer : bsW.writer Z buff live = w

inductive Phase where
  | between
  | writing (w : BitWriter) (Z : List UInt8) (buff : BitVec 32) (live : Nat)

def Contents (L : Layout) (s : State) (a b : Array Byte) : Phase → Prop
  | .between => if s.outputting then Output L s a b else Input L s a b
  | .writing w Z buff live => Writing L s a b w Z buff live

/-- Memory of a stream, with its state object and arr2 exposed for the
callees' exact `after` memories. No contents are prescribed for arr1,
ftab or the temporary coding tables. -/
structure Rep (glob : String → Ptr) (L : Layout) (s : State) (m : Mem) (os ob : Obj)
    (p : Phase := .between) : Prop where
  apart : Apart L
  others : Others glob L s.level m
  state : m[L.state.block]? = some os
  block : m[L.arr2.block]? = some ob
  sroom : Region L.state 8 55768 os
  broom : Region L.arr2 4 (capacity s.level) ob
  fixed : Fixed L (match p with
    | .between => s
    | .writing .. => { s with combinedCRC := combined s }) os.bytes
  nblock : readBytes os.bytes (L.state.offset + 108) 4 = encode 32 (BitVec.ofNat 32 s.rl.block.size)
  contents : Contents L s os.bytes ob.bytes p

variable {glob : String → Ptr} {L : Layout} {s : State} {m : Mem} {os ob : Obj} {p : Phase}

theorem Rep.input (r : Rep glob L s m os ob) (hi : s.outputting = false) :
    Input L s os.bytes ob.bytes := by simpa [Contents, hi] using r.contents

theorem Rep.output (r : Rep glob L s m os ob) (ho : s.outputting = true) :
    Output L s os.bytes ob.bytes := by simpa [Contents, ho] using r.contents



/-- All the pointer reads of teardown in the initial memory. Subsequent
reads in ClosePre also require the allocator to preserve the relevant slots. -/
structure EndFields (L : Layout) (m : Mem) : Prop where
  present : BZ2_bzCompressEnd.HasWorkspaces L.teardown
  state : ReadsPtr m L.teardown.stream 48 L.teardown.state.ptr
  back : ReadsPtr m L.teardown.state 0 L.teardown.arg
  arr1 : ReadsPtr m L.teardown.state 24 (BZ2_bzCompressEnd.workspacePtr L.teardown.arr1)
  arr2 : ReadsPtr m L.teardown.state 32 (BZ2_bzCompressEnd.workspacePtr L.teardown.arr2)
  ftab : ReadsPtr m L.teardown.state 40 (BZ2_bzCompressEnd.workspacePtr L.teardown.ftab)
  free : ReadsPtr m L.teardown.stream 64 (.fn L.free)
  context : ReadsPtr m L.teardown.stream 72 L.opaquePtr
  clear : ∃ o, m[L.stream.block]? = some o ∧
    BZ2_bzCompressEnd.Slot o (L.stream.offset + 48) ∧ o.writable = true

private theorem reads {a : Address} {o : Obj} {n d : Nat} {q : Ptr}
    (ho : m[a.block]? = some o) (hr : Region a 8 n o)
    (ha : d % 8 = 0) (hs : d + 8 ≤ n)
    (hv : readBytes o.bytes (a.offset + d) 8 = encodePtr q) : ReadsPtr m a d q := by
  have := hr.fits
  have := hr.aligned
  exact ⟨o, ho, ⟨⟨hr.live, by omega, by omega⟩, by rw [hv, bsW.decodePtr_encodePtr]⟩⟩

/-- The fields used at `bzlib.c:472-481`, including the free callback. -/
theorem Rep.endFields (r : Rep glob L s m os ob p) : EndFields L m := by
  obtain ⟨o, ho, hs⟩ := r.others.stream
  exact {
    present := ⟨rfl, rfl, rfl⟩
    state := reads ho hs.room (by decide) (by decide) hs.state
    back := reads r.state r.sroom (by decide) (by decide) r.fixed.back
    arr1 := reads r.state r.sroom (by decide) (by decide) r.fixed.arr1
    arr2 := reads r.state r.sroom (by decide) (by decide) r.fixed.arr2
    ftab := reads r.state r.sroom (by decide) (by decide) r.fixed.ftab
    free := reads ho hs.room (by decide) (by decide) hs.free
    context := reads ho hs.room (by decide) (by decide) hs.opaquePtr
    clear := ⟨o, ho, ⟨hs.room.live, by have := hs.room.aligned; omega,
      by have := hs.room.fits; omega⟩, hs.room.writable⟩ }

/-- Replace the pointer and count of each window. -/
def windows (L : Layout) (o : Obj) (ni : Ptr) (ai : BitVec 32) (no : Ptr) (ao : BitVec 32) : Obj :=
  let a := writeBytes o.bytes L.stream.offset (encodePtr ni ++ encode 32 ai)
  { o with bytes := writeBytes a (L.stream.offset + 24) (encodePtr no ++ encode 32 ao) }

private theorem windowRead (a : Array Byte) (base d n : Nat) (x y : List Byte)
    (hs : base + 80 ≤ a.size) (hx : x.length = 12) (hy : y.length = 12)
    (hd : 12 ≤ d) (hn : d + n ≤ 80) (hi : d + n ≤ 24 ∨ 36 ≤ d) :
    readBytes (writeBytes (writeBytes a base x) (base + 24) y) (base + d) n =
      readBytes a (base + d) n := by
  apply bsW.readBytes_congr _ _ _ _ (by simp only [bsW.writeBytes_size]; omega) (by omega)
  intro i hi'
  rw [bsW.writeBytes_get! (writeBytes a base x) _ _ (base + d + i)
      (by rw [bsW.writeBytes_size]; omega),
    ite_neg (by omega), bsW.writeBytes_get! a _ _ (base + d + i) (by omega), ite_neg (by omega)]

theorem StreamFields.windows {o : Obj} (h : StreamFields L o)
    (ni : Ptr) (ai : BitVec 32) (no : Ptr) (ao : BitVec 32) :
    StreamFields L (BZ2_compressBlock.windows L o ni ai no ao) := by
  have hs := h.room.fits
  have hx : (encodePtr ni ++ encode 32 ai).length = 12 := by simp [encodePtr, bsW.encode32_length]
  have hy : (encodePtr no ++ encode 32 ao).length = 12 := by simp [encodePtr, bsW.encode32_length]
  unfold BZ2_compressBlock.windows
  generalize (encodePtr ni ++ encode 32 ai) = x at hx ⊢
  generalize (encodePtr no ++ encode 32 ao) = y at hy ⊢
  have keep (d n : Nat) := windowRead o.bytes L.stream.offset d n x y hs hx hy
  exact {
    room := ⟨h.room.live, h.room.writable, h.room.aligned,
      by simp only [bsW.writeBytes_size]; exact hs⟩
    inLo := (keep 12 4 (by decide) (by decide) (by decide)).trans h.inLo
    inHi := (keep 16 4 (by decide) (by decide) (by decide)).trans h.inHi
    outLo := (keep 36 4 (by decide) (by decide) (by decide)).trans h.outLo
    outHi := (keep 40 4 (by decide) (by decide) (by decide)).trans h.outHi
    state := (keep 48 8 (by decide) (by decide) (by decide)).trans h.state
    free := (keep 64 8 (by decide) (by decide) (by decide)).trans h.free
    opaquePtr := (keep 72 8 (by decide) (by decide) (by decide)).trans h.opaquePtr }

/-- A caller may replace all four window fields with arbitrary values. -/
theorem Rep.windows (r : Rep glob L s m os ob p) {o : Obj} (ho : m[L.stream.block]? = some o)
    (ni : Ptr) (ai : BitVec 32) (no : Ptr) (ao : BitVec 32) :
    Rep glob L s (m.set! L.stream.block (BZ2_compressBlock.windows L o ni ai no ao)) os ob p := by
  have h := r.apart.other L.stream.block (by simp)
  have hd := r.apart.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨o', ho', hs⟩ := r.others.stream
  rw [ho] at ho'
  cases Option.some.inj ho'
  obtain ⟨t, ht⟩ := r.others.table
  have hl := add_pair_to_block.lt_size_of_get? ho
  refine { r with
    state := by simp only [Array.set!, Array.getElem?_setIfInBounds_ne h.1, r.state]
    block := by simp only [Array.set!, Array.getElem?_setIfInBounds_ne h.2, r.block]
    others := ⟨⟨_, by simp [Array.set!, hl], hs.windows ni ai no ao⟩, ?_, ?_,
      ⟨t, { ht with obj := ?_ }⟩⟩ }
  · simp only [Array.set!, Array.getElem?_setIfInBounds_ne hd.1.1]
    exact r.others.arr1
  · simp only [Array.set!, Array.getElem?_setIfInBounds_ne hd.1.2.1]
    exact r.others.ftab
  · simp only [Array.set!, Array.getElem?_setIfInBounds_ne hd.1.2.2, ht.obj]

end Bzip2.Bridge.Fn.BZ2_compressBlock
