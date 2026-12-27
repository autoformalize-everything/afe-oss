import fn.BZ2_compressBlock.Closed
import fn.BZ2_compressBlock.Stores

/-! # The caller's state after a closing

Both callers set `s->state = BZ_S_OUTPUT` right after the call (`bzlib.c:387`, `392`). With that
store the memory represents the Oracle's `State.compressBlock` again (`Leaves.rep`), whose
invariant holds (`Leaves.inv`).
-/

namespace Bzip2.Bridge.Fn.BZ2_compressBlock

open Bzip2.Bridge
open Bzip2.Oracle.Stream.Compress (State)

variable {glob : String → Ptr} {L : Layout} {s : State} {m : Mem} {os ob : Obj} {last : Bool}

/-- The store `s->state = BZ_S_OUTPUT`, 1 (`bzlib_private.h:183`). -/
def outputting (L : Layout) (a : Array Byte) : Array Byte :=
  writeBytes a (L.state.offset + 12) (encode 32 (1 : BitVec 32))

/-- The state `s` with the result `c` of a closing, waiting to be copied out. -/
def closedState (s : State) (c : Bzip2.Oracle.Stream.Compress.Block.Closed) : State :=
  { s with zbits := c.zbits, bits := c.bits, combinedCRC := c.combinedCRC, outputting := true }

private theorem Leaves.rep_any {r : Bzip2.Oracle.Stream.Compress.Block.Closed}
    (c : Leaves glob L s last r m os ob) (ap : Apart L)
    (hr : s.rl.block.size + r.zbits.size ≤ capacity s.level ∧ r.zbits.size < 2 ^ 31)
    (hl : last = true → s.mode = .finishing ∧ s.availInExpect = 0 ∧ s.rlEmpty = true) :
    Rep glob L (closedState s r) (withState m L os (outputting L os.bytes))
      { os with bytes := outputting L os.bytes } ob := by
  have hf := c.sroom.fits
  have hb := bsW.lt_size_of_get? c.state
  have k (d n : Nat) (hn : d + n ≤ 668) (hd : d + n ≤ 12 ∨ 16 ≤ d) :
      readBytes (outputting L os.bytes) (L.state.offset + d) n =
        readBytes os.bytes (L.state.offset + d) n :=
    read_apart _ _ _ _ _ (by omega) (by simp only [bsW.encode32_length]; omega)
  have ks : readBytes (outputting L os.bytes) (L.state.offset + 12) 4 =
      encode 32 (1 : BitVec 32) := read_store _ _ _ (by omega)
  have sz : (outputting L os.bytes).size = os.bytes.size := bsW.writeBytes_size _ _ _
  generalize outputting L os.bytes = a at k ks sz ⊢
  have f := c.fixed
  have ne (b : Nat) (h : b ≠ L.state.block) :
      (withState m L os a)[b]? = m[b]? := by
    simp only [withState, Array.set!, Array.getElem?_setIfInBounds_ne (Ne.symm h)]
  have ho (i : Nat) (hi : i ∈ [L.stream.block, L.arr1.block, L.ftab.block, L.table.block]) :=
    ne i (ap.other i hi).1
  obtain ⟨t, ht⟩ := c.others.table
  exact {
    apart := ap
    others := ⟨by rw [ho _ (by simp)]; exact c.others.stream,
      by rw [ho _ (by simp)]; exact c.others.arr1, by rw [ho _ (by simp)]; exact c.others.ftab,
      ⟨t, { ht with obj := (ho _ (by simp)).trans ht.obj }⟩⟩
    state := by simp [withState, Array.set!, hb]
    block := (ne _ ap.arrays).trans c.block
    sroom := ⟨c.sroom.live, c.sroom.writable, c.sroom.aligned, by rw [sz]; exact hf⟩
    broom := c.broom
    fixed := {
      back := (k 0 8 (by decide) (by decide)).trans f.back
      mode := (k 8 4 (by decide) (by decide)).trans f.mode
      state := ks
      expect := fun he => (k 16 4 (by decide) (by decide)).trans (f.expect he)
      arr1 := (k 24 8 (by decide) (by decide)).trans f.arr1
      arr2 := (k 32 8 (by decide) (by decide)).trans f.arr2
      ftab := (k 40 8 (by decide) (by decide)).trans f.ftab
      ptr := (k 56 8 (by decide) (by decide)).trans f.ptr
      block := (k 64 8 (by decide) (by decide)).trans f.block
      mtfv := (k 72 8 (by decide) (by decide)).trans f.mtfv
      factor := (k 88 4 (by decide) (by decide)).trans f.factor
      ch := (k 92 4 (by decide) (by decide)).trans f.ch
      len := (k 96 4 (by decide) (by decide)).trans f.len
      limit := (k 112 4 (by decide) (by decide)).trans f.limit
      pos := (k 120 4 (by decide) (by decide)).trans f.pos
      combined := (k 652 4 (by decide) (by decide)).trans f.combined
      verbosity := (k 656 4 (by decide) (by decide)).trans f.verbosity
      number := (k 660 4 (by decide) (by decide)).trans f.number
      level := (k 664 4 (by decide) (by decide)).trans f.level }
    nblock := (k 108 4 (by decide) (by decide)).trans c.nblock
    contents := ({
      ptr := (k 80 8 (by decide) (by decide)).trans c.ptr
      numZ := (k 116 4 (by decide) (by decide)).trans c.numZ
      fits := hr.1
      count := hr.2
      unread := fun i _ hi => c.data i hi
      bits := fun _ hn => by
        cases last with
        | true => exact absurd (hl rfl) hn
        | false =>
          obtain ⟨buff, live, b, w⟩ := c.bits rfl
          exact ⟨buff, live, ⟨(k 640 4 (by decide) (by decide)).trans b.buff_bytes,
            (k 644 4 (by decide) (by decide)).trans b.live_bytes, b.bound, b.low⟩, w⟩ } :
        Output L (closedState s r) _ _) }

/-- **The relation of the state after a closing.** The last block is closed only when the input
and the pending run are used up (`bzlib.c:384-386`), so no other block needs the bit buffer. -/
theorem Leaves.rep (c : Closed glob L s last m os ob) (ap : Apart L) (h : Inv s)
    (hl : last = true → s.mode = .finishing ∧ s.availInExpect = 0 ∧ s.rlEmpty = true) :
    Rep glob L (s.compressBlock last) (withState m L os (outputting L os.bytes))
      { os with bytes := outputting L os.bytes } ob := by
  exact Leaves.rep_any c ap (h.output_room last) hl

/-- The invariant after a closing, given that nothing of the block has been handed out yet
(`prepare_new_block` sets `state_out_pos`, `bzlib.c:122`). -/
theorem Leaves.inv (c : Closed glob L s last m os ob) (h : Inv s) (hp : s.stateOutPos = 0) :
    Inv (s.compressBlock last) := by
  have hb : Bzip2.Proofs.Compress.Writer.WF (s.compressBlock last).bits ∧
      (s.compressBlock last).bits.bitLen ≤ 32 := by
    cases last with
    | true =>
      have e : (s.compressBlock true).bits = {} := by
        show (Bzip2.Oracle.Stream.Compress.Block.closeBlock _ _ _ _ _ _ _).bits = _
        rw [closing_eq]
        rfl
      rw [e]
      exact ⟨Bzip2.Proofs.Compress.Writer.wf_empty, by decide⟩
    | false =>
      obtain ⟨buff, live, b, w⟩ := c.bits rfl
      have e : (s.compressBlock false).bits = bsW.writer [] buff live := w.symm
      rw [e, writer_length]
      exact ⟨bsW.wf_writer _ _ _, by simpa using b.bound⟩
  exact {
    level := h.level
    factor := h.factor
    number := h.number
    expect := h.expect
    size := h.size
    run := h.run
    len := h.len
    flags := h.flags
    used := h.used
    wf := hb.1
    pending := hb.2
    first := fun ho => absurd ho (by simp [State.compressBlock])
    pos := by show s.stateOutPos ≤ _; omega
    input := fun ho => absurd ho (by simp [State.compressBlock]) }

end Bzip2.Bridge.Fn.BZ2_compressBlock
