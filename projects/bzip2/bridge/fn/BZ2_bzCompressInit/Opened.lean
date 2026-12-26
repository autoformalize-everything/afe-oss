import fn.BZ2_bzCompressInit.Finish

/-!
# Compressor initializer: the open stream

The exact memory of the success block, read back field by field, is `BZ2_compressBlock.Rep` for
the Oracle's first state. That takes separate objects for the stream, the state, the three
workspaces and the CRC table (`Apart`), which the run itself does not.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzCompressInit

open Bzip2.Bridge
open Bzip2.Oracle.Stream.Compress (State init)
open BZ2_bzDecompressInit (Address Region readPtr write Callbacks StreamPre)
open BZ2_compressBlock (Layout Rep Inv Apart EndFields StreamFields Fixed)

-- Unification must not look inside a store when it compares two offsets.
attribute [local irreducible] field write encode encodePtr

/-- Reads a field through the stores: skip those elsewhere, and stop at the one that wrote it or
at a hypothesis about the memory before them. -/
macro "read_back" : tactic => `(tactic| (
  repeat rw [field_write_other (by (repeat apply Region.after_write); assumption) (by decide)
    (by simp only [encodePtr_length, bsW.encode32_length]; omega)]
  first
    | assumption
    | (refine field_write_int (n := ?n) ?_ ?_ _; rotate_left;
        ((repeat apply Region.after_write); assumption); decide)
    | (refine field_write_ptr (n := ?n) ?_ ?_ _; rotate_left;
        ((repeat apply Region.after_write); assumption); decide)))

/-- The memory before `prepare_new_block`'s stores. -/
def filled (m : Mem) (s d : Address) (a1 a2 : Ptr) (v : BitVec 32) (st : State) : Mem :=
  runFields (attached (aliases (stateFields m d v st) d a1 a2) s d) d st

section fields
variable {m : Mem} {s d : Address} {a1 a2 a3 : Ptr} {v : BitVec 32} {st : State}

theorem region_filled {a : Address} {n : Nat} (h : Region m a n) :
    Region (filled m s d a1 a2 v st) a n :=
  Region.after_write (Region.after_write
    (region_attached (region_aliases (region_stateFields h v st) a1 a2)) _ _ _) _ _ _

theorem field_obj {a : Address} {i n : Nat} {o : Obj} {bs : List Byte} (ho : m[a.block]? = some o)
    (h : field m a i n = some bs) : readBytes o.bytes (a.offset + i) n = bs := by
  simpa only [field, ho, Option.map_some, Option.some.injEq] using h

/-- The objects other than the stream's and the state's are as they were. -/
theorem filled_ne {b : Nat} (h1 : s.block ≠ b) (h2 : d.block ≠ b) :
    (filled m s d a1 a2 v st)[b]? = m[b]? := by
  unfold filled runFields attached aliases stateFields
  dsimp only
  simp only [get?_write_ne h1, get?_write_ne h2]

theorem initialized_ne {b : Nat} (h2 : d.block ≠ b) :
    (initialized m s d a1 a2 v st)[b]? = (filled m s d a1 a2 v st)[b]? := by
  simp only [initialized, filled, Array.getElem?_modify, h2, ↓reduceIte]

/-- `prepare_new_block` leaves the other fields. -/
theorem est_keep {a : Array Byte} {so i n : Nat} (hs : so + i + n ≤ a.size)
    (hi : i + n ≤ 108 ∨ 112 ≤ i ∧ i + n ≤ 116 ∨ 652 ≤ i ∧ i + n ≤ 660 ∨ 664 ≤ i) :
    readBytes (prepare_new_block.est a so st) (so + i) n = readBytes a (so + i) n := by
  apply bsW.readBytes_congr _ _ _ _ (by rw [prepare_new_block.est_size]; omega) (by omega)
  intro k hk
  exact prepare_new_block.est_other (by omega)

/-- What the stores leave in the state's fields, `prepare_new_block`'s apart. -/
structure Filled (m : Mem) (s d : Address) (a1 a2 a3 : Ptr) (v : BitVec 32) (st : State) :
    Prop where
  back : field m d 0 8 = some (encodePtr s.ptr)
  mode : field m d 8 4 = some (encode 32 (BitVec.ofNat 32 (BZ2_compressBlock.modeCode st.mode)))
  state : field m d 12 4 = some (encode 32 (BitVec.ofNat 32 (if st.outputting then 1 else 2)))
  arr1 : field m d 24 8 = some (encodePtr a1)
  arr2 : field m d 32 8 = some (encodePtr a2)
  ftab : field m d 40 8 = some (encodePtr a3)
  ptr : field m d 56 8 = some (encodePtr a1)
  block : field m d 64 8 = some (encodePtr a2)
  mtfv : field m d 72 8 = some (encodePtr a1)
  factor : field m d 88 4 = some (encode 32 (BitVec.ofNat 32 st.workFactor))
  ch : field m d 92 4 =
    some (encode 32 (BitVec.ofNat 32 (BZ2_compressBlock.charCode st.rl.ch)))
  len : field m d 96 4 = some (encode 32 (BitVec.ofNat 32 st.rl.len))
  limit : field m d 112 4 =
    some (encode 32 (BitVec.ofNat 32 (Bzip2.Oracle.Compress.Blocks.nblockMax st.level)))
  combined : field m d 652 4 = some (encode 32 st.combinedCRC.toBitVec)
  verbosity : field m d 656 4 = some (encode 32 v)
  level : field m d 664 4 = some (encode 32 (BitVec.ofNat 32 st.level))

section skip
variable {i n : Nat} (hq : Region m d 55768) (hi : i + n ≤ 668)
include hq hi

theorem runFields_skip (hi' : i + n ≤ 92 ∨ 100 ≤ i) :
    field (runFields m d st) d i n = field m d i n := by
  unfold runFields
  dsimp only
  iterate 2 rw [field_write_other (by (repeat apply Region.after_write); exact hq) (by omega)
    (by simp only [bsW.encode32_length]; omega)]

theorem attached_skip (hb : s.block ≠ d.block) :
    field (attached m s d) d i n = field m d i n := by
  unfold attached
  dsimp only
  iterate 5 rw [field_write_other (by (repeat apply Region.after_write); exact hq) (by omega)
    (Or.inl hb)]

theorem aliases_skip (hi' : i + n ≤ 56 ∨ 88 ≤ i) :
    field (aliases m d a1 a2) d i n = field m d i n := by
  unfold aliases
  dsimp only
  iterate 4 rw [field_write_other (by (repeat apply Region.after_write); exact hq) (by omega)
    (by simp only [encodePtr_length]; omega)]

theorem stateFields_skip
    (hi' : i + n ≤ 8 ∨ 16 ≤ i ∧ i + n ≤ 88 ∨ 92 ≤ i ∧ i + n ≤ 112 ∨ 116 ≤ i ∧ i + n ≤ 652) :
    field (stateFields m d v st) d i n = field m d i n := by
  unfold stateFields
  dsimp only
  iterate 8 rw [field_write_other (by (repeat apply Region.after_write); exact hq) (by omega)
    (by simp only [bsW.encode32_length]; omega)]

end skip

theorem runFields_read (hq : Region m d 55768) :
    field (runFields m d st) d 92 4 =
        some (encode 32 (BitVec.ofNat 32 (BZ2_compressBlock.charCode st.rl.ch))) ∧
      field (runFields m d st) d 96 4 = some (encode 32 (BitVec.ofNat 32 st.rl.len)) := by
  unfold runFields
  dsimp only
  constructor <;> read_back

theorem aliases_read (hq : Region m d 55768) :
    field (aliases m d a1 a2) d 56 8 = some (encodePtr a1) ∧
      field (aliases m d a1 a2) d 64 8 = some (encodePtr a2) ∧
      field (aliases m d a1 a2) d 72 8 = some (encodePtr a1) := by
  unfold aliases
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> read_back

theorem stateFields_read1 (hq : Region m d 55768) :
    field (stateFields m d v st) d 8 4 =
        some (encode 32 (BitVec.ofNat 32 (BZ2_compressBlock.modeCode st.mode))) ∧
      field (stateFields m d v st) d 12 4 =
        some (encode 32 (BitVec.ofNat 32 (if st.outputting then 1 else 2))) ∧
      field (stateFields m d v st) d 88 4 =
        some (encode 32 (BitVec.ofNat 32 st.workFactor)) := by
  unfold stateFields
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> read_back

theorem stateFields_read2 (hq : Region m d 55768) :
    field (stateFields m d v st) d 112 4 =
        some (encode 32 (BitVec.ofNat 32 (Bzip2.Oracle.Compress.Blocks.nblockMax st.level))) ∧
      field (stateFields m d v st) d 652 4 = some (encode 32 st.combinedCRC.toBitVec) ∧
      field (stateFields m d v st) d 656 4 = some (encode 32 v) ∧
      field (stateFields m d v st) d 664 4 = some (encode 32 (BitVec.ofNat 32 st.level)) := by
  unfold stateFields
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> read_back

theorem filled_fields (h : Slots m s d a1 a2 a3) (hb : s.block ≠ d.block) :
    Filled (filled m s d a1 a2 v st) s d a1 a2 a3 v st := by
  have hq := h.region
  have q1 := region_stateFields (d := d) hq v st
  have q2 := region_aliases (d := d) q1 a1 a2
  have q3 := region_attached (s := s) (d := d) q2
  have low {i n : Nat} (hi : i + n ≤ 668) (hr : i + n ≤ 92 ∨ 100 ≤ i)
      (ha : i + n ≤ 56 ∨ 88 ≤ i) :
      field (filled m s d a1 a2 v st) d i n = field (stateFields m d v st) d i n :=
    (runFields_skip q3 hi hr).trans ((attached_skip q2 hi hb).trans (aliases_skip q1 hi ha))
  have mid {i : Nat} (hi : 56 ≤ i ∧ i + 8 ≤ 80) :
      field (filled m s d a1 a2 v st) d i 8 =
        field (aliases (stateFields m d v st) d a1 a2) d i 8 :=
    (runFields_skip q3 (by omega) (by omega)).trans (attached_skip q2 (by omega) hb)
  have old {i : Nat} (hi : i + 8 ≤ 8 ∨ 16 ≤ i ∧ i + 8 ≤ 56) :
      field (filled m s d a1 a2 v st) d i 8 = field m d i 8 :=
    (low (by omega) (by omega) (by omega)).trans (stateFields_skip hq (by omega) (by omega))
  obtain ⟨x1, x2, x3⟩ := stateFields_read1 (v := v) (st := st) hq
  obtain ⟨y1, y2, y3, y4⟩ := stateFields_read2 (v := v) (st := st) hq
  obtain ⟨z1, z2, z3⟩ := aliases_read (a1 := a1) (a2 := a2) q1
  exact {
    back := (old (by decide)).trans (readPtr_field.mp h.back)
    mode := (low (by decide) (by decide) (by decide)).trans x1
    state := (low (by decide) (by decide) (by decide)).trans x2
    arr1 := (old (by decide)).trans (readPtr_field.mp h.arr1)
    arr2 := (old (by decide)).trans (readPtr_field.mp h.arr2)
    ftab := (old (by decide)).trans (readPtr_field.mp h.ftab)
    ptr := (mid (by decide)).trans z1
    block := (mid (by decide)).trans z2
    mtfv := (mid (by decide)).trans z3
    factor := (low (by decide) (by decide) (by decide)).trans x3
    ch := (runFields_read q3).1
    len := (runFields_read q3).2
    limit := (low (by decide) (by decide) (by decide)).trans y1
    combined := (low (by decide) (by decide) (by decide)).trans y2
    verbosity := (low (by decide) (by decide) (by decide)).trans y3
    level := (low (by decide) (by decide) (by decide)).trans y4 }

/-- What `attached` leaves in the stream. -/
theorem attached_stream {c : Callbacks} {m0 : Mem} (hq : Region m s 80)
    (h : StreamPre m0 s (full c)) (he : m[s.block]? = m0[s.block]?) {o : Obj}
    (ho : (attached m s d)[s.block]? = some o) (p1 p2 p3 t : Address) :
    StreamFields (layout c v s d p1 p2 p3 t) o := by
  have h1 : field m s 64 8 = some (encodePtr (.fn (freeName c))) := by
    have := readPtr_field.mp h.free
    unfold field at this ⊢
    rw [he]
    exact this
  have h2 : field m s 72 8 = some (encodePtr c.context) := by
    have := readPtr_field.mp h.context
    unfold field at this ⊢
    rw [he]
    exact this
  obtain ⟨ha, o', ho', hl, hw, hsz⟩ := region_attached (s := s) (d := d) hq
  rw [ho] at ho'
  cases Option.some.inj ho'
  have r : field (attached m s d) s 12 4 = some (encode 32 (0 : BitVec 32)) ∧
      field (attached m s d) s 16 4 = some (encode 32 (0 : BitVec 32)) ∧
      field (attached m s d) s 36 4 = some (encode 32 (0 : BitVec 32)) ∧
      field (attached m s d) s 40 4 = some (encode 32 (0 : BitVec 32)) ∧
      field (attached m s d) s 48 8 = some (encodePtr d.ptr) ∧
      field (attached m s d) s 64 8 = some (encodePtr (.fn (freeName c))) ∧
      field (attached m s d) s 72 8 = some (encodePtr c.context) := by
    unfold attached
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> read_back
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := r
  exact ⟨⟨hl, hw, ha, hsz⟩, field_obj ho r1, field_obj ho r2, field_obj ho r3, field_obj ho r4,
    field_obj ho r5, field_obj ho r6, field_obj ho r7⟩

/-- What the stores leave in the stream. -/
theorem filled_stream {c : Callbacks} (h : StreamPre m s (full c)) (hb : s.block ≠ d.block)
    {o : Obj} (ho : (filled m s d a1 a2 v st)[s.block]? = some o) (p1 p2 p3 t : Address) :
    StreamFields (layout c v s d p1 p2 p3 t) o := by
  have hb' := Ne.symm hb
  have e1 (m : Mem) : (runFields m d st)[s.block]? = m[s.block]? := by
    unfold runFields
    simp only [get?_write_ne hb']
  have e2 : (aliases (stateFields m d v st) d a1 a2)[s.block]? = m[s.block]? := by
    unfold aliases stateFields
    simp only [get?_write_ne hb']
  exact attached_stream (region_aliases (region_stateFields h.region v st) a1 a2) h e2
    ((e1 _).symm.trans ho) p1 p2 p3 t

end fields

theorem firstState_inv {level wf : BitVec 32} (h : badParams level wf = false) :
    Inv (firstState level wf) := by
  obtain ⟨h1, h2, h3⟩ := level_range h
  exact {
    level := ⟨h1, h2⟩
    factor := by
      unfold firstState
      dsimp only
      split
      · decide
      · rename_i hn
        have : wf.toNat ≠ 0 := by simpa using hn
        omega
    number := (by decide : 1 ≤ 1 ∧ 1 < 2 ^ 31)
    expect := (by decide : 0 < 2 ^ 32)
    size := Nat.zero_le _
    run := ⟨fun _ => rfl, fun _ => rfl⟩
    len := Nat.zero_le _
    flags := by simp [firstState]
    used := fun x => by
      have hx := x.toNat_lt
      have e : (firstState level wf).rl.inUse[x.toNat]! = false := by
        change (Array.replicate 256 false)[x.toNat]! = false
        rw [getElem!_pos _ _ (by simpa using hx), Array.getElem_replicate]
      rw [e]
      exact ⟨fun h => (Bool.false_ne_true h).elim, fun h => (List.not_mem_nil h).elim⟩
    wf := Bzip2.Proofs.Compress.Writer.wf_empty
    pending := (by decide : ({} : Bzip2.Oracle.BitIO.BitWriter).bitLen ≤ 32)
    first := fun _ _ => rfl
    pos := Nat.zero_le _
    input := fun _ => rfl }

/-- The representation of the Oracle's first state. -/
theorem rep_initialized {glob : String → Ptr} {c : Callbacks} {level wf v : BitVec 32}
    {s d p1 p2 p3 t : Address} {m : Mem} (h : StreamPre m s (full c))
    (hd : Slots m s d p1.ptr p2.ptr p3.ptr)
    (s1 : Space m p1 (4 * (100000 * level.toNat)))
    (s2 : Space m p2 (BZ2_compressBlock.capacity level.toNat)) (s3 : Space m p3 (4 * 65537))
    (ha : Apart (layout c v s d p1 p2 p3 t))
    (ht : ∃ ot, add_pair_to_block.Table glob m d.block t.block t.offset ot) :
    ∃ os ob, Rep glob (layout c v s d p1 p2 p3 t) (firstState level wf)
      (initialized m s d p1.ptr p2.ptr v (firstState level wf)) os ob := by
  have hs := ha.other s.block (by simp [layout, owner])
  have h1 := ha.other p1.block (by simp [layout, owner])
  have h3 := ha.other p3.block (by simp [layout, owner])
  have h4 := ha.other t.block (by simp [layout, owner])
  have hn := ha.distinct
  have h2 : p2.block ≠ d.block := ha.arrays
  simp only [layout, owner, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hs h1 h3 h4 hn
  set st := firstState level wf with hst
  have fd := filled_fields (v := v) (st := st) hd hs.1
  have hr := region_filled (s := s) (d := d) (a1 := p1.ptr) (a2 := p2.ptr) (v := v) (st := st)
    hd.region
  have hg := region_filled (s := s) (d := d) (a1 := p1.ptr) (a2 := p2.ptr) (v := v) (st := st)
    h.region
  have keep (b : Nat) (e1 : s.block ≠ b) (e2 : d.block ≠ b) :
      (initialized m s d p1.ptr p2.ptr v st)[b]? = m[b]? :=
    (initialized_ne e2).trans (filled_ne e1 e2)
  obtain ⟨hal, os, hos, hl, hw, hsz⟩ := hr
  obtain ⟨-, og, hog, -⟩ := hg
  obtain ⟨o1, ho1, r1⟩ := s1
  obtain ⟨o2, ho2, r2⟩ := s2
  obtain ⟨o3, ho3, r3⟩ := s3
  obtain ⟨ot, ht⟩ := ht
  have old {i n : Nat} {bs : List Byte}
      (hf : field (filled m s d p1.ptr p2.ptr v st) d i n = some bs)
      (hi : i + n ≤ 668) (hi' : i + n ≤ 108 ∨ 112 ≤ i ∧ i + n ≤ 116 ∨ 652 ≤ i ∧ i + n ≤ 660 ∨
        664 ≤ i) :
      readBytes (prepare_new_block.est os.bytes d.offset st) (d.offset + i) n = bs :=
    (est_keep (by omega) hi').trans (field_obj hos hf)
  refine ⟨{ os with bytes := prepare_new_block.est os.bytes d.offset st }, o2, {
    apart := ha
    others := {
      stream := ⟨og, (initialized_ne (Ne.symm hs.1)).trans hog, filled_stream h hs.1 hog _ _ _ _⟩
      arr1 := ⟨o1, (keep _ hn.1.1 (Ne.symm h1.1)).trans ho1, r1⟩
      ftab := ⟨o3, (keep _ hn.1.2.1 (Ne.symm h3.1)).trans ho3, r3⟩
      table := ⟨ot, { ht with obj := (keep _ hn.1.2.2 (Ne.symm h4.1)).trans ht.obj }⟩ }
    state := by
      change (initialized m s d p1.ptr p2.ptr v st)[d.block]? = _
      change ((filled m s d p1.ptr p2.ptr v st).modify d.block _)[d.block]? = _
      simp only [Array.getElem?_modify, hos, ↓reduceIte, Option.map_some]
    block := (keep _ hs.2 (Ne.symm h2)).trans ho2
    sroom := ⟨hl, hw, hal, by rw [prepare_new_block.est_size]; exact hsz⟩
    broom := r2
    fixed := {
      back := old fd.back (by decide) (by decide)
      mode := old fd.mode (by decide) (by decide)
      state := old fd.state (by decide) (by decide)
      expect := fun hm => by rcases hm with hm | hm <;> cases hm
      arr1 := old fd.arr1 (by decide) (by decide)
      arr2 := old fd.arr2 (by decide) (by decide)
      ftab := old fd.ftab (by decide) (by decide)
      ptr := old fd.ptr (by decide) (by decide)
      block := old fd.block (by decide) (by decide)
      mtfv := old fd.mtfv (by decide) (by decide)
      factor := old fd.factor (by decide) (by decide)
      ch := old fd.ch (by decide) (by decide)
      len := old fd.len (by decide) (by decide)
      limit := old fd.limit (by decide) (by decide)
      pos := prepare_new_block.readBytes_est_outPos (by omega)
      combined := old fd.combined (by decide) (by decide)
      verbosity := old fd.verbosity (by decide) (by decide)
      number := prepare_new_block.readBytes_est_blockNo (by omega)
      level := old fd.level (by decide) (by decide) }
    nblock := prepare_new_block.readBytes_est_nblock (by omega)
    contents := {
      numZ := prepare_new_block.readBytes_est_numZ (by omega)
      crc := prepare_new_block.readBytes_est_crc (by omega)
      flags := fun i hi => prepare_new_block.est_u hi (by omega)
      data := fun i hi => absurd hi (Nat.not_lt_zero i)
      bits := fun hb => absurd rfl hb } }⟩

end Bzip2.Bridge.Fn.BZ2_bzCompressInit
