import fn.BZ2_bzWriteOpen.Changes

/-!
# The handle before and after a successful `BZ2_bzCompressInit`

`filled`: the `bzFile` as the function fills it in (`bzlib.c:941-948`). `opened`: the memory after
the last two stores (`bzlib.c:956-957`). `opened_rep`: it is `WriteRep` for the Oracle's new
handle.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzWriteOpen

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib)
open Bzip2.Oracle.Stdio (Handle Writer Code File)
open BZ2_bzCompressInit
open BZ2_bzDecompressInit (Address Region write Callbacks StreamPre readPtr callbackPtr
  readPtr_write_ptr)
open BZ2_compressBlock (Layout Rep Inv Apart StreamFields)

/-- The callbacks of `bzf->strm` before the call: none (`bzlib.c:946-948`). -/
def noCallbacks : Callbacks := ⟨none, none, .null⟩

theorem noCallbacks_none : NoCallbacks noCallbacks := ⟨rfl, rfl, rfl⟩

/-- `&(bzf->strm)`. -/
def strmAt (n : Nat) : Address := ⟨n, 5016⟩

/-- The `bzFile` at the base of object `n`, filled in for the file `f` (`bzlib.c:941-948`). -/
def filled (n : Nat) (f : Ptr) (m : Mem) : Mem :=
  let m := write m ⟨n, 0⟩ 5096 (encode 32 (0 : BitVec 32))
  let m := write m ⟨n, 0⟩ 5100 (encode 8 (0 : BitVec 8))
  let m := write m ⟨n, 0⟩ 5008 (encode 32 (0 : BitVec 32))
  let m := write m ⟨n, 0⟩ 0 (encodePtr f)
  let m := write m ⟨n, 0⟩ 5012 (encode 8 (1 : BitVec 8))
  let m := write m ⟨n, 0⟩ 5072 (encodePtr .null)
  let m := write m ⟨n, 0⟩ 5080 (encodePtr .null)
  write m ⟨n, 0⟩ 5088 (encodePtr .null)

/-- The last two stores (`bzlib.c:956-957`). -/
def opened (n : Nat) (m : Mem) : Mem :=
  write (write m ⟨n, 0⟩ 5024 (encode 32 (0 : BitVec 32))) ⟨n, 0⟩ 5100 (encode 8 (1 : BitVec 8))

theorem encode8_length (v : BitVec 8) : (encode 8 v).length = 1 := by simp [encode]

section fields

attribute [local irreducible] field write encode encodePtr

variable {n : Nat} {f : Ptr} {m : Mem}

theorem region_filled (h : Region m ⟨n, 0⟩ 5104) : Region (filled n f m) ⟨n, 0⟩ 5104 := by
  unfold filled
  repeat apply Region.after_write
  exact h

theorem field_write_byte {a : Address} {k i : Nat} (h : Region m a k) (hi : i + 1 ≤ k)
    (v : BitVec 8) : field (write m a i (encode 8 v)) a i 1 = some (encode 8 v) := by
  simpa only [encode8_length] using
    field_write_same (bs := encode 8 v) h (by rw [encode8_length]; exact hi)

/-- Reads a field of the `bzFile` back through the stores. -/
macro "read_handle" : tactic => `(tactic| (
  repeat rw [field_write_other (by (repeat apply Region.after_write); assumption) (by decide)
    (by simp only [encodePtr_length, bsW.encode32_length, encode8_length]; omega)]
  first
    | assumption
    | (refine field_write_int (n := ?n) ?_ ?_ _; rotate_left;
        ((repeat apply Region.after_write); assumption); decide)
    | (refine field_write_byte (k := ?n) ?_ ?_ _; rotate_left;
        ((repeat apply Region.after_write); assumption); decide)
    | (refine field_write_ptr (n := ?n) ?_ ?_ _; rotate_left;
        ((repeat apply Region.after_write); assumption); decide)))

/-- What the stores leave that the initializer does not touch. -/
theorem filled_fields (h : Region m ⟨n, 0⟩ 5104) :
    field (filled n f m) ⟨n, 0⟩ 0 8 = some (encodePtr f) ∧
      field (filled n f m) ⟨n, 0⟩ 5008 4 = some (encode 32 (0 : BitVec 32)) ∧
      field (filled n f m) ⟨n, 0⟩ 5012 1 = some (encode 8 (1 : BitVec 8)) ∧
      field (filled n f m) ⟨n, 0⟩ 5096 4 = some (encode 32 (0 : BitVec 32)) := by
  unfold filled
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> read_handle

theorem filled_slots (h : Region m ⟨n, 0⟩ 5104) :
    field (filled n f m) ⟨n, 0⟩ 5072 8 = some (encodePtr .null) ∧
      field (filled n f m) ⟨n, 0⟩ 5080 8 = some (encodePtr .null) ∧
      field (filled n f m) ⟨n, 0⟩ 5088 8 = some (encodePtr .null) := by
  unfold filled
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> read_handle

end fields

/-- A field of `strm` is a field of the `bzFile`. -/
theorem field_strm (m : Mem) (n i k : Nat) :
    field m (strmAt n) i k = field m ⟨n, 0⟩ (5016 + i) k := by
  simp [field, strmAt]

theorem region_strm {m : Mem} {n : Nat} (h : Region m ⟨n, 0⟩ 5104) : Region m (strmAt n) 80 := by
  obtain ⟨-, o, ho, hl, hw, hs⟩ := h
  exact ⟨by simp [strmAt], o, ho, hl, hw, by simp only [strmAt] at hs ⊢; omega⟩

/-- The stream as the initializer takes it: no callbacks. -/
theorem filled_stream {m : Mem} {n : Nat} {f : Ptr} (h : Region m ⟨n, 0⟩ 5104) :
    StreamPre (filled n f m) (strmAt n) noCallbacks := by
  obtain ⟨h1, h2, h3⟩ := filled_slots (f := f) h
  exact ⟨region_strm (region_filled h), readPtr_field.mpr (by rw [field_strm]; exact h1),
    readPtr_field.mpr (by rw [field_strm]; exact h2),
    readPtr_field.mpr (by rw [field_strm]; exact h3), usable_null _⟩

/-- Stores elsewhere in the `bzFile` keep the fields of `strm` that the compressor's
representation speaks of. -/
theorem stream_store {L : Layout} {m : Mem} {n : Nat} (hL : L.stream = ⟨n, 5016⟩)
    (hr : Region m ⟨n, 0⟩ 5104) (h : ∃ o, m[n]? = some o ∧ StreamFields L o) {i : Nat}
    {bs : List Byte} (hi : i + bs.length ≤ 5028 ∨ 5096 ≤ i) :
    ∃ o, (write m ⟨n, 0⟩ i bs)[n]? = some o ∧ StreamFields L o := by
  obtain ⟨o, ho, s⟩ := h
  obtain ⟨-, o', ho', -, -, hs⟩ := hr
  rw [ho] at ho'
  cases ho'
  have hr : Region m ⟨n, 0⟩ 5104 := ⟨rfl, o, ho, s.room.live, s.room.writable, hs⟩
  have hw := get?_write_same (a := ⟨n, 0⟩) ho i bs
  have keep (j k : Nat) {x : List Byte} (hj : 12 ≤ j ∧ j + k ≤ 80)
      (e : readBytes o.bytes (L.stream.offset + j) k = x) :
      readBytes (writeBytes o.bytes (0 + i) bs) (L.stream.offset + j) k = x := by
    have hf := field_write_other (b := ⟨n, 0⟩) (j := i) (bs := bs) hr
      (show 5016 + j + k ≤ 5104 by omega) (by simp only; omega)
    simp only [field, hw, ho, Option.map_some, Option.some.injEq, Nat.zero_add] at hf
    rw [hL] at e ⊢
    rw [Nat.zero_add]
    exact hf.trans e
  refine ⟨_, hw, ?_⟩
  exact {
    room := ⟨s.room.live, s.room.writable, s.room.aligned, by
      simp only [StackNeutral.writeBytes_size]; exact s.room.fits⟩
    inLo := keep 12 4 (by decide) s.inLo
    inHi := keep 16 4 (by decide) s.inHi
    outLo := keep 36 4 (by decide) s.outLo
    outHi := keep 40 4 (by decide) s.outHi
    state := keep 48 8 (by decide) s.state
    free := keep 64 8 (by decide) s.free
    opaquePtr := keep 72 8 (by decide) s.opaquePtr }

/-! ## The initializer's success -/

/-- What `BZ2_bzCompressInit` leaves when it returns `BZ_OK`, from the memory `m` with the
`bzFile` in object `n`. -/
structure InitOk (E : Env) (level v wf : BitVec 32) (n : Nat) (t : Address) (L : Layout)
    (m m' : Mem) : Prop where
  stream : L.stream = ⟨n, 5016⟩
  table : L.table = owner t
  rep : ∃ os ob, Rep E.glob L (firstState level wf) m' os ob
  inv : Inv (firstState level wf)
  free : L.free = "default_bzfree"
  opaquePtr : L.opaquePtr = .null
  verbosity : L.verbosity = v
  totals : L.totalInLo = 0 ∧ L.totalInHi = 0 ∧ L.totalOutLo = 0 ∧ L.totalOutHi = 0
  bases : ∀ a ∈ [L.state, L.arr1, L.arr2, L.ftab], a.offset = 0
  fresh : ∀ a ∈ [L.state, L.arr1, L.arr2, L.ftab], m.size ≤ a.block
  heap : ∀ b ∈ blocks L, HeapBlock m' b
  distinct : (objects L).Nodup
  old : ∀ b < m.size, b ≠ n → m'[b]? = m[b]?
  region : Region m' ⟨n, 0⟩ 5104
  fields : ∀ i k, i + k ≤ 5016 ∨ 5096 ≤ i → i + k ≤ 5104 →
    field m' ⟨n, 0⟩ i k = field m ⟨n, 0⟩ i k
  grows : ∀ k own, Grows k m own → Grows k m' (blocks L ++ own)

section success

variable {E : Env} {ok : Mem → Nat → Bool} {place : Mem → Nat → Option Nat}
  {level wf v : BitVec 32} {m : Mem} {n : Nat}

theorem installed_ne {s : Address} {c : Callbacks} {b : Nat} (h : b ≠ s.block) :
    (c.installed m s)[b]? = m[b]? := by
  unfold Callbacks.installed Callbacks.withAlloc
  dsimp only
  split <;> split <;> simp only [get?_write_ne (Ne.symm h)]

theorem heapBlock_write {b : Nat} (h : HeapBlock m b) (a : Address) (i : Nat) (bs : List Byte) :
    HeapBlock (write m a i bs) b :=
  (block_write (p := ⟨b, 0⟩) ⟨rfl, h⟩ a i bs).2

/-- The initializer's last store, `prepare_new_block`'s, after the others. -/
theorem initialized_eq (m : Mem) (s d : Address) (a1 a2 : Ptr) (v : BitVec 32)
    (st : Oracle.Stream.Compress.State) : initialized m s d a1 a2 v st =
      (BZ2_bzCompressInit.filled m s d a1 a2 v st).modify d.block
        fun o => { o with bytes := prepare_new_block.est o.bytes d.offset st } := rfl

theorem heapBlock_initialized {b : Nat} (h : HeapBlock m b) (s d : Address) (a1 a2 : Ptr)
    (st : Oracle.Stream.Compress.State) : HeapBlock (initialized m s d a1 a2 v st) b := by
  have h' : HeapBlock (BZ2_bzCompressInit.filled m s d a1 a2 v st) b := by
    unfold BZ2_bzCompressInit.filled runFields attached aliases stateFields
    dsimp only
    repeat apply heapBlock_write
    exact h
  rw [initialized_eq]
  generalize BZ2_bzCompressInit.filled m s d a1 a2 v st = m' at h' ⊢
  obtain ⟨o, ho, hk, hl⟩ := h'
  unfold HeapBlock
  rw [Array.getElem?_modify, ho]
  by_cases hb : d.block = b
  · rw [ite_pos hb]
    exact ⟨_, rfl, hk, hl⟩
  · rw [ite_neg hb]
    exact ⟨o, rfl, hk, hl⟩

theorem grows_initialized {k : Nat} {own : List Nat} (h : Grows k m own) (s d : Address)
    (a1 a2 : Ptr) (st : Oracle.Stream.Compress.State) :
    Grows k (initialized m s d a1 a2 v st) own := by
  have h' : Grows k (BZ2_bzCompressInit.filled m s d a1 a2 v st) own := by
    unfold BZ2_bzCompressInit.filled runFields attached aliases stateFields
    dsimp only
    repeat apply Grows.write
    exact h
  rw [initialized_eq]
  generalize BZ2_bzCompressInit.filled m s d a1 a2 v st = m' at h' ⊢
  refine ⟨by simpa using h'.size, fun b o hb ho => ?_⟩
  rw [Array.getElem?_modify] at ho
  split at ho
  · cases hx : m'[b]? with
    | none => simp [hx] at ho
    | some x =>
      rw [hx] at ho
      cases ho
      exact h'.new b x hb hx
  · exact h'.new b o hb ho

/-- The initializer's stores leave the rest of the `bzFile`. -/
theorem initialized_field {d : Address} {a1 a2 : Ptr} {st : Oracle.Stream.Compress.State}
    (hr : Region m ⟨n, 0⟩ 5104) (hd : d.block ≠ n) {i k : Nat}
    (hi : i + k ≤ 5016 ∨ 5096 ≤ i) (hk : i + k ≤ 5104) :
    field (initialized m (strmAt n) d a1 a2 v st) ⟨n, 0⟩ i k = field m ⟨n, 0⟩ i k := by
  have e : field (initialized m (strmAt n) d a1 a2 v st) ⟨n, 0⟩ i k =
      field (BZ2_bzCompressInit.filled m (strmAt n) d a1 a2 v st) ⟨n, 0⟩ i k := by
    unfold field
    rw [initialized_ne hd]
  rw [e]
  unfold BZ2_bzCompressInit.filled runFields attached aliases stateFields
  dsimp only
  repeat rw [field_write_other (by (repeat apply Region.after_write); exact hr) hk
    (by first
      | exact .inl hd
      | (simp only [strmAt, encodePtr_length, bsW.encode32_length]; omega))]

theorem installed_field (hr : Region m ⟨n, 0⟩ 5104) {i k : Nat}
    (hi : i + k ≤ 5016 ∨ 5096 ≤ i) (hk : i + k ≤ 5104) :
    field (noCallbacks.installed m (strmAt n)) ⟨n, 0⟩ i k = field m ⟨n, 0⟩ i k := by
  unfold Callbacks.installed Callbacks.withAlloc
  simp only [noCallbacks, Option.isNone_none, ↓reduceIte]
  repeat rw [field_write_other (by (repeat apply Region.after_write); exact hr) hk
    (by simp only [strmAt, encodePtr_length]; omega)]

theorem region_installed (hr : Region m ⟨n, 0⟩ 5104) :
    Region (noCallbacks.installed m (strmAt n)) ⟨n, 0⟩ 5104 := by
  unfold Callbacks.installed Callbacks.withAlloc
  simp only [noCallbacks, Option.isNone_none, ↓reduceIte]
  exact (hr.after_write _ _ _).after_write _ _ _

/-- **`BZ_OK` from the initializer**: the compressor is there, with its four allocations, and the
rest of memory is as it was. -/
theorem init_ok (hh : BZ2_bzCompressInit.Heap E ok place)
    (hp : BZ2_bzCompressInit.badParams level wf = false) (hs : StackRoom E m 0)
    (h : StreamPre m (strmAt n) noCallbacks) (hr : Region m ⟨n, 0⟩ 5104) (hb : HeapBlock m n)
    {t : Address} {ot : Obj} (ht : add_pair_to_block.Table E.glob m m.size t.block t.offset ot)
    (htn : t.block ≠ n)
    (hall : let o := fresh ok place level (noCallbacks.installed m (strmAt n)) (strmAt n)
      o.state.target.isSome = true ∧ o.complete = true)
    (v : BitVec 32) :
    ∃ L, InitOk E level v wf n t L m
      ((fresh ok place level (noCallbacks.installed m (strmAt n)) (strmAt n)).memory (strmAt n) v
        (some (firstState level wf))) := by
  have hbl : Below ⟨[], none⟩ m := fun q hq => absurd hq List.not_mem_nil
  have hz := size_installed m (strmAt n) noCallbacks
  have hnlt : n < m.size := by obtain ⟨o, ho, -⟩ := hb; exact Stdio.lt_size ho
  obtain ⟨calls, -⟩ := default_premises (wf := wf) (l := ⟨[], none⟩) hh noCallbacks_none hp hs h hbl
  have hopen := opens E.glob hp calls hall v
  have hl := level_range hp
  have w := obtained hh noCallbacks_none ⟨hl.1, hl.2.1⟩ (stream_installed h)
    (l := ⟨[], none⟩) (fun q hq => absurd hq List.not_mem_nil)
    (show (strmAt n).block < _ by rw [hz]; exact hnlt)
    (by
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hall.1
      rw [hd, (grab_target hd).1])
  have old {b : Nat} (hb : b < m.size) := fresh_old (ok := ok) (place := place) (level := level)
    (m0 := noCallbacks.installed m (strmAt n)) (s := strmAt n) (b := b) (by rw [hz]; exact hb)
  have grow {k : Nat} {own : List Nat} (g : Grows k (noCallbacks.installed m (strmAt n)) own) hd :=
    fresh_grows (ok := ok) (place := place) (level := level) (s := strmAt n) g hd
  set o := fresh ok place level (noCallbacks.installed m (strmAt n)) (strmAt n) with ho
  obtain ⟨d, p1, p2, p3, e0, e1, e2, e3, hopen⟩ := hopen
  obtain rfl : d = ⟨(noCallbacks.installed m (strmAt n)).size, 0⟩ := (grab_target e0).1
  have tlt := bsW.lt_size_of_get? ht.obj
  have q1 := w.block1 p1 e1
  have q2 := w.block2 p2 e2
  have q3 := w.block3 p3 e3
  have q21 := q2.2.2 p1 e1
  have q31 := q3.2.2.1 p1 e1
  have q32 := q3.2.2.2 p2 e2
  have l1 := q1.2
  have l2 := q2.2.1
  have l3 := q3.2.1
  dsimp only at l1 l2 l3
  rw [hz] at l1 l2 l3
  have dne : (⟨(noCallbacks.installed m (strmAt n)).size, 0⟩ : Address).block ≠ n := by
    simp only [hz]; omega
  have tm : o.ftab.memory[t.block]? = some ot := by
    have e := old tlt
    unfold Allocation.linked at e
    rw [get?_write_ne (by simp only [hz]; omega)] at e
    rw [e, installed_ne htn, ht.obj]
  have O := hopen t ⟨?_, ?_, ?_⟩ ⟨ot, ?_⟩
  · have hm : o.memory (strmAt n) v (some (firstState level wf)) = initialized
        (o.ftab.linked ⟨(noCallbacks.installed m (strmAt n)).size, 0⟩ 40) (strmAt n)
        ⟨(noCallbacks.installed m (strmAt n)).size, 0⟩ o.arr1.ptr o.arr2.ptr v
        (firstState level wf) := mem_some e0 v _
    have rI := region_installed hr
    have rL : Region (o.ftab.linked ⟨(noCallbacks.installed m (strmAt n)).size, 0⟩ 40)
        ⟨n, 0⟩ 5104 := ⟨rfl, by simp only [old hnlt]; exact rI.2⟩
    have hn' : HeapBlock (o.ftab.linked ⟨(noCallbacks.installed m (strmAt n)).size, 0⟩ 40) n := by
      unfold HeapBlock
      rw [old hnlt]
      unfold Callbacks.installed Callbacks.withAlloc
      simp only [noCallbacks, Option.isNone_none, ↓reduceIte]
      exact heapBlock_write (heapBlock_write hb _ _ _) _ _ _
    refine ⟨_, {
      stream := rfl
      table := rfl
      rep := O.rep
      inv := O.inv
      free := rfl
      opaquePtr := rfl
      verbosity := rfl
      totals := ⟨rfl, rfl, rfl, rfl⟩
      bases := ?_
      fresh := ?_
      heap := ?_
      distinct := ?_
      old := fun b hb hbn => ?_
      region := ?_
      fields := fun i k hi hk => ?_
      grows := fun k own g => ?_ }⟩
    · simp only [layout, owner, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq]
      exact ⟨trivial, q1.1.1, q2.1.1, q3.1.1⟩
    · simp only [layout, owner, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq]
      omega
    · rw [hm]
      simp only [blocks, layout, owner, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq]
      exact ⟨heapBlock_initialized hn' _ _ _ _ _,
        heapBlock_initialized (heapBlock_write w.block0.2 _ _ _) _ _ _ _ _,
        heapBlock_initialized (heapBlock_write q1.1.2 _ _ _) _ _ _ _ _,
        heapBlock_initialized (heapBlock_write q2.1.2 _ _ _) _ _ _ _ _,
        heapBlock_initialized (heapBlock_write q3.1.2 _ _ _) _ _ _ _ _⟩
    · simp only [objects, blocks, layout, owner, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, List.nodup_nil, not_or, and_true, not_false_eq_true, hz]
      simp only [strmAt]
      omega
    · rw [hm, initialized_ne (by simp only [hz]; omega),
        filled_ne (by simp only [strmAt]; omega) (by simp only [hz]; omega), old hb,
        installed_ne hbn]
    · rw [hm]
      have := BZ2_bzCompressInit.region_filled (s := strmAt n)
        (d := ⟨(noCallbacks.installed m (strmAt n)).size, 0⟩) (a1 := o.arr1.ptr)
        (a2 := o.arr2.ptr) (v := v) (st := firstState level wf) rL
      exact ⟨rfl, by simp only [initialized_ne dne]; exact this.2⟩
    · rw [hm, initialized_field rL dne hi hk]
      unfold field
      simp only [old hnlt]
      exact installed_field hr hi hk
    · rw [hm]
      have gi : Grows k (noCallbacks.installed m (strmAt n)) own := by
        unfold Callbacks.installed Callbacks.withAlloc
        simp only [noCallbacks, Option.isNone_none, ↓reduceIte]
        exact (g.write _ _ _).write _ _ _
      refine (grows_initialized (grow gi e0) _ _ _ _ _).mono fun b hb => ?_
      simp only [e1, e2, e3, got, Option.elim, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, blocks, layout, owner] at hb ⊢
      tauto
  · simp only [layout, owner, hz]; omega
  · intro i hi
    simp only [layout, owner, List.mem_cons, List.not_mem_nil, or_false, hz] at hi ⊢
    simp only [strmAt] at hi
    omega
  · simp only [layout, owner, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, not_or, and_true, not_false_eq_true, strmAt]
    omega
  · simp only [hz]
    exact table_same ht tm

end success

/-! ## The new handle -/

/-- After the last two stores the memory holds the Oracle's new handle, if the C library still
holds the file and has no byte of the handle's objects. -/
theorem opened_rep {E : Env} {Lb : Lib} {L : Layout} {level v wf : BitVec 32} {n : Nat}
    {t : Address} {f : Ptr} {F : File} {m0 m' : Mem}
    (I : InitOk E level v wf n t L (filled n f m0) m')
    (hf : field (filled n f m0) ⟨n, 0⟩ 0 8 = some (encodePtr f) ∧
      field (filled n f m0) ⟨n, 0⟩ 5008 4 = some (encode 32 (0 : BitVec 32)) ∧
      field (filled n f m0) ⟨n, 0⟩ 5012 1 = some (encode 8 (1 : BitVec 8)) ∧
      field (filled n f m0) ⟨n, 0⟩ 5096 4 = some (encode 32 (0 : BitVec 32)))
    (holds : Lb.Holds .write f F (opened n m')) (isOpen : F.closed = false)
    (apart : ∀ b ∈ objects L, ∀ i, ¬ Lb.Own (opened n m') b i) :
    WriteRep E Lb L f { file := F, strm := .compress { state := firstState level wf } }
      { state := firstState level wf } (opened n m') := by
  obtain ⟨f1, f2, f3, f4⟩ := hf
  have hb : L.stream.block = n := by rw [I.stream]
  have r1 := I.region.after_write ⟨n, 0⟩ 5024 (encode 32 (0 : BitVec 32))
  have r2 := r1.after_write ⟨n, 0⟩ 5100 (encode 8 (1 : BitVec 8))
  have keep (i k : Nat) (hi : i + k ≤ 5016 ∨ 5096 ≤ i ∧ i + k ≤ 5100) :
      field (opened n m') ⟨n, 0⟩ i k = field (filled n f m0) ⟨n, 0⟩ i k := by
    unfold opened
    rw [field_write_other r1 (by omega) (by rw [encode8_length]; simp only; omega),
      field_write_other I.region (by omega) (by rw [bsW.encode32_length]; simp only; omega)]
    exact I.fields i k (by omega) (by omega)
  obtain ⟨os, ob, rep⟩ := I.rep
  obtain ⟨o1, h1, s1⟩ := rep.others.stream
  rw [hb] at h1
  have dist := I.distinct
  simp only [objects, blocks, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    List.nodup_nil, not_or, and_true, not_false_eq_true, hb] at dist
  have old (b : Nat) (hbn : b ≠ n) : (opened n m')[b]? = m'[b]? := by
    unfold opened
    rw [get?_write_ne (a := ⟨n, 0⟩) (Ne.symm hbn), get?_write_ne (a := ⟨n, 0⟩) (Ne.symm hbn)]
  obtain ⟨t1, t2, t3, t4⟩ := I.totals
  exact {
    strm := rfl
    fields := by
      rw [hb]
      exact {
        region := r2
        handle := (keep 0 8 (by decide)).trans f1
        bufN := (keep 5008 4 (by decide)).trans f2
        writing := (keep 5012 1 (by decide)).trans f3
        availIn := by
          unfold opened
          rw [field_write_other r1 (by decide) (by rw [encode8_length]; simp)]
          exact field_write_int I.region (by decide) 0
        lastErr := (keep 5096 4 (by decide)).trans f4
        initialisedOk := field_write_byte r1 (by decide) 1 }
    offset := by rw [I.stream]; rfl
    rep := ⟨os, ob, rep_transfer rep (by
        rw [hb]
        exact stream_store I.stream r1 (stream_store I.stream I.region ⟨o1, h1, s1⟩
          (by rw [bsW.encode32_length]; decide)) (by rw [encode8_length]; decide))
      fun b hb' => old b (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
        rcases hb' with rfl | rfl | rfl | rfl | rfl
        · exact Ne.symm dist.2.1.1
        · exact Ne.symm dist.2.1.2.1
        · exact Ne.symm dist.2.1.2.2.1
        · exact Ne.symm dist.2.1.2.2.2
        · exact dist.1.1)⟩
    inv := I.inv
    inLo := t1
    inHi := by simp [t2]
    outLo := t3
    outHi := by simp [t4]
    free := I.free
    opaquePtr := I.opaquePtr
    file := holds
    isOpen
    heap := fun b hb' => by
      unfold opened
      exact heapBlock_write (heapBlock_write (I.heap b hb') _ _ _) _ _ _
    bases := I.bases
    distinct := I.distinct
    apart }

end Bzip2.Bridge.Fn.BZ2_bzWriteOpen
