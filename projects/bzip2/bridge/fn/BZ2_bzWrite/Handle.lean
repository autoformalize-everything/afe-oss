import fn.BZ2_bzWrite.Contract
import fn.BZ2_bzWriteOpen.Run

/-!
# `BZ2_bzWrite`: the handle through a call

What each change that the function makes, or has made, leaves of the handle:

* `own_step`: a change that the C library does not see. `store_step` is a store to the `bzFile` or
  to `*bzerror`.
* `rep_store`: `WriteRep` after a store to a field of the `bzFile` that is not one of the
  compressor's.
* `rep_err`: after a store to `*bzerror`.
* `rep_call`: after a call of `ferror` or `fwrite`.
* `Able.keep`, `able_call`: the same for `Able`.
* `moved_moved`: the totals of the layout after two passes.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzWrite

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib AgreeOn Shape)
open Bzip2.Oracle.Stdio (File Code Handle Writer)
open BZ2_bzCompressInit (field get?_write_same get?_write_ne field_write_other field_write_same
  field_write_int field_write_ptr encodePtr_length)
open BZ2_bzDecompressInit (Address Region write)
open BZ2_compressBlock (Layout Rep StreamFields)
open BZ2_bzWriteOpen (WriteRep Framed Fields IntAt errPtr errRegion setErr blocks objects)

variable {E : Env} {Lb : Lib} {L : Layout} {f : Ptr} {h : Handle} {w : Writer} {m m' : Mem}

/-! ## Changes that the C library does not see -/

/-- A change outside the footprint, as `Stdio.Lib.Step` describes a call. -/
theorem own_step (hc : Framed Lb) (hr : Lb.Ready m) {W : Stdio.Region} (hs : m.size ≤ m'.size)
    (hk : ∀ b i o, m[b]? = some o →
      ∃ o', m'[b]? = some o' ∧ Shape o o' ∧ (¬ W b i → o'.bytes[i]? = o.bytes[i]?))
    (hW : ∀ b i, W b i → ¬ Lb.Own m b i) (same : Mem.Same m m') :
    Lb.Step W m m' ∧ Lb.Own m' = Lb.Own m ∧ ∀ d f F, Lb.Holds d f F m → Lb.Holds d f F m' := by
  have ha : AgreeOn (Lb.Own m) m m' := ⟨hs, fun b i o ho hi => by
    obtain ⟨o', h', s, e⟩ := hk b i o ho
    exact ⟨o', h', s, e fun hw => hW b i hw hi⟩⟩
  obtain ⟨ready, own, holds, std⟩ := hc.frame hr ha
  exact ⟨{
    ready
    size_le := hs
    keeps := fun b i o ho _ => hk b i o ho
    own := fun b i hi => .inl (by rw [own] at hi; exact hi)
    stack := same
    std }, own, holds⟩

theorem write_same (m : Mem) (a : Address) (i : Nat) (bs : List Byte) :
    Mem.Same m (write m a i bs) :=
  ⟨by simp [write], fun b => Mem.stackSize_modify m a.block
    (fun obj => { obj with bytes := writeBytes obj.bytes (a.offset + i) bs })
    (fun _ => ⟨rfl, rfl, StackNeutral.writeBytes_size _ _ _⟩) b⟩

/-- A store of `bs` at byte `i` of the structure at `a`, for the caller. -/
theorem store_step (hc : Framed Lb) (hr : Lb.Ready m) {a : Address} {i : Nat} {bs : List Byte}
    {W : Stdio.Region} (hfit : ∀ o, m[a.block]? = some o → a.offset + i + bs.length ≤ o.bytes.size)
    (hin : ∀ j, a.offset + i ≤ j → j < a.offset + i + bs.length → W a.block j)
    (hW : ∀ b i, W b i → ¬ Lb.Own m b i) :
    Lb.Step W m (write m a i bs) ∧ Lb.Own (write m a i bs) = Lb.Own m ∧
      ∀ d f F, Lb.Holds d f F m → Lb.Holds d f F (write m a i bs) := by
  refine own_step hc hr (by simp [write]) (fun b j o ho => ?_) hW (write_same m a i bs)
  by_cases hb : a.block = b
  · subst hb
    refine ⟨_, get?_write_same ho _ _, ⟨StackNeutral.writeBytes_size _ _ _, rfl, rfl, rfl, rfl⟩,
      fun hn => ?_⟩
    rw [Stdio.getElem?_writeBytes _ _ _ _ (hfit o ho), ite_neg fun hj => hn (hin j hj.1 hj.2)]
  · exact ⟨o, by rw [get?_write_ne hb, ho], .refl o, fun _ => rfl⟩

/-! ## Stores to the `bzFile` -/

/-- The compressor's fields of the stream after a store beside them. -/
theorem stream_store {n : Nat} (hL : L.stream = ⟨n, 5016⟩) (hr : Region m ⟨n, 0⟩ 5104)
    (h : ∃ o, m[n]? = some o ∧ StreamFields L o) {i : Nat} {bs : List Byte}
    (hi : i + bs.length ≤ 5028 ∨ 5040 ≤ i ∧ i + bs.length ≤ 5052 ∨ 5096 ≤ i) :
    ∃ o, (write m ⟨n, 0⟩ i bs)[n]? = some o ∧ StreamFields L o := by
  obtain ⟨o, ho, s⟩ := h
  have hw := get?_write_same (a := ⟨n, 0⟩) ho i bs
  have keep (j k : Nat) {x : List Byte}
      (hj : 12 ≤ j ∧ j + k ≤ 24 ∨ 36 ≤ j ∧ j + k ≤ 80)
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

theorem stream_eq (r : WriteRep E Lb L f h w m) : L.stream = ⟨L.stream.block, 5016⟩ := by
  have := r.offset
  unfold BZ2_bzWriteOpen.strmOffset at this
  rw [← this]

theorem stream_mem (L : Layout) : L.stream.block ∈ blocks L := by simp [blocks]
theorem block_object {b : Nat} (h : b ∈ blocks L) : b ∈ objects L := List.mem_cons_of_mem _ h

theorem rep_ready (hc : Framed Lb) (r : WriteRep E Lb L f h w m) : Lb.Ready m :=
  hc.holds_ready r.file

/-- **A store to the `bzFile`** that leaves the compressor's fields. The new values of the other
fields are the caller's to give. -/
theorem rep_store (hc : Framed Lb) (r : WriteRep E Lb L f h w m) {h' : Handle}
    (hs : h'.strm = h.strm) (hf : h'.file = h.file) {i : Nat} {bs : List Byte}
    (hi : i + bs.length ≤ 5028 ∨ 5040 ≤ i ∧ i + bs.length ≤ 5052 ∨ 5096 ≤ i)
    (hn : i + bs.length ≤ 5104)
    (F : Fields (write m ⟨L.stream.block, 0⟩ i bs) L.stream.block f h'.unused.size h'.lastErr) :
    WriteRep E Lb L f h' w (write m ⟨L.stream.block, 0⟩ i bs) := by
  have hd := r.distinct
  simp only [objects, blocks, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hd
  obtain ⟨-, x, hx, -, -, hsz⟩ := id r.fields.region
  have st := store_step (W := fun b _ => b = L.stream.block) hc (rep_ready hc r)
    (a := ⟨L.stream.block, 0⟩) (i := i) (bs := bs)
    (fun o ho => by rw [hx] at ho; cases ho; simp only at hsz ⊢; omega) (fun _ _ _ => rfl)
    (fun b j hb => by subst hb; exact r.apart _ (block_object (stream_mem L)) j)
  have other : ∀ b, b ≠ L.stream.block → (write m ⟨L.stream.block, 0⟩ i bs)[b]? = m[b]? :=
    fun b hb => get?_write_ne (Ne.symm hb) _ _
  obtain ⟨os, ob, rep⟩ := r.rep
  exact { r with
    strm := hs.trans r.strm
    fields := F
    rep := ⟨os, ob, BZ2_bzWriteOpen.rep_transfer rep
      (stream_store (stream_eq r) r.fields.region rep.others.stream hi) fun b hb => other b (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl <;> tauto)⟩
    file := by rw [hf]; exact st.2.2 _ _ _ r.file
    isOpen := by rw [hf]; exact r.isOpen
    heap := fun b hb => BZ2_bzWriteOpen.heapBlock_write (r.heap b hb) _ _ _
    apart := fun b hb j => by rw [st.2.1]; exact r.apart b hb j }

/-- The fields of the `bzFile` after a store to `lastErr`. -/
theorem fields_lastErr {n : Nat} {u : Nat} {c c' : Code} (F : Fields m n f u c) :
    Fields (write m ⟨n, 0⟩ 5096 (encode 32 (BitVec.ofInt 32 c'.value))) n f u c' := by
  have R := F.region
  have k (i s : Nat) (h : i + s ≤ 5096 ∨ 5100 ≤ i ∧ i + s ≤ 5104) :=
    field_write_other (b := ⟨n, 0⟩) (j := 5096) (bs := encode 32 (BitVec.ofInt 32 c'.value)) R
      (i := i) (k := s) (by omega) (by simp only [bsW.encode32_length]; omega)
  exact {
    region := R.after_write _ _ _
    handle := (k 0 8 (by omega)).trans F.handle
    bufN := (k 5008 4 (by omega)).trans F.bufN
    writing := (k 5012 1 (by omega)).trans F.writing
    availIn := (k 5024 4 (by omega)).trans F.availIn
    lastErr := field_write_int R (by omega) _
    initialisedOk := (k 5100 1 (by omega)).trans F.initialisedOk }

/-- `bzf->lastErr = c`. -/
theorem rep_lastErr (hc : Framed Lb) (r : WriteRep E Lb L f h w m) (c : Code) :
    WriteRep E Lb L f { h with lastErr := c } w
      (write m ⟨L.stream.block, 0⟩ 5096 (encode 32 (BitVec.ofInt 32 c.value))) :=
  have hl : (encode 32 (BitVec.ofInt 32 c.value)).length = 4 := bsW.encode32_length _
  rep_store (h' := { h with lastErr := c }) hc r rfl rfl (.inr (.inr le_rfl))
    (by rw [hl]; omega) (fields_lastErr (c' := c) r.fields)

/-! ## `*bzerror` -/

/-- What a call may assume of `*bzerror`, kept through the call. -/
def ErrOk (Lb : Lib) (err : Option Address) (m : Mem) : Prop :=
  ∀ e, err = some e → IntAt m e ∧ ∀ i, e.offset ≤ i → i < e.offset + 4 → ¬ Lb.Own m e.block i

theorem ErrOk.intAt {err : Option Address} (h : ErrOk Lb err m) : ∀ e, err = some e → IntAt m e :=
  fun e he => (h e he).1

/-- It survives every step of the call. -/
theorem ErrOk.step {err : Option Address} (h : ErrOk Lb err m) {W : Stdio.Region}
    (s : Lb.Step W m m') : ErrOk Lb err m' := by
  intro e he
  obtain ⟨⟨h4, x, hx, hl, hw, hs⟩, ha⟩ := h e he
  obtain ⟨x', hx', sh, -⟩ := s.keeps _ _ _ hx (ha e.offset le_rfl (by omega))
  exact ⟨⟨h4, x', hx', sh.live.trans hl, sh.writable.trans hw, by rw [sh.size]; exact hs⟩,
    fun i h1 h2 => s.apart (Stdio.lt_size hx) (ha i h1 h2)⟩

/-- A store to `*bzerror`, for the caller and the C library. -/
theorem err_step (hc : Framed Lb) (hr : Lb.Ready m) {err : Option Address} (h : ErrOk Lb err m)
    (v : BitVec 32) : Lb.Step (errRegion err) m (setErr err v m) ∧
      Lb.Own (setErr err v m) = Lb.Own m ∧
        ∀ d f F, Lb.Holds d f F m → Lb.Holds d f F (setErr err v m) := by
  cases err with
  | none =>
    refine own_step hc hr le_rfl (fun b i o ho => ⟨o, ho, .refl o, fun _ => rfl⟩) ?_ (.refl m)
    rintro b i ⟨e, he, -⟩
    cases he
  | some e =>
    obtain ⟨⟨-, x, hx, -, -, hs⟩, ha⟩ := h e rfl
    refine store_step hc hr (fun o ho => ?_) (fun j h1 h2 => ?_) ?_
    · rw [hx] at ho
      cases ho
      rw [bsW.encode32_length]
      exact hs
    · rw [bsW.encode32_length] at h2
      exact ⟨e, rfl, rfl, h1, h2⟩
    · rintro b i ⟨e', he, rfl, h1, h2⟩
      cases he
      exact ha i h1 h2

theorem setErr_ne {err : Option Address} {b : Nat} (hb : ∀ e, err = some e → e.block ≠ b)
    (v : BitVec 32) (m : Mem) : (setErr err v m)[b]? = m[b]? := by
  cases err with
  | none => rfl
  | some e => exact get?_write_ne (hb e rfl) _ _

theorem rep_err (hc : Framed Lb) (r : WriteRep E Lb L f h w m) {err : Option Address}
    (he : ErrOk Lb err m) (hb : ∀ e, err = some e → e.block ∉ objects L) (v : BitVec 32) :
    WriteRep E Lb L f h w (setErr err v m) := by
  have st := (err_step hc (rep_ready hc r) he v).1
  refine r.frame hc ⟨st.size_le, fun b i o ho hi => ?_⟩
  rcases hi with hi | hi
  · refine ⟨o, ?_, .refl o, rfl⟩
    rw [setErr_ne (fun e h => fun h' => hb e h (h' ▸ hi)), ho]
  · cases err with
    | none => exact ⟨o, ho, .refl o, rfl⟩
    | some e =>
      by_cases hbe : e.block = b
      · obtain ⟨⟨-, x, hx, -, -, hs⟩, ha⟩ := he e rfl
        subst hbe
        rw [hx] at ho
        cases ho
        refine ⟨_, get?_write_same hx _ _, ⟨StackNeutral.writeBytes_size _ _ _, rfl, rfl, rfl, rfl⟩,
          ?_⟩
        rw [Stdio.getElem?_writeBytes _ _ _ _ (by rw [bsW.encode32_length]; exact hs),
          ite_neg fun hj => ha i hj.1 (by simpa [bsW.encode32_length] using hj.2) hi]
      · exact ⟨o, by rw [← ho]; exact get?_write_ne hbe _ _, .refl o, rfl⟩

/-! ## Calls of the C library -/

/-- The objects of the handle after a call of the C library. -/
theorem object_call {W : Stdio.Region} (s : Lb.Step W m m') (hW : ∀ b i, ¬ W b i) {b : Nat}
    (ha : ∀ i, ¬ Lb.Own m b i) (hb : ∃ o, m[b]? = some o) : m'[b]? = m[b]? := by
  obtain ⟨o, ho⟩ := hb
  rw [ho]
  exact s.object ho ha (hW b)

/-- `ferror` or `fwrite`: the stream may hold another file after it. -/
theorem rep_call (r : WriteRep E Lb L f h w m) (s : Lb.Step .none m m') {F : File}
    (hF : Lb.Holds .write f F m') (ho : F.closed = false) :
    WriteRep E Lb L f { h with file := F } w m' := by
  have same : ∀ b ∈ objects L, m'[b]? = m[b]? := fun b hb =>
    object_call s (fun _ _ => id) (r.apart b hb) (r.present b hb)
  have hs := same _ (block_object (stream_mem L))
  have hf (i n : Nat) : field m' ⟨L.stream.block, 0⟩ i n = field m ⟨L.stream.block, 0⟩ i n := by
    unfold field; rw [hs]
  obtain ⟨os, ob, rep⟩ := r.rep
  exact { r with
    fields := {
      region := ⟨r.fields.region.1, by rw [hs]; exact r.fields.region.2⟩
      handle := (hf _ _).trans r.fields.handle
      bufN := (hf _ _).trans r.fields.bufN
      writing := (hf _ _).trans r.fields.writing
      availIn := (hf _ _).trans r.fields.availIn
      lastErr := (hf _ _).trans r.fields.lastErr
      initialisedOk := (hf _ _).trans r.fields.initialisedOk }
    rep := ⟨os, ob, BZ2_bzWriteOpen.rep_transfer rep (by rw [hs]; exact rep.others.stream)
      fun b hb => same b (by
        simp only [objects, blocks, List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
        tauto)⟩
    file := hF
    isOpen := ho
    heap := fun b hb => by
      unfold BZ2_bzWriteOpen.HeapBlock
      rw [same b (block_object hb)]
      exact r.heap b hb
    apart := fun b hb i => by
      obtain ⟨o, ho⟩ := r.present b hb
      exact s.apart (Stdio.lt_size ho) (r.apart b hb i) }

/-- The source bytes after a step that writes none of them. -/
theorem Src.step {s : Address} {c : ByteArray} (h : Src Lb m s c) {W : Stdio.Region}
    (st : Lb.Step W m m') (hW : ∀ i, s.offset ≤ i → i < s.offset + c.size → ¬ W s.block i) :
    Src Lb m' s c := by
  refine ⟨fun h0 => ?_, fun i h1 h2 => ?_⟩
  · obtain ⟨o, ho, hl, hz, hb⟩ := h.bytes h0
    obtain ⟨o', ho', sh, -⟩ := st.keeps _ s.offset _ ho (h.apart _ le_rfl (by omega))
    refine ⟨o', ho', sh.live.trans hl, by rw [sh.size]; exact hz, fun j hj => ?_⟩
    obtain ⟨o₂, h₂, -, e⟩ := st.keeps _ (s.offset + j) _ ho (h.apart _ (by omega) (by omega))
    rw [ho'] at h₂
    cases h₂
    rw [← hb j hj, getElem!_def, getElem!_def, e (hW _ (by omega) (by omega))]
  · obtain ⟨o, ho, -⟩ := h.bytes (by omega)
    exact st.apart (Stdio.lt_size ho) (h.apart i h1 h2)

/-! ## `Able` -/

/-- It speaks of `ftab` and of the constant table only. -/
theorem Able.keep (h : Able E L w m) (hf : m'[L.ftab.block]? = m[L.ftab.block]?)
    (hk : ∀ kg, E.glob "blocksort.c:incs" = .mem kg 0 → kg ∉ blocks L → kg < m.size →
      m'[kg]? = m[kg]?) : Able E L w m' where
  quiet := h.quiet
  runs := h.runs
  clean := by rw [hf]; exact h.clean
  incs := by
    obtain ⟨kg, obg, h1, h2, h3, h4, h5, h6⟩ := h.incs
    exact ⟨kg, obg, h1, (hk kg h1 h6 (Stdio.lt_size h2)).trans h2, h3, h4, h5, h6⟩

theorem ftab_mem (L : Layout) : L.ftab.block ∈ blocks L := by simp [blocks]

/-- A store to the `bzFile`. -/
theorem Able.store (h : Able E L w m) (hd : (objects L).Nodup) (i : Nat) (bs : List Byte) :
    Able E L w (write m ⟨L.stream.block, 0⟩ i bs) := by
  simp only [objects, blocks, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hd
  refine h.keep (get?_write_ne ?_ _ _) fun kg _ h6 _ => get?_write_ne ?_ _ _
  · exact hd.2.1.2.2.2
  · rintro rfl
    exact h6 (stream_mem L)

/-- A store to `*bzerror`. -/
theorem Able.err (h : Able E L w m) {err : Option Address}
    (hb : ∀ e, err = some e → e.block ∉ objects L)
    (hk : ∀ e o, err = some e → E.glob "blocksort.c:incs" ≠ .mem e.block o) (v : BitVec 32) :
    Able E L w (setErr err v m) := by
  refine h.keep (setErr_ne (fun e he hb' => hb e he ?_) _ _) fun kg hg _ _ =>
    setErr_ne (fun e he hb' => hk e 0 he (by rw [hg, hb'])) _ _
  rw [hb']
  exact block_object (ftab_mem L)

/-- The sort's table is one of the library's globals. -/
theorem incs_global : ∃ g ∈ Globals.all, g.name = "blocksort.c:incs" := by
  exact ⟨Globals.blocksort_incs, by simp [Globals.all], rfl⟩

/-- A call of `ferror` or `fwrite`. -/
theorem able_call (hc : Callees E Lb) (r : WriteRep E Lb L f h w m) (h : Able E L w m)
    (s : Lb.Step .none m m') : Able E L w m' := by
  have hf := block_object (ftab_mem L)
  refine h.keep (object_call s (fun _ _ => id) (r.apart _ hf) (r.present _ hf)) fun kg hg _ hlt =>
    object_call s (fun _ _ => id) ?_ ⟨_, Array.getElem?_eq_getElem hlt⟩
  obtain ⟨g, hg1, hg2⟩ := incs_global
  exact hc.own_globals (rep_ready hc.toFramed r) g hg1 (by rw [hg2]; exact hg)

/-- The address of the `bzFile` is as it was. -/
theorem Placed.step {n : Nat} (h : Placed n m) {W : Stdio.Region} (s : Lb.Step W m m')
    (ha : ¬ Lb.Own m n 0) : Placed n m' := by
  obtain ⟨x, ad, hx, h1, h2, h3⟩ := h
  obtain ⟨x', hx', sh, -⟩ := s.keeps _ _ _ hx ha
  exact ⟨x', ad, hx', sh.addr.trans h1, h2, by rw [sh.size]; exact h3⟩

/-! ## The totals -/

open handle_compress (total)

/-- Two passes move the totals on by the sums. -/
theorem moved_moved (L : Layout) (n k n' k' : Nat) :
    (L.moved n k).moved n' k' = L.moved (n + n') (k + k') := by
  have key (T d d' : Nat) :
      BitVec.ofNat 32 (total (BitVec.ofNat 32 (T + d)) (BitVec.ofNat 32 ((T + d) / 2 ^ 32)) + d') =
        BitVec.ofNat 32 (T + (d + d')) ∧
      BitVec.ofNat 32 ((total (BitVec.ofNat 32 (T + d)) (BitVec.ofNat 32 ((T + d) / 2 ^ 32)) + d') /
        2 ^ 32) = BitVec.ofNat 32 ((T + (d + d')) / 2 ^ 32) := by
    constructor <;> apply BitVec.eq_of_toNat_eq <;>
      simp only [BitVec.toNat_ofNat, total] <;> omega
  unfold Layout.moved
  simp only [(key _ _ _).1, (key _ _ _).2]

/-- The halves of a total that has moved on. -/
theorem total_moved {lo hi : BitVec 32} {T : Nat} (h1 : lo = BitVec.ofNat 32 T)
    (h2 : hi = BitVec.ofNat 32 (T / 2 ^ 32)) (d : Nat) :
    BitVec.ofNat 32 (total lo hi + d) = BitVec.ofNat 32 (T + d) ∧
      BitVec.ofNat 32 ((total lo hi + d) / 2 ^ 32) = BitVec.ofNat 32 ((T + d) / 2 ^ 32) := by
  subst h1 h2
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.toNat_ofNat, total] <;> omega

end Bzip2.Bridge.Fn.BZ2_bzWrite
