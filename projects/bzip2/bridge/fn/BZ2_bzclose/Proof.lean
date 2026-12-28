import fn.BZ2_bzclose.Blocks

/-!
# `BZ2_bzclose` refines the Oracle's `bzclose` (`bzlib.c:1517-1535`)

* `finish`: from the inner closes to the return, for a reader and a writer.
* `reader`: one call of `BZ2_bzReadClose`.
* `writer`: one or two calls of `BZ2_bzWriteClose`. When the first fails, `WriterPost.retry`
  (`fn/BZ2_bzWriteClose64/Spec.lean`) gives the second its precondition, and with `abandon` 1 it
  answers `BZ_OK`.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzclose

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Shape AgreeOn)
open Bzip2.Oracle.Stdio (File Handle Writer Code Reply bzclose writeClose writeClose64 readClose)
open BZ2_bzCompressInit (field)
open BZ2_bzDecompressInit (Address Region)
open BZ2_bzWriteOpen (WriteRep blocks objects errPtr)
open BZ2_bzWrite (ErrOk block_object stream_mem setBoth Able)
open BZ2_bzWriteClose64 (WriterPost successMem Slots LoopPre)
open BZ2_bzReadOpen (CloseAt Mine)
open BZ2_bzDecompress (Object Carried)
open BZ2_bzwrite (slot inside inside_slot inside_old inside_room pop_other)

variable {E : Env} {Lb : Lib} {m t : Mem} {a : Args} {h : Handle}

/-- The most blocks the function runs. -/
def fuelBound : Nat := 7

/-- The run of the lifted function on `a`, from `m` to `m'`. -/
def Run (E : Env) (m : Mem) (a : Args) (m' : Mem) : Prop :=
  ∃ k ≤ fuelBound, ∀ fuel, (lifted E (fuel + k) a.ptr).run m = .ok ((), m')

/-! ## From the inner closes to the return -/

/-- **What the inner closes leave**, seen from `inside E m`. -/
structure Done (E : Env) (Lb : Lib) (m : Mem) (a : Args) (h : Handle) (r : Reply Unit)
    (B : List Nat) (F : File) (t : Mem) : Prop where
  made : Made Lb m a h B
  nodup : B.Nodup
  whole : Whole Lb B m
  was : ∀ b ∈ B, BZ2_bzWriteOpen.HeapBlock m b
  live : r.alloc.live = a.alloc.live - B.length
  ended : Ended Lb B (Slot m) (inside E m) t
  open_ : F.closed = false
  file : r.file = some (if F.std then F else F.fclose)
  holds : Lb.Holds (dir h) a.f F t
  before : Lb.Holds (dir h) a.f h.file m
  was_open : h.file.closed = false
  others : Lb.Others a.f (inside E m) t
  writer : ∀ w, h.strm = .compress w → WriterClosed E m a t

theorem finish (hc : Callees E Lb) (pre : Pre E Lb m a) (eh : a.handle = some h)
    {r : Reply Unit} {B : List Nat} {F : File} (d : Done E Lb m a h r B F t) :
    ∃ t', Goes E 2 (.bb17 a.f) t .bb25 t' ∧
      Closed E Lb m a h r B F t (killStack m.size t') := by
  obtain ⟨i, o, hi, ho⟩ := pre.std (by rw [eh]; nofun)
  obtain ⟨-, -, holds0, std0⟩ := pushed hc pre.ready
  have hi' := d.ended.std _ _ (std0 _ _ hi)
  have ho' := d.ended.std _ _ (std0 _ _ ho)
  obtain ⟨t', go, cl, hold, st, oth⟩ := goes_fclose (n := m.size) hc d.holds d.open_ hi' ho'
  have own0 := (pushed (E := E) hc pre.ready).2.1
  have whole : Whole Lb B (inside E m) := fun b hb =>
    ⟨by simp only [inside, Array.size_push]; exact (d.whole b hb).1.trans (Nat.lt_succ_self _),
      by rw [own0]; exact (d.whole b hb).2⟩
  have e : Ended Lb B (Slot m) (inside E m) t' := by
    rcases st with rfl | st
    · exact d.ended
    · exact d.ended.call whole st
  obtain ⟨-, -, holds1, -⟩ := popped hc pre.ready e
  refine ⟨t', go, ?_⟩
  exact
    { made := d.made
      nodup := d.nodup
      was := d.was
      dead := d.ended.dead
      live := d.live
      ended := e.pop hc pre.ready fun b hb => (d.whole b hb).1
      open_ := d.open_
      std := by
        rw [Bool.eq_iff_iff, hc.std_iff d.holds d.open_, hc.std_iff d.before d.was_open]
        constructor
        · rintro ⟨_ | _, q⟩
          · exact ⟨.read, std_unique hc q hi' ▸ hi⟩
          · exact ⟨.write, std_unique hc q ho' ▸ ho⟩
        · rintro ⟨x, q⟩
          exact ⟨x, d.ended.std _ _ (std0 _ _ q)⟩
      file := d.file
      holds := holds1 _ _ _ hold
      fclose := cl
      others := fun x g G ne q => holds1 _ _ _ (oth x g G ne (d.others x g G ne (holds0 _ _ _ q)))
      writer := d.writer }

/-! ## A null handle -/

/-- The return for a null handle. -/
theorem null_memory : killStack m.size (inside E m) = m.push { slot E m with live := false } := by
  refine Array.ext_getElem? fun b => ?_
  rw [killStack, Array.getElem?_mapIdx, inside, Array.getElem?_push, Array.getElem?_push]
  by_cases hb : b = m.size
  · subst hb
    simp [slot]
  · rw [ite_eq_right hb, ite_eq_right hb]
    cases hx : m[b]? with
    | none => rfl
    | some x =>
      have := Stdio.lt_size hx
      simp only [Option.map_some, Option.some.injEq]
      rw [ite_eq_right (by omega)]

theorem null_run (hs : StackRoom E m 5328) (eh : a.handle = none) :
    ∃ m', Run E m a m' ∧ Post E Lb m a (bzclose a.handle a.alloc) m' := by
  refine ⟨killStack m.size (inside E m), ?_, ?_⟩
  · unfold Run
    simp only [Args.ptr, eh]
    obtain ⟨k, hk, run⟩ := returns (goes_null hs)
    exact ⟨k, by unfold fuelBound; omega, run⟩
  · rw [eh]
    exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl, null_memory⟩, fun h e => by rw [eh] at e; cases e⟩

/-! ## A handle opened for reading -/

theorem field_of_at {n o : Nat} {bs : List Byte} (h : BZ2_decompress.At m n o bs) :
    field m ⟨n, 0⟩ o bs.length = some bs := by
  obtain ⟨x, hx, -, e⟩ := h.bytes
  simp only [field, hx, Option.map_some, Nat.zero_add, e]

/-- Each object of a read handle is a live heap object. -/
theorem object_heap {hb : Nat} {f : Ptr} {Y : BZ2_decompress.Layout} {p : BZ2_decompress.PState}
    {F : File} {c : Code} (h : CloseAt Lb hb f Y p F c m) {b : Nat} (o : Object Y p b) :
    BZ2_bzWriteOpen.HeapBlock m b := by
  have arrays := h.arrays
  rcases o with rfl | rfl | ⟨q | q, rfl⟩ | ⟨q, rfl⟩
  · obtain ⟨x, hx, hl, -, hk, -⟩ := h.object
    exact ⟨x, h.place.sb ▸ hx, hk, hl⟩
  · obtain ⟨-, x, hx, hl, -, hk, -⟩ := h.state
    exact ⟨x, hx, hk, hl⟩
  · obtain ⟨-, x, hx, hl, -, hk, -⟩ := (arrays.tt q).1
    exact ⟨x, hx, hk, hl⟩
  · obtain ⟨-, x, hx, hl, -, hk, -⟩ := (arrays.ll16 q).1
    exact ⟨x, hx, hk, hl⟩
  · obtain ⟨-, x, hx, hl, -, hk, -⟩ := (arrays.ll4 q).1
    exact ⟨x, hx, hk, hl⟩

theorem object_lt {hb : Nat} {f : Ptr} {Y : BZ2_decompress.Layout} {p : BZ2_decompress.PState}
    {F : File} {c : Code} (h : CloseAt Lb hb f Y p F c m) {b : Nat} (o : Object Y p b) :
    b < m.size := by
  obtain ⟨x, hx, -⟩ := object_heap h o
  exact Stdio.lt_size hx

/-- The handle's bytes are in its objects. -/
theorem object_of_mine {hb : Nat} {Y : BZ2_decompress.Layout} {p : BZ2_decompress.PState}
    (pl : BZ2_bzReadOpen.Place hb Y) {b k : Nat} (h : Mine hb Y p b k) : Object Y p b := by
  rcases h with rfl | rfl | ⟨q, rfl, -⟩ | ⟨q, rfl, -⟩ | ⟨q, rfl, -⟩
  · exact .inl pl.sb.symm
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl ⟨.inl q, rfl⟩))
  · exact .inr (.inr (.inl ⟨.inr q, rfl⟩))
  · exact .inr (.inr (.inr ⟨q, rfl⟩))

/-- A read handle in the caller's memory is one with `bzerr` after it, and the other way round. -/
theorem close_iff (hc : Callees E Lb) (hr : Lb.Ready m) {hb : Nat} {f : Ptr}
    {Y : BZ2_decompress.Layout} {p : BZ2_decompress.PState} {F : File} {c : Code}
    (h : CloseAt Lb hb f Y p F c m) : CloseAt Lb hb f Y p F c (inside E m) := by
  obtain ⟨-, own, holds, -⟩ := pushed (E := E) hc hr
  refine h.carry (W := Stdio.Region.none) (fun b x o hx => ?_) (fun _ _ q => q.elim)
    (fun b k q => .inl (own ▸ q)) (holds _ _ _ h.file) h.opened
  exact ⟨x, (inside_old (Stdio.lt_size hx)).trans hx, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

/-- `BZ2_bzReadClose`'s precondition, with `bzerr` for `bzerror`. -/
theorem read_pre (hc : Callees E Lb) (pre : Pre E Lb m a) (eh : a.handle = some h)
    {s : BZ2_bzDecompress.OState} (hs : h.strm = .decompress s) :
    BZ2_bzReadClose.Pre Lb (inside E m) (a.reading m) := by
  have R := pre.read h s eh hs
  obtain ⟨Y, c, ap⟩ := R.handle
  obtain ⟨ready, own, -, -⟩ := pushed (E := E) hc pre.ready
  have c' := close_iff (E := E) hc pre.ready c
  refine ⟨ready, ?_, ?_, ?_, ?_, ?_⟩
  · rintro b o ⟨⟩
    exact ⟨⟨slot E m, inside_slot, rfl, rfl, by simp [slot]⟩, rfl, fun k _ _ =>
      ⟨slot_apart hc pre.ready k, Nat.lt_irrefl _⟩⟩
  · intro _
    obtain ⟨x, ad, hx, rest⟩ := R.placed
    exact ⟨x, ad, (inside_old (Stdio.lt_size hx)).trans hx, rest⟩
  · intro h' s' e hs'
    obtain rfl := Option.some.inj (eh.symm.trans e)
    obtain rfl := Bzip2.Oracle.Stdio.Strm.decompress.inj (hs.symm.trans hs')
    exact ⟨Y, s, hs, c', fun b k q => object_lt c (object_of_mine c.place q)⟩
  · intro h' w e hw
    obtain rfl := Option.some.inj (eh.symm.trans e)
    rw [hs] at hw
    cases hw
  · intro h' s' Y' e hs' c2 b o k q
    obtain rfl := Option.some.inj (eh.symm.trans e)
    obtain rfl := Bzip2.Oracle.Stdio.Strm.decompress.inj (hs.symm.trans hs')
    rw [own] at q
    exact ap b (BZ2_bzReadClose.object_unique (a := a.reading m) c2 c' o) k q

/-- The Oracle's `bzclose` of a read handle. -/
theorem bzclose_read {s : BZ2_bzDecompress.OState} (hs : h.strm = .decompress s)
    (al : Bzip2.Oracle.Stream.Alloc) :
    (bzclose (some h) al).code = none ∧ (bzclose (some h) al).handle = none ∧
      (bzclose (some h) al).file = some (if h.file.std then h.file else h.file.fclose) ∧
      (bzclose (some h) al).alloc = (readClose (some h) al).alloc := by
  simp only [bzclose, Handle.writing, hs, readClose, Bool.false_eq_true, ↓reduceIte,
    Option.map_some, and_self]

theorem reader (hc : Callees E Lb)
    (hR : BZ2_bzReadClose.Spec E (E.call "BZ2_bzReadClose"))
    (hs : StackRoom E m 5328) (pre : Pre E Lb m a) (eh : a.handle = some h)
    {s : BZ2_bzDecompress.OState} (es : h.strm = .decompress s) :
    ∃ m', Run E m a m' ∧ Post E Lb m a (bzclose a.handle a.alloc) m' := by
  have R := pre.read h s eh es
  obtain ⟨Y, c, ap⟩ := R.handle
  have c' := close_iff (E := E) hc pre.ready c
  have room : StackRoom E (inside E m) 0 := by
    have := inside_room hs
    unfold StackRoom at *
    omega
  obtain ⟨t, call, post⟩ := hR Lb hc.read (inside E m) (a.reading m) room (read_pre hc pre eh es)
  obtain ⟨-, -, B, cl⟩ := post.read h s eh es
  obtain ⟨code, handle, file, alloc⟩ := bzclose_read es a.alloc
  have mem : ∀ b, b ∈ B ↔ Object Y s.parser b := cl.all Y c'
  have dirR : dir h = .read := by simp [dir, Handle.writing, es]
  have hd : (a.reading m).handle = some h := eh
  have d : Done E Lb m a h (bzclose (some h) a.alloc) B h.file t :=
    { made := by
        unfold Made
        rw [es]
        exact ⟨cl.count, fun Y' q => cl.all Y' (close_iff hc pre.ready q)⟩
      nodup := cl.nodup
      whole := fun b hb => ⟨object_lt c ((mem b).mp hb), ap b ((mem b).mp hb)⟩
      was := fun b hb => object_heap c ((mem b).mp hb)
      live := by
        rw [alloc, ← eh]
        exact cl.live
      ended := ended_read post.streams post.size post.stack cl
      open_ := c.opened
      file := file
      holds := by rw [dirR]; exact post.streams.holds _ _ _ c'.file
      before := by rw [dirR]; exact c.file
      was_open := c.opened
      others := fun _ _ _ _ q => post.streams.holds _ _ _ q
      writer := fun w q => by rw [es] at q; cases q }
  obtain ⟨t', go, closed⟩ := finish hc pre eh d
  have reg : Region (inside E m) ⟨a.hb, 0⟩ 5104 := by
    obtain ⟨x, hx, hl, hw, -, hz⟩ := c'.object
    exact ⟨rfl, x, hx, hl, hw, by simp only; omega⟩
  have hf := field_of_at c'.handle
  rw [BZ2_decompress.encodePtr_length] at hf
  have hv : field (inside E m) ⟨a.hb, 0⟩ 5012 1 = some (encode 8 0) := by
    have h := field_of_at c'.writing
    rw [show [Byte.val 0].length = 1 from rfl] at h
    rw [bsW.encode8]
    exact h
  have enter := goes_enter (v := 0) hs reg hf hv
  rw [ite_eq_left rfl] at enter
  have call' : (E.call "BZ2_bzReadClose" [.ptr (.mem m.size 0), .ptr (.mem a.hb 0)]).run
      (inside E m) = .ok (.void, t) := by
    have := call
    simp only [BZ2_bzReadClose.Args.vals, BZ2_bzReadClose.Args.ptr, hd] at this
    exact this
  refine ⟨killStack m.size t', ?_, ?_⟩
  · unfold Run
    simp only [Args.ptr, eh]
    obtain ⟨k, hk, run⟩ := returns ((enter.trans (goes_read call')).trans go)
    exact ⟨k, by unfold fuelBound; omega, run⟩
  · rw [eh]
    exact ⟨code, handle, fun e => (by rw [eh] at e; cases e), fun h' e => by
      obtain rfl := Option.some.inj (eh.symm.trans e)
      exact ⟨B, h.file, t, closed⟩⟩

/-! ## A handle opened for writing -/

theorem old_object {L : BZ2_compressBlock.Layout} {f : Ptr} {w : Writer}
    (r : WriteRep E Lb L f h w m) {b : Nat} (hb : b ∈ objects L) : b < m.size := by
  obtain ⟨_, ho⟩ := r.present b hb
  exact Stdio.lt_size ho

/-- `BZ2_bzWriteClose`'s precondition, for the call with `abandon` 0 and `bzerr` for `bzerror`. -/
theorem write_pre (hc : Callees E Lb) (pre : Pre E Lb m a) (eh : a.handle = some h) {w : Writer}
    (hw : h.strm = .compress w) :
    BZ2_bzWriteClose64.Pre E Lb (inside E m) (BZ2_bzWriteClose.wide (a.first m)) := by
  have r := pre.write h w eh hw
  obtain ⟨ready, own, -, -⟩ := pushed (E := E) hc pre.ready
  have err : ErrOk Lb (some ⟨m.size, 0⟩) (inside E m) := by
    rintro _ ⟨⟩
    exact ⟨⟨rfl, slot E m, inside_slot, rfl, rfl, by simp [slot]⟩, fun i _ _ =>
      slot_apart hc pre.ready i⟩
  have rep : WriteRep E Lb a.L a.f h w (inside E m) :=
    r.frame hc.toClose.toCallees.toFramed (AgreeOn.push _ _)
  refine ⟨ready, err, ?_, ?_, ?_⟩
  · intro h' s e hs
    obtain rfl := Option.some.inj (eh.symm.trans e)
    rw [hw] at hs
    cases hs
  · intro h' w' e hw'
    obtain rfl := Option.some.inj (eh.symm.trans e)
    obtain rfl := Bzip2.Oracle.Stdio.Strm.compress.inj (hw.symm.trans hw')
    refine ⟨rep, ?_, ?_⟩
    · intro p hp
      simp only [BZ2_bzWriteClose.wide, Args.first, noCounters, BZ2_bzWriteClose64.Counters.slots,
        List.mem_cons, List.not_mem_nil, or_false, or_self] at hp
      rcases hp with rfl | rfl
      · exact err
      · rintro _ ⟨⟩
    · intro p hp x hx
      simp only [BZ2_bzWriteClose.wide, Args.first, noCounters, BZ2_bzWriteClose64.Counters.slots,
        List.mem_cons, List.not_mem_nil, or_false, or_self] at hp
      rcases hp with rfl | rfl
      · cases hx
        exact fun q => (Nat.lt_irrefl _) (old_object r q)
      · cases hx
  · intro h' w' e hw' _ ok last
    obtain rfl := Option.some.inj (eh.symm.trans e)
    obtain rfl := Bzip2.Oracle.Stdio.Strm.compress.inj (hw.symm.trans hw')
    have F := pre.finish h w eh hw ok last
    refine ⟨F.empty, F.able.keep
      (inside_old (old_object r (block_object (BZ2_bzWrite.ftab_mem a.L))))
      (fun _ _ _ hk => inside_old hk), ?_, F.number, F.fits⟩
    intro p hp x hx
    simp only [BZ2_bzWriteClose.wide, Args.first, noCounters, BZ2_bzWriteClose64.Counters.slots,
      List.mem_cons, List.not_mem_nil, or_false, or_self] at hp
    rw [hp] at hx
    cases hx

/-- `bzerr` as `BZ_SETERR` left it. -/
theorem load_code {n : Nat} {x : Obj} {u : Mem} (hx : u[m.size]? = some x) (hl : x.live = true)
    (hz : 4 ≤ x.bytes.size) (ne : n ≠ m.size) (v : BitVec 32)
    (ht : t[m.size]? = (setBoth (some ⟨m.size, 0⟩) n v u)[m.size]?) :
    (load 32 (.mem m.size 0) 4).run t = .ok (v, t) := by
  have e : t[m.size]? = some { x with bytes := writeBytes x.bytes 0 (encode 32 v) } := by
    rw [ht]
    unfold setBoth
    rw [BZ2_bzCompressInit.get?_write_ne ne]
    simp [BZ2_bzWriteOpen.setErr, BZ2_bzDecompressInit.write, Array.getElem?_modify, hx]
  refine run_load e hl (by decide) (by simp only [StackNeutral.writeBytes_size]; omega)
    (by decide) ?_
  rw [show (32 / 8 : Nat) = (encode 32 v).length by simp [encode]]
  rw [show (0 : Int).toNat = 0 from rfl,
    mainGtU.readBytes_writeBytes _ _ _ (by simp [encode]; omega)]
  exact unRLE_obuf_to_output_SMALL.decode_encode32 v

/-- The Oracle's `bzclose` of a write handle whose first close answers `BZ_OK`. -/
theorem bzclose_first {w : Writer} (hw : h.strm = .compress w) (al : Bzip2.Oracle.Stream.Alloc)
    (ok : (writeClose64 (some h) false al).code = some .ok) :
    bzclose (some h) al =
      { code := none, value := (), handle := (writeClose64 (some h) false al).handle,
        file := (writeClose64 (some h) false al).file.map fun f => if f.std then f else f.fclose,
        alloc := (writeClose64 (some h) false al).alloc } := by
  have w' : h.writing = true := by simp [Handle.writing, hw]
  simp only [bzclose, w', ↓reduceIte, writeClose, Reply.map, ok,
    show (some Code.ok == some Code.ok) = true from rfl]

/-- And of one whose first close fails. -/
theorem bzclose_second {w : Writer} (hw : h.strm = .compress w) (al : Bzip2.Oracle.Stream.Alloc)
    {c : Code} (code : (writeClose64 (some h) false al).code = some c) (bad : c ≠ .ok) :
    bzclose (some h) al =
      let q := writeClose64 (some h) false al
      let q' := writeClose64 q.handle true q.alloc
      { code := none, value := (), handle := q'.handle,
        file := q'.file.map fun f => if f.std then f else f.fclose, alloc := q'.alloc } := by
  have w' : h.writing = true := by simp [Handle.writing, hw]
  have b : (some c == some Code.ok) = false := by
    rw [(BZ2_bzwrite.code_tests c).2, decide_eq_false bad]
  simp only [bzclose, w', ↓reduceIte, writeClose, Reply.map, code, b, Bool.false_eq_true]

/-- With `abandon` a close answers `BZ_OK` (`bzlib.c:1040`, `bzlib.c:1048`, `bzlib.c:1068`). -/
theorem abandon_code {w : Writer} (hw : h.strm = .compress w) (al : Bzip2.Oracle.Stream.Alloc) :
    (writeClose64 (some h) true al).code = some .ok := by
  simp only [writeClose64, hw, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    show (Code.ok != Code.ok) = false from rfl]

/-- The Oracle counts five blocks less. -/
theorem close_live (s : Bzip2.Oracle.Stream.Compress.State) (al : Bzip2.Oracle.Stream.Alloc)
    (L : BZ2_compressBlock.Layout) :
    (Bzip2.Oracle.Stream.Compress.close s al).give.live = al.live - (blocks L).length := by
  simp only [Bzip2.Oracle.Stream.Compress.close, Bzip2.Oracle.Stream.Alloc.give, blocks,
    List.length_cons, List.length_nil]
  omega

theorem writer (hc : Callees E Lb)
    (hW : BZ2_bzWriteClose.Spec E (E.call "BZ2_bzWriteClose"))
    (hs : StackRoom E m 5328) (pre : Pre E Lb m a) (eh : a.handle = some h) {w : Writer}
    (hw : h.strm = .compress w) :
    ∃ m', Run E m a m' ∧ Post E Lb m a (bzclose a.handle a.alloc) m' := by
  have r := pre.write h w eh hw
  have hF : BZ2_bzWriteOpen.Framed Lb := hc.toClose.toCallees.toFramed
  obtain ⟨-, own, holds0, -⟩ := pushed (E := E) hc pre.ready
  have r' : WriteRep E Lb a.L a.f h w (inside E m) := r.frame hF (AgreeOn.push _ _)
  have room := inside_room hs
  have whole : Whole Lb (blocks a.L) m := fun b hb =>
    ⟨old_object r (block_object hb), r.apart b (block_object hb)⟩
  have hbne : a.L.stream.block ≠ m.size := (whole _ (stream_mem a.L)).1.ne
  have hd := r.distinct
  -- the first call
  obtain ⟨t1, call, post, -⟩ :=
    hW Lb hc.toClose (inside E m) (a.first m) room (write_pre hc pre eh hw)
  have WP := post.write h w eh hw
  change WriterPost E Lb a.L a.f noCounters (some ⟨m.size, 0⟩) a.alloc (inside E m)
    (writeClose64 a.handle false a.alloc) t1 at WP
  rw [eh] at WP
  have call1 : (E.call "BZ2_bzWriteClose" [.ptr (.mem m.size 0), .ptr (.mem a.hb 0),
      .int 32 (0 : BitVec 32), .ptr .null, .ptr .null]).run (inside E m) = .ok (.void, t1) := by
    have hd : (a.first m).handle = some h := eh
    simp only [BZ2_bzWriteClose.vals, BZ2_bzWriteClose64.Args.ptr, hd] at call
    exact call
  obtain ⟨c, u, i, j, h1, w1, code, file, hold, path, rep, res⟩ := WP.result
  have s1 := path_step path
  obtain ⟨x, hx, sh, -⟩ := s1.keeps _ 0 _ (inside_slot (E := E)) (slot_apart hc pre.ready 0)
  have xl : x.live = true := sh.live
  have xz : 4 ≤ x.bytes.size := by rw [sh.size]; simp [slot]
  have enter := goes_enter (v := 1) hs r'.fields.region r'.fields.handle r'.fields.writing
  rw [ite_eq_right (by decide)] at enter
  have dirW : dir h = .write := by simp [dir, Handle.writing, hw]
  have nodup : (blocks a.L).Nodup := (List.nodup_cons.mp hd).2
  have wcode : (writeClose a.handle false a.alloc).code = some c := by
    rw [eh]
    exact code
  -- what is left, from the return of the last close
  suffices last : ∃ (F : File) (t : Mem),
      Goes E 2 (.bb11 (.mem a.hb 0) (.mem m.size 0) a.f) (inside E m) (.bb17 a.f) t ∧
      WriterClosed E m a t ∧ Ended Lb (blocks a.L) (Slot m) (inside E m) t ∧ F.closed = false ∧
      Lb.Holds .write a.f F t ∧ Lb.Others a.f (inside E m) t ∧
      (bzclose (some h) a.alloc).code = none ∧ (bzclose (some h) a.alloc).handle = none ∧
      (bzclose (some h) a.alloc).file = some (if F.std then F else F.fclose) ∧
      (bzclose (some h) a.alloc).alloc.live = a.alloc.live - (blocks a.L).length by
    obtain ⟨F, t, go, wc, ended, op, hold, oth, code, handle, file, live⟩ := last
    have d : Done E Lb m a h (bzclose (some h) a.alloc) (blocks a.L) F t :=
      { made := by unfold Made; rw [hw]
        nodup := nodup
        whole := whole
        was := r.heap
        live := live
        ended := ended
        open_ := op
        file := file
        holds := by rw [dirW]; exact hold
        before := by rw [dirW]; exact r.file
        was_open := r.isOpen
        others := oth
        writer := fun _ _ => wc }
    obtain ⟨t', go', closed⟩ := finish hc pre eh d
    refine ⟨killStack m.size t', ?_, ?_⟩
    · unfold Run
      simp only [Args.ptr, eh]
      obtain ⟨k, hk, run⟩ := returns ((enter.trans go).trans go')
      exact ⟨k, by unfold fuelBound; omega, run⟩
    · rw [eh]
      exact ⟨code, handle, fun e => (by rw [eh] at e; cases e), fun h' e => by
        obtain rfl := Option.some.inj (eh.symm.trans e)
        exact ⟨blocks a.L, F, t, closed⟩⟩
  by_cases ok : c = .ok
  · -- it answers `BZ_OK`
    subst ok
    rw [ite_eq_left rfl] at res
    obtain ⟨handle, -, alloc, mem⟩ := res
    obtain ⟨ended, -⟩ := ended_write (e := some ⟨m.size, 0⟩) (L := a.L.moved i j) hc
      pre.ready (s1.mono fun _ _ q => .inl q) rep (by rintro _ ⟨⟩; rfl)
    have eq : t1 = successMem (a.L.moved i j) noCounters (some ⟨m.size, 0⟩) w1 u := mem
    have read : (load 32 (.mem m.size 0) 4).run t1 = .ok (BitVec.ofInt 32 Code.ok.value, t1) :=
      load_code hx xl xz hbne _ (by
        rw [mem]
        exact closed_other (L := a.L) (fun q => (whole _ q).1.ne rfl) _)
    have g := goes_first (f := a.f) call1 read
    rw [ite_eq_left rfl] at g
    refine ⟨h1.file, t1, g.mono (by omega), ⟨t1, .ok, call1, wcode, by rw [ite_eq_left rfl]⟩,
      eq ▸ ended, rep.isOpen, hold, WP.others, ?_⟩
    rw [bzclose_first hw _ code]
    exact ⟨rfl, handle, by simp only [file, Option.map_some], by rw [alloc]; exact close_live _ _ _⟩
  · -- it fails, and is made again with `abandon`
    obtain ⟨room2, i2, j2, retry⟩ := WP.retry hF room (by
      rw [code]; exact fun q => ok (Option.some.inj q))
    rw [ite_eq_right ok] at res
    obtain ⟨handle, -, alloc, mem, rep1, -⟩ := res
    have read : (load 32 (.mem m.size 0) 4).run t1 = .ok (BitVec.ofInt 32 c.value, t1) :=
      load_code hx xl xz hbne _ (by rw [mem])
    have g := goes_first (f := a.f) call1 read
    rw [ite_eq_right ok] at g
    have p2 := retry 1 a.alloc none noCounters (by
      intro q hq
      left
      simpa [noCounters, BZ2_bzWriteClose64.Counters.slots] using hq)
    obtain ⟨t, call2, post2, -⟩ := hW Lb hc.toClose t1
      ⟨none, (writeClose64 (some h) false a.alloc).handle, a.L.moved i2 j2, a.f, 1, noCounters,
        a.alloc⟩ room2 p2
    have WP2 := post2.write { h1 with lastErr := c } w1 handle rep1.strm
    change WriterPost E Lb (a.L.moved i2 j2) a.f noCounters none a.alloc t1
      (writeClose64 (writeClose64 (some h) false a.alloc).handle true a.alloc) t at WP2
    have call2' : (E.call "BZ2_bzWriteClose" [.ptr .null, .ptr (.mem a.hb 0),
        .int 32 (1 : BitVec 32), .ptr .null, .ptr .null]).run t1 = .ok (.void, t) := by
      simp only [BZ2_bzWriteClose.vals, BZ2_bzWriteClose64.Args.ptr, handle] at call2
      exact call2
    obtain ⟨c2, u2, i3, j3, h2, w2, code2, file2, hold2, path2, repu, res2⟩ := WP2.result
    have ok2 : c2 = .ok := by
      rw [handle, abandon_code rep1.strm] at code2
      exact (Option.some.inj code2).symm
    subst ok2
    rw [ite_eq_left rfl] at res2
    obtain ⟨handle2, -, alloc2, mem2⟩ := res2
    -- the steps so far: the first close, its code, and the second up to its last assignment
    have err : ErrOk Lb (some ⟨m.size, 0⟩) u := by
      rintro _ ⟨⟩
      exact ⟨⟨rfl, x, hx, xl, sh.writable, by simpa using xz⟩, fun k _ _ =>
        s1.apart (by simp [inside]) (slot_apart hc pre.ready k)⟩
    have s2 := (BZ2_bzWrite.both_step hF s1.ready err rep.fields.region
      (rep.apart _ (block_object (stream_mem _))) (BitVec.ofInt 32 c.value)).1
    have s2' : Lb.Step (fun b i => b ∈ blocks a.L ∨ Slot m b i) u t1 := by
      rw [mem]
      refine s2.mono fun b k q => ?_
      rcases q with ⟨y, hy, hb, -⟩ | hb
      · cases hy
        exact .inr hb
      · exact .inl (hb ▸ stream_mem a.L)
    have s3 := path_step path2
    have s : Lb.Step (fun b i => b ∈ blocks a.L ∨ Slot m b i) (inside E m) u2 :=
      ((s1.trans s2').trans s3).mono fun b k q => by
        rcases q with (q | q) | q
        · exact .inl q
        · exact q
        · exact .inl q
    obtain ⟨ended, -⟩ := ended_write (e := none) (L := (a.L.moved i2 j2).moved i3 j3) hc pre.ready s
      repu (by rintro _ ⟨⟩)
    have eq : t = successMem ((a.L.moved i2 j2).moved i3 j3) noCounters none w2 u2 := mem2
    refine ⟨h2.file, t, g.trans (goes_second call2'),
      ⟨t1, c, call1, wcode, by rw [ite_eq_right ok]; exact ⟨rep1.heap, call2'⟩⟩,
      eq ▸ ended, repu.isOpen, hold2, WP.others.trans WP2.others, ?_⟩
    rw [bzclose_second hw _ code ok]
    simp only [alloc]
    exact ⟨trivial, handle2, by simp only [file2, Option.map_some],
      by rw [alloc2]; exact close_live _ _ _⟩

/-! ## The whole function -/

/-- The lifted function returns, with `Post` of the Oracle's `bzclose`. -/
theorem refines (hc : Callees E Lb)
    (hW : BZ2_bzWriteClose.Spec E (E.call "BZ2_bzWriteClose"))
    (hR : BZ2_bzReadClose.Spec E (E.call "BZ2_bzReadClose"))
    (hs : StackRoom E m 5328) (pre : Pre E Lb m a) :
    ∃ m', Run E m a m' ∧ Post E Lb m a (bzclose a.handle a.alloc) m' := by
  cases eh : a.handle with
  | none => rw [← eh]; exact null_run hs eh
  | some h =>
    rw [← eh]
    cases es : h.strm with
    | decompress s => exact reader hc hR hs pre eh es
    | compress w => exact writer hc hW hs pre eh es

end Bzip2.Bridge.Fn.BZ2_bzclose
