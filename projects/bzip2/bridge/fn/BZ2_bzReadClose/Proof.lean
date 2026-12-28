import fn.BZ2_bzReadClose.Blocks
import fn.BZ2_bzRead.Memory

/-!
# `BZ2_bzReadClose`: the whole function

`refines`: from `Pre`, the lifted function returns within `fuelBound` of its own blocks, with
`Post` of the Oracle's answer. `null_` and `refuse` are `Post` for a null handle
and for one opened for writing; `run_read` and `closed` are the run and `Closed` for a read handle.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzReadClose

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Region AgreeOn)
open Bzip2.Oracle.Stdio (Handle Code readClose)
open Bzip2.Bridge.Fn.BZ2_decompress (At Reg Bytes Layout Frame at_put enc32_length)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (OState Object Carried allocated)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen (errPtr errBytes setErr ErrOk setErr_frame setErr_at codeBits
  CloseAt CloseIn Mine HeapObject.frame mine_of_kept)
open Bzip2.Bridge.Fn.BZ2_bzRead (setBoth setBoth_frame kept_not_free)

variable {E : Env} {L : Lib} {m : Mem} {a : Args}

/-! ## `bzerror` and the C library -/

theorem err_ok (pre : Pre L m a) : ErrOk a.err m.size m := fun b o e =>
  let ⟨r, al, _⟩ := pre.err b o e
  ⟨r, al, BZ2_bzDecompress.lt_of_reg r⟩

/-- `bzerror`'s bytes are apart from the C library's and the handle's. -/
theorem err_apart (pre : Pre L m a) {b k : Nat} (h : errBytes a.err b k) :
    ¬ L.Own m b k ∧ ¬ a.mine b k := by
  rcases e : a.err with _ | ⟨b', o⟩
  · rw [e] at h; exact h.elim
  · rw [e] at h
    obtain ⟨rfl, h1, h2⟩ := h
    exact (pre.err _ _ e).2.2 k h1 h2

/-- What the C library makes of a change outside its footprint. -/
theorem untouched (hc : Callees L) (ready : L.Ready m) {m' : Mem} (h : AgreeOn (L.Own m) m m') :
    Untouched L m m' :=
  let ⟨r, o, h, s⟩ := hc.frame ready h
  ⟨r, o, h, s⟩

theorem agree_of_frame {W : Region} {m' : Mem} (F : Frame W m m')
    (apart : ∀ b k, W b k → ¬ L.Own m b k) : AgreeOn (L.Own m) m m' := by
  refine ⟨Nat.le_of_eq F.size.symm, fun b i o hb ho => ?_⟩
  obtain ⟨o', h2, l2, w2, k2, s2, a2, e2⟩ := F.obj b o hb
  exact ⟨o', h2, ⟨s2, k2, l2, w2, a2⟩, e2 i fun w => apart b i w ho⟩

/-- `*bzerror` after `BZ_SETERR` with a handle. -/
theorem setBoth_code {n hb : Nat} {e : Option (Nat × Nat)} (h : ErrOk e n m) (v : BitVec 32)
    (ne : ∀ k, ¬ errBytes e hb k) (b o : Nat) (he : e = some (b, o)) :
    At (setBoth m e hb v) b o (encode 32 v) := by
  refine (setErr_at h v b o he).put (Or.inl ?_)
  rintro rfl
  exact ne o (by rw [he]; exact ⟨rfl, Nat.le_refl _, by omega⟩)

/-! ## A null handle, and a handle opened for writing -/

/-- **A null handle**: `BZ_OK`. -/
theorem null_ (hc : Callees L) (pre : Pre L m a) (h : a.handle = none) :
    Post L m a (readClose a.handle a.alloc) (setErr (setErr m a.err 0) a.err 0) := by
  have ok1 : ErrOk a.err m.size (setErr m a.err 0) := (err_ok pre).frame (setErr_frame ..).growing
  have Fr : Frame (errBytes a.err) m (setErr (setErr m a.err 0) a.err 0) :=
    (setErr_frame m a.err 0).trans (setErr_frame ..)
  rw [h]
  exact
    { code := ⟨.ok, rfl, setErr_at ok1 _⟩
      size := Fr.size
      stack := Fr.growing.same
      read := fun _ _ c => by rw [h] at c; cases c
      write := fun _ _ c => by rw [h] at c; cases c
      streams := untouched hc pre.ready (agree_of_frame Fr fun _ _ w => (err_apart pre w).1)
      frame := fun _ => ⟨Fr.mono fun _ _ => Or.inl, rfl⟩ }

/-- **A handle opened for writing**: `BZ_SEQUENCE_ERROR`. -/
theorem refuse (hc : Callees L) (pre : Pre L m a) {h : Handle} {w : Bzip2.Oracle.Stdio.Writer}
    (e : a.handle = some h) (hs : h.strm = .compress w) :
    Post L m a (readClose a.handle a.alloc)
      (setBoth (setBoth m a.err a.hb 0) a.err a.hb (BitVec.ofInt 32 (-1))) := by
  have W := pre.write h w e hs
  have F1 := setBoth_frame m a.err a.hb 0
  have Fr := F1.trans (setBoth_frame (setBoth m a.err a.hb 0) a.err a.hb (BitVec.ofInt 32 (-1)))
  have ok1 : ErrOk a.err m.size (setBoth m a.err a.hb 0) := (err_ok pre).frame F1.growing
  have ne : ∀ k, ¬ errBytes a.err a.hb k := fun k c => (err_apart pre c).2 (W.mine k)
  have U := untouched hc pre.ready (agree_of_frame Fr fun b k w => by
    rcases w with w | ⟨rfl, -⟩
    · exact (err_apart pre w).1
    · exact W.apart k)
  have R : readClose a.handle a.alloc =
      Bzip2.Oracle.Stdio.setErr (some h) .sequenceError () a.alloc := by
    rw [e]; simp only [readClose, hs]
  have last : At (setBoth (setBoth m a.err a.hb 0) a.err a.hb (BitVec.ofInt 32 (-1))) a.hb 5096
      (encode 32 (BitVec.ofInt 32 (-1))) :=
    at_put (((setErr_frame _ a.err _).reg (F1.reg W.reg)).sub (o' := 5096) (n' := 4)
      (by omega) (by omega)) (by rw [enc32_length])
  rw [R]
  exact
    { code := ⟨.sequenceError, rfl, setBoth_code ok1 _ ne⟩
      size := Fr.size
      stack := Fr.growing.same
      read := fun h' s e' hs' => by
        rw [e] at e'
        obtain rfl := Option.some.inj e'
        rw [hs] at hs'
        cases hs'
      write := fun h' w' e' hs' => by
        rw [e] at e'
        obtain rfl := Option.some.inj e'
        exact ⟨.sequenceError, rfl, rfl,
          { reg := Fr.reg W.reg
            writing := Fr.at_ W.writing fun k k1 k2 w => by
              rw [List.length_singleton] at k2
              rcases w with w | ⟨-, w1, -⟩
              · exact ne k w
              · omega
            mine := W.mine
            apart := fun k c => W.apart k (U.own ▸ c)
            file := U.holds _ _ _ W.file }, last, rfl⟩
      streams := U
      frame := fun _ => ⟨Fr.mono fun _ _ => Or.imp_right fun w => ⟨by rw [e]; nofun, w⟩, rfl⟩ }

/-! ## A read handle -/

/-- The blocks that a call passes through at most. -/
def fuelBound : Nat := 9

/-- **The run on a read handle**, for each layout `Y` that it can be read with. -/
theorem run_read (dend : BZ2_bzDecompressEnd.Spec E (E.call "BZ2_bzDecompressEnd"))
    (dfree : default_bzfree.Spec E (E.call "default_bzfree")) (free : Frees E)
    (room : StackRoom E m 0) (pre : Pre L m a) {h : Handle} {s : OState} (e : a.handle = some h)
    {Y : Layout} (c : CloseAt L a.hb a.f Y s.parser h.file h.lastErr m)
    (i : ∀ b k, errBytes a.err b k → ¬ Mine a.hb Y s.parser b k) :
    ∃ k ≤ fuelBound, ∀ fuel, (lifted E (fuel + k) (errPtr a.err) (.mem a.hb 0)).run m =
      .ok ((), gone a.hb Y s.parser (setBoth m a.err a.hb 0)) := by
  have pl := c.place
  have F1 := setErr_frame m a.err 0
  have Fr := setBoth_frame m a.err a.hb 0
  obtain ⟨x, hx, hl, hw, hk, hz⟩ := c.object
  have r : Reg m a.hb 0 5104 := ⟨x, hx, hl, hw, by omega⟩
  have apart : ∀ b k, (errBytes a.err b k ∨ Bytes a.hb 5096 4 b k) →
      ¬ BZ2_bzDecompress.Kept Y s.parser b k := fun b k w q => by
    rcases w with w | ⟨rfl, w1, w2⟩
    · exact i b k w (mine_of_kept pl q)
    · exact kept_not_free c q ⟨rfl, by omega⟩
  have keep : ∀ {o bs}, At m a.hb o bs → o + bs.length ≤ 5096 ∨ 5100 ≤ o →
      At (setBoth m a.err a.hb 0) a.hb o bs := fun ha far =>
    Fr.at_ ha fun k k1 k2 w => by
      rcases w with w | ⟨-, w1, w2⟩
      · exact i _ k w (Or.inl rfl)
      · omega
  have cl : BZ2_bzDecompress.Closeable Y s.parser (setBoth m a.err a.hb 0) :=
    c.stream.carry (.of_frame Fr.growing) apart
  have call := run_end (E := E) free dfree dend cl c.distinct pl.base
    (by rw [pl.d]; exact HeapObject.frame c.state Fr.growing |>.elim fun z q => ⟨rfl, q⟩)
    (room.of_same Fr.growing.same)
    (by rw [pl.sb, pl.s]; exact keep c.bzfree (Or.inl (by simp [encodePtr])))
    (by rw [pl.sb, pl.s]; exact keep c.opaque_ (Or.inl (by simp [encodePtr])))
  rw [pl.sb, pl.s] at call
  obtain ⟨x', hx', hl', -, hk', -⟩ := Fr.obj a.hb x hx
  have out : Y.sb ∉ (BZ2_bzBuffToBuffDecompress.targets
      (BZ2_bzDecompress.endLayout Y s.parser)).map (·.block) := by
    have arrays := c.arrays
    rw [mem_targets]
    rintro (q | ⟨q | q, q'⟩ | ⟨q, q'⟩)
    · exact arrays.state q.symm
    · exact (arrays.tt q).2.2 q'.symm
    · exact (arrays.ll16 q).2.2 q'.symm
    · exact (arrays.ll4 q).2.2 q'.symm
  obtain ⟨y, hy, ly, ky⟩ := ended_file (p := s.parser) (m := setBoth m a.err a.hb 0)
    (x := x') (by rw [pl.sb]; exact hx') out
  rw [pl.sb] at hy
  have G := (goes_enter (E := E) (err_ok pre) (.mem a.hb 0)).trans
    ((goes_handle (F1.reg r) (by
      have p := pre.placed (by rw [e]; nofun)
      exact BZ2_bzRead.Placed.frame p F1.growing) (errPtr a.err)).trans
    ((goes_writing (F1.reg r) 0 (F1.at_ c.writing fun k _ _ w => i _ k w (Or.inl rfl))
      (errPtr a.err)).trans
    ((goes_end (Fr.reg r) (keep c.initialised (Or.inr (Nat.le_refl _))) call).trans
      (goes_free free hy (ky.trans (hk'.trans hk)) (ly.trans (hl'.trans hl))))))
  exact G.ret.imp fun k hk => ⟨Nat.le_trans hk.1 (by decide), hk.2⟩

/-- A pointer slot holds one pointer. -/
theorem ptr_unique {b o : Nat} {q q' : Ptr} (h : At m b o (encodePtr q))
    (h' : At m b o (encodePtr q')) : q = q' := by
  obtain ⟨x, hx, -, e⟩ := h
  obtain ⟨x', hx', -, e'⟩ := h'
  rw [hx, Option.some.injEq] at hx'
  subst hx'
  have len : ∀ r, (encodePtr r).length = 8 := BZ2_decompress.encodePtr_length
  have l : encodePtr q = encodePtr q' := List.ext_getElem? fun k => by
    by_cases hk : k < 8
    · rw [← e k (by rw [len]; exact hk), ← e' k (by rw [len]; exact hk)]
    · rw [List.getElem?_eq_none (by rw [len]; omega), List.getElem?_eq_none (by rw [len]; omega)]
  have d := congrArg decodePtr l
  rw [Bzip2.Bridge.Fn.unRLE_obuf_to_output_FAST.decodePtr_encodePtr,
    Bzip2.Bridge.Fn.unRLE_obuf_to_output_FAST.decodePtr_encodePtr] at d
  exact Option.some.inj d

/-- **The memory says which objects a handle has**: two layouts of it have the same. -/
theorem object_unique {h : Handle} {s : OState} {Y Y' : Layout}
    (c : CloseAt L a.hb a.f Y s.parser h.file h.lastErr m)
    (c' : CloseAt L a.hb a.f Y' s.parser h.file h.lastErr m) {b : Nat}
    (o : Object Y s.parser b) : Object Y' s.parser b := by
  have pl := c.place
  have pl' := c'.place
  have slot := c.stream.slot
  have slot' := c'.stream.slot
  rw [pl.sb, pl.s] at slot
  rw [pl'.sb, pl'.s] at slot'
  have db : Y.db = Y'.db := (Ptr.mem.inj (ptr_unique slot slot')).1
  have tt := c.stream.tt
  have ll16 := c.stream.ll16
  have ll4 := c.stream.ll4
  rw [db, pl.d] at tt ll16 ll4
  have tt' := c'.stream.tt
  have ll16' := c'.stream.ll16
  have ll4' := c'.stream.ll4
  rw [pl'.d] at tt' ll16' ll4'
  have e1 := ptr_unique tt tt'
  have e2 := ptr_unique ll16 ll16'
  have e3 := ptr_unique ll4 ll4'
  rcases o with rfl | rfl | ⟨q | q, rfl⟩ | ⟨q, rfl⟩
  · exact Or.inl (pl.sb.trans pl'.sb.symm)
  · exact Or.inr (Or.inl db)
  · rw [ite_eq_left q, ite_eq_left q] at e1
    exact Or.inr (Or.inr (Or.inl ⟨Or.inl q, (Ptr.mem.inj e1).1⟩))
  · rw [ite_eq_left q, ite_eq_left q] at e2
    exact Or.inr (Or.inr (Or.inl ⟨Or.inr q, (Ptr.mem.inj e2).1⟩))
  · rw [ite_eq_left q, ite_eq_left q] at e3
    exact Or.inr (Or.inr (Or.inr ⟨q, (Ptr.mem.inj e3).1⟩))

/-- Each object of a read handle has its first byte among the handle's. -/
theorem base_mine {hb : Nat} {f : Ptr} {Y : Layout} {p : BZ2_decompress.PState}
    {F : Bzip2.Oracle.Stdio.File} {e : Code} (c : CloseAt L hb f Y p F e m) {b : Nat}
    (o : Object Y p b) : Mine hb Y p b 0 := by
  have arrays := c.arrays
  have big : p.hasTt = true ∨ p.hasLl16 = true ∨ p.hasLl4 = true →
      100000 ≤ BZ2_decompress.cap p := fun e => by
    have := c.distinct.shape.level e
    unfold BZ2_decompress.cap
    omega
  rcases o with rfl | rfl | ⟨q | q, rfl⟩ | ⟨q, rfl⟩
  · exact Or.inl c.place.sb
  · exact Or.inr (Or.inl rfl)
  · have := big (Or.inl q)
    exact Or.inr (Or.inr (Or.inl ⟨q, rfl, by have := (arrays.tt q).1.1; omega, by omega⟩))
  · have := big (Or.inr (Or.inl q))
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨q, rfl, by have := (arrays.ll16 q).1.1; omega, by omega⟩)))
  · have := big (Or.inr (Or.inr q))
    exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨q, rfl, by have := (arrays.ll4 q).1.1; omega, by omega⟩)))

/-- **What the call leaves of a read handle.** -/
theorem closed (hc : Callees L) (pre : Pre L m a) {h : Handle} {s : OState} {Y : Layout}
    (e : a.handle = some h) (hs : h.strm = .decompress s)
    (c : CloseAt L a.hb a.f Y s.parser h.file h.lastErr m)
    (i : ∀ b k, Mine a.hb Y s.parser b k → a.mine b k) :
    let m' := gone a.hb Y s.parser (setBoth m a.err a.hb 0)
    m'.size = m.size ∧ Mem.Same m m' ∧ Untouched L m m' ∧
      Closed L m a h s (a.alloc.live - (2 + allocated s.parser)) (blocks a.hb Y s.parser) m' := by
  intro m'
  have pl := c.place
  have Fr := setBoth_frame m a.err a.hb 0
  have arrays := c.arrays
  have size : m'.size = m.size := (gone_size _).trans Fr.size
  have hbIn : a.hb ∈ blocks a.hb Y s.parser := (mem_blocks pl.sb).mpr (Or.inl pl.sb.symm)
  have base : ∀ b ∈ blocks a.hb Y s.parser, Mine a.hb Y s.parser b 0 := fun b hb =>
    base_mine c ((mem_blocks pl.sb).mp hb)
  have was : ∀ b ∈ blocks a.hb Y s.parser, ∃ x, m[b]? = some x ∧ x.kind = .heap ∧
      x.live = true := fun b hb => by
    rcases (mem_blocks pl.sb).mp hb with rfl | rfl | ⟨q | q, rfl⟩ | ⟨q, rfl⟩
    · obtain ⟨x, hx, hl, -, hk, -⟩ := c.object
      exact ⟨x, pl.sb ▸ hx, hk, hl⟩
    · obtain ⟨-, x, hx, hl, -, hk, -⟩ := c.state
      exact ⟨x, hx, hk, hl⟩
    · obtain ⟨-, x, hx, hl, -, hk, -⟩ := (arrays.tt q).1
      exact ⟨x, hx, hk, hl⟩
    · obtain ⟨-, x, hx, hl, -, hk, -⟩ := (arrays.ll16 q).1
      exact ⟨x, hx, hk, hl⟩
    · obtain ⟨-, x, hx, hl, -, hk, -⟩ := (arrays.ll4 q).1
      exact ⟨x, hx, hk, hl⟩
  have dead : ∀ b ∈ blocks a.hb Y s.parser, ∃ x, m'[b]? = some x ∧ x.live = false :=
    fun b hb => by
      obtain ⟨x, hx, -⟩ := was b hb
      obtain ⟨x', hx', -⟩ := Fr.obj b x hx
      exact gone_block pl.sb hb hx'
  have rest : Carried (· ∉ blocks a.hb Y s.parser) (errBytes a.err) m m' := fun b x hb hx => by
    obtain ⟨x', hx', l, w, k, z, ad, by_⟩ := Fr.obj b x hx
    refine ⟨x', (gone_other pl.sb hb).trans hx', l, w, k, z, ad, fun j nj => by_ j ?_⟩
    rintro (q | ⟨rfl, -⟩)
    · exact nj q
    · exact hb hbIn
  refine ⟨size, ⟨Nat.le_of_eq size.symm, fun b => ?_⟩,
    untouched hc pre.ready ⟨Nat.le_of_eq size.symm, fun b j x hx ho => ?_⟩,
    { nodup := blocks_nodup pl.sb arrays
      memory := ⟨Y, c, rfl⟩
      count := blocks_length _
      file := hbIn
      all := fun Y' c' b => (mem_blocks pl.sb).trans
        ⟨object_unique (a := a) c c', object_unique (a := a) c' c⟩
      mine := fun b hb => i _ _ (base b hb)
      was := was
      dead := dead
      live := by rw [blocks_length]
      rest := rest }⟩
  · -- the live stack objects
    unfold Mem.stackSize
    by_cases hb : b ∈ blocks a.hb Y s.parser
    · obtain ⟨x, hx, hk, -⟩ := was b hb
      obtain ⟨y, hy, ly⟩ := dead b hb
      rw [hx, hy]
      simp [hk, ly]
    · cases hx : m[b]? with
      | none =>
        have : m'[b]? = none := by
          rw [Array.getElem?_eq_none_iff] at hx ⊢
          omega
        rw [this]
      | some x =>
        obtain ⟨x', hx', l, -, k, z, -⟩ := rest b x hb hx
        rw [hx']
        simp only [l, k, z]
  · by_cases hb : b ∈ blocks a.hb Y s.parser
    · exact absurd ho (pre.apart h s Y e hs c b ((mem_blocks pl.sb).mp hb) j)
    · obtain ⟨x', hx', l, w, k, z, ad, by_⟩ := rest b x hb hx
      exact ⟨x', hx', ⟨z, k, l, w, ad⟩, by_ j fun q => (err_apart pre q).1 ho⟩

/-- `Stdio.readClose` of a read handle. -/
theorem readClose_read {h : Handle} {s : OState} (hs : h.strm = .decompress s)
    (al : Bzip2.Oracle.Stream.Alloc) :
    (readClose (some h) al).code = some .ok ∧ (readClose (some h) al).handle = none ∧
      (readClose (some h) al).file = some h.file ∧
      (readClose (some h) al).alloc.live = al.live - (2 + allocated s.parser) := by
  simp only [readClose, hs, true_and]
  unfold Bzip2.Oracle.Stream.Decompress.close allocated Bzip2.Oracle.Stream.Alloc.give
  cases s.parser.hasTt <;> cases s.parser.hasLl16 <;> cases s.parser.hasLl4 <;> simp <;> omega

/-! ## The whole function -/

/-- The lifted function returns, with `Post` of the Oracle's `readClose`. -/
theorem refines (hc : Callees L)
    (dend : BZ2_bzDecompressEnd.Spec E (E.call "BZ2_bzDecompressEnd"))
    (dfree : default_bzfree.Spec E (E.call "default_bzfree")) (free : Frees E)
    (room : StackRoom E m 0) (pre : Pre L m a) :
    ∃ m', (∃ k ≤ fuelBound, ∀ fuel, (lifted E (fuel + k) (errPtr a.err) a.ptr).run m =
        .ok ((), m')) ∧ Post L m a (readClose a.handle a.alloc) m' := by
  have ok := err_ok pre
  cases e : a.handle with
  | none =>
    have F1 := setErr_frame m a.err 0
    have G := (goes_enter (E := E) ok .null).trans (goes_null (ok.frame F1.growing))
    refine ⟨_, ?_, e ▸ null_ hc pre e⟩
    simp only [Args.ptr, e]
    exact G.ret.imp fun k hk => ⟨Nat.le_trans hk.1 (by decide), hk.2⟩
  | some h =>
    have ptr : a.ptr = .mem a.hb 0 := by simp only [Args.ptr, e]
    rw [ptr]
    cases hs : h.strm with
    | compress w =>
      have W := pre.write h w e hs
      have F1 := setErr_frame m a.err 0
      have Fr := setBoth_frame m a.err a.hb 0
      have ne : ∀ k, ¬ errBytes a.err a.hb k := fun k c => (err_apart pre c).2 (W.mine k)
      have G := (goes_enter (E := E) ok (.mem a.hb 0)).trans
        ((goes_handle (F1.reg W.reg)
          (BZ2_bzRead.Placed.frame (pre.placed (by rw [e]; nofun)) F1.growing)
          (errPtr a.err)).trans
        ((goes_writing (F1.reg W.reg) 1 (F1.at_ W.writing fun k _ _ w => ne k w)
          (errPtr a.err)).trans
        (goes_refuse (ok.frame Fr.growing) (Fr.reg W.reg))))
      exact ⟨_, G.ret.imp fun k hk => ⟨Nat.le_trans hk.1 (by decide), hk.2⟩, e ▸ refuse hc pre e hs⟩
    | decompress s =>
      obtain ⟨Y, s', hs', c, i⟩ := pre.read h s e hs
      rw [hs] at hs'
      obtain rfl := Bzip2.Oracle.Stdio.Strm.decompress.inj hs'
      obtain ⟨size, stack, streams, cl⟩ := closed hc pre e hs c i
      obtain ⟨code, none_, file, live⟩ := readClose_read hs a.alloc
      have ne : ∀ k, ¬ errBytes a.err a.hb k := fun k w =>
        (err_apart pre w).2 (i _ k (Or.inl rfl))
      refine ⟨_, run_read dend dfree free room pre e c
        fun b k w q => (err_apart pre w).2 (i b k q), ?_⟩
      refine
        { code := ⟨.ok, code, fun b o he => ?_⟩
          size := size
          stack := stack
          streams := streams
          read := fun h' s' e' hs' => by
            rw [e] at e'
            obtain rfl := Option.some.inj e'
            rw [hs] at hs'
            obtain rfl := Bzip2.Oracle.Stdio.Strm.decompress.inj hs'
            exact ⟨none_, file, blocks a.hb Y s.parser, by rw [live]; exact cl⟩
          write := fun h' w e' hs' => by
            rw [e] at e'
            obtain rfl := Option.some.inj e'
            rw [hs] at hs'
            cases hs'
          frame := fun no => absurd hs (no h s e) }
      -- `*bzerror`: the frees write no byte
      exact gone_at c.place.sb (setBoth_code ok 0 ne b o he) fun q => ne o (by
        rw [he]; exact ⟨q.symm, Nat.le_refl _, by omega⟩)

end Bzip2.Bridge.Fn.BZ2_bzReadClose
