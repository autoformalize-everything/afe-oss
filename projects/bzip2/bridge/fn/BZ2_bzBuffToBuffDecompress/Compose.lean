import fn.BZ2_bzBuffToBuffDecompress.Contract
import fn.BZ2_bzBuffToBuffDecompress.Reached
import fn.BZ2_bzBuffToBuffDecompress.FirstCall
import fn.BZ2_bzBuffToBuffDecompress.NoLeak
import fn.BZ2_bzBuffToBuffDecompress.Suffix

/-!
# `BZ2_bzBuffToBuffDecompress`: Init, the call and End, composed

`callPre`: at the one decompression call the caller's buffers give `BZ2_bzDecompress`'s `CallPre`.
`AfterCall`: what the call leaves, in the terms of this function's caller. `ending`: from there,
`BZ2_bzDecompressEnd` and the return of the frame give `Post`'s clauses on the memory.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress

open Bzip2.Bridge
open Bzip2.Oracle Bzip2.Oracle.Stream
open Bzip2.Bridge.Fn.BZ2_decompress (Layout Ghost PState At Reg Bytes Disj Frame GrowingFrame
  Preserves posObj encodePtr_length enc32_length)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (Handle Distinct HeapBase HeapObject endLayout OState Call
  CallPre CallPost Outside Arrays Kept PassWrites Alive allocated bytesOf)
open Bzip2.Bridge.Fn.BZ2_bzDecompressInit (Address initialState)
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)

/-- The layout of the one call: the stream is object `n`, the `DState` object `n + 1`. -/
def layout (n : Nat) (a : Args) : Layout :=
  { db := n + 1, d := 0, sb := n, s := 0, ib := a.ib, io := a.io, inputStart := 0,
    initialNext := encodePtr a.source, pb := 0, tb := 0, t := 0, lb := 0, l := 0,
    allocName := "default_bzalloc", context := .null, heap := fun _ _ => False,
    owns := fun _ o k _ _ => o = 0 ∧ k = .heap }

/-- What the memory holds beside the Oracle's state after Init. -/
def ghost (a : Args) : Ghost :=
  { currBlockNo := 0, verbosity := a.verbosity, combinedCRC := 0, totalIn := 0 }

/-- `total_in` from its two halves. -/
def joined (lo hi : BitVec 32) : BitVec 64 := BitVec.ofNat 64 (hi.toNat * 2 ^ 32 + lo.toNat)

theorem joined_lo (lo hi : BitVec 32) : (joined lo hi).extractLsb' 0 32 = lo := by
  have := lo.isLt
  have := hi.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, joined, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  omega

theorem joined_hi (lo hi : BitVec 32) : (joined lo hi).extractLsb' 32 32 = hi := by
  have := lo.isLt
  have := hi.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, joined, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- The object of the output buffer, or any old object when there is no room. -/
def outBlock (a : Args) : Nat := if 0 < a.room.toNat then a.ob else a.lb

theorem outBlock_eq {a : Args} (h : 0 < a.room.toNat) : outBlock a = a.ob := ite_eq_left h

theorem Args.sourceLen_toNat {a : Args} (h : a.input.size < 2 ^ 32) :
    a.sourceLen.toNat = a.input.size := by
  unfold Args.sourceLen
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

/-- The call's parameters. -/
def theCall (a : Args) (t : BitVec 64) : Call :=
  firstCall a.input a.sourceLen a.room.toNat startAlloc t a.dest (outBlock a) a.oo

/-- The Oracle's answer to the call is `OracleSpec.lean`'s `call`. -/
theorem theCall_step {a : Args} (h : a.input.size < 2 ^ 32) (t : BitVec 64) :
    Decompress.stepAt (initialState a.small) (theCall a t).buf (theCall a t).start
      (theCall a t).avail (theCall a t).room (theCall a t).alloc =
      call a.small a.input a.room.toNat := by
  show Decompress.stepAt (initialState a.small) a.input 0 a.sourceLen.toNat a.room.toNat
    startAlloc = _
  rw [Args.sourceLen_toNat h]
  rfl

/-- **`BZ2_bzDecompress`'s precondition at the call** (`bzlib.c:1330`). -/
theorem callPre {E : Env} {m : Mem} {a : Args} (pre : Pre E m a) (hs : StackRoom E m 112)
    (x : Nat) (hr : (stateAllocation E m x).Room ⟨m.size, 0⟩)
    (hx : Later E m (stateAllocation E m x).memory) :
    ∃ t, CallPre E (layout m.size a) (ghost a) (initialState a.small) (theCall a t)
      (callMem E m x a.verbosity a.small a.dest a.source a.sourceLen a.room) := by
  have R := callMem_reached E m hs x hx a.verbosity a.small a.dest a.source a.sourceLen a.room
  have W : let mc := callMem E m x a.verbosity a.small a.dest a.source a.sourceLen a.room
      At mc m.size 0 (encodePtr a.source) ∧ At mc m.size (0 + 24) (encodePtr a.dest) ∧
        At mc m.size (0 + 8) (encode 32 a.sourceLen) ∧ At mc m.size (0 + 32) (encode 32 a.room) :=
    windows_at (initMem_region E m x a.verbosity a.small hr).2 a.dest a.source a.sourceLen a.room
  have hsize := Args.sourceLen_toNat pre.source_size
  have hlb : a.lb < m.size := BZ2_bzDecompress.lt_of_reg pre.destLen
  have hob : outBlock a < m.size := by
    unfold outBlock
    split
    · rename_i h
      exact BZ2_bzDecompress.lt_of_reg (pre.dest h).2
    · exact hlb
  have handle : Handle (layout m.size a) (ghost a) (initialState a.small)
      (callMem E m x a.verbosity a.small a.dest a.source a.sourceLen a.room) :=
    window_handle_from_init (stateAllocation E m x) ⟨m.size, 0⟩ ⟨m.size + 1, 0⟩ a.verbosity
      a.small (layout m.size a) a.dest a.source a.sourceLen a.room (stateAllocation_target E m x)
      hr (by dsimp only; omega) rfl rfl rfl rfl rfl
      (allocation_fields E m x {} (layout m.size a) rfl rfl rfl rfl) fun _ _ => id
  dsimp only at W
  generalize callMem E m x a.verbosity a.small a.dest a.source a.sourceLen a.room = mc at *
  obtain ⟨next_in, next_out, avail_in, avail_out⟩ := W
  have base := handle.base fun status => by simp [initialState]
  obtain ⟨lo, hi, h1, h2⟩ := base.totalIn
  -- an old object is outside everything of the decompressor's
  have outside : ∀ (p : PState) b k, p.hasTt = false → p.hasLl16 = false → p.hasLl4 = false →
      b < m.size → Outside (layout m.size a) p mc b k := fun p b k e1 e2 e3 hb =>
    first_call_outside (layout m.size a) p mc m.size b k hb (by rw [R.size]) rfl rfl e1 e2 e3
      fun _ _ => id
  have inEnd : (((theCall a (joined lo hi)).begin (initialState a.small)).parser).inEnd =
      a.input.size := by
    show min (0 + a.sourceLen.toNat) a.input.size = _
    rw [hsize]
    omega
  have at_old : ∀ {b o bs}, b < m.size → At m b o bs → At mc b o bs := by
    rintro b o bs hb ⟨y, hy, r⟩
    exact ⟨y, (R.caller b hb).trans hy, r⟩
  have table : ∀ {ptr n entry}, Table m a ptr n entry → ∃ b o,
      BZ2_bzDecompress.Table32 (layout m.size a)
        ((theCall a (joined lo hi)).begin (initialState a.small)).parser (outBlock a) a.room.toNat
        mc ptr n entry b o := by
    rintro ptr n entry ⟨b, o, e, al, ne, y, hy, live, size, ent⟩
    have lt := (Array.getElem?_eq_some_iff.mp hy).1
    exact ⟨b, o, e, ⟨y, (R.caller b lt).trans hy, live, size, ent⟩, al,
      by show b ≠ m.size + 1; omega, by show b ≠ m.size; omega,
      fun h => by rw [outBlock_eq h]; exact ne h, fun k _ _ => outside _ b k rfl rfl rfl lt⟩
  refine ⟨joined lo hi, initial_call_pre E _ (ghost a) mc a.small a.input a.sourceLen a.room.toNat
    startAlloc (joined lo hi) a.dest (outBlock a) a.oo rfl handle ?_⟩
  change BZ2_bzDecompress.Caller E (layout m.size a) (ghost a)
    ((theCall a (joined lo hi)).begin (initialState a.small)) (joined lo hi) a.dest (outBlock a)
    a.oo a.room.toNat mc
  have pos : ((theCall a (joined lo hi)).begin (initialState a.small)).parser.pos = 0 := rfl
  have inp : ((theCall a (joined lo hi)).begin (initialState a.small)).parser.inp = a.input := rfl
  have header : BZ2_bzDecompress.HeaderCall E (layout m.size a)
      ((theCall a (joined lo hi)).begin (initialState a.small)).parser mc :=
    header_call (L := layout m.size a) pre.heap R.later (by rw [R.size]) rfl
      (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ => id) rfl
  have small : a.input.size - 0 < 2 ^ 32 := by have := pre.source_size; omega
  have verb : a.verbosity.toInt < 2 := by
    rcases pre.verbosity with e | e <;> rw [e] <;> decide
  have tot0 : joined lo hi + BitVec.ofNat 64 0 = joined lo hi := BitVec.add_zero _
  refine
    { source :=
        { pos_le := by rw [pos]; omega
          end_le := by rw [inEnd, inp]
          small := by rw [inEnd, pos]; exact small
          availIn := ?_
          totalLo := ?_
          totalHi := ?_
          cursor := ?_
          obj := fun h => ?_
          bytes := fun k _ k2 => ?_
          outside := fun k _ k2 => ?_ }
      sink :=
        { next := next_out
          avail := ?_
          A32 := a.room.isLt
          buffer := fun h => ?_
          outside := fun k k1 k2 => outside _ _ k rfl rfl rfl hob
          stream := Or.inl (by show outBlock a ≠ m.size; omega) }
      tables := ⟨table pre.crc, table pre.rnums⟩
      apart := fun k _ k2 hit => ?_
      header := fun _ _ => header
      room := R.room
      verbosity := verb }
  · rw [inEnd, pos, Nat.sub_zero]
    exact avail_in
  · rw [pos, tot0]
    rw [joined_lo]
    exact h1
  · rw [pos, tot0]
    rw [joined_hi]
    exact h2
  · have e : (layout m.size a).nextBytes 0 = encodePtr a.source := rfl
    rw [pos]
    refine ⟨le_refl _, by rw [e, encodePtr_length], by rw [e]; exact next_in, fun h => ?_⟩
    rw [inEnd] at h
    rw [e, (pre.source h).1]
    rfl
  · rw [pos, inEnd] at h
    obtain ⟨-, y, hy, live, size⟩ := pre.source h
    exact ⟨y, (R.caller _ (Array.getElem?_eq_some_iff.mp hy).1).trans hy, live,
      by rw [inEnd]; exact size⟩
  · rw [inEnd] at k2
    have h := pre.source_bytes k k2
    exact at_old (BZ2_bzDecompress.lt_of_at h) h
  · rw [inEnd] at k2
    exact outside _ _ _ rfl rfl rfl (BZ2_bzDecompress.lt_of_at (pre.source_bytes k k2))
  · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact avail_out
  · obtain ⟨e, y, hy, r⟩ := pre.dest h
    rw [outBlock_eq h]
    exact ⟨e, y, (R.caller _ (Array.getElem?_eq_some_iff.mp hy).1).trans hy, r⟩
  · rw [inEnd] at k2
    obtain ⟨c1, c2, c3⟩ := hit
    have room : 0 < a.room.toNat := by omega
    rw [outBlock_eq room] at c1
    exact pre.source_apart a.ib (a.io + k) ⟨rfl, by omega, by omega⟩ ⟨c1, c2, c3⟩

/-! ## After the call -/

/-- **What the call leaves**, or the store of `*destLen` after it, in the terms of this function's
caller: the memory `mm` holds the Oracle's state `s`, the caller's objects have changed only in
`V`, and the workspaces are new objects. -/
structure AfterCall (E : Env) (m : Mem) (V : Nat → Nat → Prop) (L : Layout) (g : Ghost)
    (s : OState) (mm : Mem) : Prop where
  sb : L.sb = m.size
  s_ : L.s = 0
  handle : Handle L g s mm
  distinct : Distinct L s.parser
  base : HeapBase L.owns
  state : HeapObject mm L.db L.d 64144
  room : StackRoom E mm 0
  free : At mm L.sb (L.s + 64) (encodePtr (.fn "default_bzfree"))
  context : At mm L.sb (L.s + 72) (encodePtr .null)
  stream : ∃ o, mm[m.size]? = some o ∧ o.kind = .stack
  caller : Preserves V m mm
  size : m.size ≤ mm.size
  new : ∀ p ∈ targets (endLayout L s.parser), m.size < p.block
  /-- The live objects after the stream are what End frees. -/
  only : ∀ b, m.size < b → Alive mm b → b ∈ (targets (endLayout L s.parser)).map (·.block)

/-- The memory when the function has returned: `BZ2_bzDecompressEnd`'s, and the stream dead. -/
def finalMem (E : Env) (m : Mem) (L : Layout) (p : PState) (mm : Mem) : Mem :=
  killStack m.size ((endLayout L p).closedState (allocator E ⟨L.sb, L.s⟩) (owned L p mm)).memory

/-- **End and the return**: the caller's objects are as the call left them, the live stack objects
are the caller's, every block is freed, and no new object is live. -/
theorem ending {E : Env} {m : Mem} {V : Nat → Nat → Prop} {L : Layout} {g : Ghost} {s : OState}
    {mm : Mem} (h : AfterCall E m V L g s mm)
    (blocks : ∀ b ∈ (targets (endLayout L s.parser)).map (·.block),
      ∃ o, mm[b]? = some o ∧ o.kind = .heap ∧ o.live = true) :
    (∀ b, b < m.size → (finalMem E m L s.parser mm)[b]? = mm[b]?) ∧
    Preserves V m (finalMem E m L s.parser mm) ∧ Mem.Same m (finalMem E m L s.parser mm) ∧
    (∀ b ∈ (targets (endLayout L s.parser)).map (·.block), m.size ≤ b ∧
      ∃ o, (finalMem E m L s.parser mm)[b]? = some o ∧ o.kind = .heap ∧ o.live = false) ∧
    ∀ b, m.size ≤ b → ¬ Alive (finalMem E m L s.parser mm) b := by
  have new : ∀ b ∈ (targets (endLayout L s.parser)).map (·.block), m.size < b := by
    intro b hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
    exact h.new p hp
  have get : ∀ b, b ≠ m.size →
      ((endLayout L s.parser).closedState (allocator E ⟨L.sb, L.s⟩)
        (owned L s.parser mm)).memory[b]? =
      if b ∈ (targets (endLayout L s.parser)).map (·.block)
      then mm[b]?.map fun o => { o with live := false } else mm[b]? := by
    intro b hb
    rw [closed_memory]
    unfold BZ2_bzDecompressEnd.Layout.clearState
    rw [Array.getElem?_modify, ite_eq_right, freeAll_get]
    · rfl
    · show ¬ L.sb = b
      rw [h.sb]
      exact Ne.symm hb
  have old : ∀ b, b < m.size → (finalMem E m L s.parser mm)[b]? = mm[b]? := by
    intro b hb
    unfold finalMem killStack
    rw [Array.getElem?_mapIdx, get b (by omega), ite_eq_right fun c => by have := new b c; omega]
    cases mm[b]? with
    | none => rfl
    | some o =>
      rw [Option.map_some, ite_eq_right (by omega)]
  have keep : Preserves V m (finalMem E m L s.parser mm) := by
    intro b o hb
    rw [old b (Array.getElem?_eq_some_iff.mp hb).1]
    exact h.caller b o hb
  refine ⟨old, keep, ⟨?_, fun b => ?_⟩, fun b hb => ⟨by have := new b hb; omega, ?_⟩,
    fun b hb a => ?_⟩
  · by_contra c
    have lt : m.size - 1 < m.size := by omega
    obtain ⟨o, ho, _⟩ := keep _ _ (Array.getElem?_eq_getElem lt)
    have := (Array.getElem?_eq_some_iff.mp ho).1
    omega
  · unfold finalMem
    rw [Mem.stackSize_killStack]
    split
    · rename_i lt
      have e := old b lt
      obtain ⟨o, ho, l, _, k, z, _⟩ := h.caller b _ (Array.getElem?_eq_getElem lt)
      unfold Mem.stackSize
      rw [get b (by omega), ite_eq_right fun c => by have := new b c; omega, ho,
        Array.getElem?_eq_getElem lt]
      simp only [l, k, z]
    · rw [Mem.stackSize_of_ge (by omega)]
  · obtain ⟨o, ho, k, _⟩ := blocks b hb
    have := new b hb
    refine ⟨{ o with live := false }, ?_, k, rfl⟩
    unfold finalMem killStack
    rw [Array.getElem?_mapIdx, get b (by omega), ite_eq_left hb, ho, Option.map_some,
      Option.map_some, ite_eq_right]
    rintro ⟨-, c⟩
    have c : o.kind = .stack := c
    rw [k] at c
    cases c
  · obtain ⟨o, ho, live⟩ := a
    unfold finalMem at ho
    simp only [Bzip2.Bridge.killStack, Array.getElem?_mapIdx, Option.map_eq_some_iff] at ho
    obtain ⟨x, hx, rfl⟩ := ho
    split at live
    · cases live
    · rename_i alive
      by_cases e : b = m.size
      · -- the stream, dead since the return
        refine alive ⟨hb, ?_⟩
        obtain ⟨y, hy, k⟩ := h.stream
        subst e
        rw [closed_memory] at hx
        unfold BZ2_bzDecompressEnd.Layout.clearState at hx
        rw [Array.getElem?_modify, ite_eq_left (show (endLayout L s.parser).stream.block = m.size
          from h.sb), freeAll_get, ite_eq_right fun c => by have := new _ c; omega] at hx
        change (mm[m.size]?).map _ = _ at hx
        rw [hy, Option.map_some, Option.some.injEq] at hx
        subst hx
        exact k
      · rw [get b e] at hx
        split at hx
        · obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.mp hx
          cases live
        · rename_i c
          exact c (h.only b (by omega) ⟨x, hx, live⟩)

/-- Old bytes outside the decompressor are none that the relation between calls reads. -/
theorem not_kept {L : Layout} {p : PState} {m : Mem} {b k : Nat} (o : Outside L p m b k) :
    ¬ Kept L p b k := by
  rintro ((c | ⟨e, c1, c2⟩ | ⟨f, c⟩ | ⟨f, c⟩ | ⟨f, c⟩) | c | c)
  · exact o.d c
  · exact o.s ⟨e, by omega, by omega⟩
  · exact o.arrays (Or.inl ⟨f, c⟩)
  · exact o.arrays (Or.inr (Or.inl ⟨f, c⟩))
  · exact o.arrays (Or.inr (Or.inr ⟨f, c⟩))
  · exact o.s ⟨c.1, by have := c.2.1; omega, by have := c.2.2; omega⟩
  · exact o.s ⟨c.1, by have := c.2.1; omega, by have := c.2.2; omega⟩

theorem heapObject_preserves {W : Nat → Nat → Prop} {m m' : Mem} {b o n : Nat}
    (h : HeapObject m b o n) (F : Preserves W m m') : HeapObject m' b o n := by
  obtain ⟨z, x, hx, l, w, k, s⟩ := h
  obtain ⟨y, hy, l', w', k', s', _⟩ := F b x hx
  exact ⟨z, y, hy, l'.trans l, w'.trans w, k'.trans k, by omega⟩

/-- **From the call's postcondition**, on every return. -/
theorem after_call {E : Env} {m : Mem} {a : Args} (pre : Pre E m a) {mc : Mem}
    (R : Reached E m mc)
    (slots : At mc m.size 64 (encodePtr (.fn "default_bzfree")) ∧
      At mc m.size 72 (encodePtr .null))
    {t : BitVec 64} {r : Answer × OState × Alloc} {rb : Bits 32} {L' : Layout} {g' : Ghost}
    {m1 : Mem} (cp : CallPre E (layout m.size a) (ghost a) (initialState a.small) (theCall a t) mc)
    (post : CallPost E (layout m.size a) (ghost a) (initialState a.small) (theCall a t) mc r rb L'
      g' m1) :
    AfterCall E m (Bytes a.ob a.oo a.room.toNat) L' g' r.2.1 m1 ∧
      ∀ k, Outside L' r.2.1.parser m1 a.lb k := by
  have mv := post.moved
  have distinct : Distinct L' r.2.1.parser :=
    post.distinct cp.handle
      (Distinct.initial a.small (by show m.size + 1 ≠ m.size; omega)) fun _ _ => id
  have none_ : ∀ b k, ¬ Arrays (layout m.size a) (initialState a.small).parser b k := by
    rintro b k (⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩) <;> cases c
  have old : ∀ b k, Arrays L' r.2.1.parser b k → mc.size ≤ b := by
    intro b k c
    by_contra lt
    rcases mv.arrays b k (by omega) c with c | c
    · exact none_ b k c
    · exact c
  have hlb : a.lb < m.size := BZ2_bzDecompress.lt_of_reg pre.destLen
  have hz := R.size
  have caller : Preserves (Bytes a.ob a.oo a.room.toNat) m m1 := by
    intro b o hb
    have lt := (Array.getElem?_eq_some_iff.mp hb).1
    obtain ⟨y, hy, l, w, k, z, ad, e⟩ := post.frame.obj b o ((R.caller b lt).trans hb)
    refine ⟨y, hy, l, w, k, z, ad, fun i hi => e i ?_⟩
    rintro (c | c | c | c | c)
    · have : b = m.size + 1 := c.1
      omega
    · have : b = m.size := c.1
      omega
    · exact none_ b i c
    · exact c
    · obtain ⟨c1, c2, c3⟩ := c
      have c2 : a.oo ≤ i := c2
      have c3 : i < a.oo + a.room.toNat := c3
      have c1 : b = outBlock a := c1
      rw [outBlock_eq (by omega)] at c1
      exact hi ⟨c1, c2, c3⟩
  refine ⟨
    { sb := mv.sb, s_ := mv.s, handle := post.handle, distinct := distinct
      base := by rw [mv.owns]; exact fun _ _ _ _ _ h => h
      state := by rw [mv.db, mv.d]; exact heapObject_preserves R.state post.frame.obj
      room := by
        have := R.room.of_same post.frame.same
        unfold StackRoom at this ⊢
        omega
      free := by
        rw [mv.sb, mv.s]
        exact post.slots _ _ slots.1 (by show 0 + 44 ≤ 0 + 64; omega)
          (by rw [encodePtr_length]; show 0 + 64 + 8 ≤ 0 + 80; omega)
      context := by
        rw [mv.sb, mv.s]
        exact post.slots _ _ slots.2 (by show 0 + 44 ≤ 0 + 72; omega)
          (by rw [encodePtr_length])
      stream := by
        obtain ⟨o, ho, k⟩ := R.stream
        obtain ⟨y, hy, _, _, k', _⟩ := post.frame.obj _ o ho
        exact ⟨y, hy, k'.trans k⟩
      caller := caller
      size := by have := post.frame.same.1; omega
      new := ?_
      only := ?_ }, fun k => ?_⟩
  · have big : r.2.1.parser.hasTt = true ∨ r.2.1.parser.hasLl16 = true ∨
        r.2.1.parser.hasLl4 = true → 100000 ≤ BZ2_decompress.cap r.2.1.parser := fun e => by
      have := distinct.shape.level e
      unfold BZ2_decompress.cap
      omega
    intro p hp
    unfold targets endLayout at hp
    simp only [List.mem_append, Option.mem_toList, List.mem_singleton] at hp
    rcases hp with ((hp | hp) | hp) | rfl
    · split at hp
      · rename_i e
        have := big (Or.inl e)
        have := old L'.tb L'.t (Or.inl ⟨e, rfl, le_refl _, by omega⟩)
        cases hp
        dsimp only
        omega
      · cases hp
    · split at hp
      · rename_i e
        have := big (Or.inr (Or.inl e))
        have := old L'.tb L'.t (Or.inr (Or.inl ⟨e, rfl, le_refl _, by omega⟩))
        cases hp
        dsimp only
        omega
      · cases hp
    · split at hp
      · rename_i e
        have := big (Or.inr (Or.inr e))
        have := old L'.lb L'.l (Or.inr (Or.inr ⟨e, rfl, le_refl _, by omega⟩))
        cases hp
        dsimp only
        omega
      · cases hp
    · show m.size < L'.db
      rw [mv.db]
      show m.size < m.size + 1
      omega
  · -- what is live is the `DState` or an array
    intro b hb alive
    have mem : ∀ {o}, (⟨b, o⟩ : BZ2_bzDecompressEnd.Address) ∈ targets (endLayout L' r.2.1.parser) →
        b ∈ (targets (endLayout L' r.2.1.parser)).map (·.block) := fun h =>
      List.mem_map.mpr ⟨_, h, rfl⟩
    rcases Nat.lt_or_ge b mc.size with c | c
    · have e : b = L'.db := by
        rw [mv.db]
        show b = m.size + 1
        omega
      refine mem (o := L'.d) ?_
      unfold targets endLayout
      simp [e]
    · obtain ⟨bs, m₁, sup, two, arr, sub⟩ := post.made.made
      obtain ⟨lt, alive1⟩ := sub b c alive
      obtain ⟨-, -, blocks⟩ := supplied_blocks pre.heap
        (R.later.stack (n := 6) (by omega) (by unfold maxBlock; omega))
        (by rw [Array.size_push]; omega) rfl sup two
      rcases arr b (blocks b (by rw [Array.size_push]; omega) alive1) with ⟨e, f | f⟩ | ⟨e, f⟩
      · refine mem (o := L'.t) ?_
        unfold targets endLayout
        simp [e, f]
      · refine mem (o := L'.t) ?_
        unfold targets endLayout
        simp [e, f]
      · refine mem (o := L'.l) ?_
        unfold targets endLayout
        simp [e, f]
  · refine mv.outside post.frame.same.1 ?_
    exact first_call_outside (layout m.size a) _ mc m.size a.lb k hlb (by omega) rfl rfl rfl rfl rfl
      fun _ _ => id

/-- **The store of `*destLen`** (`bzlib.c:1335`) keeps what `BZ2_bzDecompressEnd` needs. -/
theorem AfterCall.store {E : Env} {m : Mem} {V : Nat → Nat → Prop} {L : Layout} {g : Ghost}
    {s : OState} {mm : Mem} (h : AfterCall E m V L g s mm) {lb lo : Nat}
    (out : ∀ k, Outside L s.parser mm lb k) (old : lb < m.size) (v : BitVec 32) :
    AfterCall E m (fun b k => V b k ∨ Bytes lb lo 4 b k) L g s
      (putBytes mm lb lo (encode 32 v)) := by
  have F := BZ2_decompress.frame_put mm lb lo (encode 32 v)
  rw [enc32_length] at F
  have slot : ∀ {f p}, At mm L.sb (L.s + f) (encodePtr p) →
      At (putBytes mm lb lo (encode 32 v)) L.sb (L.s + f) (encodePtr p) := fun ha =>
    F.at_ ha fun k _ _ c => by
      have : L.sb = lb := c.1
      have := h.sb
      omega
  refine
    { sb := h.sb, s_ := h.s_, distinct := h.distinct, base := h.base, new := h.new
      handle := h.handle.frame F.growing fun b k c => by
        rw [c.1]
        exact not_kept (out k)
      state := heapObject_preserves h.state F.obj
      room := F.stackRoom h.room
      free := slot h.free
      context := slot h.context
      stream := by
        obtain ⟨o, ho, k⟩ := h.stream
        obtain ⟨y, hy, _, _, k', _⟩ := F.obj _ o ho
        exact ⟨y, hy, k'.trans k⟩
      caller := fun b o hb => by
        obtain ⟨y, hy, l, w, k, z, ad, e⟩ := h.caller b o hb
        obtain ⟨y', hy', l', w', k', z', ad', e'⟩ := F.obj b y hy
        exact ⟨y', hy', l'.trans l, w'.trans w, k'.trans k, z'.trans z, ad'.trans ad, fun i hi =>
          (e' i fun c => hi (Or.inr c)).trans (e i fun c => hi (Or.inl c))⟩
      size := by rw [F.size]; exact h.size
      only := fun b hb alive => h.only b hb <| by
        have lt := (Array.getElem?_eq_some_iff.mp alive.choose_spec.1).1
        exact BZ2_bzDecompress.Made.old_alive F.obj (F.size ▸ lt) alive }

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress
