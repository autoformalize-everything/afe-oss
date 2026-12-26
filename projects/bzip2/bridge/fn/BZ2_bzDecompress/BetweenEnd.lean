import fn.BZ2_bzDecompress.BetweenState

/-!
# `BZ2_bzDecompress`: what `BZ2_bzDecompressEnd` reads

`Handle.closePre`: from the relation, in every stage, `ClosePre`
(`fn/BZ2_bzDecompressEnd/Spec.lean`) for the layout `endLayout` (the three array pointers of
`bzlib.c:870-874`), which matches the Oracle's state (`WorkspaceMatches`). `Failed.closePre`: the
same from what `BZ2_decompress` leaves after an error.

`ClosePre` reads the `DState` and the stream again after each free, and the allocator is the
caller's. So the frees must leave the two objects alone (`FreesSpare`): a `free` of one
allocation that changes another live one would break any allocator contract.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzDecompress

open Bzip2.Bridge
open Bzip2.Oracle.Stream.Decompress.Machine
open Bzip2.Bridge.Fn.BZ2_decompress (Layout Ghost PState At Reg Failed encodePtr_length)
open Bzip2.Bridge.Fn.BZ2_bzDecompressEnd (ClosePre Allocator AllocatorState ReadsPtr PtrSlot
  Address WorkspaceMatches workspacePtr)

/-- What `BZ2_bzDecompressEnd` frees, for the parser state `p`. -/
def endLayout (L : Layout) (p : PState) : Bzip2.Bridge.Fn.BZ2_bzDecompressEnd.Layout :=
  { stream := ⟨L.sb, L.s⟩
    state := ⟨L.db, L.d⟩
    tt := if p.hasTt then some ⟨L.tb, L.t⟩ else none
    ll16 := if p.hasLl16 then some ⟨L.tb, L.t⟩ else none
    ll4 := if p.hasLl4 then some ⟨L.lb, L.l⟩ else none }

/-- The layout's arrays are the Oracle's. -/
theorem endLayout_matches (L : Layout) (s : OState) :
    WorkspaceMatches (endLayout L s.parser) s := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold endLayout <;> dsimp only <;> split <;> simp_all

/-- The `n` bytes from `o` of object `b` are as usable in `m'` as they were in `m`. -/
structure Spared (m m' : Mem) (b o n : Nat) : Prop where
  reg : Reg m b o n → Reg m' b o n
  at_ : ∀ k bs, At m b k bs → o ≤ k → k + bs.length ≤ o + n → At m' b k bs

theorem Spared.refl (m : Mem) (b o n : Nat) : Spared m m b o n :=
  ⟨id, fun _ _ h _ _ => h⟩

/-- The frees of `BZ2_bzDecompressEnd`, from the allocator's state `st`, leave the `DState` and
the stream alone (the last free is of the `DState` itself, and leaves the stream alone). -/
structure FreesSpare (L : Layout) (p : PState) (a : Allocator) (st : AllocatorState) : Prop where
  tt : Spared st.memory ((endLayout L p).afterTt a st).memory L.db L.d 64144 ∧
    Spared st.memory ((endLayout L p).afterTt a st).memory L.sb L.s 80
  ll16 : Spared ((endLayout L p).afterTt a st).memory
      ((endLayout L p).afterLl16 a st).memory L.db L.d 64144 ∧
    Spared ((endLayout L p).afterTt a st).memory
      ((endLayout L p).afterLl16 a st).memory L.sb L.s 80
  ll4 : Spared ((endLayout L p).afterLl16 a st).memory
      ((endLayout L p).afterLl4 a st).memory L.db L.d 64144 ∧
    Spared ((endLayout L p).afterLl16 a st).memory
      ((endLayout L p).afterLl4 a st).memory L.sb L.s 80
  state : Spared ((endLayout L p).afterLl4 a st).memory
    ((endLayout L p).afterFrees a st).memory L.sb L.s 80

theorem ptrSlot_of_at {m : Mem} {b o n k : Nat} {p : Ptr} {obj : Obj} (hr : Reg m b o n)
    (hb : m[b]? = some obj) (h : At m b k (encodePtr p)) (al : k % 8 = 0) : PtrSlot obj k p := by
  obtain ⟨y, hy, hl, _, _⟩ := hr
  rw [hb, Option.some.injEq] at hy
  subst hy
  have h' := h
  obtain ⟨z, hz, hs, _⟩ := h'
  rw [hb, Option.some.injEq] at hz
  subst hz
  rw [encodePtr_length] at hs
  refine ⟨⟨hl, al, hs⟩, ?_⟩
  rw [BZ2_decompress.at_read' h hb (encodePtr_length p)]
  exact Bzip2.Bridge.Fn.unRLE_obuf_to_output_FAST.decodePtr_encodePtr p

theorem readsPtr_of_at {m : Mem} {base : Address} {n field : Nat} {p : Ptr}
    (hr : Reg m base.block base.offset n) (al : base.offset % 8 = 0) (f : field % 8 = 0)
    (h : At m base.block (base.offset + field) (encodePtr p)) : ReadsPtr m base field p := by
  have hr' := hr
  obtain ⟨obj, hb, _⟩ := hr'
  exact ⟨obj, hb, ptrSlot_of_at hr hb h (by omega)⟩

/-- **`ClosePre` from what `BZ2_bzDecompressEnd` reads**: every read, after the frees before it. -/
theorem Closeable.closePre {L : Layout} {p : PState} {a : Allocator} {st : AllocatorState}
    (h : Closeable L p st.memory) (spare : FreesSpare L p a st) :
    ClosePre (endLayout L p) a st := by
  have dal := h.dalign
  have sal := h.salign
  have inD : ∀ (m : Mem) (f : Nat) (q : Ptr), Reg m L.db L.d 64144 → f % 8 = 0 →
      At m L.db (L.d + f) (encodePtr q) → ReadsPtr m ⟨L.db, L.d⟩ f q :=
    fun m f q hr hf ha => readsPtr_of_at (n := 64144) hr dal hf ha
  have inS : ∀ (m : Mem), Reg m L.sb L.s 80 → At m L.sb (L.s + 48) (encodePtr L.dp) →
      ReadsPtr m ⟨L.sb, L.s⟩ 48 (.mem L.db L.d) :=
    fun m hr ha => readsPtr_of_at (n := 80) hr sal (by decide) ha
  -- the reads, after each free
  have keepD : ∀ {m m' : Mem}, Spared m m' L.db L.d 64144 → ∀ f q, f + 8 ≤ 64144 →
      At m L.db (L.d + f) (encodePtr q) → At m' L.db (L.d + f) (encodePtr q) :=
    fun sp f q hf ha => sp.at_ _ _ ha (by omega) (by rw [encodePtr_length]; omega)
  have keepS : ∀ {m m' : Mem}, Spared m m' L.sb L.s 80 →
      At m L.sb (L.s + 48) (encodePtr L.dp) → At m' L.sb (L.s + 48) (encodePtr L.dp) :=
    fun sp ha => sp.at_ _ _ ha (by omega) (by rw [encodePtr_length]; omega)
  have d1 := spare.tt.1.reg h.dreg
  have s1 := spare.tt.2.reg h.sreg
  have d2 := spare.ll16.1.reg d1
  have s2 := spare.ll16.2.reg s1
  have d3 := spare.ll4.1.reg d2
  have s3 := spare.ll4.2.reg s2
  have s4 := spare.state.reg s3
  have slot3 := keepS spare.ll4.2 (keepS spare.ll16.2 (keepS spare.tt.2 h.slot))
  have ptr : ∀ (c : Bool) (b o : Nat),
      workspacePtr (if c then some ⟨b, o⟩ else none) = if c then .mem b o else .null := by
    intro c b o
    cases c <;> rfl
  refine
    { state := inS _ h.sreg h.slot
      back := inD _ 0 _ h.dreg (by decide) (by exact h.strm)
      tt := ?_, ll16 := ?_, ll4 := ?_
      finalState := inS _ s3 slot3
      clear := ?_ }
  · show ReadsPtr st.memory ⟨L.db, L.d⟩ 3152 (workspacePtr (if p.hasTt then _ else none))
    rw [ptr]
    exact inD _ 3152 _ h.dreg (by decide) h.tt
  · show ReadsPtr _ ⟨L.db, L.d⟩ 3160 (workspacePtr (if p.hasLl16 then _ else none))
    rw [ptr]
    exact inD _ 3160 _ d1 (by decide) (keepD spare.tt.1 3160 _ (by omega) h.ll16)
  · show ReadsPtr _ ⟨L.db, L.d⟩ 3168 (workspacePtr (if p.hasLl4 then _ else none))
    rw [ptr]
    exact inD _ 3168 _ d2 (by decide)
      (keepD spare.ll16.1 3168 _ (by omega) (keepD spare.tt.1 3168 _ (by omega) h.ll4))
  · have slot4 := keepS spare.state slot3
    obtain ⟨obj, hb, hl, hw, _⟩ := s4
    have hs := ptrSlot_of_at (n := 80) (spare.state.reg s3) hb slot4 (by omega)
    exact ⟨obj, hb, hs.toSlot, hw⟩

/-- **The relation gives `ClosePre`**, in every stage. -/
theorem Handle.closePre {L : Layout} {g : Ghost} {s : OState} {a : Allocator}
    {st : AllocatorState} (h : Handle L g s st.memory) (spare : FreesSpare L s.parser a st) :
    ClosePre (endLayout L s.parser) a st ∧ WorkspaceMatches (endLayout L s.parser) s :=
  ⟨h.closeable.closePre spare, endLayout_matches L s⟩

/-- **So does `Failed`**, what `BZ2_decompress` leaves after an error, with the two facts about
the stream and the `DState` that the call keeps: their alignment and `strm->state`
(`bzlib.c:813`), and the arrays as `CallPost` has them after an error too (`Blocks`). -/
theorem Failed.closePre {L : Layout} {p : PState} {a : Allocator} {st : AllocatorState}
    (h : Failed L p st.memory) (dal : L.d % 8 = 0) (sal : L.s % 8 = 0)
    (ds : BZ2_decompress.Disj L.db L.d 64144 L.sb L.s 80)
    (slot : At st.memory L.sb (L.s + 48) (encodePtr L.dp))
    (blocks : BZ2_decompress.Blocks L p st.memory) (spare : FreesSpare L p a st) :
    ClosePre (endLayout L p) a st :=
  Closeable.closePre
    ⟨h.dreg, h.sreg, dal, sal, ds, h.strm, slot, h.tt, h.ll16, h.ll4, blocks⟩ spare

end Bzip2.Bridge.Fn.BZ2_bzDecompress
