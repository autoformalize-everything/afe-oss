import fn.BZ2_bzWriteOpen.Allocator

/-!
# What a run of the function changes

Everything the function does to memory between two calls of the C library is one relation from the
memory `m` it starts in: `Kept` (the objects of `m` are as they were, but for `*bzerror`) and
`Grows` (the new ones are heap blocks). `Changed.lib` turns the two into the statement about the C
library that `Stdio.Lib.Step` makes of a call.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzWriteOpen

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Contract AgreeOn Shape)
open BZ2_bzCompressInit (field)
open BZ2_bzDecompressInit (Address write)

/-! ## `*bzerror` -/

/-- The pointer `bzerror`: null, or an address. -/
def errPtr (err : Option Address) : Ptr := err.elim .null Address.ptr

/-- The four bytes of `*bzerror`. -/
def errRegion (err : Option Address) : Stdio.Region := fun b i =>
  ∃ a, err = some a ∧ b = a.block ∧ a.offset ≤ i ∧ i < a.offset + 4

/-- The memory after `if (bzerror != NULL) *bzerror = v` (`bzlib.c:888`). -/
def setErr (err : Option Address) (v : BitVec 32) (m : Mem) : Mem :=
  err.elim m fun a => write m a 0 (encode 32 v)

/-- `a` is a writable, aligned `int`. -/
def IntAt (m : Mem) (a : Address) : Prop :=
  a.offset % 4 = 0 ∧ ∃ x, m[a.block]? = some x ∧ x.live = true ∧ x.writable = true ∧
    a.offset + 4 ≤ x.bytes.size

/-! ## The relation -/

/-- The objects of `m` are in `m'` with the same shape, and the same bytes outside `W`. -/
def Kept (W : Stdio.Region) (m m' : Mem) : Prop :=
  ∀ b o, m[b]? = some o →
    ∃ o', m'[b]? = some o' ∧ Shape o o' ∧ ∀ i, ¬ W b i → o'.bytes[i]? = o.bytes[i]?

/-- From `m` to `m'`, the objects of `m` keep all but `*bzerror`, and the new ones are heap blocks,
the live ones in `own`. -/
structure Changed (err : Option Address) (own : List Nat) (m m' : Mem) : Prop where
  kept : Kept (errRegion err) m m'
  grows : Grows m.size m' own

theorem shape_trans {o o' o'' : Obj} (h : Shape o o') (h' : Shape o' o'') : Shape o o'' :=
  ⟨h'.size.trans h.size, h'.kind.trans h.kind, h'.live.trans h.live,
    h'.writable.trans h.writable, h'.addr.trans h.addr⟩

variable {err : Option Address} {own own' : List Nat} {m m₁ m' : Mem}

theorem Changed.refl (err : Option Address) (m : Mem) : Changed err [] m m where
  kept _ o ho := ⟨o, ho, .refl o, fun _ _ => rfl⟩
  grows := .refl m

/-- A step that leaves the objects of `m`. -/
theorem Changed.step (h : Changed err own m m₁) (hg : Grows m.size m' own')
    (he : ∀ b < m.size, m'[b]? = m₁[b]?) : Changed err own' m m' where
  kept b o ho := by
    rw [he b (Stdio.lt_size ho)]
    exact h.kept b o ho
  grows := hg

/-- A store to `*bzerror`. -/
theorem Changed.setErr (h : Changed err own m m₁) (v : BitVec 32)
    (hs : ∀ a, err = some a → IntAt m a) : Changed err own m (setErr err v m₁) := by
  cases err with
  | none => exact h
  | some a =>
    obtain ⟨-, x, hx, -, -, hsz⟩ := hs a rfl
    refine ⟨fun b o ho => ?_, h.grows.write _ _ _⟩
    obtain ⟨o₁, h₁, s₁, e₁⟩ := h.kept b o ho
    change ∃ o', (write m₁ a 0 (encode 32 v))[b]? = some o' ∧ _
    by_cases hb : a.block = b
    · subst hb
      rw [hx] at ho
      cases ho
      refine ⟨_, BZ2_bzCompressInit.get?_write_same h₁ _ _, shape_trans s₁
        ⟨StackNeutral.writeBytes_size _ _ _, rfl, rfl, rfl, rfl⟩, fun i hi => ?_⟩
      rw [Stdio.getElem?_writeBytes _ _ _ _ (by rw [bsW.encode32_length, s₁.size]; exact hsz)]
      split
      · rename_i hr
        rw [bsW.encode32_length] at hr
        exact absurd ⟨a, rfl, rfl, by omega, by omega⟩ hi
      · exact e₁ i hi
    · exact ⟨o₁, (BZ2_bzCompressInit.get?_write_ne hb _ _).trans h₁, s₁, e₁⟩

theorem IntAt.kept {W : Stdio.Region} {a : Address} (h : IntAt m a) (hk : Kept W m m') :
    IntAt m' a := by
  obtain ⟨ha, x, hx, hl, hw, hs⟩ := h
  obtain ⟨x', hx', s, -⟩ := hk _ _ hx
  exact ⟨ha, x', hx', s.live.trans hl, s.writable.trans hw, by rw [s.size]; exact hs⟩

/-- What was written last is there. -/
theorem setErr_field {a : Address} (h : IntAt m a) (v : BitVec 32) :
    field (setErr (some a) v m) a 0 4 = some (encode 32 v) := by
  obtain ⟨-, x, hx, -, -, hs⟩ := h
  simp only [setErr, Option.elim, field, BZ2_bzCompressInit.get?_write_same hx, Option.map_some,
    Option.some.injEq]
  rw [bsW.readBytes_eq _ _ _ (by rw [bsW.writeBytes_size]; omega)]
  apply List.ext_getElem (by simp [bsW.encode32_length])
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range]
  rw [bsW.writeBytes_get! _ _ _ _ (by omega), ite_pos (by rw [bsW.encode32_length]; omega),
    Nat.add_sub_cancel_left, getElem!_pos _ i h2]

theorem Changed.same (h : Changed err own m m') : Mem.Same m m' := by
  refine ⟨h.grows.size, fun b => ?_⟩
  unfold Mem.stackSize
  cases hb : m[b]? with
  | some o =>
    obtain ⟨o', h', s, -⟩ := h.kept b o hb
    simp only [h', s.live, s.kind, s.size]
  | none =>
    cases hb' : m'[b]? with
    | none => rfl
    | some o' =>
      have hge : m.size ≤ b := by simpa using hb
      simp [(h.grows.new b o' hge hb').1]

/-- **What the C library's state is after it**: as before. -/
theorem Changed.lib {E : Env} {Lb : Lib} (hc : Contract E Lb) (h : Changed err own m m')
    (hr : Lb.Ready m) (ha : ∀ b i, errRegion err b i → ¬ Lb.Own m b i) :
    Lb.Step (errRegion err) m m' ∧ Lb.Own m' = Lb.Own m ∧
      ∀ d f F, Lb.Holds d f F m → Lb.Holds d f F m' := by
  have hg : AgreeOn (Lb.Own m) m m' := by
    refine ⟨h.grows.size, fun b i o ho hi => ?_⟩
    obtain ⟨o', h', s, e⟩ := h.kept b o ho
    exact ⟨o', h', s, e i fun hw => ha b i hw hi⟩
  obtain ⟨ready, own, holds, std⟩ := hc.frame hr hg
  refine ⟨{
    ready
    size_le := h.grows.size
    keeps := fun b i o ho _ => ?_
    own := fun b i hi => .inl (by rw [own] at hi; exact hi)
    stack := h.same
    std }, own, holds⟩
  obtain ⟨o', h', s, e⟩ := h.kept b o ho
  exact ⟨o', h', s, e i⟩

/-- A call of the C library that writes nothing of the caller's, from the caller's side. -/
theorem step_intAt {Lb : Lib} (h : Lb.Step .none m m') {a : Address} (hi : IntAt m a)
    (ha : ¬ Lb.Own m a.block a.offset) : IntAt m' a := by
  obtain ⟨h4, x, hx, hl, hw, hs⟩ := hi
  obtain ⟨x', hx', s, -⟩ := h.keeps _ _ _ hx ha
  exact ⟨h4, x', hx', s.live.trans hl, s.writable.trans hw, by rw [s.size]; exact hs⟩

end Bzip2.Bridge.Fn.BZ2_bzWriteOpen
