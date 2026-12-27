import fn.bzopen_or_bzdopen.Strings

/-!
# `bzopen_or_bzdopen`: its stack objects, and their end

* `Entered m m1`: `m1` is `m` with the three new stack objects `bzerr`, `unused` and `mode2`
  (`bzlib.c:1393-1398`), `mode2` zeroed. `run_entry`: the entry block makes it.
* `Left`: what the function's return leaves (`killStack`). `left`: from any memory that the calls
  made of `m1`, so that the caller sees no change.
-/

namespace Bzip2.Bridge.Fn.bzopen_or_bzdopen

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Region Shape AgreeOn)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (Alive)

/-- A live stack object of `n` bytes. -/
def Local (m : Mem) (b n : Nat) : Prop :=
  ∃ x, m[b]? = some x ∧ x.live = true ∧ x.writable = true ∧ x.kind = .stack ∧ x.bytes.size = n

/-- The memory after the entry block. -/
structure Entered (m m1 : Mem) : Prop where
  size : m1.size = m.size + 3
  old : ∀ b, b < m.size → m1[b]? = m[b]?
  err : Local m1 m.size 4
  unused : Local m1 (m.size + 1) 5000
  mode2 : ∃ x, m1[m.size + 2]? = some x ∧ x.live = true ∧ x.writable = true ∧ x.kind = .stack ∧
    x.bytes.size = 10 ∧ ∀ i < 10, x.bytes[i]? = some (.val 0)

/-- One of the three. -/
def Ours (m : Mem) (b : Nat) : Prop := b = m.size ∨ b = m.size + 1 ∨ b = m.size + 2

/-- Everything that is not the caller's. -/
def New (m : Mem) : Region := fun b _ => m.size ≤ b

/-- `mode2` after `memset`. -/
theorem zeros (a : Array Byte) (h : a.size = 10) (i : Nat) (hi : i < 10) :
    (writeBytes a 0 (List.replicate 10 (.val 0)))[i]? = some (.val 0) := by
  have len : (List.replicate 10 (Byte.val 0)).length = 10 := List.length_replicate
  have w := Stdio.getElem?_writeBytes (List.replicate 10 (Byte.val 0)) a 0 i (by omega)
  rw [w, ite_eq_left ⟨Nat.zero_le _, by omega⟩, List.getElem?_replicate, ite_eq_left (by omega)]

/-- `memset(mode2, 0, 10)`. -/
theorem zeroed (x : Obj)
    (p : x.live = true ∧ x.writable = true ∧ x.kind = .stack ∧ x.bytes.size = 10) :
    ∃ y : Obj, (y.live = true ∧ y.writable = true ∧ y.kind = .stack ∧ y.bytes.size = 10) ∧
      (∀ i < 10, y.bytes[i]? = some (.val 0)) ∧
      ∀ (m : Mem) (b : Nat), m[b]? = some x →
        (memset (.mem b 0) (Bits.ofBitVec (0 : BitVec 8)) (Bits.ofBitVec (10 : BitVec 64))).run m =
          .ok ((), m.set! b y) := by
  obtain ⟨hl, hw, hk, hs⟩ := p
  have z := zeros x.bytes hs
  have len : (writeBytes x.bytes 0 (List.replicate 10 (.val 0))).size = 10 := by
    rw [StackNeutral.writeBytes_size, hs]
  have run : ∀ (m : Mem) (b : Nat), m[b]? = some x →
      (memset (.mem b 0) (Bits.ofBitVec (0 : BitVec 8)) (Bits.ofBitVec (10 : BitVec 64))).run m =
        .ok ((), m.set! b
          { x with bytes := writeBytes x.bytes 0 (List.replicate 10 (.val 0)) }) := by
    intro m b hb
    rw [run_memset]
    have e : List.replicate (10 : BitVec 64).toNat (Byte.of (Bits.ofBitVec (0 : BitVec 8)).val
        (Bits.ofBitVec (0 : BitVec 8)).mask) = List.replicate 10 (Byte.val 0) := by decide
    rw [e]
    exact run_storeBytes (align := 1) (o := 0) hb hl hw (by omega)
      (bs := List.replicate 10 (Byte.val 0)) (by rw [List.length_replicate, hs]; decide)
      (by omega)
  generalize writeBytes x.bytes 0 (List.replicate 10 (.val 0)) = bs at z len run
  exact ⟨{ x with bytes := bs }, ⟨hl, hw, hk, len⟩, z, run⟩

/-- `bzlib.c:1393-1398`, with room for 5040 bytes: 16 for `bzerr`, 5008 for `unused` and 16 for
`mode2`. -/
theorem run_entry (E : Env) (m : Mem) (hs : StackRoom E m 5040) :
    ∃ m1, Entered m m1 ∧ StackRoom E m1 0 ∧ ∀ {α : Type} (k : Ptr → Ptr → Ptr → M α),
      (do let i ← alloca E 4
          let i13 ← alloca E 5000
          let i14 ← alloca E 10
          let _ ← memset i14 (Bits.ofBitVec (0 : BitVec 8)) (Bits.ofBitVec (10 : BitVec 64))
          k i i13 i14).run m =
        (k (.mem m.size 0) (.mem (m.size + 1) 0) (.mem (m.size + 2) 0)).run m1 := by
  obtain ⟨x1, e1⟩ : ∃ x : Obj, x = { bytes := Array.replicate 4 .undef, kind := .stack,
                                     addr := some (E.stackPlace m 4) } := ⟨_, rfl⟩
  obtain ⟨x2, e2⟩ : ∃ x : Obj, x = { bytes := Array.replicate 5000 .undef, kind := .stack,
                                     addr := some (E.stackPlace (m.push x1) 5000) } := ⟨_, rfl⟩
  obtain ⟨x3, e3⟩ : ∃ x : Obj, x = { bytes := Array.replicate 10 .undef, kind := .stack,
                                     addr := some (E.stackPlace ((m.push x1).push x2) 10) } :=
    ⟨_, rfl⟩
  have p1 : x1.live = true ∧ x1.writable = true ∧ x1.kind = .stack ∧ x1.bytes.size = 4 := by
    subst e1; exact ⟨rfl, rfl, rfl, Array.size_replicate⟩
  have p2 : x2.live = true ∧ x2.writable = true ∧ x2.kind = .stack ∧ x2.bytes.size = 5000 := by
    subst e2; exact ⟨rfl, rfl, rfl, Array.size_replicate⟩
  have p3 : x3.live = true ∧ x3.writable = true ∧ x3.kind = .stack ∧ x3.bytes.size = 10 := by
    subst e3; exact ⟨rfl, rfl, rfl, Array.size_replicate⟩
  have u1 : Mem.stackUse (m.push x1) = Mem.stackUse m + 16 := by
    rw [Mem.stackUse_push_stack _ _ p1.1 p1.2.2.1, p1.2.2.2]
    rfl
  have u2 : Mem.stackUse ((m.push x1).push x2) = Mem.stackUse m + 16 + 5008 := by
    rw [Mem.stackUse_push_stack _ _ p2.1 p2.2.2.1, u1, p2.2.2.2]
    rfl
  have u3 : Mem.stackUse (((m.push x1).push x2).push x3) = Mem.stackUse m + 16 + 5008 + 16 := by
    rw [Mem.stackUse_push_stack _ _ p3.1 p3.2.2.1, u2, p3.2.2.2]
    rfl
  unfold StackRoom at hs
  have h1 : Mem.stackUse m + Mem.reserve 4 ≤ E.stack := by simp only [Mem.reserve]; omega
  have h2 : Mem.stackUse (m.push x1) + Mem.reserve 5000 ≤ E.stack := by
    rw [u1]; simp only [Mem.reserve]; omega
  have h3 : Mem.stackUse ((m.push x1).push x2) + Mem.reserve 10 ≤ E.stack := by
    rw [u2]; simp only [Mem.reserve]; omega
  have r1 := run_alloca E 4 m h1
  rw [← e1] at r1
  have r2 := run_alloca E 5000 _ h2
  rw [← e2] at r2
  have r3 := run_alloca E 10 _ h3
  rw [← e3] at r3
  clear e1 e2 e3
  have sz : (((m.push x1).push x2).push x3).size = m.size + 3 := by simp only [Array.size_push]
  have g3 : (((m.push x1).push x2).push x3)[m.size + 2]? = some x3 := by
    rw [Array.getElem?_push, ite_eq_left (by simp only [Array.size_push])]
  obtain ⟨y, py, zero, hset⟩ := zeroed x3 p3
  have hset := hset _ _ g3
  have at_ (b : Nat) : ((((m.push x1).push x2).push x3).set! (m.size + 2) y)[b]? =
      if b = m.size + 2 then some y else if b = m.size + 1 then some x2
      else if b = m.size then some x1 else m[b]? := by
    rw [Stdio.getElem?_set! _ _ (by omega), Array.getElem?_push, Array.getElem?_push,
      Array.getElem?_push]
    simp only [Array.size_push]
    split_ifs <;> first | rfl | omega
  have use : Mem.stackUse ((((m.push x1).push x2).push x3).set! (m.size + 2) y) =
      Mem.stackUse (((m.push x1).push x2).push x3) := by
    refine Mem.stackUse_congr fun b => ?_
    unfold Mem.stackSize
    rw [Stdio.getElem?_set! _ _ (by omega)]
    by_cases hb : b = m.size + 2
    · subst hb
      rw [ite_eq_left rfl, g3]
      simp only [py, p3]
    · rw [ite_eq_right hb]
  have sz' : ((((m.push x1).push x2).push x3).set! (m.size + 2) y).size = m.size + 3 := by
    rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, sz]
  simp only [Array.size_push] at r2 r3
  have end_ : ∀ {α : Type} (k : Ptr → Ptr → Ptr → M α),
      (do let i ← alloca E 4
          let i13 ← alloca E 5000
          let i14 ← alloca E 10
          let _ ← memset i14 (Bits.ofBitVec (0 : BitVec 8)) (Bits.ofBitVec (10 : BitVec 64))
          k i i13 i14).run m =
        (k (.mem m.size 0) (.mem (m.size + 1) 0) (.mem (m.size + 2) 0)).run
          ((((m.push x1).push x2).push x3).set! (m.size + 2) y) := by
    intro α k
    rw [run_bind, r1]
    dsimp only
    rw [run_bind, r2]
    dsimp only
    rw [run_bind, r3]
    dsimp only
    rw [run_bind, show m.size + 1 + 1 = m.size + 2 from rfl, hset]
  generalize (((m.push x1).push x2).push x3).set! (m.size + 2) y = m1 at *
  refine ⟨m1, ⟨sz', fun b hb => ?_, ⟨x1, ?_, p1⟩, ⟨x2, ?_, p2⟩,
    ⟨y, ?_, py.1, py.2.1, py.2.2.1, py.2.2.2, zero⟩⟩, ?_, end_⟩
  · rw [at_, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [at_, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  · rw [at_, ite_eq_right (by omega), ite_eq_left rfl]
  · rw [at_, ite_eq_left rfl]
  · unfold StackRoom
    omega

theorem size_kill (n : Nat) (m : Mem) : (killStack n m).size = m.size := by
  unfold killStack
  exact Array.size_mapIdx

/-- The caller's objects are as they were. -/
theorem Entered.agree {m m1 : Mem} (h : Entered m m1) (R : Region) : AgreeOn R m m1 where
  size_le := by have := h.size; omega
  bytes b i o ho _ := ⟨o, (h.old b (Stdio.lt_size ho)).trans ho, .refl o, rfl⟩

theorem Entered.stack {m m1 : Mem} (h : Entered m m1) (b : Nat) (x : Obj) (hb : m.size ≤ b)
    (hx : m1[b]? = some x) : x.kind = .stack := by
  have lt := Stdio.lt_size hx
  have sz := h.size
  have : b = m.size ∨ b = m.size + 1 ∨ b = m.size + 2 := by omega
  rcases this with rfl | rfl | rfl
  · obtain ⟨y, hy, -, -, k, -⟩ := h.err
    rw [hy] at hx; cases hx; exact k
  · obtain ⟨y, hy, -, -, k, -⟩ := h.unused
    rw [hy] at hx; cases hx; exact k
  · obtain ⟨y, hy, -, -, k, -⟩ := h.mode2
    rw [hy] at hx; cases hx; exact k

/-- What the return leaves of the memory `m3`, for a call that began in `m`. -/
structure Left (L : Lib) (m m3 m' : Mem) : Prop where
  step : L.Step .none m m'
  holds : ∀ d f F, L.Holds d f F m3 → L.Holds d f F m'
  own : L.Own m' = L.Own m3
  size : m3.size ≤ m'.size
  /-- Only the three stack objects are not what they were. -/
  same : ∀ b, ¬ Ours m b → m'[b]? = m3[b]?
  dead : ∀ b, Ours m b → ¬ Alive m' b
  /-- They were stack objects in `m3`, and no byte of them was the C library's. -/
  ours : ∀ b, Ours m b → (∃ x, m3[b]? = some x ∧ x.kind = .stack) ∧ ∀ i, ¬ L.Own m3 b i

/-- **The return** (`frame`): the three stack objects end, and nothing else changes. `m1` is the
memory after the entry block and `m3` what the calls made of it, writing at most to new
objects. -/
theorem left {E : Env} {L : Lib} (hc : Callees E L) {m m1 m3 : Mem} (ready : L.Ready m)
    (h : Entered m m1) {W : Region} (hW : ∀ b i, W b i → m.size ≤ b) (S : L.Step W m1 m3) :
    Left L m m3 (killStack m.size m3) := by
  obtain ⟨-, own1, -, std1⟩ := hc.frame ready (h.agree (L.Own m))
  have sz := h.size
  have le := S.size_le
  have ap1 : ∀ b, m.size ≤ b → ∀ i, ¬ L.Own m1 b i := fun b hb i ho => by
    rw [own1] at ho
    have := hc.own_lt ready ho
    omega
  have get (b : Nat) : (killStack m.size m3)[b]? = m3[b]?.map fun o =>
      if m.size ≤ b ∧ o.kind = .stack then { o with live := false } else o := by
    unfold killStack
    rw [Array.getElem?_mapIdx]
  have ours : ∀ b, Ours m b → (∃ x, m3[b]? = some x ∧ x.kind = .stack) ∧
      ∀ i, ¬ L.Own m3 b i := by
    intro b hb
    have hb' : m.size ≤ b ∧ b < m1.size := by rcases hb with rfl | rfl | rfl <;> omega
    obtain ⟨x, hx⟩ : ∃ x, m1[b]? = some x := ⟨m1[b], Array.getElem?_eq_getElem hb'.2⟩
    obtain ⟨y, hy, sh, -⟩ := S.keeps b 0 x hx (ap1 b hb'.1 0)
    exact ⟨⟨y, hy, sh.kind.trans (h.stack b x hb'.1 hx)⟩,
      fun i => S.apart hb'.2 (ap1 b hb'.1 i)⟩
  have same : ∀ b, ¬ Ours m b → (killStack m.size m3)[b]? = m3[b]? := by
    intro b hb
    rw [get]
    cases hx : m3[b]? with
    | none => rfl
    | some x =>
      rw [Option.map_some]
      by_cases c : m.size ≤ b ∧ x.kind = .stack
      · rw [ite_eq_left c]
        have ge : m1.size ≤ b := by
          unfold Ours at hb
          omega
        have : Mem.stackSize m3 b = none := (S.stack.2 b).trans (Mem.stackSize_of_ge ge)
        have dead : x.live = false := by
          simpa [Mem.stackSize, hx, c.2] using this
        congr 1
        cases x
        simp_all
      · rw [ite_eq_right c]
  have agree : AgreeOn (L.Own m3) m3 (killStack m.size m3) :=
    ⟨Nat.le_of_eq (size_kill _ _).symm, fun b i o ho hr =>
      ⟨o, (same b fun c => (ours b c).2 i hr).trans ho, .refl o, rfl⟩⟩
  obtain ⟨ready', own', holds', std'⟩ := hc.frame S.ready agree
  refine ⟨⟨ready', by rw [size_kill]; omega, fun b i o ho ha => ?_,
    fun b i ho => ?_, ⟨by rw [size_kill]; omega, fun b => ?_⟩,
    fun d f hf => std' d f (S.std d f (std1 d f hf))⟩, holds', own',
    Nat.le_of_eq (size_kill _ _).symm, same, fun b hb => ?_, ours⟩
  · have lt := Stdio.lt_size ho
    obtain ⟨o', h', sh, e⟩ := S.keeps b i o ((h.old b lt).trans ho) (by rw [own1]; exact ha)
    refine ⟨o', (same b fun c => ?_).trans h', sh, fun _ => e fun w => ?_⟩
    · rcases c with rfl | rfl | rfl <;> omega
    · have := hW b i w; omega
  · rw [own'] at ho
    rcases S.own b i ho with c | c
    · rw [own1] at c
      exact .inl c
    · exact .inr (by omega)
  · rw [Mem.stackSize_killStack]
    by_cases lt : b < m.size
    · rw [ite_eq_left lt, S.stack.2 b]
      unfold Mem.stackSize
      rw [h.old b lt]
    · rw [ite_eq_right lt, Mem.stackSize_of_ge (by omega)]
  · rintro ⟨o, ho, hl⟩
    obtain ⟨⟨x, hx, k⟩, -⟩ := ours b hb
    have ge : m.size ≤ b := by rcases hb with rfl | rfl | rfl <;> omega
    rw [get, hx, Option.map_some, ite_eq_left ⟨ge, k⟩] at ho
    cases ho
    cases hl

/-- What is alive when the function returns was alive before, and is not one of the three. -/
theorem Left.alive {L : Lib} {m m3 m' : Mem} (h : Left L m m3 m') {b : Nat} (a : Alive m' b) :
    ¬ Ours m b ∧ Alive m3 b := by
  have no : ¬ Ours m b := fun c => h.dead b c a
  refine ⟨no, ?_⟩
  obtain ⟨o, ho, hl⟩ := a
  exact ⟨o, (h.same b no).symm.trans ho, hl⟩

end Bzip2.Bridge.Fn.bzopen_or_bzdopen
