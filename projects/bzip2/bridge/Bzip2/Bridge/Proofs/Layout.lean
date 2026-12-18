import Bzip2.Bridge.Semantics
import Mathlib.Tactic

/-!
# The layout: addresses, and placements that reuse freed memory

`Semantics.lean` gives every object an address (`Env.addr`): the one its allocator recorded in it
(`Obj.addr`, set by `Libc.mallocAt`), or else the first free address above the objects before it.
This file proves what the documentation of the layout claims:

* the address of an object that carries one is that one, and of one that carries none, the top of
  the objects before it (`Env.addr_recorded`, `Env.addr_positional`);
* on a memory in which no object carries an address, it is the layout the semantics had before
  (`Env.addr_bump`), so a statement about such a memory, `ptrtoint`'s or a difference of two
  addresses, is the one it was;
* the two placements `Placement.fresh` and `Placement.reuse` meet everything C guarantees about the
  address of a new object among the live ones (`Placement.Ok`), so a theorem that quantifies over
  the placements that meet it covers both (`fresh_ok`, `reuse_ok`);
* the guarantees say nothing of dead objects, and `reuse` uses that: it gives a new object a dead
  object's address (`reuse_takes_dead_address`). Nothing in `Placement.Ok` forbids it;
* `reuse` is the default placement of stack objects (`Env.stackPlace`), and it gives every stack
  allocation within `E.stack` a legal address under `Placement.Room`, however the heap is
  laid out (`Placement.StackOk`, `reuse_stackOk`, `Env.stackOk_default`).
-/

namespace Bzip2.Bridge

/-! ## The address of an object -/

theorem Env.addr_recorded {E : Env} {m : Mem} {b : Nat} {o : Obj} {a : Nat}
    (h : m[b]? = some o) (ha : o.addr = some a) : E.addr m b = a := by
  simp [Env.addr, Mem.addrOf, h, ha]

theorem Env.addr_positional {E : Env} {m : Mem} {b : Nat} {o : Obj}
    (h : m[b]? = some o) (ha : o.addr = none) : E.addr m b = Mem.top E.addrBase m b := by
  simp [Env.addr, Mem.addrOf, h, ha]

/-- The bump layout the semantics had before objects could carry an address: each object follows
the ones before it, each reserving `16 * (size / 16 + 1)` bytes, dead ones included. -/
def bumpAddr (base : Nat) (m : Mem) (b : Nat) : Nat :=
  m.foldl (fun a obj => a + 16 * (obj.bytes.size / 16 + 1)) (Mem.first base) 0 b

theorem Mem.first_dvd (base : Nat) : 16 ∣ Mem.first base := Dvd.intro _ rfl

theorem Mem.past_eq {a : Nat} (n : Nat) (h : 16 ∣ a) : Mem.past a n = a + 16 * (n / 16 + 1) := by
  obtain ⟨c, rfl⟩ := h
  unfold Mem.past
  omega

theorem Mem.top_dvd (base : Nat) (m : Mem) : ∀ k, 16 ∣ Mem.top base m k
  | 0 => Mem.first_dvd base
  | k + 1 => by
    have ih := Mem.top_dvd base m k
    simp only [Mem.top]
    cases m[k]? with
    | none => exact ih
    | some o =>
      show 16 ∣ max _ _
      rcases le_total (Mem.top base m k) (Mem.past (o.addr.getD (Mem.top base m k))
        o.bytes.size) with h | h
      · rw [max_eq_right h]; exact Dvd.intro _ rfl
      · rw [max_eq_left h]; exact ih

theorem bumpAddr_eq (base : Nat) (m : Mem) (b : Nat) :
    bumpAddr base m b =
      (m.extract 0 b).foldl (fun a obj => a + 16 * (obj.bytes.size / 16 + 1)) (Mem.first base) := by
  unfold bumpAddr
  exact Array.foldl_eq_foldl_extract

theorem bumpAddr_zero (base : Nat) (m : Mem) : bumpAddr base m 0 = Mem.first base := by
  rw [bumpAddr_eq]
  simp

theorem bumpAddr_succ {base : Nat} {m : Mem} {k : Nat} (h : k < m.size) :
    bumpAddr base m (k + 1) = bumpAddr base m k + 16 * (m[k].bytes.size / 16 + 1) := by
  rw [bumpAddr_eq, bumpAddr_eq, Array.extract_succ_right (by omega) h, Array.foldl_push]

/-- On a memory in which no object carries an address, the first free address above the first `k`
objects is the bump layout of before. -/
theorem Mem.top_bump (base : Nat) (m : Mem)
    (hm : ∀ (b : Nat) (o : Obj), m[b]? = some o → o.addr = none) :
    ∀ k, k ≤ m.size → Mem.top base m k = bumpAddr base m k := by
  intro k
  induction k with
  | zero => intro _; simp [Mem.top, bumpAddr_zero]
  | succ k ih =>
    intro hk
    have hlt : k < m.size := hk
    have ihk := ih (Nat.le_of_lt hlt)
    have ho : m[k]? = some m[k] := by simp [hlt]
    have hao := hm k _ ho
    have hdv := Mem.top_dvd base m k
    simp only [Mem.top, ho, hao, Option.getD_none]
    rw [Mem.past_eq _ hdv, max_eq_right (by omega), bumpAddr_succ hlt, ihk]

/-- On positional memory, the address of an object follows the bump layout: the first address,
plus `16 * (size / 16 + 1)` for each
object before it, dead ones included. -/
theorem Env.addr_bump (E : Env) (m : Mem)
    (hm : ∀ (b : Nat) (o : Obj), m[b]? = some o → o.addr = none) (b : Nat)
    (hb : b < m.size) : E.addr m b = bumpAddr E.addrBase m b := by
  have ho : m[b]? = some m[b] := by simp [hb]
  rw [Env.addr_positional ho (hm b _ ho)]
  exact Mem.top_bump E.addrBase m hm b (Nat.le_of_lt hb)

/-! ## The two placements meet what C guarantees among the live objects -/

theorem Mem.first_ge (base : Nat) : 16 ≤ Mem.first base := by
  unfold Mem.first; omega

theorem Mem.first_lt (base : Nat) (h : base < 2 ^ 62) : Mem.first base < 2 ^ 62 + 16 := by
  unfold Mem.first; omega

theorem Mem.past_gt (a n : Nat) : a + n < Mem.past a n := by
  unfold Mem.past; omega

theorem Mem.past_le (a n : Nat) : Mem.past a n ≤ a + n + 16 := by
  unfold Mem.past; omega

theorem Mem.first_le_top (base : Nat) (m : Mem) : ∀ k, Mem.first base ≤ Mem.top base m k
  | 0 => le_refl _
  | k + 1 => by
    have ih := Mem.first_le_top base m k
    simp only [Mem.top]
    cases m[k]? with
    | none => exact ih
    | some o => exact le_trans ih (le_max_left _ _)

theorem Mem.top_le_succ (base : Nat) (m : Mem) (k : Nat) :
    Mem.top base m k ≤ Mem.top base m (k + 1) := by
  simp only [Mem.top]
  cases m[k]? with
  | none => exact le_refl _
  | some o => exact le_max_left _ _

theorem Mem.top_mono (base : Nat) (m : Mem) {j k : Nat} (h : j ≤ k) :
    Mem.top base m j ≤ Mem.top base m k := by
  induction k, h using Nat.le_induction with
  | base => exact le_refl _
  | succ k _ ih => exact le_trans ih (Mem.top_le_succ base m k)

/-- The end of an object, rounded up, is below the top above it. -/
theorem Mem.past_le_top {base : Nat} {m : Mem} {k : Nat} {o : Obj} (h : m[k]? = some o) :
    Mem.past (Mem.addrOf base m k) o.bytes.size ≤ Mem.top base m (k + 1) := by
  simp only [Mem.top, Mem.addrOf, h]
  exact le_max_right _ _

/-- Every top is below `2 ^ 62 + 16` while every object ends below `2 ^ 62`. -/
theorem Mem.top_lt (base : Nat) (m : Mem) (hb : base < 2 ^ 62)
    (hroom : ∀ (b : Nat) (o : Obj), m[b]? = some o →
      Mem.addrOf base m b + o.bytes.size < 2 ^ 62) :
    ∀ k, Mem.top base m k < 2 ^ 62 + 16
  | 0 => by simpa [Mem.top] using Mem.first_lt base hb
  | k + 1 => by
    have ih := Mem.top_lt base m hb hroom k
    simp only [Mem.top]
    cases hk : m[k]? with
    | none => exact ih
    | some o =>
      have h1 := hroom k o hk
      have h2 := Mem.past_le (Mem.addrOf base m k) o.bytes.size
      simp only [Mem.addrOf, hk] at h1 h2
      exact max_lt ih (by omega)

theorem Mem.mem_lt_size {m : Mem} {b : Nat} {o : Obj} (h : m[b]? = some o) : b < m.size :=
  (Array.getElem?_eq_some_iff.mp h).1

/-- The allocation check enforces all guarantees, even outside `Placement.Room`. -/
theorem Placement.valid_iff (E : Env) (m : Mem) (n a : Nat) :
    Placement.valid E.addrBase m n a = true ↔ Placement.Guarantee E m n a := by
  simp only [Placement.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨⟨hn, ha⟩, hf⟩, hall⟩
    refine ⟨hn, ha, hf, fun b o h ho => ?_⟩
    simpa [h, ho, Env.addr] using hall b (Mem.mem_lt_size h)
  · rintro ⟨hn, ha, hf, hall⟩
    refine ⟨⟨⟨hn, ha⟩, hf⟩, fun b _ => ?_⟩
    cases h : m[b]? with
    | none => rfl
    | some o =>
      by_cases ho : o.live
      · simpa [h, ho, Env.addr] using hall b o h ho
      · simp [ho]

/-- **The bump placement meets what C guarantees.** `Placement.fresh` puts a new object above
every object so far, so above every live one. -/
theorem Placement.fresh_ok (E : Env) : Placement.Ok E (Placement.fresh E.addrBase) := by
  intro m n ⟨hb, hn, hroom⟩
  have hlt := Mem.top_lt E.addrBase m hb hroom m.size
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := Mem.first_le_top E.addrBase m m.size
    have := Mem.first_ge E.addrBase
    simp only [Placement.fresh]; omega
  · exact Mem.top_dvd E.addrBase m m.size |> fun h => by
      simpa [Placement.fresh] using Nat.mod_eq_zero_of_dvd h
  · simp only [Placement.fresh]; omega
  · intro b obj hobj _
    right
    have hbs := Mem.mem_lt_size hobj
    have h1 := Mem.past_gt (E.addr m b) obj.bytes.size
    have h2 : Mem.past (Mem.addrOf E.addrBase m b) obj.bytes.size ≤ Mem.top E.addrBase m (b + 1) :=
      Mem.past_le_top hobj
    have h3 := Mem.top_mono E.addrBase m (j := b + 1) (k := m.size) hbs
    simp only [Placement.fresh]
    simp only [Env.addr] at h1 ⊢
    omega

theorem list_foldl_inv {α : Type} (g : Nat → α → Nat) (P : Nat → Prop) :
    ∀ (l : List α) (t : Nat), P t → (∀ t x, x ∈ l → P t → P (g t x)) → P (l.foldl g t)
  | [], _, h0, _ => h0
  | x :: xs, t, h0, hs =>
    list_foldl_inv g P xs (g t x) (hs t x (by simp) h0)
      (fun t' y hy => hs t' y (List.mem_cons_of_mem x hy))

theorem list_foldl_ge {α : Type} (g : Nat → α → Nat) (hmono : ∀ t x, t ≤ g t x) :
    ∀ (l : List α) (t : Nat), t ≤ l.foldl g t
  | [], _ => le_refl _
  | x :: xs, t => le_trans (hmono t x) (list_foldl_ge g hmono xs (g t x))

theorem list_foldl_ge_elem {α : Type} (g : Nat → α → Nat) (hmono : ∀ t x, t ≤ g t x)
    (c : Nat) (x : α) (hx : ∀ t, c ≤ g t x) :
    ∀ (l : List α) (t : Nat), x ∈ l → c ≤ l.foldl g t
  | [], _, h => absurd h (by simp)
  | y :: ys, t, h => by
    rcases List.mem_cons.mp h with rfl | hy
    · exact le_trans (hx t) (list_foldl_ge g hmono ys _)
    · exact list_foldl_ge_elem g hmono c x hx ys (g t y) hy

/-- The step of the fold that `Placement.reuse` is: a live object raises the address to above its
end, a dead one leaves it. -/
def reuseStep (base : Nat) (m : Mem) (t b : Nat) : Nat :=
  match m[b]? with
  | some o => if o.live then max t (Mem.past (Mem.addrOf base m b) o.bytes.size) else t
  | none => t

theorem Placement.reuse_eq (base : Nat) (m : Mem) (n : Nat) :
    Placement.reuse base m n = (List.range m.size).foldl (reuseStep base m) (Mem.first base) := rfl

theorem reuseStep_ge (base : Nat) (m : Mem) (t b : Nat) : t ≤ reuseStep base m t b := by
  unfold reuseStep
  cases m[b]? with
  | none => exact le_refl _
  | some o =>
    by_cases h : o.live
    · simp [h]
    · simp [h]

theorem reuseStep_live {base : Nat} {m : Mem} {b : Nat} {o : Obj} (h : m[b]? = some o)
    (hl : o.live = true) (t : Nat) :
    Mem.past (Mem.addrOf base m b) o.bytes.size ≤ reuseStep base m t b := by
  unfold reuseStep
  simp [h, hl]

theorem Placement.reuse_ge_first (base : Nat) (m : Mem) (n : Nat) :
    Mem.first base ≤ Placement.reuse base m n := by
  rw [Placement.reuse_eq]
  exact list_foldl_ge _ (reuseStep_ge base m) _ _

theorem Placement.reuse_dvd (base : Nat) (m : Mem) (n : Nat) : 16 ∣ Placement.reuse base m n := by
  rw [Placement.reuse_eq]
  refine list_foldl_inv _ (fun t => 16 ∣ t) _ _ (Mem.first_dvd base) ?_
  intro t b _ ht
  unfold reuseStep
  cases hb : m[b]? with
  | none => simpa using ht
  | some o =>
    by_cases hl : o.live
    · simp only [hl, ite_true]
      rcases le_total t (Mem.past (Mem.addrOf base m b) o.bytes.size) with h | h
      · rw [max_eq_right h]; exact Dvd.intro _ rfl
      · rw [max_eq_left h]; exact ht
    · simpa [hl] using ht

theorem Placement.reuse_above_live {base : Nat} {m : Mem} {b : Nat} {o : Obj} (n : Nat)
    (h : m[b]? = some o) (hl : o.live = true) :
    Mem.past (Mem.addrOf base m b) o.bytes.size ≤ Placement.reuse base m n := by
  rw [Placement.reuse_eq]
  refine list_foldl_ge_elem _ (reuseStep_ge base m) _ b (reuseStep_live h hl) _ _ ?_
  simpa using Mem.mem_lt_size h

theorem Placement.reuse_lt (base : Nat) (m : Mem) (n : Nat) (hb : base < 2 ^ 62)
    (hroom : ∀ (b : Nat) (o : Obj), m[b]? = some o →
      Mem.addrOf base m b + o.bytes.size < 2 ^ 62) : Placement.reuse base m n < 2 ^ 62 + 16 := by
  rw [Placement.reuse_eq]
  refine list_foldl_inv _ (fun t => t < 2 ^ 62 + 16) _ _ (Mem.first_lt base hb) ?_
  intro t b _ ht
  unfold reuseStep
  cases hk : m[b]? with
  | none => simpa using ht
  | some o =>
    by_cases hl : o.live
    · simp only [hl, ite_true]
      have h1 := hroom b o hk
      have h2 := Mem.past_le (Mem.addrOf base m b) o.bytes.size
      exact max_lt ht (by omega)
    · simpa [hl] using ht

/-- **The placement that reuses freed memory meets what C guarantees.** `Placement.reuse` puts a new
object above the live objects only: it may take the address of a dead one, and nothing in
`Placement.Ok` rules that out. -/
theorem Placement.reuse_ok (E : Env) : Placement.Ok E (Placement.reuse E.addrBase) := by
  intro m n ⟨hb, hn, hroom⟩
  have hlt := Placement.reuse_lt E.addrBase m n hb hroom
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := Placement.reuse_ge_first E.addrBase m n
    have := Mem.first_ge E.addrBase
    omega
  · exact Nat.mod_eq_zero_of_dvd (Placement.reuse_dvd E.addrBase m n)
  · omega
  · intro b obj hobj hl
    right
    have h1 := Mem.past_gt (E.addr m b) obj.bytes.size
    have h2 := Placement.reuse_above_live (base := E.addrBase) n hobj hl
    simp only [Env.addr] at h1 ⊢
    omega

/-- **Reuse is possible under a placement that meets everything C guarantees.** In a memory whose
only object is a dead block recorded at the first address, `Placement.reuse` gives the next block
that same address, whatever its size: the new object has the address of a dead one. -/
theorem reuse_takes_dead_address (E : Env) (n size : Nat) :
    let m : Mem := #[{ bytes := Array.replicate size .undef, kind := .heap, live := false,
                       addr := some (Mem.first E.addrBase) }]
    Placement.Ok E (Placement.reuse E.addrBase) ∧
      Placement.reuse E.addrBase m n = E.addr m 0 ∧ (m[0]?.map Obj.live) = some false := by
  refine ⟨Placement.reuse_ok E, ?_, rfl⟩
  simp [Placement.reuse_eq, reuseStep, Env.addr, Mem.addrOf]

/-- **A stack object gets a legal address whatever the heap holds.** `Placement.reuse`, the default
placement of `alloca` (`Env.stackPlace`), puts a new object above every live one, wherever they lie
(a heap's blocks included, whatever placement chose their addresses), so it meets what C
guarantees (`Placement.StackOk`) while the memory has room. -/
theorem Placement.reuse_stackOk (E : Env) : Placement.StackOk E (Placement.reuse E.addrBase) :=
  fun m n _ hr => Placement.reuse_ok E m n hr

/-- An `Env` that has not changed the default placement of its stack objects (`Env.stackPlace`)
meets `Placement.StackOk`. -/
theorem Env.stackOk_default (E : Env) (h : E.stackPlace = Placement.reuse E.addrBase) :
    Placement.StackOk E E.stackPlace := by
  rw [h]
  exact Placement.reuse_stackOk E

end Bzip2.Bridge
