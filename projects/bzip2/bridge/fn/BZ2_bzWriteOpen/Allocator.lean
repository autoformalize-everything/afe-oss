import fn.BZ2_bzWriteOpen.Handle
import fn.BZ2_bzCompressInit.Default
import fn.default_bzfree.Spec

/-!
# `malloc` and `free`, and what the initializer does with them

`Heap` is all that is assumed of `malloc` and `free`. It is the contract of
`BZ2_bzBuffToBuffDecompress/Heap.lean` (a new block of the size asked for with no byte defined;
`free` of the base of a live block ends its lifetime and changes nothing else), but `malloc` may
also fail: `ok` says when. `heap_extAt`: the bridge's libc meets it with every placement.

`init_failed` and `init_opened` are the two outcomes of `BZ2_bzCompressInit` with null callbacks,
from its `Spec`, for every combination of failures.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzWriteOpen

open Bzip2.Bridge
open BZ2_bzCompressInit
open BZ2_bzDecompressInit (Address Region write Callbacks StreamPre)
open BZ2_compressBlock (Layout Rep Inv Apart)

/-- **The contract of `malloc` and `free`.** In the memory `m`, `malloc(n)` returns null and
changes nothing if `ok m n` is false, and else a new block of `n` undefined bytes at the address
`place m n`. -/
structure Heap (E : Env) (ok : Mem → Nat → Bool) (place : Mem → Nat → Option Nat) : Prop where
  malloc : ∀ (n : BitVec 64) (m : Mem),
    (E.call "malloc" [.int 64 (Bits.ofBitVec n)]).run m =
      if ok m n.toNat = true then
        .ok (.ptr (.mem m.size 0), m.push (heapObj n.toNat (place m n.toNat)))
      else .ok (.ptr .null, m)
  free : ∀ (m : Mem) (b : Nat) (o : Obj), m[b]? = some o → o.kind = .heap → o.live = true →
    (E.call "free" [.ptr (.mem b 0)]).run m = .ok (.void, m.set! b { o with live := false })

theorem kill_eq {m : Mem} {b : Nat} {o : Obj} (ho : m[b]? = some o) :
    kill ⟨b, 0⟩ m = m.set! b { o with live := false } := by
  have hlt := Stdio.lt_size ho
  have hget : m[b] = o := by simpa [hlt] using ho
  apply Array.ext
  · simp [kill]
  · intro i h1 h2
    simp only [kill, Array.set!, Array.getElem_modify,
      Array.getElem_setIfInBounds (show i < m.size by simpa [kill] using h2)]
    by_cases hi : b = i
    · subst hi; simp [hget]
    · simp [hi]

/-- With `default_bzfree`'s contract it is what the initializer's contract asks for. -/
theorem Heap.init {E : Env} {ok : Mem → Nat → Bool} {place : Mem → Nat → Option Nat}
    (h : Heap E ok place) (hf : Fn.default_bzfree.Spec E (E.call "default_bzfree")) :
    BZ2_bzCompressInit.Heap E ok place where
  malloc := h.malloc
  free q b m o hs ho hk hl := by
    rw [kill_eq ho]
    exact hf.2 q _ m _ hs (by simp) (usable_mem ho hl) (h.free m b o ho hk hl)

/-- **The bridge's `malloc` and `free` meet it**, wherever `malloc` places its blocks: it fails
exactly when the placement is not one C allows. -/
theorem heap_extAt {E : Env} {place : Placement} {base : Nat}
    {other : String → List Val → M Val}
    (hE : ∀ f args, f = "malloc" ∨ f = "free" →
      E.call f args = Libc.extAt place other f args base) :
    Heap E (fun m n => Placement.valid base m n (place m n)) fun m n => some (place m n) := by
  refine ⟨fun n m => ?_, fun m b o hb hk hl => ?_⟩
  · rw [hE _ _ (.inl rfl)]
    unfold Libc.extAt Libc.mallocAt
    simp only [Val.asInt, ↓reduceDIte, run_bind, run_pure,
      Bits.run_defd (a := Bits.ofBitVec _) _ _ rfl, Bits.ofBitVec_val, run_get]
    by_cases h : Placement.valid base m n.toNat (place m n.toNat) = true
    · simp only [h, ↓reduceIte]
      rfl
    · simp only [h]
      rfl
  · rw [hE _ _ (.inr rfl)]
    exact Fn.default_bzfree.libc_free_live other m b o hb hk hl

/-! ## New objects -/

/-- Every object from number `n` on is a heap block, and the live ones are in `own`. -/
structure Grows (n : Nat) (m : Mem) (own : List Nat) : Prop where
  size : n ≤ m.size
  new : ∀ b o, n ≤ b → m[b]? = some o → o.kind = .heap ∧ (o.live = true → b ∈ own)

theorem Grows.refl (m : Mem) : Grows m.size m [] where
  size := Nat.le_refl _
  new b o hb ho := absurd (Stdio.lt_size ho) (by omega)

theorem Grows.mono {n : Nat} {m : Mem} {own own' : List Nat} (h : Grows n m own)
    (hs : ∀ b ∈ own, b ∈ own') : Grows n m own' :=
  ⟨h.size, fun b o hb ho => ⟨(h.new b o hb ho).1, fun hl => hs b ((h.new b o hb ho).2 hl)⟩⟩

theorem Grows.write {n : Nat} {m : Mem} {own : List Nat} (h : Grows n m own) (a : Address)
    (i : Nat) (bs : List Byte) : Grows n (write m a i bs) own where
  size := by rw [size_write]; exact h.size
  new b o hb ho := by
    by_cases hab : a.block = b
    · subst hab
      cases hm : m[a.block]? with
      | none => simp [BZ2_bzDecompressInit.write, Array.getElem?_modify, hm] at ho
      | some x =>
        rw [get?_write_same hm] at ho
        cases ho
        exact h.new _ x hb hm
    · rw [get?_write_ne hab] at ho
      exact h.new b o hb ho

theorem Grows.push {n : Nat} {m : Mem} {own : List Nat} (h : Grows n m own) (k : Nat)
    (a : Option Nat) : Grows n (m.push (heapObj k a)) (m.size :: own) where
  size := by rw [Array.size_push]; exact Nat.le_succ_of_le h.size
  new b o hb ho := by
    rw [Array.getElem?_push] at ho
    split at ho
    · rename_i e
      cases ho
      exact ⟨rfl, fun _ => by simp [e]⟩
    · exact ⟨(h.new b o hb ho).1, fun hl => List.mem_cons_of_mem _ ((h.new b o hb ho).2 hl)⟩

/-- The block an allocation returned, if any. -/
def got (t : Option Address) : List Nat := t.elim [] fun p => [p.block]

theorem Grows.grab {ok : Mem → Nat → Bool} {place : Mem → Nat → Option Nat} {n : Nat} {m : Mem}
    {own : List Nat} (h : Grows n m own) (k : Nat) :
    Grows n (grab ok place m k).memory (got (grab ok place m k).target ++ own) := by
  unfold BZ2_bzCompressInit.grab
  split
  · exact h.push k _
  · exact h

/-- The end of a block. -/
theorem Grows.kill {n : Nat} {m : Mem} {own own' : List Nat} (h : Grows n m own)
    {p : BZ2_bzCompressEnd.Address} (hs : ∀ b ∈ own, b = p.block ∨ b ∈ own') :
    Grows n (kill p m) own' where
  size := by simpa [BZ2_bzCompressInit.kill] using h.size
  new b o hb ho := by
    by_cases hp : p.block = b
    · subst hp
      cases hm : m[p.block]? with
      | none => simp [BZ2_bzCompressInit.kill, Array.getElem?_modify, hm] at ho
      | some x =>
        simp only [BZ2_bzCompressInit.kill, Array.getElem?_modify, hm, ↓reduceIte, Option.map_some,
          Option.some.injEq] at ho
        subst ho
        exact ⟨(h.new _ x hb hm).1, fun hl => absurd hl (by simp)⟩
    · rw [kill_ne hp] at ho
      exact ⟨(h.new b o hb ho).1, fun hl =>
        (hs b ((h.new b o hb ho).2 hl)).resolve_left (Ne.symm hp)⟩

theorem Grows.release {n : Nat} {m : Mem} {own own' : List Nat} (h : Grows n m own)
    {o : Outcome} (hf : o.free = BZ2_bzCompressInit.kill) {t : Option Address}
    (hs : ∀ b ∈ own, b ∈ got t ∨ b ∈ own') : Grows n (o.release t m) own' := by
  cases t with
  | none => exact h.mono fun b hb => (hs b hb).resolve_left (by simp [got])
  | some p =>
    unfold Outcome.release
    rw [hf]
    exact h.kill fun b hb => (hs b hb).imp (by simp [got, owner]) id

/-! ## The initializer's four allocations -/

section init

variable {ok : Mem → Nat → Bool} {place : Mem → Nat → Option Nat} {level : BitVec 32} {m0 : Mem}
  {s : Address}

/-- The allocations change no object that was there. -/
theorem fresh_old {b : Nat} (hb : b < m0.size) :
    ((fresh ok place level m0 s).ftab.linked ⟨m0.size, 0⟩ 40)[b]? = m0[b]? := by
  have hd : (⟨m0.size, 0⟩ : Address).block ≠ b := by simp; omega
  set o := fresh ok place level m0 s with ho
  have g0 : o.state = grab ok place m0 55768 := rfl
  have g1 : o.arr1 =
      grab ok place (prepared o.state.memory s ⟨m0.size, 0⟩) (arr1Items level).toNat := rfl
  have g2 : o.arr2 = grab ok place (o.arr1.linked ⟨m0.size, 0⟩ 24) (arr2Items level).toNat := rfl
  have g3 : o.ftab = grab ok place (o.arr2.linked ⟨m0.size, 0⟩ 32) 262148 := rfl
  have z0 : m0.size ≤ o.state.memory.size := by rw [g0]; exact grab_size _ _
  have z1 : m0.size ≤ o.arr1.memory.size := by
    rw [g1]; exact Nat.le_trans (by rw [size_prepared]; exact z0) (grab_size _ _)
  have z2 : m0.size ≤ o.arr2.memory.size := by
    rw [g2]
    exact Nat.le_trans (by unfold Allocation.linked; rw [size_write]; exact z1) (grab_size _ _)
  have old0 : o.state.memory[b]? = m0[b]? := by rw [g0]; exact grab_old hb
  have old1 : o.arr1.memory[b]? = m0[b]? := by
    rw [g1, grab_old (by rw [size_prepared]; omega)]
    unfold prepared
    simp only [get?_write_ne hd, old0]
  have old2 : o.arr2.memory[b]? = m0[b]? := by
    rw [g2, grab_old (by unfold Allocation.linked; rw [size_write]; omega)]
    unfold Allocation.linked
    rw [get?_write_ne hd, old1]
  unfold Allocation.linked
  rw [get?_write_ne hd, g3, grab_old (by unfold Allocation.linked; rw [size_write]; omega)]
  unfold Allocation.linked
  rw [get?_write_ne hd, old2]

/-- The blocks they return are the only live new objects. -/
theorem fresh_grows {n : Nat} {own : List Nat} (h : Grows n m0 own)
    (hd : (fresh ok place level m0 s).state.target = some ⟨m0.size, 0⟩) :
    let o := fresh ok place level m0 s
    Grows n (o.ftab.linked ⟨m0.size, 0⟩ 40)
      (got o.ftab.target ++ (got o.arr2.target ++ (got o.arr1.target ++ (m0.size :: own)))) := by
  have h0 := h.grab (ok := ok) (place := place) 55768
  have e : got (grab ok place m0 55768).target = [m0.size] := by
    change got (fresh ok place level m0 s).state.target = _
    rw [hd]; rfl
  rw [e] at h0
  exact ((((h0.write _ _ _ |>.write _ _ _ |>.write _ _ _ |>.write _ _ _).grab _).write _ _ _
    |>.grab _).write _ _ _ |>.grab _).write _ _ _

/-- A free leaves the older objects. -/
theorem release_old {o : Outcome} (hf : o.free = BZ2_bzCompressInit.kill) {t : Option Address}
    {m : Mem} {b : Nat} (hb : ∀ p, t = some p → p.block ≠ b) : (o.release t m)[b]? = m[b]? := by
  cases t with
  | none => rfl
  | some p => unfold Outcome.release; rw [hf]; exact kill_ne (hb p rfl)

theorem fresh_target {p : Address} :
    let o := fresh ok place level m0 s
    (o.arr1.target = some p → m0.size ≤ p.block) ∧ (o.arr2.target = some p → m0.size ≤ p.block) ∧
      (o.ftab.target = some p → m0.size ≤ p.block) := by
  intro o
  have g1 : o.arr1 =
      grab ok place (prepared o.state.memory s ⟨m0.size, 0⟩) (arr1Items level).toNat := rfl
  have g2 : o.arr2 = grab ok place (o.arr1.linked ⟨m0.size, 0⟩ 24) (arr2Items level).toNat := rfl
  have g3 : o.ftab = grab ok place (o.arr2.linked ⟨m0.size, 0⟩ 32) 262148 := rfl
  have z0 : m0.size ≤ o.state.memory.size := grab_size _ _
  have z1 : m0.size ≤ o.arr1.memory.size := by
    rw [g1]; exact Nat.le_trans (by rw [size_prepared]; exact z0) (grab_size _ _)
  have z2 : m0.size ≤ o.arr2.memory.size := by
    rw [g2]
    exact Nat.le_trans (by unfold Allocation.linked; rw [size_write]; exact z1) (grab_size _ _)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [g1] at h
    rw [(grab_target h).1, size_prepared]
    exact z0
  · rw [g2] at h
    rw [(grab_target h).1]
    unfold Allocation.linked
    rw [size_write]
    exact z1
  · rw [g3] at h
    rw [(grab_target h).1]
    unfold Allocation.linked
    rw [size_write]
    exact z2

/-- **After a failure** nothing the initializer allocated is live, and it changed no older
object. -/
theorem freed_state {n : Nat} {own : List Nat} (h : Grows n m0 own) (v : BitVec 32) :
    let o := fresh ok place level m0 s
    Grows n (o.memory s v none) own ∧ ∀ b < m0.size, (o.memory s v none)[b]? = m0[b]? := by
  intro o
  have hf : o.free = BZ2_bzCompressInit.kill := rfl
  cases hd : o.state.target with
  | none =>
    rw [mem_none hd]
    have h0 := h.grab (ok := ok) (place := place) 55768
    change Grows n o.state.memory (got o.state.target ++ own) at h0
    rw [hd] at h0
    exact ⟨h0, fun b hb => grab_old hb⟩
  | some d =>
    obtain ⟨rfl, -⟩ := grab_target hd
    rw [mem_freed hd]
    have g := fresh_grows (level := level) (s := s) h hd
    obtain ⟨t1, t2, t3⟩ : _ ∧ _ ∧ _ := ⟨fun p => (fresh_target (ok := ok) (place := place)
      (level := level) (m0 := m0) (s := s) (p := p)).1, fun p => (fresh_target (ok := ok)
      (place := place) (level := level) (m0 := m0) (s := s) (p := p)).2.1, fun p =>
      (fresh_target (ok := ok) (place := place) (level := level) (m0 := m0) (s := s) (p := p)).2.2⟩
    constructor
    · unfold Outcome.freed Outcome.freed3 Outcome.freed2 Outcome.freed1
      refine Grows.release (own := m0.size :: own) (Grows.release
        (own := got o.ftab.target ++ (m0.size :: own)) (Grows.release
        (own := got o.arr2.target ++ (got o.ftab.target ++ (m0.size :: own))) (Grows.release g hf
          ?_) hf ?_) hf ?_) hf ?_
      all_goals
        intro b hb
        simp only [List.mem_append, List.mem_cons, got, Option.elim, List.not_mem_nil,
          or_false] at hb ⊢
        tauto
    · intro b hb
      unfold Outcome.freed Outcome.freed3 Outcome.freed2 Outcome.freed1
      rw [release_old hf (by rintro p ⟨⟩; simp; omega),
        release_old hf (fun p hp => by have := t3 p hp; omega),
        release_old hf (fun p hp => by have := t2 p hp; omega),
        release_old hf (fun p hp => by have := t1 p hp; omega)]
      exact fresh_old hb

end init

end Bzip2.Bridge.Fn.BZ2_bzWriteOpen
