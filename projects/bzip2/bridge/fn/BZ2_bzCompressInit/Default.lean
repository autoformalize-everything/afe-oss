import fn.BZ2_bzCompressInit.Proof
import fn.default_bzfree.Proof

/-!
# The contract under the default callbacks

The library's own callers pass null callbacks and a null opaque pointer (`bzlib.c:946-948`,
`bzlib.c:1270-1272`), so Init installs `default_bzalloc` and `default_bzfree`. This module shows
that `Outcome.Calls` and `Outcome.Frees` then hold for any `malloc` that returns null or a new
block, in every memory and whichever of the calls fail, so the premises of
`BZ2_bzCompressInit_returns` can be met on every path. `default_follows` is the further premise of
`BZ2_bzCompressInit_refines`, and `default_opens` ends with `Opened`.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzCompressInit

open Bzip2.Bridge
open Bzip2.Oracle.Stream (Alloc Status)
open Bzip2.Oracle.Stream.Compress (State init)
open BZ2_bzDecompressInit (Address Region readPtr write Callbacks StreamPre)
open BZ2_compressBlock (Layout Rep Inv Apart)

/-- A block `malloc` returns, at the address `a`. -/
def heapObj (n : Nat) (a : Option Nat) : Obj :=
  { bytes := Array.replicate n .undef, kind := .heap, addr := a }

/-- What `free` does to a block. -/
def kill (p : BZ2_bzCompressEnd.Address) (m : Mem) : Mem :=
  m.modify p.block fun o => { o with live := false }

/-- `malloc` returns null or a new block of the size asked for, as `ok` decides, and
`default_bzfree` ends the lifetime of a live block. -/
structure Heap (E : Env) (ok : Mem → Nat → Bool) (place : Mem → Nat → Option Nat) : Prop where
  malloc : ∀ (n : BitVec 64) (m : Mem),
    (E.call "malloc" [.int 64 (Bits.ofBitVec n)]).run m =
      if ok m n.toNat = true then
        .ok (.ptr (.mem m.size 0), m.push (heapObj n.toNat (place m n.toNat)))
      else .ok (.ptr .null, m)
  free : ∀ (q : Ptr) (b : Nat) (m : Mem) (o : Obj), StackRoom E m 0 → m[b]? = some o →
    o.kind = .heap → o.live = true →
    (E.call "default_bzfree" [.ptr q, .ptr (.mem b 0)]).run m = .ok (.void, kill ⟨b, 0⟩ m)

/-- The lifted `default_bzfree` meets `Heap.free` when `free` is `Libc`'s. -/
theorem default_free (E : Env) (hf : ∀ (b : Nat) (m : Mem) (o : Obj), m[b]? = some o →
      o.kind = .heap → o.live = true → (E.call "free" [.ptr (.mem b 0)]).run m =
        .ok (.void, m.set! b { o with live := false }))
    (q : Ptr) (b : Nat) (m : Mem) (o : Obj) (hs : StackRoom E m 0) (ho : m[b]? = some o)
    (hk : o.kind = .heap) (hl : o.live = true) (fuel : Nat) :
    (Fn.default_bzfree.entry E (fuel + 3) [.ptr q, .ptr (.mem b 0)]).run m =
      .ok (.void, kill ⟨b, 0⟩ m) := by
  have h := Fn.default_bzfree.default_bzfree_heap E m q b o hs ho hk hl (hf b m o ho hk hl) fuel
  simp only [Fn.default_bzfree.entry, run_bind, Val.run_asPtr, h, run_pure]
  congr 2
  have hlt := bsW.lt_size_of_get? ho
  have hget : m[b] = o := by simpa [hlt] using ho
  apply Array.ext
  · simp [kill]
  · intro i h1 h2
    simp only [kill, Array.set!, Array.getElem_modify,
      Array.getElem_setIfInBounds (show i < m.size by simpa [kill] using h2)]
    by_cases hi : b = i
    · subst hi; simp [hget]
    · simp [hi]

/-! ## Memories that agree on an object -/

theorem stream_same {m m' : Mem} {s : Address} {c : Callbacks} (h : StreamPre m s c)
    (hc : c.context = .null) (he : m'[s.block]? = m[s.block]?) : StreamPre m' s c where
  region := ⟨h.region.1, by rw [he]; exact h.region.2⟩
  alloc := by have := h.alloc; unfold readPtr at this ⊢; rw [he]; exact this
  free := by have := h.free; unfold readPtr at this ⊢; rw [he]; exact this
  context := by have := h.context; unfold readPtr at this ⊢; rw [he]; exact this
  contextUsable := by rw [hc]; exact usable_null _

theorem slots_same {m m' : Mem} {s d : Address} {a1 a2 a3 : Ptr} (h : Slots m s d a1 a2 a3)
    (he : m'[d.block]? = m[d.block]?) : Slots m' s d a1 a2 a3 where
  region := ⟨h.region.1, by rw [he]; exact h.region.2⟩
  back := by have := h.back; unfold readPtr at this ⊢; rw [he]; exact this
  arr1 := by have := h.arr1; unfold readPtr at this ⊢; rw [he]; exact this
  arr2 := by have := h.arr2; unfold readPtr at this ⊢; rw [he]; exact this
  ftab := by have := h.ftab; unfold readPtr at this ⊢; rw [he]; exact this

theorem size_write (m : Mem) (a : Address) (i : Nat) (bs : List Byte) :
    (write m a i bs).size = m.size := by simp [write]

theorem size_prepared (m : Mem) (s d : Address) : (prepared m s d).size = m.size := by
  simp [prepared, size_write]

theorem size_installed (m : Mem) (s : Address) (c : Callbacks) :
    (c.installed m s).size = m.size := by
  unfold Callbacks.installed Callbacks.withAlloc
  dsimp only
  split <;> split <;> simp [size_write]

/-! ## The allocations -/

section heap
variable {E : Env} {ok : Mem → Nat → Bool} {place : Mem → Nat → Option Nat}

/-- `malloc(n)` in `m`. -/
def grab (ok : Mem → Nat → Bool) (place : Mem → Nat → Option Nat) (m : Mem) (n : Nat) :
    Allocation :=
  if ok m n = true then ⟨m.push (heapObj n (place m n)), some ⟨m.size, 0⟩⟩ else ⟨m, none⟩

theorem grab_target {m : Mem} {n : Nat} {p : Address} (h : (grab ok place m n).target = some p) :
    p = ⟨m.size, 0⟩ ∧ (grab ok place m n).memory = m.push (heapObj n (place m n)) := by
  unfold grab at h ⊢
  split at h
  · rename_i hk
    rw [ite_pos hk]
    exact ⟨(Option.some.inj h).symm, rfl⟩
  · cases h

theorem grab_old {m : Mem} {n b : Nat} (h : b < m.size) :
    (grab ok place m n).memory[b]? = m[b]? := by
  unfold grab
  split
  · simp [Array.getElem?_push, Nat.ne_of_lt h]
  · rfl

theorem grab_size (m : Mem) (n : Nat) : m.size ≤ (grab ok place m n).memory.size := by
  unfold grab
  split <;> simp

/-- Every address handed out is in an object the memory has. -/
def Below (l : Ledger) (m : Mem) : Prop := ∀ q ∈ l.owned, q.block < m.size

theorem below_grab {l : Ledger} {m : Mem} (h : Below l m) (n : Nat) :
    Below (l.next (grab ok place m n).target) (grab ok place m n).memory := by
  unfold grab
  split
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · simp [owner]
    · have := h q hq
      simp only [Array.size_push]
      omega
  · exact h

theorem grab_attempt (hh : Heap E ok place) {c : Callbacks} (ha : c.alloc = none)
    {items : BitVec 32} (hi : items.toNat < 2 ^ 31) {l : Ledger} {m : Mem} (hb : Below l m) :
    Attempt E c items l m (grab ok place m items.toNat) := by
  have hn : (Fn.default_bzalloc.bytes items 1).toNat = items.toNat := by
    unfold Fn.default_bzalloc.bytes
    rw [show (1 : BitVec 32).toInt = 1 by decide, Int.mul_one,
      BitVec.toInt_eq_toNat_of_lt (by omega)]
    simp only [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    omega
  refine ⟨?_, ?_, ?_⟩
  · have name : c.allocName = "default_bzalloc" := by simp [Callbacks.allocName, ha]
    refine ⟨Or.inl name, ?_⟩
    rw [ite_pos name]
    unfold Fn.default_bzalloc.Malloc
    rw [hh.malloc, hn]
    unfold grab
    split <;> rfl
  · unfold grab
    split
    · refine ⟨by simp, fun b => ?_⟩
      rw [Mem.stackSize_push]
      split
      · rename_i e
        subst e
        rw [ite_neg (by simp [heapObj]), Mem.stackSize_of_ge (Nat.le_refl _)]
      · rfl
    · exact Mem.Same.refl m
  · intro p hp hq
    obtain ⟨rfl, -⟩ := grab_target hp
    exact Nat.lt_irrefl _ (hb _ hq)

theorem grab_isSome (m : Mem) (n : Nat) : (grab ok place m n).target.isSome = ok m n := by
  unfold grab
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h]

theorem grab_space {m : Mem} {n : Nat} {p : Address} (h : (grab ok place m n).target = some p) :
    Space (grab ok place m n).memory p n := by
  obtain ⟨rfl, hm⟩ := grab_target h
  rw [hm]
  exact ⟨heapObj n (place m n), by simp, rfl, rfl, rfl, by simp [heapObj, owner]⟩

/-- A live heap block at offset 0, which `free` accepts. -/
def Block (m : Mem) (p : Address) : Prop :=
  p.offset = 0 ∧ ∃ o, m[p.block]? = some o ∧ o.kind = .heap ∧ o.live = true

theorem grab_block {m : Mem} {n : Nat} {p : Address} (h : (grab ok place m n).target = some p) :
    Block (grab ok place m n).memory p := by
  obtain ⟨rfl, hm⟩ := grab_target h
  rw [hm]
  exact ⟨rfl, heapObj n (place m n), by simp, rfl, rfl⟩

theorem block_same {m m' : Mem} {p : Address} (h : Block m p)
    (he : m'[p.block]? = m[p.block]?) : Block m' p := ⟨h.1, by rw [he]; exact h.2⟩

theorem block_write {m : Mem} {p : Address} (h : Block m p) (a : Address) (i : Nat)
    (bs : List Byte) : Block (write m a i bs) p := by
  obtain ⟨h0, o, ho, hk, hl⟩ := h
  by_cases hb : a.block = p.block
  · have hw := get?_write_same (a := a) (hb ▸ ho) i bs
    rw [hb] at hw
    exact ⟨h0, _, hw, hk, hl⟩
  · exact ⟨h0, o, (get?_write_ne hb _ _).trans ho, hk, hl⟩

theorem space_same {m m' : Mem} {p : Address} {n : Nat} (h : Space m p n)
    (he : m'[p.block]? = m[p.block]?) : Space m' p n := by
  unfold Space at h ⊢
  rw [he]
  exact h

theorem kill_ne {m : Mem} {p : BZ2_bzCompressEnd.Address} {b : Nat} (h : p.block ≠ b) :
    (kill p m)[b]? = m[b]? := by simp [kill, Array.getElem?_modify, h]

/-! ## The outcome of the four calls -/

/-- What Init obtains from this `malloc`, from the memory `m0` with the callbacks installed. The
state, if there is one, is the block after the last object of `m0`. -/
def fresh (ok : Mem → Nat → Bool) (place : Mem → Nat → Option Nat) (level : BitVec 32) (m0 : Mem)
    (s : Address) : Outcome :=
  let d : Address := ⟨m0.size, 0⟩
  let state := grab ok place m0 55768
  let arr1 := grab ok place (prepared state.memory s d) (arr1Items level).toNat
  let arr2 := grab ok place (arr1.linked d 24) (arr2Items level).toNat
  { state, arr1, arr2, ftab := grab ok place (arr2.linked d 32) 262148, free := kill }

/-- The failures `malloc` makes are the ones the Oracle's allocator has pending. -/
structure Agrees (ok : Mem → Nat → Bool) (place : Mem → Nat → Option Nat) (level : BitVec 32)
    (m0 : Mem) (s : Address) (l : Ledger) : Prop where
  state : ok m0 55768 = l.view.take.isSome
  arr1 : let o := fresh ok place level m0 s
    ok (prepared o.state.memory s ⟨m0.size, 0⟩) (arr1Items level).toNat =
      (l.next o.state.target).view.take.isSome
  arr2 : let o := fresh ok place level m0 s
    ok (o.arr1.linked ⟨m0.size, 0⟩ 24) (arr2Items level).toNat =
      ((l.next o.state.target).next o.arr1.target).view.take.isSome
  ftab : let o := fresh ok place level m0 s
    ok (o.arr2.linked ⟨m0.size, 0⟩ 32) 262148 =
      (((l.next o.state.target).next o.arr1.target).next o.arr2.target).view.take.isSome

theorem items_toNat {level : BitVec 32} (h : 1 ≤ level.toNat ∧ level.toNat ≤ 9) :
    (arr1Items level).toNat = 4 * (100000 * level.toNat) ∧
      (arr2Items level).toNat = BZ2_compressBlock.capacity level.toNat := by
  unfold arr1Items arr2Items BZ2_compressBlock.capacity
  simp only [BitVec.toNat_ofNat]
  omega

section outcome
variable {level wf : BitVec 32} {m : Mem} {s : Address} {c : Callbacks} {l : Ledger}

/-- The library's callers: null callbacks and a null opaque pointer. -/
structure NoCallbacks (c : Callbacks) : Prop where
  alloc : c.alloc = none
  free : c.free = none
  context : c.context = .null

/-- What the calls leave, with the state at `d`: the premises of the run, and the blocks. -/
structure Obtained (o : Outcome) (E : Env) (c : Callbacks) (level : BitVec 32) (s d : Address)
    (l : Ledger) : Prop where
  calls : o.Workspaces E c level s d l
  block0 : Block o.ftab.memory d
  block1 : ∀ p, o.arr1.target = some p → Block o.ftab.memory p ∧ d.block < p.block
  block2 : ∀ p, o.arr2.target = some p → Block o.ftab.memory p ∧ d.block < p.block ∧
    ∀ q, o.arr1.target = some q → q.block < p.block
  block3 : ∀ p, o.ftab.target = some p → Block o.ftab.memory p ∧ d.block < p.block ∧
    (∀ q, o.arr1.target = some q → q.block < p.block) ∧
    ∀ q, o.arr2.target = some q → q.block < p.block
  old : ∀ b < d.block, b ≠ s.block → o.ftab.memory[b]? = o.state.memory[b]?

theorem obtained (hh : Heap E ok place) (hc : NoCallbacks c)
    (hl : 1 ≤ level.toNat ∧ level.toNat ≤ 9) {m0 : Mem} (h : StreamPre m0 s (full c))
    (hb : Below l m0) (hs : s.block < m0.size)
    (hd : (fresh ok place level m0 s).state.target = some ⟨m0.size, 0⟩) :
    Obtained (fresh ok place level m0 s) E c level s ⟨m0.size, 0⟩
      (l.next (fresh ok place level m0 s).state.target) := by
  obtain ⟨e1, e2⟩ := items_toNat hl
  have hcap : BZ2_compressBlock.capacity level.toNat < 2 ^ 31 := by
    unfold BZ2_compressBlock.capacity; omega
  have hctx : (full c).context = .null := hc.context
  -- the state
  have hm0 : (fresh ok place level m0 s).state.memory = m0.push (heapObj 55768 (place m0 55768)) :=
    (grab_target hd).2
  have b0 : Below (l.next (fresh ok place level m0 s).state.target)
      (fresh ok place level m0 s).state.memory := below_grab hb 55768
  have s0 : StreamPre (fresh ok place level m0 s).state.memory s (full c) :=
    stream_same h hctx (grab_old hs)
  have k0 : Block (fresh ok place level m0 s).state.memory ⟨m0.size, 0⟩ := grab_block hd
  have r0 : Region (fresh ok place level m0 s).state.memory ⟨m0.size, 0⟩ 55768 := by
    rw [hm0]
    exact ⟨rfl, heapObj 55768 (place m0 55768), by simp, rfl, rfl, by simp [heapObj]⟩
  have z0 : (fresh ok place level m0 s).state.memory.size = m0.size + 1 := by rw [hm0]; simp
  have hsep : Separate s 80 ⟨m0.size, 0⟩ 55768 := Or.inl (Nat.ne_of_lt hs)
  -- `arr1`
  set d : Address := ⟨m0.size, 0⟩ with hdd
  set o := fresh ok place level m0 s with ho
  have g1 : o.arr1 = grab ok place (prepared o.state.memory s d) (arr1Items level).toNat := rfl
  have g2 : o.arr2 = grab ok place (o.arr1.linked d 24) (arr2Items level).toNat := rfl
  have g3 : o.ftab = grab ok place (o.arr2.linked d 32) 262148 := rfl
  have zp : (prepared o.state.memory s d).size = m0.size + 1 := (size_prepared _ _ _).trans z0
  have dlt : d.block < m0.size + 1 := Nat.lt_succ_self _
  have slt : s.block < m0.size + 1 := Nat.lt_succ_of_lt hs
  have b0' : Below (l.next o.state.target) (prepared o.state.memory s d) := by
    unfold Below; rw [size_prepared]; exact b0
  have z1 : m0.size + 1 ≤ (o.arr1.linked d 24).size := by
    unfold Allocation.linked; rw [size_write, g1, ← zp]; exact grab_size _ _
  have t1 : Attempt E c (arr1Items level) (l.next o.state.target) (prepared o.state.memory s d)
      o.arr1 := grab_attempt hh hc.alloc (by omega) b0'
  have o1 {b : Nat} (hb : b < m0.size + 1) :
      o.arr1.memory[b]? = (prepared o.state.memory s d)[b]? := by
    rw [g1]; exact grab_old (by rw [zp]; exact hb)
  have s1 := stream_same (stream_prepared s0 hsep) hctx (o1 slt)
  have l1 := slots_same (slots_prepared (s := s) r0) (o1 dlt)
  have k1 : Block (o.arr1.linked d 24) d := by
    refine block_write (block_same ?_ (o1 dlt)) _ _ _
    unfold prepared
    exact block_write (block_write (block_write (block_write k0 _ _ _) _ _ _) _ _ _) _ _ _
  have b1 : Below ((l.next o.state.target).next o.arr1.target) (o.arr1.linked d 24) := by
    unfold Below Allocation.linked; rw [size_write, g1]; exact below_grab b0' _
  have n1 {p : Address} (e : o.arr1.target = some p) : p.block = m0.size + 1 ∧
      p.block < (o.arr1.linked d 24).size := by
    rw [g1] at e
    obtain ⟨rfl, hm⟩ := grab_target e
    refine ⟨zp, ?_⟩
    unfold Allocation.linked
    rw [size_write, g1, hm]
    simp
  -- `arr2`
  have t2 : Attempt E c (arr2Items level) ((l.next o.state.target).next o.arr1.target)
      (o.arr1.linked d 24) o.arr2 := grab_attempt hh hc.alloc (by omega) b1
  have o2 {b : Nat} (hb : b < (o.arr1.linked d 24).size) :
      o.arr2.memory[b]? = (o.arr1.linked d 24)[b]? := by rw [g2]; exact grab_old hb
  have s2 := stream_same (stream_state s1 hsep (i := 24) (bs := encodePtr o.arr1.ptr)
    (by rw [encodePtr_length]; decide)) hctx (o2 (by omega))
  have l2 := slots_same (slots_arr1 l1 o.arr1.ptr) (o2 (by omega))
  have k2 : Block (o.arr2.linked d 32) d := block_write (block_same k1 (o2 (by omega))) _ _ _
  have z2 : (o.arr1.linked d 24).size ≤ (o.arr2.linked d 32).size := by
    rw [show (o.arr2.linked d 32).size = o.arr2.memory.size from size_write _ _ _ _, g2]
    exact grab_size _ _
  have b2 : Below (((l.next o.state.target).next o.arr1.target).next o.arr2.target)
      (o.arr2.linked d 32) := by
    unfold Below
    rw [show (o.arr2.linked d 32).size = o.arr2.memory.size from size_write _ _ _ _, g2]
    exact below_grab b1 _
  have n2 {p : Address} (e : o.arr2.target = some p) : p.block = (o.arr1.linked d 24).size ∧
      p.block < (o.arr2.linked d 32).size := by
    rw [g2] at e
    obtain ⟨rfl, hm⟩ := grab_target e
    refine ⟨rfl, ?_⟩
    rw [show (o.arr2.linked d 32).size = o.arr2.memory.size from size_write _ _ _ _, g2, hm]
    simp
  -- `ftab`
  have t3 : Attempt E c 262148 (((l.next o.state.target).next o.arr1.target).next o.arr2.target)
      (o.arr2.linked d 32) o.ftab :=
    grab_attempt (items := (262148 : BitVec 32)) hh hc.alloc (by decide) b2
  have o3 {b : Nat} (hb : b < (o.arr2.linked d 32).size) :
      o.ftab.memory[b]? = (o.arr2.linked d 32)[b]? := by rw [g3]; exact grab_old hb
  have s3 := stream_same (stream_state s2 hsep (i := 32) (bs := encodePtr o.arr2.ptr)
    (by rw [encodePtr_length]; decide)) hctx (o3 (by omega))
  have l3 := slots_same (slots_arr2 l2 o.arr2.ptr) (o3 (by omega))
  have n3 {p : Address} (e : o.ftab.target = some p) :
      p.block = (o.arr2.linked d 32).size := by
    rw [g3] at e
    obtain ⟨rfl, -⟩ := grab_target e
    rfl
  -- the blocks at the end
  have up2 {b : Nat} (hb : b < (o.arr1.linked d 24).size) (hn : b ≠ d.block) :
      o.ftab.memory[b]? = (o.arr1.linked d 24)[b]? :=
    (o3 (by omega)).trans ((get?_write_ne (Ne.symm hn) _ _).trans (o2 hb))
  have w1 {p : Address} (e : o.arr1.target = some p) :
      o.ftab.memory[p.block]? = o.arr1.memory[p.block]? :=
    (up2 (n1 e).2 (by have := (n1 e).1; omega)).trans
      (get?_write_ne (by have := (n1 e).1; omega) _ _)
  have w2 {p : Address} (e : o.arr2.target = some p) :
      o.ftab.memory[p.block]? = o.arr2.memory[p.block]? :=
    (o3 (n2 e).2).trans (get?_write_ne (by have := (n2 e).1; omega) _ _)
  refine ⟨⟨s0, r0, hsep, t1, s1, l1, t2, s2, l2, t3, s3, l3, ?_, ?_, ?_⟩,
    block_same k2 (o3 (by omega)), ?_, ?_, ?_, ?_⟩
  · intro p e
    exact space_same (e1 ▸ grab_space (g1 ▸ e)) (w1 e)
  · intro p e
    exact space_same (e2 ▸ grab_space (g2 ▸ e)) (w2 e)
  · intro p e
    exact grab_space (g3 ▸ e)
  · intro p e
    exact ⟨block_same (grab_block (g1 ▸ e)) (w1 e), by have := (n1 e).1; omega⟩
  · intro p e
    refine ⟨block_same (grab_block (g2 ▸ e)) (w2 e), by have := (n2 e).1; omega, fun q e' => ?_⟩
    have := (n1 e').2
    have := (n2 e).1
    omega
  · intro p e
    refine ⟨grab_block (g3 ▸ e), by have := n3 e; omega, fun q e' => ?_, fun q e' => ?_⟩
    · have := (n1 e').2
      have := n3 e
      omega
    · have := (n2 e').2
      have := n3 e
      omega
  · intro b hb hbs
    have hbd : d.block ≠ b := Nat.ne_of_gt hb
    rw [up2 (by omega) (Ne.symm hbd)]
    unfold Allocation.linked
    rw [get?_write_ne hbd, o1 (by omega)]
    unfold prepared
    simp only [get?_write_ne hbd]

/-! ## The frees -/

theorem room_kill {E : Env} {m : Mem} {p : Address} (h : StackRoom E m 0) (hp : Block m p) :
    StackRoom E (kill (owner p) m) 0 := by
  apply h.of_same
  refine ⟨by simp [kill], fun b => ?_⟩
  obtain ⟨-, o, ho, hk, -⟩ := hp
  unfold Mem.stackSize
  by_cases hb : p.block = b
  · subst hb
    simp [kill, owner, Array.getElem?_modify, ho, hk]
  · rw [kill_ne (p := owner p) hb]

theorem released {o : Outcome} (hf : o.free = kill) (hh : Heap E ok place)
    (hc : NoCallbacks c) {m : Mem} {p : Address} (hs : StackRoom E m 0) (hp : Block m p) :
    o.Releases E c m p := by
  obtain ⟨h0, x, hx, hk, hl⟩ := hp
  have e : p = ⟨p.block, 0⟩ := by cases p; cases h0; rfl
  have hrun := hh.free c.context p.block m x hs hx hk hl
  have hu : Usable m p.ptr := usable_mem hx hl
  rw [e] at hu
  have name : freeName c = "default_bzfree" := by simp [freeName, hc.free]
  refine ⟨Or.inl name, ?_⟩
  rw [e, hf, name, run_callExt]
  · exact hrun
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact (congrArg (Usable m) hc.context).mpr (usable_null m)
    · exact hu

/-- A guarded free of a block leaves room, and every object but the block's. -/
theorem release_step {o : Outcome} (hf : o.free = kill) {t : Option Address} {m : Mem}
    (hs : StackRoom E m 0) (hb : ∀ p, t = some p → Block m p) :
    StackRoom E (o.release t m) 0 ∧
      ∀ b, (∀ p, t = some p → p.block ≠ b) → (o.release t m)[b]? = m[b]? := by
  cases t with
  | none => exact ⟨hs, fun _ _ => rfl⟩
  | some p =>
    unfold Outcome.release
    rw [hf]
    exact ⟨room_kill hs (hb p rfl), fun b h => kill_ne (h p rfl)⟩

theorem obtained_frees {o : Outcome} {d : Address} (hf : o.free = kill) (hh : Heap E ok place)
    (hc : NoCallbacks c) (w : Obtained o E c level s d l) (hsd : s.block < d.block)
    (hs : StackRoom E o.state.memory 0) : o.Frees E c s d := by
  have hctx : (full c).context = .null := hc.context
  have r5 := w.calls.room hs
  have s5 := w.calls.stream
  have l5 := w.calls.slots
  have b0 : Block (o.ftab.linked d 40) d := block_write w.block0 _ _ _
  have b1 (p) (e : o.arr1.target = some p) : Block (o.ftab.linked d 40) p :=
    block_write (w.block1 p e).1 _ _ _
  have b2 (p) (e : o.arr2.target = some p) : Block (o.ftab.linked d 40) p :=
    block_write (w.block2 p e).1 _ _ _
  have b3 (p) (e : o.ftab.target = some p) : Block (o.ftab.linked d 40) p :=
    block_write (w.block3 p e).1 _ _ _
  obtain ⟨r6, k6⟩ := release_step hf r5 b1
  change StackRoom E (o.freed1 d) 0 at r6
  have f6 (b : Nat) (h) : (o.freed1 d)[b]? = (o.ftab.linked d 40)[b]? := k6 b h
  have sf6 := f6 s.block fun p e => by have := (w.block1 p e).2; omega
  have df6 := f6 d.block fun p e => by have := (w.block1 p e).2; omega
  have s6 := stream_same s5 hctx sf6
  have l6 := slots_same l5 df6
  have b2' (p) (e : o.arr2.target = some p) : Block (o.freed1 d) p :=
    block_same (b2 p e) (f6 _ fun q e' => by have := (w.block2 p e).2.2 q e'; omega)
  have b3' (p) (e : o.ftab.target = some p) : Block (o.freed1 d) p :=
    block_same (b3 p e) (f6 _ fun q e' => by have := (w.block3 p e).2.2.1 q e'; omega)
  obtain ⟨r7, k7⟩ := release_step hf r6 b2'
  change StackRoom E (o.freed2 d) 0 at r7
  have f7 (b : Nat) (h) : (o.freed2 d)[b]? = (o.freed1 d)[b]? := k7 b h
  have sf7 := f7 s.block fun p e => by have := (w.block2 p e).2.1; omega
  have df7 := f7 d.block fun p e => by have := (w.block2 p e).2.1; omega
  have s7 := stream_same s6 hctx sf7
  have l7 := slots_same l6 df7
  have b3'' (p) (e : o.ftab.target = some p) : Block (o.freed2 d) p :=
    block_same (b3' p e) (f7 _ fun q e' => by have := (w.block3 p e).2.2.2 q e'; omega)
  obtain ⟨r8, k8⟩ := release_step hf r7 b3''
  change StackRoom E (o.freed3 d) 0 at r8
  have f8 (b : Nat) (h) : (o.freed3 d)[b]? = (o.freed2 d)[b]? := k8 b h
  have sf8 := f8 s.block fun p e => by have := (w.block3 p e).2.1; omega
  have df8 := f8 d.block fun p e => by have := (w.block3 p e).2.1; omega
  exact {
    arr1 := fun p e => released hf hh hc r5 (b1 p e)
    stream1 := s6
    region1 := l6.region
    slot2 := l6.arr2
    arr2 := fun p e => released hf hh hc r6 (b2' p e)
    stream2 := s7
    region2 := l7.region
    slot3 := l7.ftab
    ftab := fun p e => released hf hh hc r7 (b3'' p e)
    stream3 := stream_same s7 hctx sf8
    state := released hf hh hc r8 (block_same (block_same (block_same b0 df6) df7) df8) }

/-- **The premises hold for the library's callers.** With null callbacks, whichever of the four
calls of `malloc` fail, every premise of `BZ2_bzCompressInit_returns` about the allocator holds. -/
theorem default_premises (hh : Heap E ok place) (hc : NoCallbacks c)
    (hp : badParams level wf = false) (hs : StackRoom E m 0) (h : StreamPre m s c)
    (hb : Below l m) :
    (fresh ok place level (c.installed m s) s).Calls E c level m s l ∧
      ∀ d, (fresh ok place level (c.installed m s) s).state.target = some d →
        (fresh ok place level (c.installed m s) s).Frees E c s d := by
  have hz := size_installed m s c
  obtain ⟨x, hx, -⟩ := h.region.2
  have hlt : s.block < (c.installed m s).size := by rw [hz]; exact bsW.lt_size_of_get? hx
  have hb' : Below l (c.installed m s) := by unfold Below; rw [hz]; exact hb
  have hl := level_range hp
  have t0 : Attempt E c 55768 l (c.installed m s)
      (fresh ok place level (c.installed m s) s).state :=
    grab_attempt (items := (55768 : BitVec 32)) hh hc.alloc (by decide) hb'
  have key (d) (e : (fresh ok place level (c.installed m s) s).state.target = some d) :
      d = ⟨(c.installed m s).size, 0⟩ ∧
        Obtained (fresh ok place level (c.installed m s) s) E c level s d
          (l.next (fresh ok place level (c.installed m s) s).state.target) := by
    obtain ⟨rfl, -⟩ := grab_target e
    exact ⟨rfl, obtained hh hc ⟨hl.1, hl.2.1⟩ (stream_installed h) hb' hlt e⟩
  refine ⟨⟨t0, fun d e => (key d e).2.calls⟩, fun d e => ?_⟩
  obtain ⟨rfl, w⟩ := key d e
  exact obtained_frees rfl hh hc w hlt ((room_installed hs).of_same t0.same)

/-- The premise about the Oracle's allocator holds when `malloc` fails where it does. -/
theorem default_follows {m0 : Mem} (ha : Agrees ok place level m0 s l) :
    (fresh ok place level m0 s).Follows l :=
  ⟨(grab_isSome _ _).trans ha.state, fun _ => (grab_isSome _ _).trans ha.arr1,
    fun _ => (grab_isSome _ _).trans ha.arr2, fun _ => (grab_isSome _ _).trans ha.ftab⟩

theorem table_same {glob : String → Ptr} {m m' : Mem} {b tb tof : Nat} {ot : Obj}
    (h : add_pair_to_block.Table glob m b tb tof ot) (he : m'[tb]? = some ot) :
    add_pair_to_block.Table glob m' b tb tof ot := { h with obj := he }

/-- **Init opens a stream.** With null callbacks and a `malloc` that does not fail, the call
returns `BZ_OK` and what it leaves is `Opened`: `Rep` for the Oracle's first state, and what
`BZ2_bzCompressEnd` starts from. The CRC table is in its own object, as the library's global is. -/
theorem default_opens (hcfg : Fn.bz_config_ok.Spec E (E.call "bz_config_ok"))
    (hd : Fn.default_bzalloc.Spec E (E.call "default_bzalloc"))
    (hi : Fn.init_RL.Spec E (E.call "init_RL"))
    (hn : Fn.prepare_new_block.Spec E (E.call "prepare_new_block"))
    (hh : Heap E (fun _ _ => true) place) (hc : NoCallbacks c) (hp : badParams level wf = false)
    (hs : StackRoom E m 0) (h : StreamPre m s c) {t : Address} {ot : Obj}
    (ht : add_pair_to_block.Table E.glob m m.size t.block t.offset ot) (hts : t.block ≠ s.block)
    (v : BitVec 32) (fuel : Nat) :
    ∃ L m' after, L.stream = owner s ∧
      (lifted E (fuel + 20) s.ptr (Bits.ofBitVec level) (Bits.ofBitVec v)
        (Bits.ofBitVec wf)).run m = .ok (Bits.ofBitVec (0 : BitVec 32), m') ∧
      Opened E.glob L (firstState level wf) m' ⟨[], none⟩ after := by
  have hb : Below ⟨[], none⟩ m := fun q hq => absurd hq List.not_mem_nil
  obtain ⟨calls, frees⟩ := default_premises (wf := wf) hh hc hp hs h hb
  have hrun := BZ2_bzCompressInit_returns E hcfg hd hi hn m hs s level v wf c _ _ hp h calls
    (fun d e _ => frees d e) fuel
  have hall : (fresh (fun _ _ => true) place level (c.installed m s) s).state.target.isSome = true ∧
      (fresh (fun _ _ => true) place level (c.installed m s) s).complete = true := ⟨rfl, rfl⟩
  have hopen := opens E.glob hp calls hall v
  rw [answer_ok hall] at hrun
  obtain ⟨hrun, -, -⟩ := hrun
  rw [code_ok] at hrun
  have hz := size_installed m s c
  have hl := level_range hp
  obtain ⟨x, hx, -⟩ := h.region.2
  have hlt : s.block < (c.installed m s).size := by rw [hz]; exact bsW.lt_size_of_get? hx
  have w := obtained hh hc ⟨hl.1, hl.2.1⟩ (stream_installed h)
    (l := ⟨[], none⟩) (fun q hq => absurd hq List.not_mem_nil) hlt rfl
  set o := fresh (fun _ _ => true) place level (c.installed m s) s
  obtain ⟨d, p1, p2, p3, e0, e1, e2, e3, hopen⟩ := hopen
  have ed : d = ⟨(c.installed m s).size, 0⟩ := (grab_target e0).1
  have db : d.block = m.size := by rw [ed]; exact hz
  have tlt := bsW.lt_size_of_get? ht.obj
  have q1 := (w.block1 p1 e1).2
  have q2 := (w.block2 p2 e2).2
  have q3 := (w.block3 p3 e3).2
  have q21 := q2.2 p1 e1
  have q31 := q3.2.1 p1 e1
  have q32 := q3.2.2 p2 e2
  dsimp only at q1 q2 q3
  have tm : o.ftab.memory[t.block]? = some ot := by
    rw [w.old t.block (by dsimp only; omega) hts]
    refine (grab_old (by omega)).trans (Eq.trans ?_ ht.obj)
    unfold Callbacks.installed Callbacks.withAlloc
    dsimp only
    split <;> split <;> simp only [get?_write_ne (Ne.symm hts)]
  refine ⟨_, _, _, rfl, hrun, hopen t ⟨?_, ?_, ?_⟩ ⟨ot, ?_⟩⟩
  · simp only [layout, owner]; omega
  · intro i hi
    simp only [layout, owner, List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
    omega
  · simp only [layout, owner, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, not_or, and_true, not_false_eq_true]
    omega
  · rw [db]
    exact table_same ht tm

end outcome

end heap

end Bzip2.Bridge.Fn.BZ2_bzCompressInit
