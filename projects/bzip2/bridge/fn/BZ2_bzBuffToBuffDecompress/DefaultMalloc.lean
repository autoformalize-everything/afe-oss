import fn.BZ2_bzBuffToBuffDecompress.Spec
import Bzip2.Bridge.Proofs.Layout

/-!
# The bridge's `malloc` and `free` meet `Heap`

`heap_default`: let `malloc` and `free` be the bridge's (`Libc.extAt`), with the bump placement
(`Placement.fresh`, `Libc.malloc`'s) or the one that reuses freed memory (`Placement.reuse`) for the
heap, and `Placement.reuse`, the default of `Env.stackPlace`, for the stack. If the layout starts
below `2^61` and every object of the caller's memory `m` ends below `2^61`, then `Heap E m` holds.
Nothing else is asked of the allocator.

With either placement a new object starts at most one rounding step above the highest object there
is, so each of the at most five new objects of a `Later` memory raises the highest end by at most
`maxBlock + 16` (`Later.objects_below`). That keeps every object below `2^62`, which is the room
that the placements need (`Placement.Room`).

`BZ2_bzBuffToBuffDecompress_refines_default` is `BZ2_bzBuffToBuffDecompress_refines` with this in
place of `Pre.heap`. The Oracle's allocator of that theorem lets no allocation fail
(`Decompress.run`'s).
-/

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress

open Bzip2 Bzip2.Bridge
open Bzip2.Oracle Bzip2.Oracle.Stream
open Bzip2.Bridge.Fn.BZ2_decompress (Frame)

/-! ## Where the objects end -/

/-- Every object of `m`, dead ones included, ends below `B`, with the rounding of the layout. -/
def Below (E : Env) (B : Nat) (m : Mem) : Prop :=
  ∀ b o, m[b]? = some o → Mem.past (E.addr m b) o.bytes.size ≤ B

/-- Then so does the first free address. -/
theorem top_le {E : Env} {B : Nat} {m : Mem} (first : Mem.first E.addrBase ≤ B)
    (below : Below E B m) : ∀ k, Mem.top E.addrBase m k ≤ B
  | 0 => by simpa [Mem.top] using first
  | k + 1 => by
    have ih := top_le first below k
    simp only [Mem.top]
    cases hk : m[k]? with
    | none => exact ih
    | some o =>
      have h := below k o hk
      simp only [Env.addr, Mem.addrOf, hk] at h
      exact max_le ih h

/-- Both placements put a new object no higher. -/
theorem place_le {E : Env} {B n : Nat} {m : Mem} {place : Placement}
    (hplace : place = Placement.fresh E.addrBase ∨ place = Placement.reuse E.addrBase)
    (first : Mem.first E.addrBase ≤ B) (below : Below E B m) : place m n ≤ B := by
  rcases hplace with rfl | rfl
  · exact top_le first below m.size
  · rw [Placement.reuse_eq]
    refine list_foldl_inv _ (fun t => t ≤ B) _ _ first fun t b _ ht => ?_
    unfold reuseStep
    cases hb : m[b]? with
    | none => exact ht
    | some o =>
      dsimp only
      split
      · exact max_le ht (below b o hb)
      · exact ht

/-- Stores move no object. -/
theorem top_frame {base : Nat} {W : Nat → Nat → Prop} {m m' : Mem} (F : Frame W m m') :
    ∀ k, Mem.top base m' k = Mem.top base m k
  | 0 => rfl
  | k + 1 => by
    simp only [Mem.top, top_frame F k]
    rcases Nat.lt_or_ge k m.size with c | c
    · obtain ⟨o', h, _, _, _, size, addr, _⟩ := F.obj k m[k] (Array.getElem?_eq_getElem c)
      rw [h, Array.getElem?_eq_getElem c]
      dsimp only
      rw [size, addr]
    · rw [Array.getElem?_eq_none c, Array.getElem?_eq_none (F.size ▸ c)]

theorem Below.frame {E : Env} {B : Nat} {W : Nat → Nat → Prop} {m m' : Mem} (h : Below E B m)
    (F : Frame W m m') : Below E B m' := by
  intro b o' hb
  have lt : b < m.size := F.size ▸ Mem.mem_lt_size hb
  obtain ⟨y, hy, _, _, _, size, addr, _⟩ := F.obj b m[b] (Array.getElem?_eq_getElem lt)
  rw [hb, Option.some.injEq] at hy
  subst hy
  have old := h b _ (Array.getElem?_eq_getElem lt)
  simp only [Env.addr, Mem.addrOf, Array.getElem?_eq_getElem lt] at old
  simp only [Env.addr, Mem.addrOf, hb, top_frame F b]
  rw [size, addr]
  exact old

/-- A new object leaves the ones before it where they were. -/
theorem top_push {base : Nat} {m : Mem} (obj : Obj) :
    ∀ k, k ≤ m.size → Mem.top base (m.push obj) k = Mem.top base m k
  | 0, _ => rfl
  | k + 1, h => by
    have lt : k < m.size := h
    simp only [Mem.top, top_push obj k (Nat.le_of_lt lt)]
    rw [Array.getElem?_push, ite_eq_right (by omega)]

theorem Below.push {E : Env} {B B' a : Nat} {m : Mem} {obj : Obj} (h : Below E B m)
    (addr : obj.addr = some a) (le : B ≤ B') (end_ : Mem.past a obj.bytes.size ≤ B') :
    Below E B' (m.push obj) := by
  intro b o hb
  rw [Array.getElem?_push] at hb
  split at hb
  · rename_i e
    cases hb
    simp only [Env.addr, Mem.addrOf, Array.getElem?_push, ite_eq_left e, addr, Option.getD_some]
    exact end_
  · rename_i e
    have lt : b < m.size := Mem.mem_lt_size hb
    have old := h b o hb
    simp only [Env.addr, Mem.addrOf, hb] at old
    simp only [Env.addr, Mem.addrOf, Array.getElem?_push, ite_eq_right e, hb,
      top_push obj b (Nat.le_of_lt lt)]
    exact le_trans old le

/-- Only live objects restrict a placement that reuses freed addresses. -/
def LiveBelow (E : Env) (B : Nat) (m : Mem) : Prop :=
  ∀ b o, m[b]? = some o → o.live = true → Mem.past (E.addr m b) o.bytes.size ≤ B

theorem reuse_le_live {E : Env} {B n : Nat} {m : Mem}
    (first : Mem.first E.addrBase ≤ B) (below : LiveBelow E B m) :
    Placement.reuse E.addrBase m n ≤ B := by
  rw [Placement.reuse_eq]
  refine list_foldl_inv _ (fun t => t ≤ B) _ _ first fun t b _ ht => ?_
  unfold reuseStep
  cases hb : m[b]? with
  | none => exact ht
  | some o =>
    by_cases hl : o.live = true
    · simp only [hl, ite_true]
      exact max_le ht (below b o hb hl)
    · simpa [hl] using ht

theorem LiveBelow.frame {E : Env} {B : Nat} {W : Nat → Nat → Prop} {m m' : Mem}
    (h : LiveBelow E B m) (F : Frame W m m') : LiveBelow E B m' := by
  intro b o' hb hl
  have lt : b < m.size := F.size ▸ Mem.mem_lt_size hb
  obtain ⟨y, hy, live, _, _, size, addr, _⟩ :=
    F.obj b m[b] (Array.getElem?_eq_getElem lt)
  rw [hb, Option.some.injEq] at hy
  subst hy
  have old := h b _ (Array.getElem?_eq_getElem lt) (live.symm.trans hl)
  simp only [Env.addr, Mem.addrOf, Array.getElem?_eq_getElem lt] at old
  simp only [Env.addr, Mem.addrOf, hb, top_frame F b]
  rw [size, addr]
  exact old

theorem LiveBelow.push {E : Env} {B B' a : Nat} {m : Mem} {obj : Obj}
    (h : LiveBelow E B m) (addr : obj.addr = some a) (le : B ≤ B')
    (end_ : Mem.past a obj.bytes.size ≤ B') : LiveBelow E B' (m.push obj) := by
  intro b o hb live
  rw [Array.getElem?_push] at hb
  split at hb
  · rename_i e
    cases hb
    simp only [Env.addr, Mem.addrOf, Array.getElem?_push, ite_eq_left e, addr,
      Option.getD_some]
    exact end_
  · rename_i e
    have lt : b < m.size := Mem.mem_lt_size hb
    have old := h b o hb live
    simp only [Env.addr, Mem.addrOf, hb] at old
    simp only [Env.addr, Mem.addrOf, Array.getElem?_push, ite_eq_right e, hb,
      top_push obj b (Nat.le_of_lt lt)]
    exact le_trans old le


/-- The bridge's `malloc` returns a new block only at the address that its placement gives. -/
theorem malloc_address64 {E : Env} {place : Placement} {other : String → List Val → M Val}
    (hE : ∀ f args, f = "malloc" ∨ f = "free" → E.call f args =
      Libc.extAt place other f args E.addrBase)
    {m : Mem} {n a : Nat} (hn : n < 2 ^ 64)
    (run : (E.call "malloc" [.int 64 (Bits.ofBitVec (BitVec.ofNat 64 n))]).run m =
      .ok (.ptr (.mem m.size 0), m.push (block n a))) : a = place m n := by
  have hz : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]
    omega
  rw [hE _ _ (Or.inl rfl)] at run
  unfold Libc.extAt Libc.mallocAt at run
  simp only [Val.asInt, ↓reduceDIte, run_bind, run_pure,
    Bits.run_defd (a := Bits.ofBitVec _) _ _ rfl, Bits.ofBitVec_val, run_get, hz] at run
  cases ok : Placement.valid E.addrBase m n (place m n) with
  | false =>
    rw [ok] at run
    exact absurd (show (Except.ok (Val.ptr .null, m) : Except Stop (Val × Mem)) =
      .ok (.ptr (.mem m.size 0), m.push (block n a)) from run) (by simp)
  | true =>
    rw [ok] at run
    have e : (Except.ok (Val.ptr (.mem m.size 0), m.push
        { bytes := Array.replicate n .undef, kind := .heap, addr := some (place m n) }) :
          Except Stop (Val × Mem)) = .ok (.ptr (.mem m.size 0), m.push (block n a)) := run
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at e
    have at_ := congrArg (fun x : Mem => x[m.size]?.map Obj.addr) e
    simp only [Array.getElem?_push_size, Option.map_some, block, Option.some.injEq] at at_
    exact at_.symm

theorem malloc_address {E : Env} {place : Placement} {other : String → List Val → M Val}
    (hE : ∀ f args, f = "malloc" ∨ f = "free" → E.call f args =
      Libc.extAt place other f args E.addrBase)
    {m : Mem} {n a : Nat} (hn : n ≤ maxBlock)
    (run : (E.call "malloc" [.int 64 (Bits.ofBitVec (BitVec.ofNat 64 n))]).run m =
      .ok (.ptr (.mem m.size 0), m.push (block n a))) : a = place m n := by
  exact malloc_address64 hE (by unfold maxBlock at hn; omega) run

/-- The bound after `k` new objects, from objects of the caller's that end below `2^61`. -/
def bound (k : Nat) : Nat := 2 ^ 61 + 64 + k * (maxBlock + 16)

/-- The same bound from any upper bound on the caller's object ends. -/
def boundFrom (B k : Nat) : Nat := B + 64 + k * (maxBlock + 16)

/-- **In every memory that `Later` describes, every object ends below the bound.** -/
theorem Later.objects_below_from {E : Env} {place : Placement}
    {other : String → List Val → M Val} (B : Nat)
    (hplace : place = Placement.fresh E.addrBase ∨ place = Placement.reuse E.addrBase)
    (hE : ∀ f args, f = "malloc" ∨ f = "free" → E.call f args =
      Libc.extAt place other f args E.addrBase)
    (hstack : E.stackPlace = Placement.reuse E.addrBase) (hbase : E.addrBase < B)
    {m0 m : Mem} (hroom : ∀ b o, m0[b]? = some o → E.addr m0 b + o.bytes.size < B)
    (h : Later E m0 m) : m0.size ≤ m.size ∧ Below E (boundFrom B (m.size - m0.size)) m := by
  have first : ∀ k, Mem.first E.addrBase ≤ boundFrom B k := fun k => by
    unfold boundFrom Mem.first
    omega
  have grow : ∀ (m : Mem) (n a : Nat) (obj : Obj), m0.size ≤ m.size → obj.bytes.size = n →
      n ≤ maxBlock → obj.addr = some a → a ≤ boundFrom B (m.size - m0.size) →
      Below E (boundFrom B (m.size - m0.size)) m →
      m0.size ≤ (m.push obj).size ∧
        Below E (boundFrom B ((m.push obj).size - m0.size)) (m.push obj) := by
    intro m n a obj size hsize hn haddr ha below
    have next : boundFrom B ((m.push obj).size - m0.size) =
        boundFrom B (m.size - m0.size) + (maxBlock + 16) := by
      unfold boundFrom
      rw [Array.size_push, show m.size + 1 - m0.size = m.size - m0.size + 1 by omega,
        Nat.add_mul]
      omega
    refine ⟨by rw [Array.size_push]; omega, ?_⟩
    rw [next]
    refine below.push haddr (Nat.le_add_right ..) ?_
    have := Mem.past_le a obj.bytes.size
    omega
  induction h with
  | refl =>
    refine ⟨le_refl _, fun b o hb => ?_⟩
    have := hroom b o hb
    have := Mem.past_le (E.addr m0 b) o.bytes.size
    unfold boundFrom
    omega
  | frame _ F ih =>
    obtain ⟨size, below⟩ := ih
    rw [F.size]
    exact ⟨size, below.frame F⟩
  | @stack m n _ _ hn ih =>
    obtain ⟨size, below⟩ := ih
    exact grow m n _ _ size (by simp [stackObj]) hn rfl
      (place_le (Or.inr hstack) (first _) below) below
  | @heap m n a _ _ hn run ih =>
    obtain ⟨size, below⟩ := ih
    refine grow m n a _ size (by simp [block]) hn rfl ?_ below
    rw [malloc_address hE hn run]
    exact place_le hplace (first _) below

/-- With reuse, dead objects need no address bound: only live objects influence
the next heap or stack placement. -/
theorem Later.live_objects_below_from {E : Env} {other : String → List Val → M Val}
    (B : Nat)
    (hE : ∀ f args, f = "malloc" ∨ f = "free" → E.call f args =
      Libc.extAt (Placement.reuse E.addrBase) other f args E.addrBase)
    (hstack : E.stackPlace = Placement.reuse E.addrBase) (hbase : E.addrBase < B)
    {m0 m : Mem}
    (hroom : ∀ b o, m0[b]? = some o → o.live = true →
      E.addr m0 b + o.bytes.size < B)
    (h : Later E m0 m) :
    m0.size ≤ m.size ∧ LiveBelow E (boundFrom B (m.size - m0.size)) m := by
  have first : ∀ k, Mem.first E.addrBase ≤ boundFrom B k := fun k => by
    unfold boundFrom Mem.first
    omega
  have grow : ∀ (m : Mem) (n a : Nat) (obj : Obj), m0.size ≤ m.size →
      obj.bytes.size = n → n ≤ maxBlock → obj.addr = some a →
      a ≤ boundFrom B (m.size - m0.size) →
      LiveBelow E (boundFrom B (m.size - m0.size)) m →
      m0.size ≤ (m.push obj).size ∧
        LiveBelow E (boundFrom B ((m.push obj).size - m0.size)) (m.push obj) := by
    intro m n a obj size hsize hn haddr ha below
    have next : boundFrom B ((m.push obj).size - m0.size) =
        boundFrom B (m.size - m0.size) + (maxBlock + 16) := by
      unfold boundFrom
      rw [Array.size_push, show m.size + 1 - m0.size = m.size - m0.size + 1 by omega,
        Nat.add_mul]
      omega
    refine ⟨by rw [Array.size_push]; omega, ?_⟩
    rw [next]
    refine below.push haddr (Nat.le_add_right ..) ?_
    have := Mem.past_le a obj.bytes.size
    omega
  induction h with
  | refl =>
    refine ⟨le_refl _, fun b o hb hl => ?_⟩
    have := hroom b o hb hl
    have := Mem.past_le (E.addr m0 b) o.bytes.size
    unfold boundFrom
    omega
  | frame _ F ih =>
    obtain ⟨size, below⟩ := ih
    rw [F.size]
    exact ⟨size, below.frame F⟩
  | @stack m n _ _ hn ih =>
    obtain ⟨size, below⟩ := ih
    exact grow m n _ _ size (by simp [stackObj]) hn rfl
      (by rw [hstack]; exact reuse_le_live (first _) below) below
  | @heap m n a _ _ hn run ih =>
    obtain ⟨size, below⟩ := ih
    refine grow m n a _ size (by simp [block]) hn rfl ?_ below
    rw [malloc_address hE hn run]
    exact reuse_le_live (first _) below

/-- The original decompressor bound, as a specialization of the general bound. -/
theorem Later.objects_below {E : Env} {place : Placement} {other : String → List Val → M Val}
    (hplace : place = Placement.fresh E.addrBase ∨ place = Placement.reuse E.addrBase)
    (hE : ∀ f args, f = "malloc" ∨ f = "free" → E.call f args =
      Libc.extAt place other f args E.addrBase)
    (hstack : E.stackPlace = Placement.reuse E.addrBase) (hbase : E.addrBase < 2 ^ 61)
    {m0 m : Mem} (hroom : ∀ b o, m0[b]? = some o → E.addr m0 b + o.bytes.size < 2 ^ 61)
    (h : Later E m0 m) : m0.size ≤ m.size ∧ Below E (bound (m.size - m0.size)) m := by
  simpa only [boundFrom, bound] using
    Later.objects_below_from (2 ^ 61) hplace hE hstack hbase hroom h

/-! ## The contract -/

/-- **The bridge's `malloc` and `free` meet `Heap`**, with the default placements, from a memory
whose objects all end below `2^61`. -/
theorem heap_default {E : Env} {place : Placement} {other : String → List Val → M Val}
    (hplace : place = Placement.fresh E.addrBase ∨ place = Placement.reuse E.addrBase)
    (hE : ∀ f args, f = "malloc" ∨ f = "free" → E.call f args =
      Libc.extAt place other f args E.addrBase)
    (hstack : E.stackPlace = Placement.reuse E.addrBase) (hbase : E.addrBase < 2 ^ 61)
    {m : Mem} (hroom : ∀ b o, m[b]? = some o → E.addr m b + o.bytes.size < 2 ^ 61) :
    Heap E m := by
  refine heap_extAt hE fun mc n later hn => ?_
  have few := later.few
  obtain ⟨_, below⟩ := later.objects_below hplace hE hstack hbase hroom
  have room : Placement.Room E mc n := by
    refine ⟨by omega, by unfold maxBlock at hn; omega, fun b o hb => ?_⟩
    have := below b o hb
    have := Mem.past_gt (E.addr mc b) o.bytes.size
    have : bound (mc.size - m.size) ≤ bound 5 := by
      unfold bound
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    have : bound 5 < 2 ^ 62 := by decide
    omega
  rw [Placement.valid_iff]
  rcases hplace with rfl | rfl
  · exact Placement.fresh_ok E mc n room
  · exact Placement.reuse_ok E mc n room

/-- Reuse only consults live objects, so dead objects from an earlier call may
have arbitrary addresses. -/
theorem heap_reuse_live {E : Env} {other : String → List Val → M Val}
    (hE : ∀ f args, f = "malloc" ∨ f = "free" → E.call f args =
      Libc.extAt (Placement.reuse E.addrBase) other f args E.addrBase)
    (hstack : E.stackPlace = Placement.reuse E.addrBase)
    (hbase : E.addrBase < 2 ^ 61) {m : Mem}
    (hroom : ∀ b o, m[b]? = some o → o.live = true →
      E.addr m b + o.bytes.size < 2 ^ 61) : Heap E m := by
  refine heap_extAt hE fun mc n later hn => ?_
  have few := later.few
  obtain ⟨_, below⟩ :=
    later.live_objects_below_from (2 ^ 61) hE hstack hbase hroom
  have first : Mem.first E.addrBase ≤ boundFrom (2 ^ 61) (mc.size - m.size) := by
    unfold Mem.first boundFrom
    omega
  have pa := reuse_le_live (n := n) first below
  have pa' : Placement.reuse E.addrBase mc n < 2 ^ 62 + 16 := by
    unfold boundFrom maxBlock at pa
    omega
  rw [Placement.valid_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := Placement.reuse_ge_first E.addrBase mc n
    have := Mem.first_ge E.addrBase
    omega
  · exact Nat.mod_eq_zero_of_dvd (Placement.reuse_dvd E.addrBase mc n)
  · unfold maxBlock at hn
    omega
  · intro b obj hobj hl
    right
    have h1 := Mem.past_gt (E.addr mc b) obj.bytes.size
    have h2 := Placement.reuse_above_live (base := E.addrBase) n hobj hl
    simp only [Env.addr] at h1 ⊢
    omega

/-- **`BZ2_bzBuffToBuffDecompress` with the bridge's `malloc` and `free`**:
`BZ2_bzBuffToBuffDecompress_refines` with nothing assumed of the allocator but which it is. -/
theorem BZ2_bzBuffToBuffDecompress_refines_default (E : Env) (place : Placement)
    (other : String → List Val → M Val)
    (hplace : place = Placement.fresh E.addrBase ∨ place = Placement.reuse E.addrBase)
    (hE : ∀ f args, f = "malloc" ∨ f = "free" → E.call f args =
      Libc.extAt place other f args E.addrBase)
    (hstack : E.stackPlace = Placement.reuse E.addrBase) (hbase : E.addrBase < 2 ^ 61)
    (callees : Callees E) (m : Mem) (a : Args) (hs : StackRoom E m 112) (pre : ApiPre E m a)
    (hroom : ∀ b o, m[b]? = some o → E.addr m b + o.bytes.size < 2 ^ 61) :
    ∃ (st : Answer) (rv : BitVec 32) (m' : Mem),
      Decompress.run a.small a.input [(a.input.size, a.room.toNat)] =
        [{ status := .ok, allocs := 1 }, st, { status := .ok, allocs := 0 }] ∧
      (∀ fuel, (lifted E (fuel + 8) a.dest (.mem a.lb a.lo) a.source (Bits.ofBitVec a.sourceLen)
        (Bits.ofBitVec (BZ2_bzDecompressInit.modeBits 32 a.small))
        (Bits.ofBitVec a.verbosity)).run m = .ok (Bits.ofBitVec rv, m')) ∧
      Post m a st rv m' :=
  BZ2_bzBuffToBuffDecompress_refines E callees m a hs
    ⟨pre, heap_default hplace hE hstack hbase hroom⟩

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress
