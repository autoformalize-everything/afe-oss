import fn.BZ2_bzBuffToBuffCompress.Spec
import fn.BZ2_bzBuffToBuffDecompress.DefaultMalloc

/-! The bridge's default malloc also covers the level-nine `arr2` allocation. -/

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress

open Bzip2.Bridge
open BZ2_bzBuffToBuffDecompress (Below boundFrom maxBlock block)

private theorem below_mono {E : Env} {m : Mem} {B C : Nat}
    (h : Below E B m) (le : B ≤ C) : Below E C m :=
  fun b o hb => Nat.le_trans (h b o hb) le

private theorem malloc_default {E : Env} {place : Placement}
    {other : String → List Val → M Val}
    (hplace : place = Placement.fresh E.addrBase ∨ place = Placement.reuse E.addrBase)
    (hE : ∀ f args, f = "malloc" ∨ f = "free" → E.call f args =
      Libc.extAt place other f args E.addrBase)
    {t : Mem} {n : Nat} (hn : n < 2 ^ 64) (room : Placement.Room E t n) :
    Malloc E t n (place t n) := by
  have valid : Placement.valid E.addrBase t n (place t n) = true := by
    rw [Placement.valid_iff]
    rcases hplace with rfl | rfl
    · exact Placement.fresh_ok E t n room
    · exact Placement.reuse_ok E t n room
  have hz : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]
    omega
  unfold Malloc
  rw [hE _ _ (Or.inl rfl)]
  unfold Libc.extAt Libc.mallocAt
  simp only [Val.asInt, ↓reduceDIte, run_bind, run_pure,
    Bits.run_defd (a := Bits.ofBitVec _) _ _ rfl, Bits.ofBitVec_val, run_get, hz, valid]
  rfl

private theorem later_below {E : Env} {place : Placement}
    {other : String → List Val → M Val}
    (hplace : place = Placement.fresh E.addrBase ∨ place = Placement.reuse E.addrBase)
    (hE : ∀ f args, f = "malloc" ∨ f = "free" → E.call f args =
      Libc.extAt place other f args E.addrBase)
    (hstack : E.stackPlace = Placement.reuse E.addrBase) (hbase : E.addrBase < 2 ^ 60)
    {m t : Mem} (hroom : ∀ b o, m[b]? = some o → E.addr m b + o.bytes.size < 2 ^ 60)
    (later : BZ2_bzBuffToBuffDecompress.Later E m t) :
    Below E (boundFrom (2 ^ 60) (t.size - m.size)) t :=
  (later.objects_below_from (2 ^ 60) hplace hE hstack hbase hroom).2

private theorem large_below {E : Env} {place : Placement}
    {other : String → List Val → M Val}
    (hplace : place = Placement.fresh E.addrBase ∨ place = Placement.reuse E.addrBase)
    (hE : ∀ f args, f = "malloc" ∨ f = "free" → E.call f args =
      Libc.extAt place other f args E.addrBase)
    (hstack : E.stackPlace = Placement.reuse E.addrBase) (hbase : E.addrBase < 2 ^ 60)
    {m t : Mem} (hroom : ∀ b o, m[b]? = some o → E.addr m b + o.bytes.size < 2 ^ 60)
    (large : Large E m t) :
    ∀ b o, t[b]? = some o → E.addr t b + o.bytes.size < 2 ^ 62 := by
  obtain ⟨u, addr, lu, zu, alloc, lt⟩ := large
  have bu := later_below hplace hE hstack hbase hroom lu
  have au : addr = place u 3600136 :=
    BZ2_bzBuffToBuffDecompress.malloc_address64 hE (by decide) alloc
  have ub : Below E (2 ^ 61) u := below_mono bu (by
    have few := lu.few
    rw [zu] at few
    unfold boundFrom maxBlock
    omega)
  have first : Mem.first E.addrBase ≤ boundFrom (2 ^ 60) (u.size - m.size) := by
    unfold Mem.first boundFrom
    omega
  have pa : addr ≤ boundFrom (2 ^ 60) (u.size - m.size) := by
    rw [au]
    exact BZ2_bzBuffToBuffDecompress.place_le hplace first bu
  have bp : Below E (2 ^ 61) (u.push (block 3600136 addr)) := by
    refine Below.push ub rfl (le_refl _) ?_
    simp only [block, Array.size_replicate]
    have past := Mem.past_le addr 3600136
    have few := lu.few
    rw [zu] at few
    unfold boundFrom maxBlock at pa
    omega
  have room : ∀ b o, (u.push (block 3600136 addr))[b]? = some o →
      E.addr (u.push (block 3600136 addr)) b + o.bytes.size < 2 ^ 61 := by
    intro b o hb
    have p := bp b o hb
    have gt := Mem.past_gt (E.addr (u.push (block 3600136 addr)) b) o.bytes.size
    omega
  have bt := (lt.objects_below_from (2 ^ 61) hplace hE hstack (by omega) room).2
  intro b o hb
  have p := bt b o hb
  have gt := Mem.past_gt (E.addr t b) o.bytes.size
  have few := lt.few
  unfold boundFrom maxBlock at p
  omega

private theorem reached_below {E : Env} {place : Placement}
    {other : String → List Val → M Val}
    (hplace : place = Placement.fresh E.addrBase ∨ place = Placement.reuse E.addrBase)
    (hE : ∀ f args, f = "malloc" ∨ f = "free" → E.call f args =
      Libc.extAt place other f args E.addrBase)
    (hstack : E.stackPlace = Placement.reuse E.addrBase) (hbase : E.addrBase < 2 ^ 60)
    {m t : Mem} (hroom : ∀ b o, m[b]? = some o → E.addr m b + o.bytes.size < 2 ^ 60)
    (reach : Reached E m t) :
    ∀ b o, t[b]? = some o → E.addr t b + o.bytes.size < 2 ^ 62 := by
  rcases reach with l | l
  · have bt := later_below hplace hE hstack hbase hroom l
    intro b o hb
    have p := bt b o hb
    have gt := Mem.past_gt (E.addr t b) o.bytes.size
    have few := l.few
    unfold boundFrom maxBlock at p
    omega
  · exact large_below hplace hE hstack hbase hroom l

/-- The default heap and stack placements satisfy the compressor's allocation contract. -/
theorem heap_default {E : Env} {place : Placement}
    {other : String → List Val → M Val}
    (hplace : place = Placement.fresh E.addrBase ∨ place = Placement.reuse E.addrBase)
    (hE : ∀ f args, f = "malloc" ∨ f = "free" → E.call f args =
      Libc.extAt place other f args E.addrBase)
    (hstack : E.stackPlace = Placement.reuse E.addrBase) (hbase : E.addrBase < 2 ^ 60)
    {m : Mem} (hroom : ∀ b o, m[b]? = some o → E.addr m b + o.bytes.size < 2 ^ 60) :
    Heap E m := by
  have hroom61 : ∀ b o, m[b]? = some o → E.addr m b + o.bytes.size < 2 ^ 61 := by
    intro b o hb
    have h := hroom b o hb
    omega
  have baseHeap : BZ2_bzBuffToBuffDecompress.Heap E m :=
    BZ2_bzBuffToBuffDecompress.heap_default hplace hE hstack (by omega) hroom61
  refine { toHeap := baseHeap, overshoot := ?_, last := ?_ }
  · intro u later size
    have bu := later_below hplace hE hstack hbase hroom later
    have few := later.few
    have room : Placement.Room E u 3600136 := by
      refine ⟨by omega, by decide, fun b o hb => ?_⟩
      have p := bu b o hb
      have gt := Mem.past_gt (E.addr u b) o.bytes.size
      unfold boundFrom maxBlock at p
      omega
    exact ⟨place u 3600136, malloc_default hplace hE (by decide) room⟩
  · intro u large size
    have below := large_below hplace hE hstack hbase hroom large
    have room : Placement.Room E u 262148 :=
      ⟨by omega, by decide, below⟩
    exact ⟨place u 262148, malloc_default hplace hE (by decide) room⟩

/-- The default placements discharge both allocator and final stack placement assumptions. -/
theorem BZ2_bzBuffToBuffCompress_refines_default (E : Env) (place : Placement)
    (other : String → List Val → M Val)
    (hplace : place = Placement.fresh E.addrBase ∨ place = Placement.reuse E.addrBase)
    (hE : ∀ f args, f = "malloc" ∨ f = "free" → E.call f args =
      Libc.extAt place other f args E.addrBase)
    (hstack : E.stackPlace = Placement.reuse E.addrBase) (hbase : E.addrBase < 2 ^ 60)
    (c : Callees E) (m : Mem) (a : Args) (hs : StackRoom E m 5408) (api : Api E m a)
    (hroom : ∀ b o, m[b]? = some o → E.addr m b + o.bytes.size < 2 ^ 60) :
    ∃ (r : Report) (v : Mem),
      Bzip2.Oracle.Stream.Compress.run a.level.toNat a.wf.toNat a.input
        [(.finish, a.input.size, a.cap)] =
          [{ status := .ok, allocs := 4 }, r, { status := .ok, allocs := 0 }] ∧
      (∀ fuel, (lifted E (fuel + 5) a.dest a.len.ptr a.src a.n a.level a.v a.wf).run m =
        .ok (result r.status, v)) ∧ Post m a r v ∧
      (result r.status = 0 → r.status = .streamEnd ∧
        Bzip2.Spec.Format.ValidCompression a.level.toNat a.input.data.toList
          r.produced.data.toList) := by
  have fit : Fits E m := fits_reuse hstack (by omega) (by
    intro t reach _ b o hb live
    exact reached_below hplace hE hstack hbase hroom reach b o hb)
  exact BZ2_bzBuffToBuffCompress_refines E c m a hs
    ⟨api, heap_default hplace hE hstack hbase hroom, fit⟩

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress
