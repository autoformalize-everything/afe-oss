import fn.BZ2_bzclose.Contract

/-!
# `BZ2_bzclose`: what the inner closes leave (`bzlib.c:1525-1530`)

`Ended Lb B W m t` says that the objects of `B` have ended and nothing else of the caller's has
changed but bytes in `W`.

* `Ended.call`: `fclose` after it. `Ended.pop`: the end of `bzerr` after it.
* `ended_read`: `BZ2_bzReadClose` on a read handle leaves it.
* `ended_write`: so does a `BZ2_bzWriteClose` that answers `BZ_OK`, and `Kept` is what one that
  fails leaves.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzclose

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Region Shape AgreeOn)
open Bzip2.Oracle.Stdio (File Handle Writer Code)
open BZ2_compressBlock (Layout)
open BZ2_bzWriteOpen (WriteRep HeapBlock blocks objects errPtr setErr)
open BZ2_bzWrite (setBoth block_object stream_mem setErr_ne write_same)
open BZ2_bzWriteClose64 (Counters Path successMem closed freed setErr_same)
open BZ2_bzCompressInit (kill kill_ne get?_write_ne)
open BZ2_bzwrite (slot inside inside_old pop_other pop_agree pop_same)

variable {E : Env} {Lb : Lib} {m t u : Mem} {B : List Nat} {W : Region}

/-! ## Any call, and the return -/

/-- The objects of `B` are the caller's, whole. -/
def Whole (Lb : Lib) (B : List Nat) (m : Mem) : Prop :=
  ∀ b ∈ B, b < m.size ∧ ∀ i, ¬ Lb.Own m b i

/-- A call of the C library after the closes. -/
theorem Ended.call (h : Ended Lb B W m t) (hB : Whole Lb B m) (s : Lb.Step .none t u) :
    Ended Lb B W m u where
  ready := s.ready
  size_le := h.size_le.trans s.size_le
  dead b hb := by
    obtain ⟨x, hx, hl⟩ := h.dead b hb
    obtain ⟨lt, no⟩ := hB b hb
    exact ⟨x, s.object hx (fun i c => (h.own b i c).elim (no i) fun ge => by omega)
      fun _ => id, hl⟩
  keeps b i o ho hb hi := by
    obtain ⟨o1, h1, s1, e1⟩ := h.keeps b i o ho hb hi
    have lt := Stdio.lt_size ho
    obtain ⟨o2, h2, s2, e2⟩ :=
      s.keeps b i o1 h1 fun c => (h.own b i c).elim hi fun ge => by omega
    exact ⟨o2, h2, ⟨s2.size.trans s1.size, s2.kind.trans s1.kind, s2.live.trans s1.live,
      s2.writable.trans s1.writable, s2.addr.trans s1.addr⟩, fun n => (e2 id).trans (e1 n)⟩
  own b i c := by
    rcases s.own b i c with c | ge
    · exact h.own b i c
    · exact .inr (h.size_le.trans ge)
  stack := h.stack.trans s.stack
  std d f c := s.std d f (h.std d f c)

/-- What `bzerr` may take, seen from the caller. -/
def Slot (m : Mem) : Region := fun b _ => b = m.size

theorem pushed (hc : Callees E Lb) (hr : Lb.Ready m) :
    Lb.Ready (inside E m) ∧ Lb.Own (inside E m) = Lb.Own m ∧
      (∀ d f F, Lb.Holds d f F m → Lb.Holds d f F (inside E m)) ∧
      ∀ d f, Lb.Std d f m → Lb.Std d f (inside E m) :=
  hc.frame hr (AgreeOn.push m (slot E m))

theorem slot_apart (hc : Callees E Lb) (hr : Lb.Ready m) (i : Nat) :
    ¬ Lb.Own (inside E m) m.size i := by
  rw [(pushed hc hr).2.1]
  exact fun c => (Nat.lt_irrefl _) (hc.own_lt hr c)

/-- The end of `bzerr` keeps every stream. -/
theorem popped (hc : Callees E Lb) (hr : Lb.Ready m) (h : Ended Lb B W (inside E m) t) :
    Lb.Ready (killStack m.size t) ∧ Lb.Own (killStack m.size t) = Lb.Own t ∧
      (∀ d f F, Lb.Holds d f F t → Lb.Holds d f F (killStack m.size t)) ∧
      ∀ d f, Lb.Std d f t → Lb.Std d f (killStack m.size t) :=
  hc.frame h.ready (pop_agree h.stack fun i c =>
    (h.own _ _ c).elim (slot_apart hc hr i) fun ge => by
      simp only [inside, Array.size_push] at ge; omega)

/-- **The return**: the caller does not see `bzerr`. -/
theorem Ended.pop (hc : Callees E Lb) (hr : Lb.Ready m) (hB : ∀ b ∈ B, b < m.size)
    (h : Ended Lb B (Slot m) (inside E m) t) : Ended Lb B .none m (killStack m.size t) := by
  obtain ⟨-, own, -, std⟩ := pushed (E := E) hc hr
  obtain ⟨ready', own', -, std'⟩ := popped hc hr h
  have same := pop_same h.stack
  refine ⟨ready', same.1, ?_, ?_, ?_, same, fun d f c => std' d f (h.std d f (std d f c))⟩
  · intro b hb
    obtain ⟨x, hx, hl⟩ := h.dead b hb
    exact ⟨x, (pop_other h.stack (hB b hb).ne).trans hx, hl⟩
  · intro b i o ho hb hi
    have lt := Stdio.lt_size ho
    obtain ⟨x, hx, sh, eq⟩ := h.keeps b i o ((inside_old lt).trans ho) hb (by rwa [own])
    exact ⟨x, (pop_other h.stack lt.ne).trans hx, sh, fun _ => eq lt.ne⟩
  · intro b i c
    rw [own'] at c
    rcases h.own b i c with c | ge
    · exact .inl (by rwa [own] at c)
    · exact .inr (by simp only [inside, Array.size_push] at ge; omega)

/-! ## `BZ2_bzWriteClose` -/

/-- A step within the handle's blocks and `bzerr`, before they end. -/
theorem Ended.of_step {W' : Region} (s : Lb.Step W' m u) (hW : ∀ b i, b ∉ B → W' b i → W b i)
    (ready : Lb.Ready t) (own : Lb.Own t = Lb.Own u)
    (size : t.size = u.size) (stack : Mem.Same u t) (std : ∀ d f, Lb.Std d f u → Lb.Std d f t)
    (dead : ∀ b ∈ B, ∃ x, t[b]? = some x ∧ x.live = false)
    (rest : ∀ b x, b ∉ B → u[b]? = some x → ∃ x', t[b]? = some x' ∧ Shape x x' ∧
      ∀ i, ¬ W b i → x'.bytes[i]? = x.bytes[i]?) :
    Ended Lb B W m t where
  ready := ready
  size_le := size ▸ s.size_le
  dead := dead
  keeps b i o ho hb hi := by
    obtain ⟨o1, h1, s1, e1⟩ := s.keeps b i o ho hi
    obtain ⟨o2, h2, s2, e2⟩ := rest b o1 hb h1
    exact ⟨o2, h2, ⟨s2.size.trans s1.size, s2.kind.trans s1.kind, s2.live.trans s1.live,
      s2.writable.trans s1.writable, s2.addr.trans s1.addr⟩,
      fun n => (e2 i n).trans (e1 fun w => n (hW b i hb w))⟩
  own b i c := s.own b i (own ▸ c)
  stack := s.stack.trans stack
  std d f c := std d f (s.std d f c)

variable {L : Layout} {f : Ptr} {h : Handle} {w : Writer} {e : Option BZ2_bzDecompressInit.Address}

/-- With null counters a close steps from its start to the last assignment of the code, in the
handle's blocks. -/
theorem path_step {v : Option Bzip2.Oracle.Stdio.Counts} (p : Path Lb L f noCounters m v u) :
    Lb.Step (fun b _ => b ∈ blocks L) m u := by
  obtain ⟨x, s, s'⟩ := p.before
  have s' : Lb.Step (fun b _ => b ∈ blocks L) x u := by
    split at s' <;> exact s'
  exact (s.trans s').mono fun b i c => c.elim False.elim id

/-- The frees do not touch another object. -/
theorem closed_other {b : Nat} (hb : b ∉ blocks L) (m : Mem) : (closed L m)[b]? = m[b]? := by
  simp only [blocks, List.mem_cons, List.not_mem_nil, or_false, not_or] at hb
  simp only [closed, freed, BZ2_bzCompressEnd.Layout.clearState, Layout.teardown, kill,
    Array.getElem?_modify, Ne.symm hb.1, Ne.symm hb.2.1, Ne.symm hb.2.2.1, Ne.symm hb.2.2.2.1,
    Ne.symm hb.2.2.2.2, ↓reduceIte]

/-- And each of the handle's blocks has ended. -/
theorem closed_dead {b : Nat} {x : Obj} (hb : b ∈ blocks L) (hx : m[b]? = some x) :
    ∃ y, (closed L m)[b]? = some y ∧ y.live = false := by
  simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  simp only [closed, freed, BZ2_bzCompressEnd.Layout.clearState, Layout.teardown, kill,
    Array.getElem?_modify, hx]
  rcases hb with rfl | rfl | rfl | rfl | rfl <;> split_ifs <;>
    first
    | exact ⟨_, rfl, rfl⟩
    | exact absurd rfl ‹_›

theorem closed_size (m : Mem) : (closed L m).size = m.size := by
  simp [closed, freed, BZ2_bzCompressEnd.Layout.clearState, kill]

/-- `BZ_SETERR` does not touch an object that is neither `*bzerror`'s nor the handle's. -/
theorem both_other {n b : Nat} (h1 : ∀ x, e = some x → x.block ≠ b) (h2 : n ≠ b)
    (v : BitVec 32) (m : Mem) : (setBoth e n v m)[b]? = m[b]? := by
  unfold setBoth
  rw [get?_write_ne h2, setErr_ne h1]

/-- An object keeps its shape under `BZ_SETERR`. -/
theorem both_shape {n b : Nat} {x : Obj} (hx : m[b]? = some x) (v : BitVec 32) :
    ∃ y, (setBoth e n v m)[b]? = some y ∧ Shape x y := by
  have one (a : BZ2_bzDecompressInit.Address) (i : Nat) (bs : List Byte) {m : Mem} {x : Obj}
      (hx : m[b]? = some x) :
      ∃ y, (BZ2_bzDecompressInit.write m a i bs)[b]? = some y ∧ Shape x y := by
    unfold BZ2_bzDecompressInit.write
    rw [Array.getElem?_modify, hx]
    split
    · exact ⟨_, rfl, StackNeutral.writeBytes_size _ _ _, rfl, rfl, rfl, rfl⟩
    · exact ⟨_, rfl, .refl _⟩
  unfold setBoth
  cases e with
  | none => exact one _ _ _ hx
  | some a =>
    obtain ⟨y, hy, s⟩ := one a 0 (encode 32 v) hx
    obtain ⟨z, hz, s'⟩ := one ⟨n, 0⟩ 5096 (encode 32 v) hy
    exact ⟨z, hz, s'.size.trans s.size, s'.kind.trans s.kind, s'.live.trans s.live,
      s'.writable.trans s.writable, s'.addr.trans s.addr⟩

/-- **A `BZ2_bzWriteClose` that answers `BZ_OK`** ends the handle's five blocks and nothing else,
and every stream holds what it held. `s` is what came before the last assignment of the code. -/
theorem ended_write (hc : Callees E Lb) (hr : Lb.Ready m)
    (s : Lb.Step (fun b i => b ∈ blocks L ∨ Slot m b i) (inside E m) u)
    (rep : WriteRep E Lb L f h w u)
    (he : ∀ x, e = some x → x.block = m.size) :
    Ended Lb (blocks L) (Slot m) (inside E m) (successMem L noCounters e w u) ∧
      ∀ d g F, Lb.Holds d g F u → Lb.Holds d g F (successMem L noCounters e w u) := by
  change Ended _ _ _ _ (closed L (setBoth e L.stream.block 0 u)) ∧
    ∀ d g F, _ → Lb.Holds d g F (closed L (setBoth e L.stream.block 0 u))
  have nslot : ∀ i, ¬ Lb.Own u m.size i := fun i =>
    s.apart (by simp [inside]) (slot_apart hc hr i)
  have other : ∀ b, b ∉ blocks L → b ≠ m.size →
      (closed L (setBoth e L.stream.block 0 u))[b]? = u[b]? := fun b hb ne => by
    rw [closed_other hb]
    exact both_other (fun x hx c => ne (c.symm.trans (he x hx)))
      (fun c => hb (c ▸ stream_mem L)) _ _
  have dead : ∀ b ∈ blocks L, ∃ x, (closed L (setBoth e L.stream.block 0 u))[b]? = some x ∧
      x.live = false := fun b hb => by
    obtain ⟨x, hx, -⟩ := rep.heap b hb
    obtain ⟨y, hy, -⟩ := both_shape (e := e) (n := L.stream.block) hx 0
    exact closed_dead hb hy
  have rest : ∀ b x, b ∉ blocks L → u[b]? = some x →
      ∃ x', (closed L (setBoth e L.stream.block 0 u))[b]? = some x' ∧ Shape x x' ∧
        ∀ i, ¬ Slot m b i → x'.bytes[i]? = x.bytes[i]? := fun b x hb hx => by
    by_cases ne : b = m.size
    · obtain ⟨y, hy, sh⟩ := both_shape (e := e) (n := L.stream.block) hx 0
      exact ⟨y, (closed_other hb _).trans hy, sh, fun _ n => absurd ne n⟩
    · exact ⟨x, (other b hb ne).trans hx, .refl x, fun _ _ => rfl⟩
  have size : (closed L (setBoth e L.stream.block 0 u)).size = u.size := by
    rw [closed_size]
    unfold setBoth setErr BZ2_bzDecompressInit.write
    cases e <;> simp [Option.elim]
  have same : Mem.Same u (closed L (setBoth e L.stream.block 0 u)) := by
    refine ⟨size.ge, fun b => ?_⟩
    unfold Mem.stackSize
    by_cases hb : b ∈ blocks L
    · obtain ⟨x, hx, hk, -⟩ := rep.heap b hb
      obtain ⟨y, hy, ly⟩ := dead b hb
      rw [hx, hy]
      simp [hk, ly]
    · cases hx : u[b]? with
      | none =>
        rw [Array.getElem?_eq_none_iff.mpr (by rw [size]; exact Array.getElem?_eq_none_iff.mp hx)]
      | some x =>
        obtain ⟨y, hy, sh, -⟩ := rest b x hb hx
        rw [hy]
        simp only [sh.live, sh.kind, sh.size]
  obtain ⟨ready, own, holds, std⟩ := hc.frame s.ready
    (m' := closed L (setBoth e L.stream.block 0 u)) ⟨size.ge, fun b i o ho hi =>
      ⟨o, (other b (fun hb => rep.apart b (block_object hb) i hi)
        (fun c => nslot i (c ▸ hi))).trans ho, .refl o, rfl⟩⟩
  exact ⟨.of_step s (fun b i nb c => c.resolve_left nb) ready own size same std dead rest,
    holds⟩

/-! ## `BZ2_bzReadClose` -/

/-- **`BZ2_bzReadClose` on a read handle** ends the handle's objects and nothing else. -/
theorem ended_read {a : Args} {s : BZ2_bzDecompress.OState} {n : Nat}
    (hu : BZ2_bzReadClose.Untouched Lb (inside E m) t) (size : t.size = (inside E m).size)
    (stack : Mem.Same (inside E m) t)
    (c : BZ2_bzReadClose.Closed Lb (inside E m) (a.reading m) h s n B t) :
    Ended Lb B (Slot m) (inside E m) t where
  ready := hu.ready
  size_le := size.ge
  dead := c.dead
  keeps b i o ho hb _ := by
    obtain ⟨o', h', l, wr, k, z, ad, by_⟩ := c.rest b o hb ho
    exact ⟨o', h', ⟨z, k, l, wr, ad⟩, fun ne => by_ i fun q => ne q.1⟩
  own b i q := .inl (hu.own ▸ q)
  stack := stack
  std := hu.std

end Bzip2.Bridge.Fn.BZ2_bzclose
