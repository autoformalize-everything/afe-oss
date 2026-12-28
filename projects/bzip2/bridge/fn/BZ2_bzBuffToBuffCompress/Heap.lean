import fn.BZ2_bzBuffToBuffCompress.Api
import fn.BZ2_bzBuffToBuffDecompress.Teardown

/-! Reuse the buffer decompressor's allocator. At level nine the overshoot
in arr2 (bzlib.c:178) puts it 136 bytes over that contract's limit. Only
this request and the following ftab request need an extension. -/

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress

open Bzip2.Bridge
open BZ2_bzCompressInit (Allocation Outcome prepared kill size_write size_prepared)
open BZ2_bzBuffToBuffDecompress (Later block maxBlock write_frame stream cleared nullCallbacks)
open BZ2_bzDecompressInit (write Address)
open BZ2_compressBlock (Grown capacity)

def Malloc (E : Env) (t : Mem) (n addr : Nat) : Prop :=
  (E.call "malloc" [.int 64 (Bits.ofBitVec (BitVec.ofNat 64 n))]).run t =
    .ok (.ptr (.mem t.size 0), t.push (block n addr))

/-- Later, also allowing the level-nine arr2 as the fourth new object. -/
def Large (E : Env) (m t : Mem) : Prop :=
  ∃ u addr, Later E m u ∧ u.size = m.size + 3 ∧ Malloc E u 3600136 addr ∧
    Later E (u.push (block 3600136 addr)) t

def Reached (E : Env) (m t : Mem) := Later E m t ∨ Large E m t

structure Heap (E : Env) (m : Mem) : Prop extends BZ2_bzBuffToBuffDecompress.Heap E m where
  overshoot : ∀ u, Later E m u → u.size = m.size + 3 → ∃ addr, Malloc E u 3600136 addr
  last : ∀ u, Large E m u → u.size = m.size + 4 → ∃ addr, Malloc E u 262148 addr

/-- Placement of the local yy with the stream and all four heap objects live.
Grown permits arbitrary stores and extra dead objects. -/
def Fits (E : Env) (m : Mem) : Prop :=
  ∀ t, Reached E m t → t.size = m.size + 5 →
    ∀ u, Grown t u → E.stackPlace u 256 + 256 < 2^64

variable {E : Env} {m t : Mem}

theorem fits_reuse (hp : E.stackPlace = Placement.reuse E.addrBase)
    (hb : E.addrBase < 2^62)
    (room : ∀ t, Reached E m t → t.size = m.size + 5 →
      ∀ b o, t[b]? = some o → o.live = true → E.addr t b + o.bytes.size < 2^62) :
    Fits E m :=
  fun t h z => handle_compress.fits_reuse hp hb (room t h z)

theorem new_of_malloc {n addr b : Nat} (h : Malloc E t n addr) (hn : n < 2^31) (hb : t.size = b) :
    New E t n ⟨t.push (block n addr), some (base b)⟩ (base b) := by
  subst b
  refine ⟨rfl, rfl, rfl, ⟨addr, rfl⟩, ?_⟩
  have e : default_bzalloc.bytes (BitVec.ofNat 32 n) 1 = BitVec.ofNat 64 n := by
    unfold default_bzalloc.bytes
    rw [bsW.toInt_ofNat32 n hn, show (1 : BitVec 32).toInt = 1 from rfl, Int.mul_one]
    exact BitVec.ofInt_natCast ..
  unfold default_bzalloc.Malloc
  rw [e]
  exact h

theorem small_new (h : Heap E m) (l : Later E m t) {n b : Nat} (hn : n ≤ maxBlock)
    (hb : t.size = b) (few : b < m.size + 5) :
    ∃ r, New E t n r (base b) ∧ Later E m r.memory := by
  obtain ⟨addr, a⟩ := h.malloc _ _ l hn
  exact ⟨_, new_of_malloc a (by unfold maxBlock at hn; omega) hb, l.heap (by omega) hn a⟩

theorem arr2_new (h : Heap E m) (l : Later E m t) (z : t.size = m.size + 3)
    {lv : Nat} (hl : lv ≤ 9) :
    ∃ r, New E t (capacity lv) r (twoAt m) ∧ Reached E m r.memory := by
  by_cases hn : capacity lv ≤ maxBlock
  · obtain ⟨r, e, u⟩ := small_new h l hn z (by omega)
    exact ⟨r, e, .inl u⟩
  have eq : capacity lv = 3600136 := by unfold capacity maxBlock at *; omega
  rw [eq]
  obtain ⟨addr, a⟩ := h.overshoot t l z
  exact ⟨_, new_of_malloc a (by decide) z, .inr ⟨t, addr, l, z, a, .refl⟩⟩

theorem tab_new (h : Heap E m) (l : Reached E m t) (z : t.size = m.size + 4) :
    ∃ r, New E t 262148 r (tabAt m) ∧ Reached E m r.memory := by
  rcases l with l | l
  · obtain ⟨r, e, u⟩ := small_new h l (n := 262148) (by decide) z (by omega)
    exact ⟨r, e, .inl u⟩
  obtain ⟨addr, a⟩ := h.last t l z
  obtain ⟨u, p, lu, zu, alloc, lt⟩ := l
  exact ⟨_, new_of_malloc a (by decide) z, .inr ⟨u, p, lu, zu, alloc,
    lt.heap (by rw [Array.size_push]; omega) (by decide) a⟩⟩

theorem later_write (l : Later E m t) (s : Address) (i : Nat) (bs : List Byte) :
    Later E m (write t s i bs) := l.frame (write_frame ..)

theorem allocate (h : Heap E m) (lv : BitVec 32) (hl : lv.toNat ≤ 9) :
    ∃ o, Allocated E m lv o ∧ Reached E m o.ftab.memory := by
  have l : Later E m (installed E m) := by
    unfold installed BZ2_bzDecompressInit.Callbacks.installed
      BZ2_bzDecompressInit.Callbacks.withAlloc
      before cleared
    simp only [nullCallbacks, Option.isNone_none, ↓reduceIte]
    iterate 5 apply later_write
    exact Later.stack (n := 80) .refl (by omega) (by decide)
  obtain ⟨s, hs, ls⟩ := small_new h l (n := 55768) (by decide) (installed_size E m) (by omega)
  have lp : Later E m (prepared s.memory (base m.size) (stateAt m)) := by
    unfold prepared
    dsimp only
    iterate 4 apply later_write
    exact ls
  have zp : (prepared s.memory (base m.size) (stateAt m)).size = m.size + 2 := by
    rw [size_prepared, hs.size, installed_size]
  obtain ⟨x, hx, lx⟩ := small_new h lp (n := 4 * (100000 * lv.toNat))
    (by unfold maxBlock; omega) zp (by omega)
  have l1 : Later E m (x.linked (stateAt m) 24) := later_write lx _ _ _
  have z1 : (x.linked (stateAt m) 24).size = m.size + 3 := by
    rw [Allocation.linked, size_write, hx.size, zp]
  obtain ⟨y, hy, ly⟩ := arr2_new h l1 z1 hl
  have l2 : Reached E m (y.linked (stateAt m) 32) := by
    rcases ly with l | ⟨u, p, lu, zu, a, lt⟩
    · exact .inl (later_write l _ _ _)
    · exact .inr ⟨u, p, lu, zu, a, later_write lt _ _ _⟩
  have z2 : (y.linked (stateAt m) 32).size = m.size + 4 := by
    rw [Allocation.linked, size_write, hy.size, z1]
  obtain ⟨z, hz, lz⟩ := tab_new h l2 z2
  exact ⟨⟨s, x, y, z, kill⟩, ⟨hs, hx, hy, hz⟩, lz⟩

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress
