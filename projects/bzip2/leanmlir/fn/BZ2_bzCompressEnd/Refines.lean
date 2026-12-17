import BZ2_bzCompressEnd.Safe
import Bzip2.Oracle.Stream.Compress

/-!
# Refinement of `Bzip2.Oracle.Stream.Compress.close` (`bzlib.c:468-484`)

The allocator counts live blocks in its pool. The pool can include other streams'
allocations and dead blocks, in any order. The failure schedule is an external parameter
because only allocations consult it. The oracle ignores the compressor state at close,
so the result holds for every mode and every choice of the other compressor fields.
-/

namespace Bzip2LeanMLIR.Fn.BZ2_bzCompressEnd

open LeanMLIR Bzip2LeanMLIR.CFG Bzip2.Oracle.Stream

/-- Liveness of an allocation according to SLLVM memory. -/
def isLive (s : GlobalState) (id : BlockId) : Bool :=
  match s.mem.mem[id]? with
  | some (.live _) => true
  | _ => false

/-- The Oracle allocator represented by the caller's pool and failure schedule. -/
def decode (pool : List BlockId) (failIn : Option Nat) (s : GlobalState) : Alloc :=
  { live := pool.countP (isLive s), failIn }

variable {s t : GlobalState} {p e a b c fp ctx : Pointer} {pool : List BlockId}

private theorem count_release (hn : pool.Nodup) (hm : p.id ∈ pool)
    (hl : isLive s p.id = true) :
    pool.countP (isLive (release s p)) + 1 = pool.countP (isLive s) := by
  induction pool with
  | nil => cases hm
  | cons id rest ih =>
    obtain ⟨hne, hrest⟩ := List.nodup_cons.mp hn
    by_cases h : id = p.id
    · subst id
      have dead : isLive (release s p) p.id = false := by simp [isLive, release]
      rw [List.countP_cons_of_pos hl, List.countP_cons_of_neg (by simp [dead])]
      congr 1
      apply List.countP_congr
      intro x hx
      have hx' : x ≠ p.id := fun eq => hne (eq ▸ hx)
      rw [isLive, release_other _ _ _ hx']
      rfl
    · have he : isLive (release s p) id = isLive s id := by
        rw [isLive, release_other _ _ _ h]
        rfl
      have ht := ih hrest ((List.mem_cons.mp hm).resolve_left (Ne.symm h))
      rw [List.countP_cons, List.countP_cons, he]
      omega

theorem decode_release (hn : pool.Nodup) (ha : Allocation s pool p) (f : Option Nat) :
    (decode pool f (release s p)).live + 1 = (decode pool f s).live := by
  obtain ⟨block, hb⟩ := ha.live
  exact count_release hn ha.member (by simp [isLive, hb])

theorem decode_clear (hc : Cleared s p t) (pool : List BlockId) (f : Option Nat) :
    decode pool f t = decode pool f s := by
  obtain ⟨block, hb, rfl⟩ := hc
  unfold decode
  congr 1
  apply List.countP_congr
  intro id _
  by_cases h : id = p.id
  · subst id
    simp [isLive, hb]
  · simp only [isLive, Std.HashMap.getElem?_insert, beq_iff_eq, Ne.symm h, ↓reduceIte]

private theorem CanFree.count {keep : List BlockId} (h : CanFree s pool p keep)
    (hp : p ≠ nullPtr) (hn : pool.Nodup) (f : Option Nat) :
    (decode pool f (releaseIf s p)).live + 1 = (decode pool f s).live := by
  rw [releaseIf, ite_eq_right (mt (same_iff _ _).mp hp)]
  exact decode_release hn ((h.resolve_left hp).1) f

/-- On an initialized stream all four allocations are present. The exact decrease
excludes any reliance on truncation of the Oracle's natural-number subtraction. -/
theorem bzCompressEnd_refines {X : Env} (hX : FreeSpec X pool fp ctx)
    (h : Ready s pool p e a b c fp ctx) (hn : pool.Nodup)
    (ha : a ≠ nullPtr) (hb : b ≠ nullPtr) (hc : c ≠ nullPtr)
    (state : Compress.State) (failIn : Option Nat) :
    ∃ t, (sem X (args p) : StateT GlobalState PoisonOr _) s =
        .value (.cons (v32 Status.ok.code) .nil, t) ∧
      Cleared (release (release (release (release s a) b) c) e) p t ∧
      Field t p 48 nullPtr ∧
      (decode pool failIn t).live + 4 = (decode pool failIn s).live ∧
      decode pool failIn t = Compress.close state (decode pool failIn s) := by
  obtain ⟨t, run, clear, field⟩ := safe hX h
  have bLive := h.first.preserve_next (by simp) h.second
  have cLive := bLive.preserve_next (by simp) (h.first.preserve_next (by simp) h.third)
  have eLive := cLive.preserve_alloc (by simp)
    (bLive.preserve_alloc (by simp) (h.first.preserve_alloc (by simp) h.estate))
  have count : (decode pool failIn t).live + 4 = (decode pool failIn s).live := by
    rw [decode_clear clear]
    unfold freeArrays
    have h1 := h.first.count ha hn failIn
    have h2 := bLive.count hb hn failIn
    have h3 := cLive.count hc hn failIn
    have h4 := decode_release hn eLive failIn
    omega
  refine ⟨t, run, ?_, field, count, ?_⟩
  · simpa only [freeArrays, releaseIf, same_false ha, same_false hb, same_false hc,
      Bool.false_eq_true, ↓reduceIte] using clear
  · simp only [Compress.close, Alloc.give, decode] at count ⊢
    congr 1
    omega

end Bzip2LeanMLIR.Fn.BZ2_bzCompressEnd
