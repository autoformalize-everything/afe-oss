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
  {Valid : GlobalState → Prop} {writes : FreeWrites}

theorem FreeEffect.isLive_other (effect : FreeEffect writes s p t) {id : BlockId}
    (h : id ≠ p.id) :
    isLive t id = isLive s id := by
  have frame := effect.frame id h
  cases hb : s.mem.mem[id]? with
  | none =>
    rw [hb] at frame
    simp [isLive, hb, frame]
  | some b =>
    cases b with
    | dead =>
      rw [hb] at frame
      simp [isLive, hb, frame]
    | live b =>
      rw [hb] at frame
      obtain ⟨_, ht, _, _⟩ := frame
      simp [isLive, hb, ht]

private theorem count_free (effect : FreeEffect writes s p t) (hn : pool.Nodup)
    (hm : p.id ∈ pool)
    (hl : isLive s p.id = true) :
    pool.countP (isLive t) + 1 = pool.countP (isLive s) := by
  induction pool with
  | nil => cases hm
  | cons id rest ih =>
    obtain ⟨hne, hrest⟩ := List.nodup_cons.mp hn
    by_cases h : id = p.id
    · subst id
      have dead : isLive t p.id = false := by simp [isLive, effect.retired]
      rw [List.countP_cons_of_pos hl, List.countP_cons_of_neg (by simp [dead])]
      congr 1
      apply List.countP_congr
      intro x hx
      have hx' : x ≠ p.id := fun eq => hne (eq ▸ hx)
      rw [effect.isLive_other hx']
    · have he := effect.isLive_other h
      have ht := ih hrest ((List.mem_cons.mp hm).resolve_left (Ne.symm h))
      rw [List.countP_cons, List.countP_cons, he]
      omega

theorem FreeEffect.count (effect : FreeEffect writes s p t) (hn : pool.Nodup)
    (ha : Allocation s pool p) (f : Option Nat) :
    (decode pool f t).live + 1 = (decode pool f s).live := by
  obtain ⟨block, hb⟩ := ha.live
  exact count_free effect hn ha.member (by simp [isLive, hb])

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

private theorem FreeStep.count (h : FreeStep writes pool s p t)
    (hp : p ≠ nullPtr) (hn : pool.Nodup) (f : Option Nat) :
    (decode pool f t).live + 1 = (decode pool f s).live := by
  obtain ⟨ha, effect⟩ := h.resolve_left (fun hnull => hp hnull.1)
  exact effect.count hn ha f

/-- On an initialized stream all four allocations are present. The exact decrease
excludes any reliance on truncation of the Oracle's natural-number subtraction. -/
theorem bzCompressEnd_refines {X : Env} (hX : FreeSpec X pool fp ctx Valid writes)
    (hv : Valid s) (h : Ready s pool p e a b c fp ctx)
    (hr : CloseReadOnly writes p e) (hn : pool.Nodup)
    (ha : a ≠ nullPtr) (hb : b ≠ nullPtr) (hc : c ≠ nullPtr)
    (state : Compress.State) (failIn : Option Nat) :
    ∃ t u, (sem X (args p) : StateT GlobalState PoisonOr _) s =
        .value (.cons (v32 Status.ok.code) .nil, t) ∧
      CloseFrees writes pool s a b c e u ∧ Valid u ∧ Cleared u p t ∧
      Field t p 48 nullPtr ∧
      (decode pool failIn t).live + 4 = (decode pool failIn s).live ∧
      decode pool failIn t = Compress.close state (decode pool failIn s) := by
  obtain ⟨t, u, run, frees, valid, clear, field⟩ := safe hX hv h hr
  have count : (decode pool failIn t).live + 4 = (decode pool failIn s).live := by
    obtain ⟨_, _, _, f1, f2, f3, estate, f4⟩ := frees
    rw [decode_clear clear]
    have h1 := f1.count ha hn failIn
    have h2 := f2.count hb hn failIn
    have h3 := f3.count hc hn failIn
    have h4 := f4.count hn estate failIn
    omega
  refine ⟨t, u, run, frees, valid, clear, field, count, ?_⟩
  simp only [Compress.close, Alloc.give, decode] at count ⊢
  congr 1
  omega

end Bzip2LeanMLIR.Fn.BZ2_bzCompressEnd
