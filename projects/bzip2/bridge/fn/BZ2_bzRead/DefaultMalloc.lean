import fn.BZ2_bzRead.Contract

/-!
# `BZ2_decompress`'s `Spec` and the addresses of `pos`: no usual `malloc` meets its precondition

`BZ2_decompress`'s `Spec` (`fn/BZ2_decompress/Spec.lean`) asks for `CallEnv`, and `CallEnv.alloc`
(`fn/BZ2_decompress/RunCall.lean`) for the block arrays' allocations in every memory with the local
`pos` (`decompress.c:310`) pushed at **any** address, not only at the one `alloca` gives it,
`E.stackPlace m 6`. In some of these memories an allocator cannot succeed:

* `no_reading_above`: one that puts a new block above every live object, as both of the bridge's
  placements do (`above_fresh`, which is `Libc.malloc`'s, and `above_reuse`): there is no address
  above a `pos` at `2 ^ 64 - 16`;
* `no_reading_blind`: one that chooses without looking at where stack objects are, as an allocator
  that keeps books of its own heap does: `pos` may be at the address it chooses.

So with such a `malloc`, and an Oracle allocator that lets the next allocation succeed, there is
no reading (`Reads`) of a call from the header (`idx s.pc ≤ 3`), and `BZ2_decompress`'s `Spec` says
nothing of that call. `HeaderCall` of `BZ2_bzDecompress` and `Mallocs` here have the same clause
because of it. This is why `results/BZ2_bzRead.toml` stops at L2 (`blocked`).

The theorems do not cover an allocator that sees where `pos` is and places its blocks around it, nor
an Oracle allocator that lets the next allocation fail.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzRead

open Bzip2.Bridge
open Bzip2.Oracle.Stream.Decompress.Machine (getBits fill)
open Bzip2.Bridge.Fn.BZ2_decompress (Layout PState Ghost Locals At Reg Frame Own kept posObj idx
  CallEnv ReadsLevel BeforeAlloc frame_put at_put)
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes putBytes_get?)

/-- `E`'s `malloc` is the bridge's, with the placement `place`. -/
def UsesPlacement (E : Env) (place : Placement) (base : Nat) : Prop :=
  ∃ other, ∀ args, E.call "malloc" args = Libc.extAt place other "malloc" args base

/-- `place` puts a new object above every live one. -/
def Above (place : Placement) (base : Nat) : Prop :=
  ∀ (m : Mem) (n b : Nat) (o : Obj), m[b]? = some o → o.live = true →
    Mem.addrOf base m b < place m n

/-- `place` does not look at the addresses of stack objects. -/
def Blind (place : Placement) : Prop :=
  ∀ (m m' : Mem) (n : Nat), m.size = m'.size →
    (∀ (b : Nat) (o : Obj), m[b]? = some o → ∃ a, m'[b]? = some { o with addr := a } ∧
      (o.kind ≠ .stack → a = o.addr)) → place m n = place m' n

theorem above_fresh (base : Nat) : Above (Placement.fresh base) base := by
  intro m n b o h _
  have h1 := Mem.past_le_top (base := base) h
  have h2 := Mem.top_mono base m (j := b + 1) (k := m.size) (Mem.mem_lt_size h)
  have h3 := Mem.past_gt (Mem.addrOf base m b) o.bytes.size
  unfold Placement.fresh
  omega

theorem above_reuse (base : Nat) : Above (Placement.reuse base) base := by
  intro m n b o h l
  have h1 := Placement.reuse_above_live (base := base) n h l
  have h3 := Mem.past_gt (Mem.addrOf base m b) o.bytes.size
  omega

/-- The memory at the level byte (`decompress.c:206`), at level 1, with `pos` at `addr`. -/
def atLevel (L : Layout) (m : Mem) (addr : Nat) : Mem :=
  putBytes (m.push (posObj addr)) L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 1))

/-- `pos` is in it, live and at `addr`. -/
theorem atLevel_pos (L : Layout) (m : Mem) (addr : Nat) :
    ∃ o, (atLevel L m addr)[m.size]? = some o ∧ o.live = true ∧ o.addr = some addr := by
  unfold atLevel
  rw [putBytes_get?, Array.getElem?_push_size]
  by_cases e : m.size = L.db
  · exact ⟨_, by simp [e]; rfl, rfl, rfl⟩
  · exact ⟨posObj addr, by simp [e], rfl, rfl⟩

/-- How many bytes the first allocation asks for at level 1. -/
def firstSize (s : PState) : Nat := if s.small then 200000 else 400000

/-- **If `malloc` refuses at one address of `pos`, `CallEnv` does not hold.** -/
theorem no_callEnv {E : Env} {place : Placement} {base : Nat} (hE : UsesPlacement E place base)
    {L : Layout} {g : Ghost} {s : PState} {m : Mem} (name : L.allocName = "default_bzalloc")
    (early : idx s.pc ≤ 3) (reg : ∀ addr, Reg (m.push (posObj addr)) L.db L.d 64144) (ok : s.alloc.take ≠ none)
    (addr : Nat)
    (bad : Placement.valid base (atLevel L m addr) (firstSize s)
      (place (atLevel L m addr) (firstSize s)) = false) :
    ¬ CallEnv E L g s m := by
  intro env
  have calls := env.alloc early addr { s with bsLive := 8, bsBuff := 49 } _ (Frame.refl _ _) rfl
  have lvl : ReadsLevel { s with bsLive := 8, bsBuff := 49 } 1 := by
    have f : fill { s with bsLive := 8, bsBuff := 49, pc := .magic4 } 8 =
        { s with bsLive := 8, bsBuff := 49, pc := .magic4 } := by
      rw [fill]; simp
    refine ⟨49, BZ2_decompress.gbDrop { s with bsLive := 8, bsBuff := 49, pc := .magic4 } 8, ?_,
      by decide⟩
    rw [BZ2_decompress.getBits_run, f, ite_eq_left (le_refl 8)]
    congr 2
    show ((49 : UInt32) >>> (8 - 8 : Nat).toUInt32) &&& ((1 <<< (8 : Nat).toUInt32) - 1) = 49
    decide
  have len : (encode 32 (BitVec.ofNat 32 1)).length = 4 := BZ2_decompress.enc32_length _
  have F : Frame (BeforeAlloc L) (m.push (posObj addr)) (atLevel L m addr) := by
    refine (frame_put _ _ _ _).mono fun b k c => ?_
    rw [len] at c
    obtain ⟨c1, c2, c3⟩ := c
    exact Or.inr (Or.inl ⟨c1, by omega, by omega⟩)
  have lat : At (atLevel L m addr) L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 1)) := by
    obtain ⟨o, h1, h2, h3, h4⟩ := reg addr
    exact at_put (n := 4) ⟨o, h1, h2, h3, by omega⟩ (by omega)
  have c := calls _ 1 F lvl (le_refl _) (by omega) lat
  -- the first allocation succeeds, says the Oracle
  have first : ∃ r, BZ2_decompress.Allocates E L s.alloc (firstSize s) (atLevel L m addr) r := by
    unfold firstSize
    dsimp only at c
    split at c
    · rename_i h
      obtain ⟨r, _, h1, _⟩ := c
      rw [ite_eq_left h]
      exact ⟨r, h1⟩
    · rename_i h
      obtain ⟨r, h1⟩ := c
      rw [ite_eq_right h]
      exact ⟨r, h1⟩
  obtain ⟨r, al⟩ := first
  have call := al.call
  rw [ite_eq_left name] at call
  obtain ⟨other, hE⟩ := hE
  have hz : default_bzalloc.bytes (BitVec.ofNat 32 (firstSize s)) 1 =
      BitVec.ofNat 64 (firstSize s) := by
    unfold firstSize
    split <;> decide
  have ht : (BitVec.ofNat 64 (firstSize s)).toNat = firstSize s := by
    unfold firstSize
    split <;> decide
  unfold default_bzalloc.Malloc at call
  rw [hz, hE] at call
  unfold Libc.extAt Libc.mallocAt at call
  simp only [Val.asInt, ↓reduceDIte, run_bind, run_pure,
    Bits.run_defd (a := Bits.ofBitVec _) _ _ rfl, Bits.ofBitVec_val, run_get, ht, bad] at call
  have null : r.ptr = .null := by
    injection call with call
    injection call with call _
    injection call with call
    exact call.symm
  -- and `malloc` returned null
  have mt := al.matchesOracle
  unfold BZ2_bzDecompressInit.Allocation.Matches at mt
  cases t : s.alloc.take with
  | none => exact ok t
  | some a' =>
    rw [t] at mt
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp mt.1
    unfold BZ2_bzDecompressInit.Allocation.ptr at null
    rw [hd] at null
    cases null

/-- **No reading with a `malloc` that places above every live object**: `BZ2_decompress`'s `Spec`
says nothing of a call from the header. `Libc.malloc` is one (`above_fresh`). -/
theorem no_reading_above {E : Env} {place : Placement} {base : Nat}
    (hE : UsesPlacement E place base) (above : Above place base) {L : Layout} {g : Ghost}
    {x : Locals} {s : PState} {m : Mem} {args : List Val} (name : L.allocName = "default_bzalloc")
    (early : idx s.pc ≤ 3) (ok : s.alloc.take ≠ none) :
    ¬ BZ2_decompress.Reads E args m L g x s := by
  rintro ⟨-, -, between, env, -⟩
  refine no_callEnv hE name early (fun a => (between.rep a).core.dreg) ok (2 ^ 64 - 16) ?_ env
  obtain ⟨o, h, l, a⟩ := atLevel_pos L m (2 ^ 64 - 16)
  have up := above _ (firstSize s) _ _ h l
  have e : Mem.addrOf base (atLevel L m (2 ^ 64 - 16)) m.size = 2 ^ 64 - 16 := by
    unfold Mem.addrOf; rw [h]; simp only [a, Option.getD_some]
  have big : 16 ≤ firstSize s := by unfold firstSize; split <;> omega
  rw [e] at up
  rw [← Bool.not_eq_true]
  intro v
  unfold Placement.valid at v
  simp only [Bool.and_eq_true, decide_eq_true_eq] at v
  omega

/-- **Nor with one that does not look at where stack objects are.** -/
theorem no_reading_blind {E : Env} {place : Placement} {base : Nat}
    (hE : UsesPlacement E place base) (blind : Blind place) {L : Layout} {g : Ghost}
    {x : Locals} {s : PState} {m : Mem} {args : List Val} (name : L.allocName = "default_bzalloc")
    (early : idx s.pc ≤ 3) (ok : s.alloc.take ≠ none) :
    ¬ BZ2_decompress.Reads E args m L g x s := by
  rintro ⟨-, -, between, env, -⟩
  let A := place (atLevel L m 0) (firstSize s)
  refine no_callEnv hE name early (fun a => (between.rep a).core.dreg) ok A ?_ env
  have same : place (atLevel L m A) (firstSize s) = A := by
    refine (blind _ _ _ (by simp [atLevel, putBytes]) fun b o h => ?_).symm
    unfold atLevel at h ⊢
    rw [putBytes_get?] at h ⊢
    rw [Array.getElem?_push] at h ⊢
    by_cases e : b = m.size
    · simp only [e, ↓reduceIte, Option.map_some] at h ⊢
      split at h <;> cases h
      · rename_i c; exact ⟨some A, by simp [posObj, c], fun k => absurd rfl k⟩
      · rename_i c; exact ⟨some A, by simp [posObj, c], fun k => absurd rfl k⟩
    · simp only [e, ↓reduceIte] at h ⊢
      exact ⟨o.addr, h, fun _ => rfl⟩
  obtain ⟨o, h, l, a⟩ := atLevel_pos L m A
  rw [same, ← Bool.not_eq_true]
  intro v
  unfold Placement.valid at v
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at v
  have q := v.2 m.size (Mem.mem_lt_size h)
  simp [h, l, Mem.addrOf, a] at q

end Bzip2.Bridge.Fn.BZ2_bzRead
