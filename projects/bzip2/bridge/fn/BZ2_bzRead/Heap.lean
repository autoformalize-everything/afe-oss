import fn.BZ2_bzRead.Contract

/-!
# `BZ2_bzRead`: what `BZ2_bzDecompress` asks of the allocator

`header_call`: `HeaderCall` (`fn/BZ2_bzDecompress/PassParser.lean`), from `Mallocs`. It is
`header_call` of `fn/BZ2_bzBuffToBuffDecompress/Heap.lean` with failures: each of the two calls of
`malloc` in the small mode may fail, and the second is made in either case
(`decompress.c:212-216`).
-/

namespace Bzip2.Bridge.Fn.BZ2_bzRead

open Bzip2.Bridge
open Bzip2.Oracle.Stream (Alloc)
open Bzip2.Bridge.Fn.BZ2_decompress (Layout PState At Reg Preserves Frame GrowingFrame Allocates
  AllocationCalls HeapApart IntStorage IntBytes Own kept Disj BeforeAlloc frame_put)
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)
open Bzip2.Bridge.Fn.BZ2_bzDecompressInit (Allocation)
open Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress (Later block maxBlock)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen (Attempt)

/-- One allocation of `BZ2_decompress` (`decompress.c:212-218`), from one `malloc`, which may
fail. -/
theorem allocates {E : Env} {m : Mem} {L : Layout} {a : Alloc} {n : Nat} (one : Attempt E m n a)
    (name : L.allocName = "default_bzalloc") (owns : ∀ b n a, L.owns b 0 .heap n (some a))
    (hn : n ≤ maxBlock) :
    ∃ r : Allocation, Allocates E L a n m r ∧ IntStorage r n ∧ r.after = next a ∧
      (∀ d, r.target = some d → d.block = m.size) ∧
      (r.memory = m ∨ ∃ x, r.memory = m.push (block n x) ∧
        (E.call "malloc" [.int 64 (Bits.ofBitVec (BitVec.ofNat 64 n))]).run m =
          .ok (.ptr (.mem m.size 0), m.push (block n x))) := by
  have call : ∀ r : Allocation,
      (E.call "malloc" [.int 64 (Bits.ofBitVec (BitVec.ofNat 64 n))]).run m =
        .ok (.ptr r.ptr, r.memory) →
      if L.allocName = "default_bzalloc" then
        Fn.default_bzalloc.Malloc E (BitVec.ofNat 32 n) 1 m r.ptr r.memory
      else (E.call L.allocName (BZ2_decompress.allocArgs L n)).run m =
        .ok (.ptr r.ptr, r.memory) := by
    intro r e
    rw [ite_eq_left name]
    have hb : default_bzalloc.bytes (BitVec.ofNat 32 n) 1 = BitVec.ofNat 64 n := by
      unfold default_bzalloc.bytes
      unfold maxBlock at hn
      rw [BZ2_hbCreateDecodeTables.toInt_ofNat32 n (by omega),
        show (1 : BitVec 32).toInt = 1 from rfl, Int.mul_one]
      exact BitVec.ofInt_natCast ..
    unfold default_bzalloc.Malloc
    rw [hb]
    exact e
  unfold Attempt at one
  unfold next
  cases t : a.take with
  | none =>
    rw [t] at one
    refine ⟨⟨m, none, a.afterFailure⟩,
      ⟨Or.inl name, call _ one, ?_, BZ2_bzDecompress.growing_refl _ m,
      (by intro d hd; cases hd), (by intro d hd; cases hd)⟩, (by intro d hd; cases hd), rfl,
      (by intro d hd; cases hd), Or.inl rfl⟩
    unfold Allocation.Matches
    rw [t]
    exact ⟨rfl, rfl⟩
  | some a' =>
    rw [t] at one
    obtain ⟨x, e⟩ := one
    refine ⟨⟨m.push (block n x), some ⟨m.size, 0⟩, a'⟩,
      ⟨Or.inl name, call _ e, ?_, ⟨⟨by simp, fun b => ?_⟩, ?_⟩,
      ?_, ?_⟩, ?_, rfl, ?_, Or.inr ⟨x, rfl, e⟩⟩
    · unfold Allocation.Matches
      rw [t]
      exact ⟨rfl, rfl⟩
    · show Mem.stackSize (m.push (block n x)) b = _
      rw [Mem.stackSize_push]
      split
      · rename_i e
        rw [ite_eq_right (by simp [block]), e, Mem.stackSize_of_ge (le_refl _)]
      · rfl
    · intro b o hb
      have := (Array.getElem?_eq_some_iff.mp hb).1
      exact ⟨o, by dsimp only; rw [Array.getElem?_push, ite_eq_right (by omega), hb],
        rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    · rintro d ⟨⟩
      exact ⟨⟨rfl, block n x, Array.getElem?_push_size, rfl, rfl, by simp [block]⟩,
        Or.inl (le_refl _)⟩
    · rintro d ⟨⟩ obj hb
      have : obj = block n x := by
        exact (show block n x = obj by simpa using hb).symm
      subst obj
      exact owns _ _ _
    · rintro d ⟨⟩ i hi
      refine ⟨.undef, ⟨block n x, Array.getElem?_push_size, by simp [block]; omega, ?_⟩, rfl⟩
      intro k hk
      have : k = 0 := by simp only [List.length_singleton] at hk; omega
      subst k
      simp [block, hi]
    · rintro d ⟨⟩
      rfl

/-- **What `BZ2_bzDecompress` asks of the allocator** while the header is being read. -/
theorem header_call {E : Env} {m : Mem} {L : Layout} {p : PState}
    (h : Mallocs E L.db m p.alloc) (hd : L.d = 0) (name : L.allocName = "default_bzalloc")
    (owns : ∀ b n a, L.owns b 0 .heap n (some a)) (none_ : ∀ b k, ¬ L.heap b k) :
    BZ2_bzDecompress.HeaderCall E L p m := by
  refine ⟨fun p' m' F hk m1 level F1 _ l1 l9 at40 => ?_,
    fun k c => (none_ _ _ c).elim, fun k c => (none_ _ _ c).elim, fun k c => (none_ _ _ c).elim,
    fun k _ _ c => none_ _ _ c⟩
  have ea : p'.alloc = p.alloc := by
    unfold kept at hk
    simp only [Prod.mk.injEq] at hk
    exact hk.2.2.2.2.2.1
  have sz1 : m1.size = m.size + 1 := by rw [F1.size, F.size, Array.size_push]
  have later1 : Later E m m1 :=
    (((Later.refl (E := E) (m0 := m)).stack (n := 6) (by omega) (by decide)).frame F).frame F1
  dsimp only at at40
  rw [hd, Nat.zero_add] at at40
  obtain ⟨tt, ll16, -⟩ := h m1 level later1 l1 l9 at40
  dsimp only
  rw [ea]
  split
  · obtain ⟨r1, al1, -, af1, tg1, me1⟩ := allocates (L := { L with pb := m.size }) ll16 name owns
      (by unfold maxBlock; omega)
    let m2 := putBytes r1.memory L.db (L.d + 3160) (encodePtr r1.ptr)
    have later2 : Later E m m2 := by
      refine Later.frame ?_ (frame_put ..)
      rcases me1 with e | ⟨x, e, run⟩
      · rw [e]; exact later1
      · rw [e]
        exact later1.heap (by omega) (by unfold maxBlock; omega) run
    have at2 : At m2 L.db 40 (encode 32 (BitVec.ofNat 32 level)) := by
      have at1 : At r1.memory L.db 40 (encode 32 (BitVec.ofNat 32 level)) := by
        rcases me1 with e | ⟨x, e, -⟩
        · rw [e]; exact at40
        · rw [e]; exact at40.push _
      refine at1.put ?_
      rw [BZ2_decompress.enc32_length, BZ2_decompress.encodePtr_length, hd]
      exact Or.inr (Or.inl (by omega))
    obtain ⟨-, -, ll4⟩ := h m2 level later2 l1 l9 at2
    rw [← af1] at ll4
    obtain ⟨r2, al2, int, -, tg2, -⟩ := allocates (L := { L with pb := m.size }) ll4 name owns
      (by unfold maxBlock; omega)
    refine ⟨r1, r2, al1, al2, int, fun d1 d2 h1 h2 => Or.inl ?_⟩
    rw [tg1 d1 h1, tg2 d2 h2]
    have : m1.size < r1.memory.size := by
      obtain ⟨-, x, hx, -⟩ := (al1.region d1 h1).1
      have := (Array.getElem?_eq_some_iff.mp hx).1
      rwa [tg1 d1 h1] at this
    have e2 : m2.size = r1.memory.size := by simp [m2, putBytes]
    show m2.size ≠ m1.size
    omega
  · obtain ⟨r, al, -⟩ := allocates (L := { L with pb := m.size }) tt name owns
      (by unfold maxBlock; omega)
    exact ⟨r, al⟩

end Bzip2.Bridge.Fn.BZ2_bzRead
