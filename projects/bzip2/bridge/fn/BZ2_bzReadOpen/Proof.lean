import fn.BZ2_bzReadOpen.Answers

/-!
# `BZ2_bzReadOpen` refines `Stdio.readOpen` (`bzlib.c:1090-1142`)

`refines` puts the parts together. The function has two halves. Up to the return of `ferror`
(`bzlib.c:1101-1110`) the caller's memory `m` becomes `m1`, the memory that the C library leaves.
From there on the function changes `*bzerror` and objects of its own only (`Writes`), and
`finish` turns that into what `Post` says of the caller and the C library.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzReadOpen

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Region)
open Bzip2.Oracle.Stdio (File Code maxUnused readOpen Reply)
open Bzip2.Oracle.Stream (Alloc)
open Bzip2.Bridge.Fn.BZ2_decompress (At Reg Bytes Frame GrowingFrame enc32_length putList)
open Bzip2.Bridge.Fn.BZ2_bzDecompressInit (initialState modeBits badVerbosity)
open Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress (callbacks Later block)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (Alive HeapObject)

/-- Fuel for every call: a constant number of blocks, and two for each of at most 5000 bytes. -/
def fuelBound : Nat := 10040

/-- **From the memory `m1` that the C library left**: what the function then does keeps the
library's state, and with what came before it is one step from the caller's memory. -/
theorem finish {E : Env} {L : Lib} (hc : Callees E L) {e : Option (Nat × Nat)} {m m1 m' : Mem}
    {f : Ptr} (small : ∀ b k, errBytes e b k → b < m.size)
    (apart : ∀ b k, errBytes e b k → ¬ L.Own m b k)
    (S : L.Step (errBytes e) m m1) (O : L.Others f m m1)
    (G : GrowingFrame (Writes e m1.size) m1 m') :
    L.Step (errBytes e) m m' ∧ L.Others f m m' ∧ L.Own m' = L.Own m1 ∧
      ∀ d g F, L.Holds d g F m1 → L.Holds d g F m' := by
  have ap1 : ∀ b k, errBytes e b k → ¬ L.Own m1 b k := fun b k w =>
    S.apart (small b k w) (apart b k w)
  obtain ⟨S', own, holds⟩ := stream_step hc S.ready ap1 G
  exact ⟨(S.trans S').mono fun _ _ w => w.elim id id,
    fun d g F ne h => holds d g F (O d g F ne h), own, holds⟩

/-- A failed call leaves no live object of its own. -/
theorem post_failed {E : Env} {L : Lib} {m m1 m' : Mem} {a : Args} {R : Reply Unit} {c : Code}
    (hR : R = { code := some c, value := (), handle := none, file := a.oracleFile,
      alloc := R.alloc })
    (live : R.alloc.live = a.alloc.live)
    (code : ∀ b o, a.err = some (b, o) → At m' b o (encode 32 (codeBits c)))
    (file : ∀ F, a.oracleFile = some F → L.Holds .read a.file F m')
    (S : L.Step (errBytes a.err) m m') (O : L.Others a.file m m')
    (begins : Begins E m a m1.size) (dead : ∀ b, m1.size ≤ b → ¬ Alive m' b) :
    Post E L m a R .null m' := by
  have h1 : R.code = some c := by rw [hR]
  have h2 : R.handle = none := by rw [hR]
  have h3 : R.file = a.oracleFile := by rw [hR]
  exact
    { code := ⟨c, h1, code⟩
      null := fun _ => rfl
      handle := fun h e => by rw [h2] at e; cases e
      file := fun F e => file F (h3.symm.trans e)
      others := O
      step := S
      allocs := ⟨m1.size, [], begins, List.nodup_nil, live.symm, fun b hb => by cases hb,
        fun b hb => ⟨fun h => absurd h (dead b hb), fun h => by cases h⟩⟩ }

theorem not_alive_of_ge {m : Mem} {b : Nat} (h : m.size ≤ b) : ¬ Alive m b := fun ⟨o, ho, _⟩ => by
  rw [Array.getElem?_eq_none h] at ho
  cases ho

/-- `ferror` and the test of its result (`bzlib.c:1110`). -/
theorem goes_ferror {E : Env} {m m1 : Mem} {arg file : Ptr} {v s : Bits 32} {u : Ptr}
    {nu : Bits 32} {r : BitVec 32}
    (run : (callExt E "ferror" [.ptr file]).run m = .ok (.int 32 r, m1)) :
    Goes E 1 (.bb41 arg file v s u nu) m
      (if r != 0 then .bb44 arg else .bb52 arg file v s u nu) m1 := by
  have ne : Bits.ne (Bits.ofBitVec r) (Bits.ofBitVec (0 : BitVec 32)) = Bits.ofBool (r != 0) := by
    simp only [bits_simp]
  refine Goes.one ?_
  show (bb41 E arg file v s u nu).run m = _
  unfold bb41
  rw [run_bind, run_bind, run]
  cases c : (r != 0) <;>
    simp only [Val.asInt, ↓reduceDIte, run_pure, run_bind, ne, c, Bits.run_branch,
      Bool.false_eq_true, ↓reduceIte]

/-- `malloc(sizeof(bzFile))` and the test of its result (`bzlib.c:1113-1114`). -/
theorem goes_malloc {E : Env} {m m1 : Mem} {arg file : Ptr} {v s : Bits 32} {u : Ptr}
    {nu : Bits 32} {p : Ptr} (up : Usable m1 p)
    (run : (E.call "malloc" [.int 64 (Bits.ofBitVec (BitVec.ofNat 64 5104))]).run m =
      .ok (.ptr p, m1)) :
    Goes E 1 (.bb52 arg file v s u nu) m
      (if p == .null then .bb56 arg p else .bb64 arg file v s u nu p) m1 := by
  have ok : ∀ v ∈ [Val.int 64 (Bits.ofBitVec (BitVec.ofNat 64 5104))], ArgOk m v := by
    intro v hv
    rw [List.mem_singleton] at hv
    subst hv
    rfl
  refine Goes.one ?_
  show (bb52 E arg file v s u nu).run m = _
  unfold bb52
  rw [run_bind, run_bind, show (5104 : BitVec 64) = BitVec.ofNat 64 5104 from rfl, run_callExt ok,
    run]
  cases c : (p == .null) <;>
    simp only [Val.asPtr, run_pure, run_bind, run_eq_null E up, c, Bits.run_branch,
      Bool.false_eq_true, ↓reduceIte]

end Bzip2.Bridge.Fn.BZ2_bzReadOpen
