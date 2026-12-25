import fn.BZ2_decompress.SymbolsState

/-!
# `getelementptr`, loads and stores in the symbol loop

The lemmas of `StateMem.lean`, with offsets as natural numbers.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)

namespace Sym

variable {m : Mem} {b o n p q k : Nat}

theorem gepN (h : Reg m b o n) (d : Int) (e : (p : Int) + d = (q : Int)) (hp : p ≤ o + n)
    (hq : q ≤ o + n) : (gep (.mem b (p : Int)) [d]).run m = .ok (.mem b (q : Int), m) := by
  rw [run_gep1 h d (by omega) (by omega) (by omega) (by omega), e]

theorem gepNil (h : Reg m b o n) (hp : p ≤ o + n) :
    (gep (.mem b (p : Int)) []).run m = .ok (.mem b (p : Int), m) :=
  run_gep0 h (by omega) (by omega)

theorem ld32 (h : Reg m b o n) {v : BitVec 32} {a : Nat} (hat : At m b k (encode 32 v))
    (ha : k % a = 0) : (load 32 (.mem b (k : Int)) a).run m = .ok (Bits.ofBitVec v, m) :=
  run_load32 h rfl hat ha

theorem ld8 (h : Reg m b o n) {v : BitVec 8} (hat : At m b k [.val v]) :
    (load 8 (.mem b (k : Int)) 1).run m = .ok (Bits.ofBitVec v, m) :=
  run_load8 h rfl hat

theorem ldByte (h : Reg m b o n) {v : BitVec 8} (hat : At m b k [.val v]) :
    (loadByte (.mem b (k : Int)) 1).run m = .ok (.val v, m) := by
  obtain ⟨obj, hb, hl, _, _⟩ := h
  obtain ⟨obj', hb', hs, hr⟩ := hat.bytes
  rw [hb, Option.some.injEq] at hb'
  subst hb'
  simp only [List.length_singleton] at hs hr
  refine run_loadByte hb hl (Int.natCast_nonneg _) (by omega) (by omega) ?_
  rw [Int.toNat_natCast, hr]

theorem st32 (h : Reg m b o n) {v : BitVec 32} {a : Nat} (h0 : o ≤ k) (h1 : k + 4 ≤ o + n)
    (ha : k % a = 0) :
    (store (Bits.ofBitVec v) (.mem b (k : Int)) a).run m = .ok ((), putBytes m b k (encode 32 v)) :=
  run_store32 h rfl h0 h1 ha

theorem st8 (h : Reg m b o n) {v : BitVec 8} (h0 : o ≤ k) (h1 : k + 1 ≤ o + n) :
    (store (Bits.ofBitVec v) (.mem b (k : Int)) 1).run m = .ok ((), putBytes m b k [.val v]) :=
  run_store8 h rfl h0 h1

theorem stByte (h : Reg m b o n) {v : BitVec 8} (h0 : o ≤ k) (h1 : k + 1 ≤ o + n) :
    (storeByte (.val v) (.mem b (k : Int)) 1).run m = .ok ((), putBytes m b k [.val v]) := by
  rw [storeByte_val]
  exact st8 h h0 h1

end Sym

end Bzip2.Bridge.Fn.BZ2_decompress
