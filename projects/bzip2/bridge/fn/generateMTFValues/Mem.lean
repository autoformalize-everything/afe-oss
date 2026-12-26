import fn.generateMTFValues.Lifted
import fn.makeMaps_e.Spec
import fn.makeMaps_e.Mem
import Bzip2.Bridge.Proofs.Ops
import Bzip2.Proofs.Rle.MtfEncode

/-!
# The memory `generateMTFValues` works on (`compress.c:119-231`)

The function reads and writes four objects:
* the `EState` `s` (object `sb`, from byte `so`): the pointer fields `ptr`, `block`, `mtfv`
  (bytes 56, 64, 72; `bzlib_private.h:216-218`), `nblock` (108, `bzlib_private.h:230`),
  `nInUse` and `unseqToSeq` (124 and 384, written by `makeMaps_e`), `nMTF` (668) and
  `mtfFreq[258]` (672 to 1704; `bzlib_private.h:254-255`);
* `arr1` (object `pb`, from byte `po`), which `s->ptr` and `s->mtfv` both point to
  (`bzlib.c:199-201`): `ptr[i]` is read as a `UInt32` and `mtfv[wr]` written as a `UInt16`
  behind the reads (`compress.c:166`, `compress.c:178-182`, `compress.c:206`);
* `arr2` (object `bb`, from byte `bo`), which `s->block` points to (`bzlib.c:198`), read only;
* the local `yy[256]` (`compress.c:122`), a new stack object.

`memA c Y P B` is the memory with the `EState`'s bytes `B`, `arr1`'s bytes `P` and `yy`'s bytes
`Y`, every other object as in the initial memory `c.m`. The predicates `FR`, `PR` and `YR` say
what the loops keep of each: the counts in `mtfFreq`, the symbols in `mtfv` and the `ptr` entries
not yet overwritten, and the move-to-front list in `yy`.
-/

namespace Bzip2.Bridge.Fn.generateMTFValues

open Bzip2.Bridge
open Bzip2.Oracle.Compress.Mtf (makeMaps)

/-- The objects and values a call `generateMTFValues(s)` is made on. -/
structure Ctx where
  /-- The memory at the call. -/
  m : Mem
  /-- The `EState`: object `sb`, from byte `so`. -/
  sb : Nat
  so : Nat
  /-- `arr1` (`s->ptr`, `s->mtfv`): object `pb`, from byte `po`. -/
  pb : Nat
  po : Nat
  /-- `arr2` (`s->block`): object `bb`, from byte `bo`. -/
  bb : Nat
  bo : Nat
  /-- `s->nblock`. -/
  n : Nat
  oS : Obj
  oP : Obj
  oB : Obj
  /-- The bytes `s->inUse[i]`. -/
  u : Nat → BitVec 8
  /-- `ptr[i]`, for `i < nblock`. -/
  ptrv : Nat → Nat
  /-- `block[j]`, for `j < nblock`. -/
  blk : Nat → BitVec 8
  /-- The address of `yy`, the placement's (`E.stackPlace m 256`). -/
  a : Nat

/-- The 4 bytes at `q` of `X` are the little-endian `i32` `v`. -/
def At32 (X : Array Byte) (q : Nat) (v : Nat) : Prop :=
  ∀ k < 4, X[q + k]! = .val ((BitVec.ofNat 32 v).extractLsb' (8 * k) 8)

/-- What `generateMTFValues(s)` needs (`compress.c:119-231`), for the objects and values `c`. -/
structure Hyps (E : Env) (c : Ctx) : Prop where
  /-- The `EState`, live and writable, 8-aligned (its pointer fields are loaded with
  `align 8`), with at least the bytes through `mtfFreq`. -/
  sobj : c.m[c.sb]? = some c.oS
  slive : c.oS.live = true
  swrit : c.oS.writable = true
  salign : c.so % 8 = 0
  ssize : c.so + 1704 ≤ c.oS.bytes.size
  /-- `s->inUse[i]`, defined, as `makeMaps_e` needs (`compress.c:111`). -/
  inUse : ∀ i < 256, c.oS.bytes[c.so + 128 + i]! = .val (c.u i)
  /-- `s->ptr` and `s->mtfv` are `arr1` (`bzlib.c:199-201`), `s->block` is `arr2`
  (`bzlib.c:198`). -/
  fptr : readBytes c.oS.bytes (c.so + 56) 8 = encodePtr (.mem c.pb (c.po : Int))
  fblock : readBytes c.oS.bytes (c.so + 64) 8 = encodePtr (.mem c.bb (c.bo : Int))
  fmtfv : readBytes c.oS.bytes (c.so + 72) 8 = encodePtr (.mem c.pb (c.po : Int))
  /-- `s->nblock = n`. -/
  fnblock : At32 c.oS.bytes (c.so + 108) c.n
  nlt : c.n + 2 < 2 ^ 31
  /-- `arr1`: live, writable, 4-aligned, with room for `nblock` `UInt32`s and `nblock + 1`
  `UInt16`s. -/
  pobj : c.m[c.pb]? = some c.oP
  plive : c.oP.live = true
  pwrit : c.oP.writable = true
  palign : c.po % 4 = 0
  psize : c.po + 4 * c.n ≤ c.oP.bytes.size
  psize2 : c.po + 2 * (c.n + 1) ≤ c.oP.bytes.size
  /-- `ptr[i]`, for `i < nblock`, at most `nblock` (`ptr` is a permutation of `0 .. nblock-1`
  after sorting). -/
  fptrv : ∀ i < c.n, At32 c.oP.bytes (c.po + 4 * i) (c.ptrv i)
  ptrv_le : ∀ i < c.n, c.ptrv i ≤ c.n
  /-- `arr2`: live, with `nblock` defined bytes from `bo`, each one marked in `inUse`. -/
  bobj : c.m[c.bb]? = some c.oB
  blive : c.oB.live = true
  bsize : c.bo + c.n ≤ c.oB.bytes.size
  fblk : ∀ j < c.n, c.oB.bytes[c.bo + j]! = .val (c.blk j)
  blk_used : ∀ j < c.n, c.u (c.blk j).toNat ≠ 0
  /-- Three distinct objects. -/
  sp : c.sb ≠ c.pb
  sbb : c.sb ≠ c.bb
  pbb : c.pb ≠ c.bb
  /-- `yy` is at `E.stackPlace m 256`, and lies in the 64-bit address space
  (`Placement.Guarantee.fits`). -/
  addr : c.a = E.stackPlace c.m 256
  fits : c.a + 256 < 2 ^ 64

/-! ## The objects and the memory -/

/-- The Oracle's `makeMaps` of the flags. -/
abbrev R (c : Ctx) : Array UInt8 × Nat := makeMaps (makeMaps_e.inUseOf c.u)

/-- `s->nInUse` after `makeMaps_e`. -/
abbrev N (c : Ctx) : Nat := (R c).2

/-- The `EState`'s bytes after `makeMaps_e` (`makeMaps_e.after`). -/
abbrev Bm (c : Ctx) : Array Byte :=
  makeMaps_e.bytesOf c.oS.bytes c.so (makeMaps_e.inUseOf c.u) (R c) 256

/-- `yy` with bytes `Y`. -/
def yobj (c : Ctx) (Y : Array Byte) : Obj := { bytes := Y, kind := .stack, addr := some c.a }

/-- The memory with the `EState`'s bytes `B`, `arr1`'s bytes `P` and `yy`'s bytes `Y`. -/
def memA (c : Ctx) (Y P B : Array Byte) : Mem :=
  ((c.m.push (yobj c Y)).set! c.sb { c.oS with bytes := B }).set! c.pb { c.oP with bytes := P }

/-- `yy`'s object number. -/
abbrev yb (c : Ctx) : Nat := c.m.size

theorem lt_size_of_get? {α : Type} {a : Array α} {i : Nat} {x : α} (h : a[i]? = some x) :
    i < a.size := by
  rcases Nat.lt_or_ge i a.size with h' | h'
  · exact h'
  · simp [Array.getElem?_eq_none h'] at h

section
variable {E : Env} {c : Ctx}

theorem memA_get? (h : Hyps E c) (Y P B : Array Byte) (b : Nat) :
    (memA c Y P B)[b]? =
      if b = c.pb then some { c.oP with bytes := P }
      else if b = c.sb then some { c.oS with bytes := B }
      else if b = c.m.size then some (yobj c Y) else c.m[b]? := by
  have hs := lt_size_of_get? h.sobj
  have hp := lt_size_of_get? h.pobj
  simp only [memA, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
    Array.size_setIfInBounds, Array.size_push, Array.getElem?_push,
    show c.pb < c.m.size + 1 by omega, show c.sb < c.m.size + 1 by omega, ite_true]
  by_cases h1 : b = c.pb
  · subst h1; simp
  · by_cases h2 : b = c.sb
    · subst h2; simp [Ne.symm h1, h1]
    · simp [Ne.symm h1, Ne.symm h2, h1, h2]

theorem memA_s (h : Hyps E c) (Y P B : Array Byte) :
    (memA c Y P B)[c.sb]? = some { c.oS with bytes := B } := by
  rw [memA_get? h, ite_neg h.sp, ite_pos rfl]

theorem memA_p (h : Hyps E c) (Y P B : Array Byte) :
    (memA c Y P B)[c.pb]? = some { c.oP with bytes := P } := by
  rw [memA_get? h, ite_pos rfl]

theorem memA_y (h : Hyps E c) (Y P B : Array Byte) :
    (memA c Y P B)[yb c]? = some (yobj c Y) := by
  have hs := lt_size_of_get? h.sobj
  have hp := lt_size_of_get? h.pobj
  rw [memA_get? h, yb, ite_neg (by omega), ite_neg (by omega), ite_pos rfl]

theorem memA_b (h : Hyps E c) (Y P B : Array Byte) :
    (memA c Y P B)[c.bb]? = some c.oB := by
  have hb := lt_size_of_get? h.bobj
  rw [memA_get? h, ite_neg (Ne.symm h.pbb), ite_neg (Ne.symm h.sbb), ite_neg (by omega), h.bobj]

theorem memA_size (Y P B : Array Byte) : (memA c Y P B).size = c.m.size + 1 := by
  simp [memA]

theorem memA_ext {M : Mem} (Y P B : Array Byte)
    (hget : ∀ b : Nat, M[b]? = (memA c Y P B)[b]?) : M = memA c Y P B :=
  Array.ext_getElem? hget

theorem memA_set_s (h : Hyps E c) (Y P B B' : Array Byte) :
    (memA c Y P B).set! c.sb { { c.oS with bytes := B } with bytes := B' } = memA c Y P B' := by
  apply memA_ext
  intro b
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, memA_get? h, memA_get? h,
    memA_size]
  have hs := lt_size_of_get? h.sobj
  by_cases h1 : b = c.sb
  · subst h1; simp [h.sp]; omega
  · simp [Ne.symm h1, h1]

theorem memA_set_p (h : Hyps E c) (Y P P' B : Array Byte) :
    (memA c Y P B).set! c.pb { { c.oP with bytes := P } with bytes := P' } = memA c Y P' B := by
  apply memA_ext
  intro b
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, memA_get? h, memA_get? h,
    memA_size]
  have hs := lt_size_of_get? h.pobj
  by_cases h1 : b = c.pb
  · subst h1; simp; omega
  · simp [Ne.symm h1, h1]

theorem memA_set_y (h : Hyps E c) (Y Y' P B : Array Byte) :
    (memA c Y P B).set! (yb c) { yobj c Y with bytes := Y' } = memA c Y' P B := by
  apply memA_ext
  intro b
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, memA_get? h, memA_get? h,
    memA_size]
  have hs := lt_size_of_get? h.sobj
  have hp := lt_size_of_get? h.pobj
  by_cases h1 : b = c.m.size
  · subst h1
    simp [yobj, show c.m.size ≠ c.pb by omega, show c.m.size ≠ c.sb by omega]
  · simp [Ne.symm h1, h1]

/-- The memory after `alloca` and `makeMaps_e`: `yy` all undefined, `arr1` as it was, the
`EState` as `makeMaps_e` leaves it. -/
theorem memA_after (h : Hyps E c) :
    makeMaps_e.after (c.m.push (yobj c (Array.replicate 256 .undef))) c.sb c.so c.oS c.u =
      memA c (Array.replicate 256 .undef) c.oP.bytes (Bm c) := by
  have hs := lt_size_of_get? h.sobj
  have hp := lt_size_of_get? h.pobj
  apply memA_ext
  intro b
  rw [memA_get? h]
  simp only [makeMaps_e.after, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
    Array.size_push, Array.getElem?_push]
  by_cases h1 : b = c.pb
  · subst h1
    simp [h.sp, h.pobj]
    omega
  · by_cases h2 : b = c.sb
    · subst h2; simp [h1]; omega
    · simp [Ne.symm h2, h1, h2]

end

/-! ## The operations, specialised -/

section ops
variable {M : Mem} {b : Nat} {o : Obj}

theorem gep1 (hM : M[b]? = some o) (hl : o.live = true) (q : Nat) (d : Int) (q' : Nat)
    (hd : (q : Int) + d = q') (hq : q ≤ o.bytes.size) (hn : q' ≤ o.bytes.size) :
    (gep (.mem b (q : Int)) [d]).run M = .ok (.mem b (q' : Int), M) := by
  rw [run_gep hM hl (by simp [inbounds]; omega)]
  simp [hd]

theorem gep0 (hM : M[b]? = some o) (hl : o.live = true) (q : Nat) (hq : q ≤ o.bytes.size) :
    (gep (.mem b (q : Int)) []).run M = .ok (.mem b (q : Int), M) := by
  rw [run_gep hM hl (by simp [inbounds]; omega)]
  simp

theorem load32 (hM : M[b]? = some o) (hl : o.live = true) (q : Nat) (al : Nat)
    (hq : q + 4 ≤ o.bytes.size) (ha : q % al = 0) (v : Nat) (hv : At32 o.bytes q v) :
    (load 32 (.mem b (q : Int)) al).run M = .ok (Bits.ofBitVec (BitVec.ofNat 32 v), M) := by
  have ha' : ((q : Nat) : Int) % (al : Nat) = 0 := by
    rw [← Int.natCast_mod, ha]; rfl
  apply run_load hM hl (by omega) (by simp; omega) ha'
  rw [show ((q : Nat) : Int).toNat = q by omega, readBytes_four _ _ hq]
  have e0 := hv 0 (by omega)
  rw [Nat.add_zero] at e0
  rw [e0, hv 1 (by omega), hv 2 (by omega), hv 3 (by omega)]
  exact makeMaps_e.decode_encode32 _

theorem load8 (hM : M[b]? = some o) (hl : o.live = true) (q : Nat) (al : Nat)
    (hq : q < o.bytes.size) (ha : q % al = 0) (v : BitVec 8) (hv : o.bytes[q]! = .val v) :
    (load 8 (.mem b (q : Int)) al).run M = .ok (Bits.ofBitVec v, M) := by
  have ha' : ((q : Nat) : Int) % (al : Nat) = 0 := by
    rw [← Int.natCast_mod, ha]; rfl
  apply run_load hM hl (by omega) (by simp; omega) ha'
  rw [show ((q : Nat) : Int).toNat = q by omega, readBytes_one _ _ hq, hv]
  simp [decode, decodeNat]

theorem loadByte1 (hM : M[b]? = some o) (hl : o.live = true) (q : Nat) (al : Nat)
    (hq : q < o.bytes.size) (ha : q % al = 0) :
    (loadByte (.mem b (q : Int)) al).run M = .ok (o.bytes[q]!, M) := by
  have ha' : ((q : Nat) : Int) % (al : Nat) = 0 := by
    rw [← Int.natCast_mod, ha]; rfl
  rw [run_loadByte_raw (run_access hM hl (by omega) (by omega) ha'),
    show ((q : Nat) : Int).toNat = q by omega]

theorem loadPtr1 (hM : M[b]? = some o) (hl : o.live = true) (q : Nat)
    (hq : q + 8 ≤ o.bytes.size) (ha : q % 8 = 0) (p : Ptr)
    (hv : readBytes o.bytes q 8 = encodePtr p) :
    (loadPtr (.mem b (q : Int)) 8).run M = .ok (p, M) := by
  have ha' : ((q : Nat) : Int) % ((8 : Nat) : Int) = 0 := by
    rw [← Int.natCast_mod, ha]; rfl
  apply run_loadPtr hM hl (by omega) (by omega) ha'
  rw [show ((q : Nat) : Int).toNat = q by omega, hv]
  simp [encodePtr, decodePtr, List.range_succ]

end ops

section stores
variable {E : Env} {c : Ctx}

theorem store_s (h : Hyps E c) (Y P B : Array Byte) (hB : B.size = c.oS.bytes.size) {w : Nat}
    (v : BitVec w) (q al : Nat) (hq : q + w / 8 ≤ B.size) (ha : q % al = 0) :
    (store (Bits.ofBitVec v) (.mem c.sb (q : Int)) al).run (memA c Y P B) =
      .ok ((), memA c Y P (writeBytes B q (encode w v))) := by
  have ha' : ((q : Nat) : Int) % (al : Nat) = 0 := by
    rw [← Int.natCast_mod, ha]; rfl
  rw [run_store (memA_s h Y P B) h.slive h.swrit (by omega) (by simp; omega) ha']
  rw [show ((q : Nat) : Int).toNat = q by omega, memA_set_s h]

theorem store_p (h : Hyps E c) (Y P B : Array Byte) {w : Nat}
    (v : BitVec w) (q al : Nat) (hq : q + w / 8 ≤ P.size) (ha : q % al = 0) :
    (store (Bits.ofBitVec v) (.mem c.pb (q : Int)) al).run (memA c Y P B) =
      .ok ((), memA c Y (writeBytes P q (encode w v)) B) := by
  have ha' : ((q : Nat) : Int) % (al : Nat) = 0 := by
    rw [← Int.natCast_mod, ha]; rfl
  rw [run_store (memA_p h Y P B) h.plive h.pwrit (by omega) (by simp; omega) ha']
  rw [show ((q : Nat) : Int).toNat = q by omega, memA_set_p h]

theorem store_y (h : Hyps E c) (Y P B : Array Byte) {w : Nat}
    (v : BitVec w) (q al : Nat) (hq : q + w / 8 ≤ Y.size) (ha : q % al = 0) :
    (store (Bits.ofBitVec v) (.mem (yb c) (q : Int)) al).run (memA c Y P B) =
      .ok ((), memA c (writeBytes Y q (encode w v)) P B) := by
  have ha' : ((q : Nat) : Int) % (al : Nat) = 0 := by
    rw [← Int.natCast_mod, ha]; rfl
  rw [run_store (memA_y h Y P B) rfl rfl (by omega) (by simp [yobj]; omega) ha']
  rw [show ((q : Nat) : Int).toNat = q by omega]
  exact congrArg _ (congrArg _ (memA_set_y h Y _ P B))

end stores

/-! ## What the loops keep -/

/-- The `EState`'s bytes `B`: `mtfFreq[x]` holds the count of `x` in the symbols `out` written so
far, for `x < K`; every other byte is as `makeMaps_e` left it. -/
def FR (c : Ctx) (B : Array Byte) (K : Nat) (out : List Nat) : Prop :=
  B.size = c.oS.bytes.size ∧
  (∀ p < B.size, (p < c.so + 672 ∨ c.so + 672 + 4 * K ≤ p) → B[p]! = (Bm c)[p]!) ∧
  ∀ x < K, At32 B (c.so + 672 + 4 * x) (out.count x)

/-- `arr1`'s bytes `P`, after the symbols `out` written: `mtfv[t]` (bytes `po + 2 * t` and
`po + 2 * t + 1`) holds `out[t]` as a little-endian `UInt16` (`compress.c:178-182`,
`compress.c:206`), and every byte before `po` or from `po + 2 * |out|` on is as it was, so the
entries `ptr[i]` for `i ≥ |out| / 2` are still there (`compress.c:166`). -/
def PR (c : Ctx) (P : Array Byte) (out : List Nat) : Prop :=
  P.size = c.oP.bytes.size ∧
    (∀ p < P.size, (p < c.po ∨ c.po + 2 * out.length ≤ p) →
      P[p]! = c.oP.bytes[p]!) ∧
    ∀ t < out.length, ∀ k < 2,
      P[c.po + 2 * t + k]! = .val ((BitVec.ofNat 16 out[t]!).extractLsb' (8 * k) 8)

/-- `yy`'s bytes `Y`: 256 of them, `yy[q] = g q` for `q < K`. -/
def YR (Y : Array Byte) (K : Nat) (g : Nat → Nat) : Prop :=
  Y.size = 256 ∧ ∀ q < K, Y[q]! = .val (BitVec.ofNat 8 (g q))

theorem bytesOf_get (B : Array Byte) (so : Nat) (inUse : Array Bool) (r : Array UInt8 × Nat)
    (j p : Nat) (hp : p < B.size) :
    (makeMaps_e.bytesOf B so inUse r j)[p]! =
      if so + 124 ≤ p ∧ p < so + 128 then
        .val ((BitVec.ofNat 32 r.2).extractLsb' (8 * (p - (so + 124))) 8)
      else if so + 384 ≤ p ∧ p < so + 384 + j ∧ inUse[p - (so + 384)]! = true then
        .val (r.1[p - (so + 384)]!).toBitVec
      else B[p]! := by
  rw [getElem!_pos _ p (by simpa [makeMaps_e.bytesOf] using hp)]
  simp [makeMaps_e.bytesOf, getElem!_pos B p hp]

theorem Bm_size (c : Ctx) : (Bm c).size = c.oS.bytes.size := by
  simp [makeMaps_e.bytesOf]

theorem Bm_other (c : Ctx) (p : Nat) (hp : p < c.oS.bytes.size)
    (h1 : ¬(c.so + 124 ≤ p ∧ p < c.so + 128)) (h2 : ¬(c.so + 384 ≤ p ∧ p < c.so + 640)) :
    (Bm c)[p]! = c.oS.bytes[p]! := by
  rw [bytesOf_get _ _ _ _ _ _ hp, ite_neg h1, ite_neg (by omega)]

theorem Bm_nInUse (c : Ctx) (hs : c.so + 1704 ≤ c.oS.bytes.size) :
    At32 (Bm c) (c.so + 124) (N c) := by
  intro k hk
  rw [bytesOf_get _ _ _ _ _ _ (by omega), ite_pos (by omega),
    show c.so + 124 + k - (c.so + 124) = k by omega]

theorem Bm_unseq (c : Ctx) (hs : c.so + 1704 ≤ c.oS.bytes.size) (x : Nat) (hx : x < 256)
    (hu : (makeMaps_e.inUseOf c.u)[x]! = true) :
    (Bm c)[c.so + 384 + x]! = .val ((R c).1[x]!).toBitVec := by
  rw [bytesOf_get _ _ _ _ _ _ (by omega), ite_neg (by omega), ite_pos (by
    rw [show c.so + 384 + x - (c.so + 384) = x by omega]; exact ⟨by omega, by omega, hu⟩),
    show c.so + 384 + x - (c.so + 384) = x by omega]

section inv
variable {E : Env} {c : Ctx} {B P Y : Array Byte} {K : Nat} {out : List Nat} {g : Nat → Nat}

theorem FR_get (hB : FR c B K out) (p : Nat) (hp : p < B.size)
    (h1 : p < c.so + 672 ∨ c.so + 672 + 4 * K ≤ p) : B[p]! = (Bm c)[p]! :=
  hB.2.1 p hp h1

theorem FR_nblock (h : Hyps E c) (hB : FR c B K out) : At32 B (c.so + 108) c.n := by
  intro k hk
  have hs := h.ssize
  rw [FR_get hB _ (by rw [hB.1]; omega) (by omega), Bm_other c _ (by omega) (by omega) (by omega)]
  exact h.fnblock k hk

theorem FR_nInUse (h : Hyps E c) (hB : FR c B K out) : At32 B (c.so + 124) (N c) := by
  intro k hk
  have hs := h.ssize
  rw [FR_get hB _ (by rw [hB.1]; omega) (by omega)]
  exact Bm_nInUse c hs k hk

theorem FR_unseq (h : Hyps E c) (hB : FR c B K out) (x : Nat) (hx : x < 256)
    (hu : (makeMaps_e.inUseOf c.u)[x]! = true) :
    B[c.so + 384 + x]! = .val ((R c).1[x]!).toBitVec := by
  have hs := h.ssize
  rw [FR_get hB _ (by rw [hB.1]; omega) (by omega)]
  exact Bm_unseq c hs x hx hu

theorem encode32_length (v : BitVec 32) : (encode 32 v).length = 4 := by simp [encode]

theorem encode32_get (v : BitVec 32) (k : Nat) (hk : k < 4) :
    (encode 32 v).getD k default = .val (v.extractLsb' (8 * k) 8) := by
  rw [encode32]
  interval_cases k <;> rfl

/-- The initialisation of `mtfFreq[K]` to 0 (`compress.c:157`). -/
theorem FR_init (h : Hyps E c) (hB : FR c B K []) (hK : K < 258) :
    FR c (writeBytes B (c.so + 672 + 4 * K) (encode 32 (BitVec.ofNat 32 0))) (K + 1) [] := by
  have hs := h.ssize
  have hBs := hB.1
  refine ⟨by rw [makeMaps_e.writeBytes_size, hBs], ?_, ?_⟩
  · intro p hp h1
    rw [makeMaps_e.writeBytes_size] at hp
    rw [makeMaps_e.writeBytes_get _ _ _ _ hp, encode32_length, ite_neg (by omega)]
    exact hB.2.1 p hp (by omega)
  · intro x hx k hk
    rw [makeMaps_e.writeBytes_get _ _ _ _ (by omega), encode32_length]
    by_cases hxK : x = K
    · subst hxK
      rw [ite_pos (by omega), show c.so + 672 + 4 * x + k - (c.so + 672 + 4 * x) = k by omega,
        encode32_get _ _ hk]
      rfl
    · rw [ite_neg (by omega)]
      exact hB.2.2 x (by omega) k hk

/-- A symbol `x < K` written: `mtfFreq[x]++` (`compress.c:179`, `compress.c:182`,
`compress.c:206`, ...). -/
theorem FR_inc (h : Hyps E c) (hB : FR c B K out) (hK : K ≤ 258) (x : Nat) (hx : x < K) :
    FR c (writeBytes B (c.so + 672 + 4 * x) (encode 32 (BitVec.ofNat 32 (out.count x + 1)))) K
      (out ++ [x]) := by
  have hs := h.ssize
  have hBs := hB.1
  refine ⟨by rw [makeMaps_e.writeBytes_size, hBs], ?_, ?_⟩
  · intro p hp h1
    rw [makeMaps_e.writeBytes_size] at hp
    rw [makeMaps_e.writeBytes_get _ _ _ _ hp, encode32_length, ite_neg (by omega)]
    exact hB.2.1 p hp h1
  · intro y hy k hk
    rw [makeMaps_e.writeBytes_get _ _ _ _ (by omega), encode32_length]
    by_cases hxy : y = x
    · subst hxy
      rw [ite_pos (by omega), show c.so + 672 + 4 * y + k - (c.so + 672 + 4 * y) = k by omega,
        encode32_get _ _ hk, List.count_append]
      simp
    · rw [ite_neg (by omega), List.count_append]
      have := hB.2.2 y hy k hk
      simp [Ne.symm hxy, this]

theorem FR_count (hB : FR c B K out) (x : Nat) (hx : x < K) :
    At32 B (c.so + 672 + 4 * x) (out.count x) := hB.2.2 x hx

/-- A symbol `d` written at `mtfv[|out|]` (`compress.c:178`, ...): two bytes at
`po + 2 * |out|`. -/
theorem PR_write (hP : PR c P out) (d : Nat) (hq : c.po + 2 * (out.length + 1) ≤ P.size) :
    PR c (writeBytes P (c.po + 2 * out.length) (encode 16 (BitVec.ofNat 16 d))) (out ++ [d]) := by
  have hl : (encode 16 (BitVec.ofNat 16 d)).length = 2 := by simp [encode]
  refine ⟨by rw [makeMaps_e.writeBytes_size, hP.1], ?_, ?_⟩
  · intro p hp h1
    rw [makeMaps_e.writeBytes_size] at hp
    rw [List.length_append, List.length_singleton] at h1
    rw [makeMaps_e.writeBytes_get _ _ _ _ hp, hl, ite_neg (by omega)]
    exact hP.2.1 p hp (by omega)
  · intro t ht k hk
    rw [List.length_append, List.length_singleton] at ht
    rw [makeMaps_e.writeBytes_get _ _ _ _ (by omega), hl]
    by_cases htl : t = out.length
    · subst htl
      rw [ite_pos (by omega), show c.po + 2 * out.length + k - (c.po + 2 * out.length) = k by omega,
        getElem!_pos _ _ (by simp), List.getElem_append_right (by omega)]
      simp only [Nat.sub_self, List.getElem_singleton]
      interval_cases k <;> rfl
    · have htl' : t < out.length := by omega
      rw [ite_neg (by omega), hP.2.2 t htl' k hk, getElem!_pos (out ++ [d]) t (by simp; omega),
        List.getElem_append_left htl', getElem!_pos out t htl']

theorem PR_get (hP : PR c P out) (q : Nat) (hq : q < P.size) (hw : c.po + 2 * out.length ≤ q) :
    P[q]! = c.oP.bytes[q]! := hP.2.1 q hq (Or.inr hw)

theorem PR_init (c : Ctx) : PR c c.oP.bytes [] :=
  ⟨rfl, fun _ _ _ => rfl, fun t ht => absurd ht (by simp)⟩

theorem YR_write (hY : YR Y K g) (hK : K ≤ 256) (q : Nat) (v : Nat) :
    YR (writeBytes Y q (encode 8 (BitVec.ofNat 8 v))) K (fun r => if r = q then v else g r) := by
  refine ⟨by rw [makeMaps_e.writeBytes_size, hY.1], ?_⟩
  intro r hr
  rw [makeMaps_e.writeBytes_get _ _ _ _ (by rw [hY.1]; omega)]
  by_cases hrq : r = q
  · subst hrq
    simp [encode]
  · rw [ite_neg (by simp [encode]; omega), hY.2 r hr]
    simp [hrq]

/-- A write just past the bytes `YR` covers. -/
theorem YR_ext (hY : YR Y K g) (hK : K < 256) (v : Nat) :
    YR (writeBytes Y K (encode 8 (BitVec.ofNat 8 v))) (K + 1)
      (fun r => if r = K then v else g r) := by
  refine ⟨by rw [makeMaps_e.writeBytes_size, hY.1], ?_⟩
  intro r hr
  rw [makeMaps_e.writeBytes_get _ _ _ _ (by rw [hY.1]; omega)]
  by_cases hrq : r = K
  · subst hrq
    simp [encode]
  · rw [ite_neg (by simp [encode]; omega), hY.2 r (by omega)]
    simp [hrq]

theorem YR_congr (hY : YR Y K g) (g' : Nat → Nat) (hg : ∀ q < K, g q = g' q) : YR Y K g' :=
  ⟨hY.1, fun q hq => by rw [hY.2 q hq, hg q hq]⟩

end inv

end Bzip2.Bridge.Fn.generateMTFValues
