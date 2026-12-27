import fn.BZ2_bzerror.Run
import fn.BZ2_bzerror.Memory

/-!
# `BZ2_bzerror` refines `Bzip2.Oracle.Stdio.bzerror` (`bzlib.c:1562-1569`)

* `BZ2_bzerror_refines` (L2): for every open handle, the run stores the reply's code in `*errnum`,
  changes nothing else, and returns a pointer to the reply's string.
* `BZ2_bzerror_reading`, `BZ2_bzerror_writing`: the same from `ReadRep` and `WriteRep`, for an
  `errnum` that is not in the heap, such as the address of a local variable: `ReadRep` and
  `WriteRep` hold again after the call.
* `BZ2_bzerror_safe` (L1): no undefined behaviour, and the function returns.

The subscript is `-err`, for the `err` that is stored (`bzlib.c:1566-1568`): it is in the table
because `lastErr` is one of the library's codes (`Open.lastErr`), of which the least is -7.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzerror

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib)
open Bzip2.Oracle.Stdio (Handle Writer Code bzerror errorStrings)
open Bzip2.Oracle.Stream (Alloc)
open Bzip2.Bridge.Fn.BZ2_decompress (At Reg at_put)
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes putBytes_get? decode_encode32)
open Bzip2.Bridge.Fn.BZ2_bzDecompressInit (Address)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen (ReadRep codeBits)
open Bzip2.Bridge.Fn.BZ2_bzWriteOpen (WriteRep Framed IntAt handlePtr)

variable {E : Env} {Lb : Lib} {h : Handle} {m : Mem} {err : Address}

/-- The code the Oracle stores for `lastErr = c`. -/
def stored (c : Code) : Code := if 0 < c.value then .ok else c

theorem selected_eq (c : Code) : selected c = codeBits (stored c) := by
  cases c with
  | stream s => cases s <;> decide
  | ioError => decide
  | unexpectedEof => decide

/-- The subscript is the Oracle's index. -/
theorem subscript_eq (c : Code) : subscript c = ((-(stored c).value).toNat : Int) := by
  cases c with
  | stream s => cases s <;> decide
  | ioError => decide
  | unexpectedEof => decide

/-- **The run**, from what a call assumes: one block, the exact memory, and the name. -/
theorem run_pre {b : Ptr} (hs : StackRoom E m 0) (pre : Pre E Lb b err h m) :
    ∃ p, NameAt m p errorStrings[(-(stored h.lastErr).value).toNat]! ∧
      ∀ fuel, (lifted E (fuel + 1) b err.ptr).run m =
        .ok (p, putBytes m err.block err.offset (encode 32 (codeBits (stored h.lastErr)))) := by
  obtain ⟨⟨o, rfl, rep⟩, ⟨align, x, hx, hl, hw, fits⟩, names, ap⟩ := pre
  obtain ⟨tb, tof, t, hg, ht, tl, ta, tf, te⟩ := names
  obtain ⟨y, hy, yl, yf, ye⟩ := Open.lastErr rep
  have ne : tb ≠ err.block := (ap _ _ hg).symm
  have bound := subscript_bounds h.lastErr
  have index := subscript_eq h.lastErr
  obtain ⟨p, hp, name⟩ := te (-(stored h.lastErr).value).toNat (by omega)
  refine ⟨p, name, fun fuel => ?_⟩
  let i : Inputs E m o.block 0 err.block err.offset h.lastErr p :=
    { handleObj := y, errObj := x, tableObj := t
      handle_at := hy
      handle_live := yl
      handle_fits := by omega
      handle_align := by omega
      lastErr := by rw [Nat.zero_add, ye]; exact decode_encode32 _
      err_at := hx
      err_live := hl
      err_writable := hw
      err_fits := fits
      err_align := align
      tableBlock := tb
      tableOffset := tof
      table_at := hg
      table_obj := by
        rw [after, Stdio.getElem?_set! _ _ (Stdio.lt_size hx), ite_eq_right ne, ht]
      table_live := tl
      table_fits := tf
      table_align := ta
      table_entry := by rw [index, Int.toNat_natCast, hp, bsW.decodePtr_encodePtr] }
  have run := BZ2_bzerror_returns E m o.block 0 err.block err.offset h.lastErr p i hs fuel
  rw [putBytes_eq_set hx, ← selected_eq]
  exact run

/-- **L2: `BZ2_bzerror` refines `bzerror`.** On an open handle `h` at `b`, with `errnum` pointing to
an `int`, the function returns after one block, with what `Post` says of the Oracle's reply. -/
theorem BZ2_bzerror_refines (E : Env) (Lb : Lib) (hc : Framed Lb) (m : Mem) (b : Ptr)
    (err : Address) (h : Handle) (alloc : Alloc) (hs : StackRoom E m 0)
    (pre : Pre E Lb b err h m) :
    ∃ p m', (∀ fuel, (lifted E (fuel + 1) b err.ptr).run m = .ok (p, m')) ∧
      Post E Lb b err h alloc m (bzerror h alloc) p m' := by
  obtain ⟨p, name, run⟩ := run_pre hs pre
  refine ⟨p, _, run, ?_⟩
  obtain ⟨-, x, hx, hl, hw, fits⟩ := pre.int
  exact
    { code := ⟨stored h.lastErr, rfl,
        at_put (n := 4) ⟨x, hx, hl, hw, fits⟩ (Nat.le_of_eq (encode32_length _)), rfl⟩
      name := name.keep pre.int _
      names := pre.names.keep pre.int pre.apart _
      handle := ⟨h, rfl, rfl, fun o _ rep ap => Open.keep hc rep pre.int ap _⟩
      alloc := ⟨rfl, by simp [putBytes]⟩ }

/-- An `int` that a caller may pass whatever handle it has: it is not in the heap, is not the
library's table of names or CRC table, and has no byte of the C library's. The address of a local
variable is one. -/
structure Local (E : Env) (Lb : Lib) (err : Address) (m : Mem) : Prop where
  int : IntAt m err
  notHeap : ∀ x, m[err.block]? = some x → x.kind ≠ .heap
  names : ∀ tb tof, E.glob "bzlib.c:bzerrorstrings" = .mem tb tof → err.block ≠ tb
  crc : ∀ tb tof, E.glob "BZ2_crc32Table" = .mem tb tof → err.block ≠ tb
  own : ∀ k, err.offset ≤ k → k < err.offset + 4 → ¬ Lb.Own m err.block k

theorem Local.apart (l : Local E Lb err m) {o : Open} (r : o.Rep E Lb h m) :
    Apart Lb o err m := by
  obtain ⟨-, x, hx, -⟩ := l.int
  exact Open.apart_of_local r hx (l.notHeap x hx) l.crc l.own

/-- **A reading handle**: `*errnum`, the pointer to the name, and `ReadRep` of the reply's handle
after the call. -/
theorem BZ2_bzerror_reading (E : Env) (Lb : Lib) (hc : Framed Lb) (m : Mem) (hb : Nat) (f : Ptr)
    (v : BitVec 32) (err : Address) (h : Handle) (alloc : Alloc) (hs : StackRoom E m 0)
    (rep : ReadRep Lb hb f v h m) (names : NameTable E.glob m) (l : Local E Lb err m) :
    ∃ p m' c h', (∀ fuel, (lifted E (fuel + 1) (.mem hb 0) err.ptr).run m = .ok (p, m')) ∧
      (bzerror h alloc).code = some c ∧
      m' = putBytes m err.block err.offset (encode 32 (codeBits c)) ∧
      NameAt m' p (bzerror h alloc).value ∧
      (bzerror h alloc).handle = some h' ∧ ReadRep Lb hb f v h' m' ∧ NameTable E.glob m' := by
  obtain ⟨Y, g, s, r⟩ := rep
  let o : Open := .read hb f v Y g s
  have r : o.Rep E Lb h m := r
  obtain ⟨p, m', run, post⟩ := BZ2_bzerror_refines E Lb hc m o.ptr err h alloc hs
    ⟨⟨o, rfl, r⟩, l.int, names, l.names⟩
  obtain ⟨c, hcode, -, hm⟩ := post.code
  obtain ⟨h', hh, -, keep⟩ := post.handle
  exact ⟨p, m', c, h', run, hcode, hm, post.name, hh, ⟨Y, g, s, keep o rfl r (l.apart r)⟩,
    post.names⟩

/-- **A writing handle**: `*errnum`, the pointer to the name, and `WriteRep` of the reply's handle
after the call. -/
theorem BZ2_bzerror_writing (E : Env) (Lb : Lib) (hc : Framed Lb) (m : Mem)
    (L : BZ2_compressBlock.Layout) (f : Ptr) (w : Writer) (err : Address) (h : Handle)
    (alloc : Alloc) (hs : StackRoom E m 0) (rep : WriteRep E Lb L f h w m)
    (names : NameTable E.glob m) (l : Local E Lb err m) :
    ∃ p m' c h', (∀ fuel, (lifted E (fuel + 1) (handlePtr L) err.ptr).run m = .ok (p, m')) ∧
      (bzerror h alloc).code = some c ∧
      m' = putBytes m err.block err.offset (encode 32 (codeBits c)) ∧
      NameAt m' p (bzerror h alloc).value ∧
      (bzerror h alloc).handle = some h' ∧ WriteRep E Lb L f h' w m' ∧ NameTable E.glob m' := by
  let o : Open := .write L f w
  have r : o.Rep E Lb h m := rep
  obtain ⟨p, m', run, post⟩ := BZ2_bzerror_refines E Lb hc m o.ptr err h alloc hs
    ⟨⟨o, rfl, r⟩, l.int, names, l.names⟩
  obtain ⟨c, hcode, -, hm⟩ := post.code
  obtain ⟨h', hh, -, keep⟩ := post.handle
  exact ⟨p, m', c, h', run, hcode, hm, post.name, hh, keep o rfl r (l.apart r), post.names⟩

/-- **L1, safe**: no undefined behaviour, and the function returns. Nothing is assumed of the C
library. -/
theorem BZ2_bzerror_safe (E : Env) (Lb : Lib) (m : Mem) (b : Ptr) (err : Address) (h : Handle)
    (hs : StackRoom E m 0) (pre : Pre E Lb b err h m) :
    ∃ k, ∀ fuel, ∃ r m', (lifted E (fuel + k) b err.ptr).run m = .ok (r, m') :=
  let ⟨p, _, run⟩ := run_pre hs pre
  ⟨1, fun fuel => ⟨p, _, run fuel⟩⟩

end Bzip2.Bridge.Fn.BZ2_bzerror
