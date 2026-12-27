import fn.BZ2_bzerror.Contract
import Bzip2.Bridge.Lifted.Globals

/-!
# The handle and the names in memory

* `Open.lastErr`: `lastErr` is one of the library's codes, from the handle's representation.
* `Open.keep`: a store to `*errnum` apart from the handle leaves the handle.
* `Open.apart_of_local`: an `int` that is not in the heap is apart from every handle.
* `NameTable.of_globals`: the initializers of `bzlib.c` give the table of names.
* `NameTable.keep`: a store to `*errnum` leaves the table.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzerror

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib BytesAt)
open Bzip2.Oracle.Stdio (Handle errorStrings)
open Bzip2.Bridge.Fn.BZ2_decompress (At frame_put)
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes putBytes_get?)
open Bzip2.Bridge.Fn.BZ2_bzDecompressInit (Address)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen (CloseAt Mine codeBits)
open Bzip2.Bridge.Fn.BZ2_bzWriteOpen (Framed IntAt objects)

variable {E : Env} {Lb : Lib} {h : Handle} {m : Mem} {err : Address}

/-! ## The store -/

/-- The memory of a store to a whole object, as the lifted `store` leaves it. -/
theorem putBytes_eq_set {m : Mem} {b o : Nat} {x : Obj} (hx : m[b]? = some x) (bs : List Byte) :
    putBytes m b o bs = m.set! b { x with bytes := writeBytes x.bytes o bs } := by
  apply Array.ext_getElem?
  intro i
  rw [putBytes_get?, Stdio.getElem?_set! _ _ (Stdio.lt_size hx)]
  by_cases e : i = b
  · subst e
    simp [hx]
  · simp [e]

theorem encode32_length (v : BitVec 32) : (encode 32 v).length = 4 := by simp [encode]

/-! ## The handle -/

private theorem closeAt_lastErr {hb f Y p F c} (r : CloseAt Lb hb f Y p F c m) :
    ∃ x, m[hb]? = some x ∧ x.live = true ∧ 5100 ≤ x.bytes.size ∧
      readBytes x.bytes 5096 4 = encode 32 (codeBits c) := by
  obtain ⟨x, hx, hl, -, -, hs⟩ := r.object
  obtain ⟨x', hx', -, he⟩ := r.lastErr.bytes
  rw [hx] at hx'
  cases hx'
  exact ⟨x, hx, hl, by omega, by rwa [encode32_length] at he⟩

/-- **`lastErr` is one of the library's codes**: the Oracle's `h.lastErr`, in every state of an
open handle. -/
theorem Open.lastErr {o : Open} (r : o.Rep E Lb h m) :
    ∃ x, m[o.block]? = some x ∧ x.live = true ∧ 5100 ≤ x.bytes.size ∧
      readBytes x.bytes 5096 4 = encode 32 (codeBits h.lastErr) := by
  cases o with
  | read hb f v Y g s => exact closeAt_lastErr (BZ2_bzReadOpen.ReadAt.close r)
  | failed hb f Y s => exact closeAt_lastErr r.2
  | write L f w =>
    have fields := BZ2_bzWriteOpen.WriteRep.fields r
    obtain ⟨-, x, hx, hl, -, hs⟩ := fields.region
    have he := fields.lastErr
    simp only [BZ2_bzCompressInit.field, hx, Option.map_some, Option.some.injEq,
      Nat.zero_add] at he
    dsimp only at hs
    exact ⟨x, hx, hl, by omega, he⟩

/-- A store to an `int` apart from the handle leaves the handle, and what the C library's state
says. -/
theorem Open.keep (hc : Framed Lb) {o : Open} (r : o.Rep E Lb h m) (int : IntAt m err)
    (ap : Apart Lb o err m) (v : BitVec 32) :
    o.Rep E Lb h (putBytes m err.block err.offset (encode 32 v)) := by
  obtain ⟨-, x, hx, -, -, hs⟩ := int
  have len := encode32_length v
  have fits : err.offset + (encode 32 v).length ≤ x.bytes.size := by omega
  have ag := Stdio.AgreeOn.write (R := Lb.Own m) hx fits
    fun i h1 h2 => (ap i h1 (by omega)).2
  rw [← putBytes_eq_set hx] at ag
  have G := (frame_put m err.block err.offset (encode 32 v)).growing
  have sep {hb Y p} (hm : ∀ k, err.offset ≤ k → k < err.offset + 4 → ¬ Mine hb Y p err.block k) :
      ∀ b k, BZ2_decompress.Bytes err.block err.offset (encode 32 v).length b k →
        ¬ Mine hb Y p b k := by
    rintro b k ⟨rfl, h1, h2⟩
    exact hm k h1 (by omega)
  cases o with
  | read hb f v' Y g s =>
    have r : BZ2_bzReadOpen.ReadAt Lb hb f v' Y g s h m := r
    obtain ⟨-, own, holds, -⟩ := hc.frame (hc.holds_ready r.close.file) ag
    exact r.frame G (sep fun k h1 h2 => (ap k h1 h2).1) (fun b k hk => .inl (by rwa [own] at hk))
      (holds _ _ _ r.close.file) r.close.opened (Nat.le_refl _)
  | failed hb f Y s =>
    obtain ⟨strm, r⟩ := r
    obtain ⟨-, own, holds, -⟩ := hc.frame (hc.holds_ready r.file) ag
    exact ⟨strm, r.frame G (sep fun k h1 h2 => (ap k h1 h2).1)
      (fun b k hk => .inl (by rwa [own] at hk)) (holds _ _ _ r.file) r.opened⟩
  | write L f w =>
    have r : BZ2_bzWriteOpen.WriteRep E Lb L f h w m := r
    rw [putBytes_eq_set hx]
    exact r.store hc hx fits (ap err.offset (Nat.le_refl _) (by omega)).1
      fun i h1 h2 => (ap i h1 (by omega)).2

private theorem closeAt_heap {hb f Y p F c} (r : CloseAt Lb hb f Y p F c m) {b k : Nat}
    (hm : Mine hb Y p b k) : ∃ x, m[b]? = some x ∧ x.kind = .heap := by
  rcases hm with rfl | rfl | ⟨e, rfl, -⟩ | ⟨e, rfl, -⟩ | ⟨e, rfl, -⟩
  · obtain ⟨x, hx, -, -, hk, -⟩ := r.object
    exact ⟨x, hx, hk⟩
  · obtain ⟨-, x, hx, -, -, hk, -⟩ := r.state
    exact ⟨x, hx, hk⟩
  · obtain ⟨-, x, hx, -, -, hk, -⟩ := (r.arrays.tt e).1
    exact ⟨x, hx, hk⟩
  · obtain ⟨-, x, hx, -, -, hk, -⟩ := (r.arrays.ll16 e).1
    exact ⟨x, hx, hk⟩
  · obtain ⟨-, x, hx, -, -, hk, -⟩ := (r.arrays.ll4 e).1
    exact ⟨x, hx, hk⟩

/-- An `int` of the caller's that is no heap object, such as a local variable, is apart from
every handle: a handle is heap objects, and for writing the CRC table. -/
theorem Open.apart_of_local {o : Open} (r : o.Rep E Lb h m) {x : Obj}
    (hx : m[err.block]? = some x) (hk : x.kind ≠ .heap)
    (crc : ∀ tb tof, E.glob "BZ2_crc32Table" = .mem tb tof → err.block ≠ tb)
    (own : ∀ k, err.offset ≤ k → k < err.offset + 4 → ¬ Lb.Own m err.block k) :
    Apart Lb o err m := by
  refine fun k h1 h2 => ⟨fun hm => ?_, own k h1 h2⟩
  have no : ¬ ∃ y, m[err.block]? = some y ∧ y.kind = .heap := by
    rintro ⟨y, hy, hh⟩
    rw [hx] at hy
    cases hy
    exact hk hh
  cases o with
  | read hb f v Y g s => exact no (closeAt_heap (BZ2_bzReadOpen.ReadAt.close r) hm)
  | failed hb f Y s => exact no (closeAt_heap r.2 hm)
  | write L f w =>
    have r : BZ2_bzWriteOpen.WriteRep E Lb L f h w m := r
    rcases List.mem_cons.mp hm with e | hb
    · obtain ⟨os, ob, rep⟩ := r.rep
      obtain ⟨t, ht⟩ := rep.others.table
      exact crc _ _ ht.glob_eq e
    · obtain ⟨y, hy, hh, -⟩ := r.heap _ hb
      exact no ⟨y, hy, hh⟩

/-! ## The names -/

/-- A store to a writable object leaves every name: the names are read-only. -/
theorem NameAt.keep {p : Ptr} {s : String} (n : NameAt m p s) (int : IntAt m err)
    (bs : List Byte) : NameAt (putBytes m err.block err.offset bs) p s := by
  obtain ⟨b, o, x, cs, hp, hx, hl, hw, rest⟩ := n
  obtain ⟨-, y, hy, -, hy', -⟩ := int
  refine ⟨b, o, x, cs, hp, ?_, hl, hw, rest⟩
  have ne : b ≠ err.block := by
    rintro rfl
    rw [hy] at hx
    cases hx
    rw [hy'] at hw
    cases hw
  rw [putBytes_get?, hx]
  simp [ne]

/-- A store to another object than the table leaves the table and the names. -/
theorem NameTable.keep (n : NameTable E.glob m) (int : IntAt m err)
    (ap : ∀ tb tof, E.glob "bzlib.c:bzerrorstrings" = .mem tb tof → err.block ≠ tb)
    (bs : List Byte) : NameTable E.glob (putBytes m err.block err.offset bs) := by
  obtain ⟨tb, tof, t, hg, ht, hl, ha, hs, he⟩ := n
  have ne : tb ≠ err.block := (ap _ _ hg).symm
  refine ⟨tb, tof, t, hg, ?_, hl, ha, hs, fun i hi => ?_⟩
  · rw [putBytes_get?, ht]
    simp [ne]
  · obtain ⟨p, hp, hn⟩ := he i hi
    exact ⟨p, hp, hn.keep int bs⟩

/-- The names the literals of `bzlib.c:1543-1558` read, and that they are the Oracle's. -/
private theorem literal {glob : String → Ptr} {b : Nat} {g : Global} {s : String}
    (bs : List (BitVec 8)) (hm : m[b]? = some (g.obj glob)) (hw : g.writable = false)
    (hb : (g.obj glob).bytes = ((bs ++ [0]).map Byte.val).toArray) (h0 : ∀ c ∈ bs, c ≠ 0)
    (hs : s = text bs) : NameAt m (.mem b 0) s := by
  refine ⟨b, 0, _, bs, rfl, hm, rfl, hw, fun i hi => ?_, h0, hs⟩
  rw [hb, Nat.zero_add]
  rw [List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hi]
  rfl

/-- The characters of a global that is a string literal. -/
private def chars (g : Global) : List (BitVec 8) :=
  match g.init with
  | [.ints _ vs] => vs.dropLast.map (BitVec.ofNat 8)
  | _ => []

/-- Entry `i` of an array of pointers. -/
private theorem slot : ∀ (ps : List Ptr) (i : Nat) (hi : i < ps.length),
    ((ps.flatMap encodePtr).drop (i * 8)).take 8 = encodePtr ps[i]
  | p :: ps, 0, _ => by
    have len : (encodePtr p).length = 8 := by simp [encodePtr]
    rw [Nat.zero_mul, List.drop_zero, List.flatMap_cons]
    exact List.take_left' len
  | p :: ps, i + 1, hi => by
    have len : (encodePtr p).length = 8 := by simp [encodePtr]
    rw [List.flatMap_cons, show (i + 1) * 8 = 8 + i * 8 by omega, ← List.drop_drop,
      List.drop_left' len, List.getElem_cons_succ]
    exact slot ps i (Nat.lt_of_succ_lt_succ hi)

/-- The names of the literals that `bzerrorstrings` points to. -/
private def literals : List String :=
  Globals.bzlib_bzerrorstrings.init.map fun
    | .ptr g => g
    | _ => ""

private theorem table_slot (glob : String → Ptr) (i : Nat) (hi : i < literals.length) :
    readBytes (Globals.bzlib_bzerrorstrings.obj glob).bytes (0 + i * 8) 8 =
      encodePtr (glob literals[i]) := by
  have e : (Globals.bzlib_bzerrorstrings.obj glob).bytes =
      ((literals.map glob).flatMap encodePtr).toArray := rfl
  have h := slot (literals.map glob) i (by simpa using hi)
  rw [List.getElem_map] at h
  rw [e, ← h, Nat.zero_add]
  simp [readBytes]

/-- **The table of names is what `bzlib.c` initializes.** If every global of the library is at the
base of an object that is as its initializer leaves it, `NameTable` holds. The library never writes
to the table or to a string, so this is the state in which every call finds them. -/
theorem NameTable.of_globals {glob : String → Ptr}
    (h : ∀ g ∈ Globals.all, ∃ b : Nat, glob g.name = .mem b 0 ∧ m[b]? = some (g.obj glob)) :
    NameTable glob m := by
  obtain ⟨tb, ht, mt⟩ := h Globals.bzlib_bzerrorstrings (by simp [Globals.all])
  refine ⟨tb, 0, _, ht, mt, rfl, rfl, Nat.le_refl 128, fun i hi => ?_⟩
  have name (g : Global) (hg : g ∈ Globals.all) (hw : g.writable = false)
      (hb : (g.obj glob).bytes = ((chars g ++ [0]).map Byte.val).toArray)
      (h0 : ∀ c ∈ chars g, c ≠ 0) (s : String) (hs : s = text (chars g)) :
      NameAt m (glob g.name) s := by
    obtain ⟨b, e, hm⟩ := h g hg
    rw [e]
    exact literal _ hm hw hb h0 hs
  have entry (g : Global) (hi : i < literals.length) (e : literals[i] = g.name)
      (hg : g ∈ Globals.all) (hw : g.writable = false)
      (hb : (g.obj glob).bytes = ((chars g ++ [0]).map Byte.val).toArray)
      (h0 : ∀ c ∈ chars g, c ≠ 0) (hs : errorStrings[i]! = text (chars g)) :
      ∃ p, readBytes (Globals.bzlib_bzerrorstrings.obj glob).bytes (0 + i * 8) 8 = encodePtr p ∧
        NameAt m p errorStrings[i]! := by
    refine ⟨_, table_slot glob i hi, ?_⟩
    rw [e]
    exact name g hg hw hb h0 _ hs
  interval_cases i
  · exact entry Globals.bzlib__str_10 (by decide) rfl (by simp [Globals.all]) rfl rfl
      (by decide) rfl
  · exact entry Globals.bzlib__str_11 (by decide) rfl (by simp [Globals.all]) rfl rfl
      (by decide) rfl
  · exact entry Globals.bzlib__str_12 (by decide) rfl (by simp [Globals.all]) rfl rfl
      (by decide) rfl
  · exact entry Globals.bzlib__str_13 (by decide) rfl (by simp [Globals.all]) rfl rfl
      (by decide) rfl
  · exact entry Globals.bzlib__str_14 (by decide) rfl (by simp [Globals.all]) rfl rfl
      (by decide) rfl
  · exact entry Globals.bzlib__str_15 (by decide) rfl (by simp [Globals.all]) rfl rfl
      (by decide) rfl
  · exact entry Globals.bzlib__str_16 (by decide) rfl (by simp [Globals.all]) rfl rfl
      (by decide) rfl
  · exact entry Globals.bzlib__str_17 (by decide) rfl (by simp [Globals.all]) rfl rfl
      (by decide) rfl
  · exact entry Globals.bzlib__str_18 (by decide) rfl (by simp [Globals.all]) rfl rfl
      (by decide) rfl
  · exact entry Globals.bzlib__str_19 (by decide) rfl (by simp [Globals.all]) rfl rfl
      (by decide) rfl
  · exact entry Globals.bzlib__str_20 (by decide) rfl (by simp [Globals.all]) rfl rfl
      (by decide) rfl
  · exact entry Globals.bzlib__str_20 (by decide) rfl (by simp [Globals.all]) rfl rfl
      (by decide) rfl
  · exact entry Globals.bzlib__str_20 (by decide) rfl (by simp [Globals.all]) rfl rfl
      (by decide) rfl
  · exact entry Globals.bzlib__str_20 (by decide) rfl (by simp [Globals.all]) rfl rfl
      (by decide) rfl
  · exact entry Globals.bzlib__str_20 (by decide) rfl (by simp [Globals.all]) rfl rfl
      (by decide) rfl
  · exact entry Globals.bzlib__str_20 (by decide) rfl (by simp [Globals.all]) rfl rfl
      (by decide) rfl

end Bzip2.Bridge.Fn.BZ2_bzerror
