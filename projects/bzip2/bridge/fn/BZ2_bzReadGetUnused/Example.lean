import fn.BZ2_bzReadGetUnused.Spec
import fn.BZ2_bzReadGetUnused.Stack
import fn.BZ2_bzReadOpen.Example

/-!
# `BZ2_bzReadGetUnused` after `BZ2_bzReadOpen`: `Pre` can be met, and a run for each return

* `pre_cells`: in any memory with a read handle, whatever its last code, `Pre` holds for a caller
  that adds an `int` for `bzerror`, a `void*` for `unused` and an `int` for `nUnused`.
* `on_stdin`: such a handle exists. `BZ2_bzReadOpen` of `stdin` gives one that holds the bytes at
  its `unused`. With its `lastErr` set to `BZ_STREAM_END`, as `BZ2_bzRead` sets it at the end of a
  stream (`bzlib.c:1211-1212`), the call stores `BZ_OK` and those bytes. The one hypothesis besides
  the room is the `Spec` of `BZ2_bzDecompressInit`, as in `BZ2_bzReadOpen`'s example.
* The `#guard`s run the lifted code on a handle that the lifted `BZ2_bzReadOpen` made, once for each
  way it returns, with `bzerror` null and not null.

`BZ2_bzReadGetUnused_stack` has the bound 0, the least a bound can be. The environment of the runs
has no stack at all (`stack := 0`), so they return with exactly that much free.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzReadGetUnused.Example

open Bzip2.Bridge
open Bzip2.Bridge.Stdio
open Bzip2.Oracle.Stdio (Host Handle readGetUnused readOpen)
open Bzip2.Bridge.Fn.BZ2_decompress (At Reg Layout Ghost PState GrowingFrame Frame frame_put at_put)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (OState)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen (CloseAt ReadAt ReadRep Mine growing_push errPtr codeBits)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen.Example (ample ample_callees eb linked leaves libc pre_stdin)
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)

/-! ## `Pre` can be met -/

/-- A variable of the caller's, of `n` bytes, not yet set. -/
def cell (n : Nat) : Obj := { bytes := Array.replicate n .undef, kind := .heap }

/-- `int bzerr; void* unused; int nUnused;`, after the objects of `m`. -/
def cells (m : Mem) : Mem := ((m.push (cell 4)).push (cell 8)).push (cell 4)

theorem cells_old {m : Mem} {b : Nat} (hb : b < m.size) : (cells m)[b]? = m[b]? := by
  unfold cells
  rw [Array.getElem?_push, ite_eq_right (by simp only [Array.size_push]; omega),
    Array.getElem?_push, ite_eq_right (by simp only [Array.size_push]; omega),
    Array.getElem?_push, ite_eq_right (by omega)]

theorem cells_err (m : Mem) : (cells m)[m.size]? = some (cell 4) := by
  unfold cells
  rw [Array.getElem?_push, ite_eq_right (by simp only [Array.size_push]; omega),
    Array.getElem?_push, ite_eq_right (by simp only [Array.size_push]; omega),
    Array.getElem?_push, ite_eq_left rfl]

theorem cells_unused (m : Mem) : (cells m)[m.size + 1]? = some (cell 8) := by
  unfold cells
  rw [Array.getElem?_push, ite_eq_right (by simp only [Array.size_push]; omega),
    Array.getElem?_push, ite_eq_left (by simp only [Array.size_push])]

theorem cells_count (m : Mem) : (cells m)[m.size + 2]? = some (cell 4) := by
  unfold cells
  rw [Array.getElem?_push, ite_eq_left (by simp only [Array.size_push])]

/-- The bytes of a handle are in objects that exist. -/
theorem mine_lt {L : Lib} {hb : Nat} {f : Ptr} {Y : Layout} {p : PState}
    {F : Oracle.Stdio.File} {c : Oracle.Stdio.Code} {m : Mem} (h : CloseAt L hb f Y p F c m)
    {b k : Nat} (mine : Mine hb Y p b k) : b < m.size := by
  rcases mine with rfl | rfl | ⟨e, rfl, _⟩ | ⟨e, rfl, _⟩ | ⟨e, rfl, _⟩
  · exact BZ2_bzDecompress.lt_of_at h.handle
  · exact BZ2_bzDecompress.lt_of_reg h.stream.dreg
  · obtain ⟨-, x, hx, -⟩ := (h.arrays.tt e).1
    exact (Array.getElem?_eq_some_iff.mp hx).1
  · obtain ⟨-, x, hx, -⟩ := (h.arrays.ll16 e).1
    exact (Array.getElem?_eq_some_iff.mp hx).1
  · obtain ⟨-, x, hx, -⟩ := (h.arrays.ll4 e).1
    exact (Array.getElem?_eq_some_iff.mp hx).1

/-- The call with the three variables. -/
def args (m : Mem) (hb : Nat) (f : Ptr) (v : BitVec 32) (Y : Layout) (g : Ghost) (s : OState)
    (h : Handle) : Args where
  err := some (m.size, 0)
  handle := some h
  hb := hb
  f := f
  v := v
  Y := Y
  g := g
  s := s
  unused := .mem (m.size + 1) 0
  ub := m.size + 1
  uo := 0
  nUnused := .mem (m.size + 2) 0
  nb := m.size + 2
  no := 0
  alloc := {}

/-- **`Pre` holds** for a read handle in any memory and three variables of the caller's. -/
theorem pre_cells {E : Env} {L : Lib} (hc : Contract E L) {m : Mem} {hb : Nat} {f : Ptr}
    {v : BitVec 32} {Y : Layout} {g : Ghost} {s : OState} {h : Handle}
    (r : ReadAt L hb f v Y g s h m) : Pre L (cells m) (args m hb f v Y g s h) := by
  have ready := hc.holds_ready r.close.file
  have agree : AgreeOn (L.Own m) m (cells m) :=
    ⟨by simp only [cells, Array.size_push]; omega, fun b i o ho _ =>
      ⟨o, (cells_old (Array.getElem?_eq_some_iff.mp ho).1).trans ho,
        ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩⟩
  obtain ⟨ready', own, holds, -⟩ := hc.frame ready agree
  have G : GrowingFrame (fun _ _ => False) m (cells m) :=
    ((growing_push _ m (cell 4) (by simp [cell])).trans
      (growing_push _ _ (cell 8) (by simp [cell]))).trans
        (growing_push _ _ (cell 4) (by simp [cell]))
  have r' : ReadAt L hb f v Y g s h (cells m) :=
    r.frame G (fun _ _ w => w.elim) (fun b k o => Or.inl (by rwa [own] at o))
      (holds _ _ _ r.close.file) r.close.opened (Nat.le_refl _)
  have slot : ∀ b k, (args m hb f v Y g s h).Slots b k → m.size ≤ b := fun b k w => by
    rcases w with w | ⟨_, w | w⟩
    · exact le_of_eq w.1.symm
    · have : b = m.size + 2 := w.1
      omega
    · have : b = m.size + 1 := w.1
      omega
  exact
    { err := by
        rintro b o ⟨⟩
        exact ⟨⟨_, cells_err m, rfl, rfl, by simp [cell]⟩, rfl⟩
      ready := ready'
      handle := by
        rintro _ ⟨⟩
        exact Or.inl r'
      usable := fun _ => ⟨⟨_, cells_unused m, rfl⟩, ⟨_, cells_count m, rfl⟩⟩
      slots := fun _ _ =>
        ⟨⟨rfl, ⟨_, cells_unused m, rfl, rfl, by simp [cell, args]⟩, rfl⟩,
          ⟨rfl, ⟨_, cells_count m, rfl, rfl, by simp [cell, args]⟩, rfl⟩,
          Or.inl (by simp only [args]; omega), fun b k w => by
            have : b = m.size := w.1
            constructor <;> rintro ⟨e, _⟩ <;> simp only [args] at e <;> omega⟩
      apart := fun b k w => ⟨fun o => by
          have := hc.own_lt ready (by rwa [own] at o)
          have := slot b k w
          omega, fun _ c => by
          have := mine_lt r.close c
          have := slot b k w
          omega⟩ }

/-- `bzf->lastErr = BZ_STREAM_END`, as `BZ2_bzRead` leaves it (`bzlib.c:1211-1212`). -/
def ended (m : Mem) (hb : Nat) : Mem := putBytes m hb 5096 (encode 32 (codeBits .streamEnd))

theorem ended_read {E : Env} {L : Lib} (hc : Contract E L) {m : Mem} {hb : Nat} {f : Ptr}
    {v : BitVec 32} {Y : Layout} {g : Ghost} {s : OState} {h : Handle}
    (r : ReadAt L hb f v Y g s h m) :
    ReadAt L hb f v Y g s { h with lastErr := .streamEnd } (ended m hb) := by
  have G := frame_put m hb 5096 (encode 32 (codeBits .streamEnd))
  rw [BZ2_decompress.enc32_length] at G
  have lib := library_frame (Unnoticed.of_contract hc) (hc.holds_ready r.close.file) G
    fun b k w => r.close.apart b k (Or.inl w.1)
  obtain ⟨o, ho, hl, hw, -, hs⟩ := r.close.object
  exact readAt_lastErr r G (fun _ _ w => Or.inr w) lib.2.1 (lib.2.2.1 _ _ _ r.close.file)
    (at_put (n := 8) ⟨o, ho, hl, hw, by omega⟩ (by rw [BZ2_decompress.enc32_length]; omega))

/-- **After `BZ2_bzReadOpen` on `stdin`**, with the bytes `u` at its `unused`: once the last code is
`BZ_STREAM_END`, the call answers `BZ_OK` and `u`, in every environment with room for it. -/
theorem on_stdin (init : BZ2_bzDecompressInit.Spec ample (ample.call "BZ2_bzDecompressInit"))
    (H : Host) (ho : H.stdin.closed = false) (he : H.stdin.error = false) (u : ByteArray)
    (hu : u.size ≤ 5000)
    (hs : StackRoom ample (BZ2_bzReadOpen.Example.mem H u) 0) :
    ∃ (m : Mem) (a : Args), a.ptr ≠ .null ∧ Pre Model.lib m a ∧
      ∀ E, StackRoom E m 0 → ∃ m', (entry E fuelBound a.vals).run m = .ok (.void, m') ∧
        Post Model.lib m a (readGetUnused a.handle a.hasPtrs a.alloc) m' ∧
        (readGetUnused a.handle a.hasPtrs a.alloc).code = some .ok ∧
        (readGetUnused a.handle a.hasPtrs a.alloc).value = some u := by
  have n1 : (BitVec.ofNat 32 u.size).toNat = u.size := by
    rw [BitVec.toNat_ofNat]
    omega
  have n2 : (BitVec.ofNat 32 u.size).toInt = u.size := by
    rw [BitVec.toInt_eq_toNat_of_lt (by omega), n1]
  obtain ⟨p, m, -, post⟩ := BZ2_bzReadOpen.Example.on_stdin init H ho u 0 0
    (BitVec.ofNat 32 u.size) (fun _ => le_of_eq n1) hs
  have ok := BZ2_bzReadOpen.readOpen_ok (F := { H.stdin with std := true })
    (v := (0 : BitVec 32).toInt) (s := (0 : BitVec 32).toInt) (bytes := some u)
    (n := (BitVec.ofNat 32 u.size).toInt) (a := {}) (a1 := { live := 1 }) (a2 := { live := 2 })
    (by
      rw [n2]
      have h1 : decide ((u.size : Int) < 0) = false := by simp
      have h2 : decide (((Oracle.Stdio.maxUnused : Nat) : Int) < (u.size : Int)) = false := by
        have : ((Oracle.Stdio.maxUnused : Nat) : Int) = 5000 := rfl
        rw [this, decide_eq_false_iff_not]
        omega
      simp only [BZ2_bzReadOpen.Rejects, h1, h2, Option.isNone_some, Option.isSome_some,
        Bool.false_and, Bool.or_false, Bool.and_false]
      decide) he rfl rfl
  obtain ⟨hb, -, -, -, ⟨Y, g, s, r⟩, -⟩ := post.handle _ (by rw [ok])
  rw [n2, Int.toNat_natCast] at r
  have all : u.extract 0 u.size = u := ByteArray.extract_zero_size
  simp only [Option.getD_some, all] at r
  have pre := pre_cells Meets.contract (ended_read Meets.contract r)
  refine ⟨_, _, by simp [args, Args.ptr], pre, fun E room => ?_⟩
  obtain ⟨m', run, left⟩ := entry_spec E fuelBound (Nat.le_refl _) Model.lib
    (Unnoticed.of_contract Meets.contract) _ _ room pre
  exact ⟨m', run, left, rfl, rfl⟩

/-! ## A run for each return -/

/-- The memory after `BZ2_bzReadOpen` of an empty `stdin`, with the bytes `42 5a` at its `unused`,
and `lastErr` then set to `code`. The `bzFile` is object `eb + 2`. -/
def opened (code : BitVec 32) : Mem :=
  match BZ2_bzReadOpen.Example.run {} [0x42, 0x5a] 2 with
  | some (_, m) => putBytes m (eb + 2) 5096 (encode 32 code)
  | none => #[]

/-- What a run leaves: `bzerr`, `unused` and `nUnused` of the caller, and the handle's `lastErr`. -/
structure Left where
  err : Option (BitVec 32)
  unused : Option Ptr
  count : Option (BitVec 32)
  last : Option (BitVec 32)
  deriving BEq

/-- The run with `fuelBound` blocks, no stack, and `code` in `lastErr`. `err`, `hasUnused` and
`hasCount` say whether the pointer is given or null. -/
def run (code : BitVec 32) (err : Bool) (handle : Bool := true) (hasUnused : Bool := true)
    (hasCount : Bool := true) : Option Left :=
  let m := opened code
  let n := m.size
  let given (b : Bool) (p : Ptr) : Ptr := if b then p else .null
  match (lifted (libc 0) fuelBound (given err (.mem n 0)) (given handle (.mem (eb + 2) 0))
      (given hasUnused (.mem (n + 1) 0)) (given hasCount (.mem (n + 2) 0))).run (cells m) with
  | .ok (_, m') => some
      { err := decode 32 (readBytes m'[n]!.bytes 0 4)
        unused := decodePtr (readBytes m'[n + 1]!.bytes 0 8)
        count := decode 32 (readBytes m'[n + 2]!.bytes 0 4)
        last := decode 32 (readBytes m'[eb + 2]!.bytes 5096 4) }
  | .error _ => none

/-- There is no room to spare: the environment's stack is 0 bytes, and none is in use. -/
theorem room : (libc 0).stack = 0 := rfl

#guard Mem.stackUse (cells (opened 4)) == 0

-- Success (`bzlib.c:1238-1240`): `BZ_OK` in both places, and the two bytes at `buf`, offset 8.
#guard run 4 true == some ⟨some 0, some (.mem (eb + 2) 8), some 2, some 0⟩
#guard run 4 false == some ⟨none, some (.mem (eb + 2) 8), some 2, some 0⟩
-- A null handle (`bzlib.c:1231-1232`): only `*bzerror` is written.
#guard run 4 true (handle := false) == some ⟨some (-2), none, none, some 4⟩
#guard run 4 false (handle := false) == some ⟨none, none, none, some 4⟩
-- `lastErr` is `BZ_OK` and not `BZ_STREAM_END` (`bzlib.c:1233-1234`).
#guard run 0 true == some ⟨some (-1), none, none, some (-1)⟩
#guard run 0 false == some ⟨none, none, none, some (-1)⟩
-- A null `unused`, a null `nUnused`, or both (`bzlib.c:1235-1236`).
#guard run 4 true (hasUnused := false) == some ⟨some (-2), none, none, some (-2)⟩
#guard run 4 true (hasCount := false) == some ⟨some (-2), none, none, some (-2)⟩
#guard run 4 false (hasUnused := false) (hasCount := false) == some ⟨none, none, none, some (-2)⟩

end Bzip2.Bridge.Fn.BZ2_bzReadGetUnused.Example
