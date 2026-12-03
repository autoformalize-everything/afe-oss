import Bzip2.Proofs.StreamInvariance.Machine
import Bzip2.Proofs.Decompress.Header

/-!
# Stream invariance, block header: the loops of `Header.parse` and what the arms leave alone

`Header.parse` reads a block's header with loops: `for` loops over a range, and `while` loops. The
definitions here are the bodies of those loops, written with the same layout as the loops of
`Header.parse` (they are the bodies the `do` notation elaborates to, up to the `throw`s that end
a branch), so that a loop of `Header.parse` is `forIn` of one of them. The proofs of the
modules that follow state, of each loop, what it returns when the parser's arms read the same
bits.

`Fr1` to `Fr4` say which fields of the parser's state the arms of the block header do not change,
from the arm of the first group flag on (`Fr1`), from the arm of the number of tables on (`Fr2`),
from the arms of the selectors on (`Fr3`), and from the arm of the first code length on (`Fr4`).
-/

namespace Bzip2.Proofs.StreamInvariance.Header.Block.Defs

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Stream.Decompress
  Bzip2.Oracle.Stream.Decompress.Machine Bzip2.Proofs.StreamInvariance.Machine

/-! ### The loop bodies -/

/-- The body of the loop over the 16 group flags (`decompress.c:267-272`). -/
def flagBody (i : Nat) (s : BitReader × Array Bool) :
    Except Error (ForInStep (BitReader × Array Bool)) :=
  s.1.readBit >>= fun x => pure (ForInStep.yield (x.2, s.2.set! i x.1))

/-- The body of the loop over the 16 bytes of the group `i` (`decompress.c:278-281`). -/
def groupBody (i j : Nat) (s : BitReader × Array UInt8) :
    Except Error (ForInStep (BitReader × Array UInt8)) :=
  s.1.readBit >>= fun x =>
    if x.1 = true then pure (ForInStep.yield (x.2, s.2.push (i * 16 + j).toUInt8))
    else pure (ForInStep.yield (x.2, s.2))

/-- The body of the loop over the groups, the flags of which are `flags`
(`decompress.c:276-281`). -/
def mapBody (flags : Array Bool) (i : Nat) (s : BitReader × Array UInt8) :
    Except Error (ForInStep (BitReader × Array UInt8)) :=
  if flags[i]! = true then
    (forIn [:16] (s.1, s.2) (groupBody i)) >>= fun s => pure (ForInStep.yield (s.1, s.2))
  else pure (ForInStep.yield (s.1, s.2))

/-- The body of the `while` loop that reads a selector in unary (`decompress.c:292-298`), with
`g` tables. -/
def unaryBody (g : Nat) (_ : Unit) (s : BitReader × Nat × Bool) :
    Except Error (ForInStep (BitReader × Nat × Bool)) :=
  if s.2.2 = true then
    s.1.readBit >>= fun x =>
      if x.1 = true then
        (if s.2.1 + 1 ≥ g then throw (Error.data "selector exceeds group count")
         else pure (ForInStep.yield (x.2, s.2.1 + 1, s.2.2)))
      else pure (ForInStep.yield (x.2, s.2.1, false))
  else pure (ForInStep.done s)

/-- The body of the loop over the selectors, with `g` tables (`decompress.c:291-306`): all are
read, and the first 18002 are kept. -/
def selBody (g : Nat) (i : Nat) (s : BitReader × Array Nat) :
    Except Error (ForInStep (BitReader × Array Nat)) :=
  forIn Lean.Loop.mk (s.1, 0, true) (unaryBody g) >>= fun s1 =>
    if i < Decompress.Header.maxSelectors then
      pure (ForInStep.yield (s1.1, s.2.push s1.2.1))
    else pure (ForInStep.yield (s1.1, s.2))

/-- The body of the `while` loop that reads the steps of a code length (`decompress.c:326-332`). -/
def deltaBody (_ : Unit) (s : BitReader × Nat × Bool) :
    Except Error (ForInStep (BitReader × Nat × Bool)) :=
  if s.2.2 = true then
    (if (decide (s.2.1 < 1) || decide (s.2.1 > 20)) = true then
      throw (Error.data "code length outside 1..20")
     else s.1.readBit >>= fun x =>
      if x.1 = true then
        (x.2.readBit >>= fun y => pure (ForInStep.yield
          (y.2, if y.1 = true then s.2.1 - 1 else s.2.1 + 1, s.2.2)))
      else pure (ForInStep.yield (x.2, s.2.1, false)))
  else pure (ForInStep.done s)

/-- The body of the loop over the code lengths of a table (`decompress.c:324-334`). -/
def lenBody (_ : Nat) (s : BitReader × Nat × Array UInt8) :
    Except Error (ForInStep (BitReader × Nat × Array UInt8)) :=
  forIn Lean.Loop.mk (s.1, s.2.1, true) deltaBody >>= fun s4 =>
    pure (ForInStep.yield (s4.1, s4.2.1, s.2.2.push s4.2.1.toUInt8))

/-- The body of the loop over the tables, of `size` code lengths each (`decompress.c:323-335`). -/
def tableBody (size : Nat) (_ : Nat) (s : BitReader × Array Decompress.Huffman.Tables) :
    Except Error (ForInStep (BitReader × Array Decompress.Huffman.Tables)) :=
  s.1.readBits 5 >>= fun x =>
    forIn [:size] (x.2, x.1.toNat, (#[] : Array UInt8)) lenBody >>= fun s' =>
      pure (ForInStep.yield (s'.1, s.2.push (Decompress.Huffman.createDecodeTables s'.2.2
        (Array.foldl (fun m l => min m l.toNat) 32 s'.2.2)
        (Array.foldl (fun m l => max m l.toNat) 0 s'.2.2))))

/-! ### The fields the arms leave alone -/

/-- From the arm of the first group flag on, the arms leave the block CRC, the randomisation
flag, `origPtr` and the level alone. -/
structure Fr1 (m m' : State) : Prop where
  /-- `storedBlockCRC`. -/
  crc : m'.storedBlockCRC = m.storedBlockCRC
  /-- `blockRandomised`. -/
  rand : m'.blockRandomised = m.blockRandomised
  /-- `origPtr`. -/
  ptr : m'.origPtr = m.origPtr
  /-- `blockSize100k`. -/
  level : m'.blockSize100k = m.blockSize100k

/-- From the arm of the number of tables on, the arms leave the bytes in use alone too. -/
structure Fr2 (m m' : State) : Prop extends Fr1 m m' where
  /-- `usedBytes`. -/
  used : m'.usedBytes = m.usedBytes

/-- From the arms of the selectors on, the arms leave the number of tables alone too. -/
structure Fr3 (m m' : State) : Prop extends Fr2 m m' where
  /-- `nGroups`. -/
  groups : m'.nGroups = m.nGroups

/-- From the arm of the first code length on, the arms leave the selectors alone too. -/
structure Fr4 (m m' : State) : Prop extends Fr3 m m' where
  /-- `selector`. -/
  selector : m'.selector = m.selector
  /-- `nSelectors`. -/
  nSel : m'.nSelectors = m.nSelectors

theorem Fr1.refl (m : State) : Fr1 m m := ⟨rfl, rfl, rfl, rfl⟩

theorem Fr1.trans {m m' m'' : State} (h : Fr1 m m') (h' : Fr1 m' m'') : Fr1 m m'' :=
  ⟨h'.crc.trans h.crc, h'.rand.trans h.rand, h'.ptr.trans h.ptr, h'.level.trans h.level⟩

theorem Fr2.refl (m : State) : Fr2 m m := ⟨Fr1.refl m, rfl⟩

theorem Fr2.trans {m m' m'' : State} (h : Fr2 m m') (h' : Fr2 m' m'') : Fr2 m m'' :=
  ⟨h.toFr1.trans h'.toFr1, h'.used.trans h.used⟩

theorem Fr3.refl (m : State) : Fr3 m m := ⟨Fr2.refl m, rfl⟩

theorem Fr3.trans {m m' m'' : State} (h : Fr3 m m') (h' : Fr3 m' m'') : Fr3 m m'' :=
  ⟨h.toFr2.trans h'.toFr2, h'.groups.trans h.groups⟩

theorem Fr4.refl (m : State) : Fr4 m m := ⟨Fr3.refl m, rfl, rfl⟩

theorem Fr4.trans {m m' m'' : State} (h : Fr4 m m') (h' : Fr4 m' m'') : Fr4 m m'' :=
  ⟨h.toFr3.trans h'.toFr3, h'.selector.trans h.selector, h'.nSel.trans h.nSel⟩

/-! ### Small facts -/

/-- Reading a result of `Except` whose first part is known. -/
theorem ok_bind {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {a : α} {b : β}
    (hx : x = .ok a) (hf : f a = .ok b) : (x >>= f) = .ok b := by
  rw [hx]
  exact hf

/-- The loop `for i in [:n]` is a loop over the list `range' 0 n`. -/
theorem forIn_range {m : Type → Type} [Monad m] {γ : Type} (n : Nat) (init : γ)
    (f : Nat → γ → m (ForInStep γ)) :
    forIn [:n] init f = forIn (List.range' 0 n) init f :=
  Bzip2.Proofs.Decompress.Header.forIn_range n init f

/-- Arrays of the same size that agree below it are equal. -/
theorem array_ext {α : Type} [Inhabited α] {a b : Array α} (hs : a.size = b.size)
    (h : ∀ j, j < a.size → a[j]! = b[j]!) : a = b := by
  apply Array.ext hs
  intro i hi hi'
  have := h i hi
  rwa [getElem!_pos a i hi, getElem!_pos b i hi'] at this

end Bzip2.Proofs.StreamInvariance.Header.Block.Defs
