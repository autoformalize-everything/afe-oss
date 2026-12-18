import Bzip2.Bridge.Link

/-!
# Tests of the semantics' rules

For each rule of the strict memory model (`Bzip2/Bridge/Semantics.lean`, `bridge/README.md`,
"The semantics"), a small case where it fires and the nearest case where it does not. Each `#guard`
runs a piece of the semantics, written as the lifted code would write it, and states what it does:
`fires x "text"` is that the run stops with UB whose message contains `text`, `runs x` that it
returns. A `#guard` that fails stops the file with an error: run it with
`lake env lean bridge/tests/Rules.lean` (`bridge/tests/run-rules.sh`).

1. Undefined bits: new objects, loads and stores, propagation, the uses that are UB, the sentinel
   loop of `fallbackSort`, `undef`.
2. Pointers: arithmetic, comparisons, `ptrtoint` and `inttoptr`, a pointer changed in place, the
   end of an object's lifetime, a pointer copied byte by byte, gaps between objects, the quirk
   `cmpDeadPtr` off and on (what it defines, and every use of a dead pointer it leaves undefined)
   and the placements that reuse a dead object's address.
3. The rules the semantics had before: poison (`nsw`/`nuw`), shifts, division, accesses, stores to
   constants, calls.
-/

open Bzip2.Bridge

namespace Bzip2.Bridge.Rules

/-- An environment with no external function but `f` (which returns `void`) and `g` (which
returns the integer 5); the first object starts at 4096. An `undef` operand has the bits `0x5A`. -/
def E : Env where
  glob := fun _ => .null
  call := fun
    | "f", _ => pure .void
    | "g", _ => pure (.int 32 5)
    | f, _ => ub s!"external {f} called"
  arb := fun _ => 0x5A

/-- The UB message of a run, if it stops with UB. -/
def ubMsg {α : Type} (x : M α) (m : Mem := #[]) : Option String :=
  match x.run m with
  | .error (.ub s) => some s
  | _ => none

/-- The run stops with UB, and the message contains `s`. -/
def fires {α : Type} (x : M α) (s : String) (m : Mem := #[]) : Bool :=
  match ubMsg x m with
  | some msg => (msg.splitOn s).length > 1
  | none => false

/-- The run returns (no UB, no exit, no out of fuel). -/
def runs {α : Type} (x : M α) (m : Mem := #[]) : Bool :=
  match x.run m with
  | .ok _ => true
  | _ => false

/-- What the run returns, if it does. -/
def value {α : Type} (x : M α) (m : Mem := #[]) : Option α :=
  match x.run m with
  | .ok (a, _) => some a
  | _ => none

/-- A byte value with only some bits defined: the value `v`, defined where `d` has a 1. -/
def part (v d : BitVec 8) : Bits 8 := ⟨v &&& d, d, .none⟩

/-- A heap object holding `bs`. -/
def object (bs : List Byte) : M Ptr := do
  let m ← get
  set (m.push { bytes := bs.toArray, kind := .heap })
  pure (.mem m.size 0)

/-- A fully defined `i32`. -/
def i32 (n : Nat) : Bits 32 := Bits.ofBitVec (BitVec.ofNat 32 n)

/-- An `i8` with no defined bit. -/
def u8 : Bits 8 := Bits.undef (E.arb 8)

/-- An `i32` with no defined bit. -/
def u32 : Bits 32 := Bits.undef (E.arb 32)

/-! ## 1. Uninitialized bits, tracked per bit -/

/-! ### A new object has no defined bit; a load gives the mask, a store keeps it -/

-- `alloca`: a fresh object's bytes are undefined, and loading them is not UB ...
#guard (value (do let p ← alloca E 4; load 32 p 4)) == some (Bits.undef 0)
-- ... its mask is zero, whatever bits an `Env` might have given it (`E.junk` is gone) ...
#guard ((value (do let p ← alloca E 4; load 32 p 4)).map (·.mask)) == some 0
-- ... and once a store wrote them, they are defined.
#guard (value (do let p ← alloca E 4; store (i32 7) p 4; load 32 p 4)) == some (i32 7)
-- `malloc` likewise.
#guard ((value (do let p ← Libc.malloc 8; load 8 p 1)).map (·.mask)) == some 0
#guard (value (do let p ← Libc.malloc 8; store (i32 7) p 4; load 32 p 4)) == some (i32 7)
-- A store of the right width writes only its own bytes: the byte next to it stays undefined.
#guard ((value (do let p ← alloca E 8; store (i32 7) p 4
                   load 8 (← gep p [4]) 1)).map (·.mask)) == some 0

-- A load gives a value with the mask of its bytes, a store keeps the mask of its value.
#guard (value (do let p ← alloca E 1; store (part 0xA0 0xF0) p 1; load 8 p 1))
  == some (part 0xA0 0xF0)
-- Copying undefined bits is not UB, and the copy is as undefined as the original.
#guard (value (do let p ← alloca E 4; let q ← alloca E 4; let v ← load 32 p 4; store v q 4
                  load 32 q 4)) == some (Bits.undef 0)
-- Four bytes, two defined: the word's mask is those bytes' masks side by side.
#guard (value (do let p ← alloca E 4; store (part 0x12 0xFF) p 1
                  store (part 0x34 0xFF) (← gep p [3]) 1
                  load 32 p 4)) == some ⟨0x34000012, 0xFF0000FF, .none⟩

/-! ### Propagation: `and`, `or`, `xor`, `not`, `trunc`, `zext`, `sext`, shifts -/

/-- `0b1010 ????`: the high nibble defined, the low one not. -/
def hi8 : Bits 8 := part 0xA0 0xF0

-- `and`: defined where both bits are, or either is a defined 0.
#guard (Bits.and hi8 (Bits.ofBitVec 0x0F)).mask == 0xF0     -- low nibble: `?` and a defined 1
#guard (Bits.and hi8 (Bits.ofBitVec 0x00)) == Bits.ofBitVec 0 -- a defined 0 everywhere
#guard (Bits.and hi8 (Bits.ofBitVec 0xFF)) == hi8            -- a defined 1 changes nothing
#guard (Bits.and hi8 hi8).mask == 0xF0
-- `or`: defined where both bits are, or either is a defined 1.
#guard (Bits.or hi8 (Bits.ofBitVec 0xFF)) == Bits.ofBitVec 0xFF
#guard (Bits.or hi8 (Bits.ofBitVec 0x00)) == hi8
#guard (Bits.or hi8 (Bits.ofBitVec 0x01)).mask == 0xF1   -- a defined 1 defines its own bit
#guard (Bits.or hi8 (Bits.ofBitVec 0x00)).mask == 0xF0   -- a defined 0 does not
-- `xor` and `not`: defined where both bits are.
#guard (Bits.xor hi8 (Bits.ofBitVec 0xFF)) == part 0x50 0xF0
#guard (Bits.xor hi8 hi8).mask == 0xF0
#guard (Bits.not hi8) == part 0x50 0xF0
#guard (Bits.not (Bits.ofBitVec (0xA5 : BitVec 8))) == Bits.ofBitVec (0x5A : BitVec 8)
-- The operators on `Bits`, as the lifted code writes them.
#guard (hi8 &&& Bits.ofBitVec 0x00) == Bits.ofBitVec 0
#guard (hi8 ||| Bits.ofBitVec 0xFF) == Bits.ofBitVec 0xFF
#guard (hi8 ^^^ Bits.ofBitVec 0xFF) == part 0x50 0xF0
-- `trunc`: the mask is cut as the value is; `zext`: the new bits are defined zeros.
#guard ((⟨0xAB00, 0x00FF, .none⟩ : Bits 16).setWidth 8).mask == 0xFF   -- the low byte
#guard ((⟨0xAB00, 0xFF00, .none⟩ : Bits 16).setWidth 8).mask == 0x00
#guard (hi8.setWidth 16) == (⟨0x00A0, 0xFFF0, .none⟩ : Bits 16)
#guard ((Bits.ofBitVec (0xA5 : BitVec 8)).setWidth 16) == Bits.ofBitVec 0x00A5
-- `sext`: the new bits copy the sign bit's mask: defined if it is, undefined if it is not.
#guard (hi8.signExtend 16) == (⟨0xFFA0, 0xFFF0, .none⟩ : Bits 16)
#guard ((part 0x20 0x7F).signExtend 16).mask == 0x007F
#guard ((Bits.ofBitVec (0xA5 : BitVec 8)).signExtend 16) == Bits.ofBitVec 0xFFA5
-- Shifts by a defined amount carry the mask along; the bits shifted in are defined zeros (`ashr`:
-- copies of the sign bit, defined as it is).
#guard (value (shl false false hi8 (Bits.ofBitVec 4))) == some (part 0x00 0x0F)
#guard (value (lshr hi8 (Bits.ofBitVec 4))) == some (Bits.ofBitVec 0x0A)
#guard (value (ashr hi8 (Bits.ofBitVec 4))) == some (Bits.ofBitVec 0xFA)
#guard (value (ashr (part 0x20 0x7F) (Bits.ofBitVec 4))).map (·.mask) == some 0x07
-- `bitcast` of a pointer to another pointer type is a copy: the lifter emits the same value.

-- Arithmetic and comparisons lose the whole mask on a partial input.
#guard (value (add false false hi8 (Bits.ofBitVec 1))) == some (Bits.undef 0)
#guard (value (add false false (Bits.ofBitVec (1 : BitVec 8)) (Bits.ofBitVec 2)))
  == some (Bits.ofBitVec 3)
#guard (value (sub false false hi8 hi8)) == some (Bits.undef 0)
#guard (value (mul false false hi8 (Bits.ofBitVec 0))) == some (Bits.undef 0)  -- even `x * 0`
#guard (value (udiv hi8 (Bits.ofBitVec 3))) == some (Bits.undef 0)
#guard (Bits.eq hi8 (Bits.ofBitVec 0xA0)) == Bits.undef 0       -- a comparison of `?`s
#guard (Bits.ult hi8 (Bits.ofBitVec 0xFF)) == Bits.undef 0  -- even where the high nibble decides
#guard (Bits.eq (Bits.ofBitVec (0xA0 : BitVec 8)) (Bits.ofBitVec 0xA0)) == Bits.ofBool true
-- Select and phi carry the chosen mask unchanged.
#guard (value (Bits.select (Bits.ofBool true) hi8 (Bits.ofBitVec 0))) == some hi8
#guard (value (Bits.select (Bits.ofBool true) (Bits.ofBitVec 9) hi8)) == some (Bits.ofBitVec 9)
#guard (value (Bits.select (Bits.ofBool false) (Bits.ofBitVec 9) hi8)) == some hi8
#guard (Bits.phi hi8) == hi8  -- a phi of a value with an undefined bit
#guard (Bits.phi (Bits.ofBitVec (9 : BitVec 8))) == Bits.ofBitVec 9

/-! ### UB when an undefined bit reaches ... -/

-- a branch condition
#guard fires (Bits.branch (Bits.undef 0)) "branch"
#guard (value (Bits.branch (Bits.ofBool true))) == some true
#guard fires (Bits.branch (Bits.eq hi8 hi8)) "branch"  -- through a comparison of undefined bits
-- a `switch` condition
#guard fires (Bits.switch hi8) "switch"
#guard (value (Bits.switch (Bits.ofBitVec (3 : BitVec 8)))) == some 3
-- a `select` condition
#guard fires (Bits.select (Bits.undef 0) (Bits.ofBitVec (1 : BitVec 8)) (Bits.ofBitVec 2)) "select"
#guard fires (select (Bits.undef 0) Ptr.null Ptr.null) "select"
#guard (value (select (Bits.ofBool true) (Ptr.mem 0 0) Ptr.null)) == some (Ptr.mem 0 0)
-- an address: a `getelementptr` index ...
#guard fires (Bits.index (part 0x01 0xFE)) "index"
#guard fires (Bits.index u32) "index"
#guard (value (Bits.index (Bits.ofBitVec (-3 : BitVec 8)))) == some (-3)
-- A pointer assembled from undefined bytes can only be copied.
#guard fires (do let s ← alloca E 8; let p ← loadPtr s 8; gep p [0]) "invalid pointer"
#guard fires (do let s ← alloca E 8; let p ← loadPtr s 8; load 8 p 1) "invalid pointer"
-- a divisor
#guard fires (udiv (Bits.ofBitVec (9 : BitVec 8)) hi8) "divisor"
#guard fires (urem (Bits.ofBitVec (9 : BitVec 8)) hi8) "divisor"
#guard fires (sdiv (Bits.ofBitVec (9 : BitVec 8)) hi8) "divisor"
#guard fires (srem (Bits.ofBitVec (9 : BitVec 8)) hi8) "divisor"
#guard (value (udiv (Bits.ofBitVec (9 : BitVec 8)) (Bits.ofBitVec 2))) == some (Bits.ofBitVec 4)
-- a shift amount
#guard fires (shl false false (Bits.ofBitVec (1 : BitVec 8)) hi8) "shift amount"
#guard fires (lshr (Bits.ofBitVec (1 : BitVec 8)) hi8) "shift amount"
#guard fires (ashr (Bits.ofBitVec (1 : BitVec 8)) hi8) "shift amount"
#guard (value (shl false false (Bits.ofBitVec (1 : BitVec 8)) (Bits.ofBitVec 3)))
  == some (Bits.ofBitVec 8)
-- a pointer that is called
#guard fires (do let s ← alloca E 8; let p ← loadPtr s 8; callInd E p []) "invalid pointer"
#guard fires (callInd E Ptr.null []) "null"
#guard runs (callInd E (.fn "f") [])
-- an argument of an external function (libc, stdio, `bzalloc`, `bzfree`)
#guard fires (callExt E "f" [.int 32 u32]) "argument of external function f"
#guard fires (callExt E "f" [.int 8 hi8]) "argument of external function f"
#guard runs (callExt E "f" [.int 32 (i32 3)])
#guard fires (callInd E (.fn "f") [.ptr Ptr.null, .int 32 u32]) "argument of external function f"
#guard runs (callInd E (.fn "f") [.ptr Ptr.null, .int 32 (i32 3)])
-- a library function takes its arguments as they are: undefined bits may be passed on
#guard runs (E.call "f" [.int 32 u32])
-- the bytes, or the value, a function hands back to code outside the library
#guard fires (do let p ← object [.val 1, .val 2, .undef]; handBack p 3) "handed back"
#guard fires (do let p ← object [.val 1, .val 2, .part 3 0xFE]; handBack p 3) "handed back"
#guard runs (do let p ← object [.val 1, .val 2, .undef]; handBack p 2)
#guard runs (do let p ← object [.val 1, .val 2, .val 3]; handBack p 3)
#guard fires (handBackVal (.int 32 u32)) "undefined bit"
#guard runs (handBackVal (.int 32 (i32 3)))

/-! ### The sentinel loop of `fallbackSort` (`blocksort.c:254-257`)

`SET_BH(zz)` is `bhtab[zz >> 5] |= 1 << (zz & 31)` and `CLEAR_BH` is `&= ~(1 << ..)`, applied to
a word that was never written. No undefined bit of it is ever tested: the bits set or cleared are
defined, and `ISSET_BH` tests only those. -/

/-- The word `w` of a heap object `bh` of two words that were never written, after
`SET_BH(3)`: load, `or` with `1 << 3`, store. -/
def sentinel : M Ptr := do
  let bh ← Libc.malloc 8
  let w ← load 32 bh 4
  let bit ← shl false false (i32 1) (i32 3)
  store (w ||| bit) bh 4
  pure bh

/-- `ISSET_BH(k)` on that word: `(bh[0] & (1 << k)) != 0`, then a branch. -/
def isSet (k : Nat) : M Bool := do
  let bh ← sentinel
  let w ← load 32 bh 4
  let bit ← shl false false (i32 1) (i32 k)
  Bits.branch (Bits.ne (w &&& bit) (i32 0))

#guard (value (isSet 3)) == some true       -- the bit that was set: defined, and tested
#guard fires (isSet 4) "branch"             -- the next bit: never written, so testing it is UB
#guard (value (do let bh ← sentinel; let w ← load 32 bh 4
                  -- `CLEAR_BH(5)` too: `and` with `~(1 << 5)` makes bit 5 a defined 0
                  let bit ← shl false false (i32 1) (i32 5)
                  store (w &&& (bit ^^^ Bits.ofBitVec (BitVec.allOnes 32))) bh 4
                  let w ← load 32 bh 4
                  Bits.branch (Bits.ne (w &&& bit) (i32 0)))) == some false
-- a whole-word compare (`WORD_BH(k) == 0xffffffff`) tests every bit of it
#guard fires (do let bh ← sentinel; let w ← load 32 bh 4
                 Bits.branch (Bits.eq w (i32 0xffffffff))) "branch"

/-! ### `undef` -/

-- An `undef` operand has the bits `E.arb` gives, none defined: nothing can depend on them.
#guard (Bits.undef (E.arb 32)).mask == 0
#guard (Bits.undef (E.arb 32) : Bits 32).val == 0x5A
#guard fires (Bits.branch (Bits.undef (E.arb 1))) "branch"
#guard fires (callExt E "f" [.int 32 (Bits.undef (E.arb 32))]) "argument of external function f"

/-! ## 2. Pointers, as C has them -/

/-- Two live heap objects of eight defined bytes each. -/
def two : Mem := #[{ bytes := Array.replicate 8 (.val 7), kind := .heap },
                   { bytes := Array.replicate 8 (.val 8), kind := .heap }]

/-! ### Arithmetic stays within `[0, size]` of the object; only `+ 0` on null -/

#guard runs (gep (.mem 0 0) [8]) two                  -- one past the end is allowed ...
#guard fires (gep (.mem 0 0) [9]) "leaves its object" two   -- ... beyond it is not
#guard fires (gep (.mem 0 0) [-1]) "leaves its object" two
#guard runs (gep (.mem 0 0) [4, 4]) two
#guard fires (gep (.mem 0 0) [9, -1]) "leaves its object" two  -- every partial sum counts
#guard fires (do let p ← gep (.mem 0 0) [8]; load 8 p 1) "out of bounds" two  -- not dereferenced
#guard runs (do let p ← gep (.mem 0 0) [8]; gep p [-8]) two
#guard (value (gep Ptr.null [0, 0])) == some Ptr.null
#guard fires (gep Ptr.null [4]) "null"
#guard fires (gep Ptr.null [0, 1]) "null"
#guard fires (gep (.fn "f") [0]) "function pointer"

/-! ### A relational comparison needs one object; equality may compare any two -/

#guard (value (ptrLt (.mem 0 1) (.mem 0 2)) two) == some (Bits.ofBool true)
#guard (value (ptrLe (.mem 0 2) (.mem 0 2)) two) == some (Bits.ofBool true)
#guard (value (ptrLt (.mem 0 8) (.mem 0 2)) two) == some (Bits.ofBool false)   -- one past the end
#guard fires (ptrLt (.mem 0 1) (.mem 1 2)) "different objects" two
#guard fires (ptrLe (.mem 0 1) (.mem 1 2)) "different objects" two
#guard fires (ptrLt Ptr.null Ptr.null) "one object" two
#guard fires (ptrLt (.mem 0 0) Ptr.null) "one object" two
#guard (value (ptrEq E (.mem 0 1) (.mem 1 2)) two) == some (Bits.ofBool false)   -- equality: any two
#guard (value (ptrEq E (.mem 0 1) (.mem 0 1)) two) == some (Bits.ofBool true)
#guard (value (ptrEq E (.mem 0 0) Ptr.null) two) == some (Bits.ofBool false)
#guard (value (ptrNe E (.mem 0 0) Ptr.null) two) == some (Bits.ofBool true)
#guard (value (ptrEq E Ptr.null Ptr.null)) == some (Bits.ofBool true)
#guard (value (ptrEq E (.fn "f") (.fn "f"))) == some (Bits.ofBool true)

/-! ### `ptrtoint`, the difference of two, and `inttoptr` -/

-- The difference of two `ptrtoint`s of one object is a plain integer ...
#guard (value (do let a ← ptrtoint E 64 (.mem 0 6); let b ← ptrtoint E 64 (.mem 0 2)
                  sub false false a b) two) == some (Bits.ofBitVec 4)
-- ... of two objects it is UB (C11 6.5.6p9), whatever their addresses.
#guard fires (do let a ← ptrtoint E 64 (.mem 1 6); let b ← ptrtoint E 64 (.mem 0 2)
                 sub false false a b) "different objects" two
-- Subtracting a plain integer from a tagged address yields a plain integer.
#guard (value (ptrtoint E 64 (.mem 1 6)) two).map (·.tag) == some (Tag.addr 1)
#guard (value (do let a ← ptrtoint E 64 (.mem 0 6); sub false false a (Bits.ofBitVec 2)) two)
  == some (Bits.ofBitVec (4096 + 4))
#guard (value (ptrtoint E 64 Ptr.null)) == some ⟨0, BitVec.allOnes 64, .nullAddr⟩
-- `inttoptr` gives a pointer without provenance, whatever the integer ...
#guard fires (do let a ← ptrtoint E 64 (.mem 0 0); let q ← inttoptr a; load 8 q 1)
  "without provenance" two
#guard fires (do let q ← inttoptr (i32 0); load 8 q 1) "without provenance" two
#guard fires (do let q ← inttoptr (i32 0); ptrEq E q Ptr.null) "without provenance" two
#guard fires (do let q ← inttoptr (i32 0); gep q [0]) "without provenance" two
#guard fires (do let q ← inttoptr (i32 0); ptrtoint E 64 q) "without provenance" two
#guard fires (do let q ← inttoptr (i32 0); callInd E q []) "without provenance" two
-- ... and it may be copied.
#guard runs (do let q ← inttoptr (i32 0); let s ← alloca E 8; storePtr q s 8
                let r ← loadPtr s 8
                let _ ← select (Bits.ofBool true) r Ptr.null; pure ()) two
-- the pointer itself, not converted, is fine
#guard runs (do let a ← ptrtoint E 64 (.mem 0 0); let _ ← pure a; load 8 (.mem 0 0) 1) two

/-! ### A pointer changed in place is invalid -/

/-- A slot (a heap object of eight bytes) holding a pointer to object 0 at offset 2, and the
memory it makes. -/
def slot : Mem := Id.run do
  let m := two.push { bytes := (encodePtr (.mem 0 2)).toArray, kind := .heap }
  m

-- Loaded whole, the pointer is valid ...
#guard (value (loadPtr (.mem 2 0) 8) slot) == some (Ptr.mem 0 2)
#guard runs (do let p ← loadPtr (.mem 2 0) 8; load 8 p 1) slot
-- ... with one byte overwritten by an integer store, the load gives an invalid pointer:
#guard (value (do store (Bits.ofBitVec (0 : BitVec 8)) (.mem 2 3) 1; loadPtr (.mem 2 0) 8) slot)
  == some Ptr.invalid
-- copying it is allowed (a store and a load of it), any other use is UB.
#guard (value (do store (Bits.ofBitVec (0 : BitVec 8)) (.mem 2 3) 1; let p ← loadPtr (.mem 2 0) 8
                  storePtr p (.mem 1 0) 8; loadPtr (.mem 1 0) 8) slot) == some Ptr.invalid
#guard fires (do store (Bits.ofBitVec (0 : BitVec 8)) (.mem 2 3) 1; let p ← loadPtr (.mem 2 0) 8
                 load 8 p 1) "invalid pointer" slot
#guard fires (do store (Bits.ofBitVec (0 : BitVec 8)) (.mem 2 3) 1; let p ← loadPtr (.mem 2 0) 8
                 gep p [0]) "invalid pointer" slot
#guard fires (do store (Bits.ofBitVec (0 : BitVec 8)) (.mem 2 3) 1; let p ← loadPtr (.mem 2 0) 8
                 ptrEq E p Ptr.null) "invalid pointer" slot
#guard fires (do store (Bits.ofBitVec (0 : BitVec 8)) (.mem 2 3) 1; let p ← loadPtr (.mem 2 0) 8
                 ptrtoint E 64 p) "invalid pointer" slot
#guard fires (do store (Bits.ofBitVec (0 : BitVec 8)) (.mem 2 3) 1; let p ← loadPtr (.mem 2 0) 8
                 callExt E "f" [.ptr p]) "invalid pointer" slot
#guard fires (do store (Bits.ofBitVec (0 : BitVec 8)) (.mem 2 3) 1; let p ← loadPtr (.mem 2 0) 8
                 Libc.free p) "invalid pointer" slot
-- stored back and loaded again, it is still invalid, so dereferencing it is UB
#guard fires (do store (Bits.ofBitVec (0 : BitVec 8)) (.mem 2 3) 1; let p ← loadPtr (.mem 2 0) 8
                 storePtr p (.mem 1 0) 8; let q ← loadPtr (.mem 1 0) 8; load 8 q 1)
  "invalid pointer" slot
-- the same byte stored back unchanged keeps the pointer valid (the nearest case that does not fire)
#guard runs (do let b ← loadByte (.mem 2 3) 1; storeByte b (.mem 2 3) 1
                let p ← loadPtr (.mem 2 0) 8
                load 8 p 1) slot
-- a fragment of another pointer in its place, or an undefined byte, also makes it invalid
#guard (value (do let b ← loadByte (.mem 2 3) 1; storeByte b (.mem 2 4) 1
                  loadPtr (.mem 2 0) 8) slot)
  == some Ptr.invalid                                                 -- fragment 3 where 4 was
#guard (value (do store (Bits.undef (0 : BitVec 8)) (.mem 2 5) 1; loadPtr (.mem 2 0) 8) slot)
  == some Ptr.invalid
-- an integer load of a pointer's bytes is UB (as before)
#guard fires (load 64 (.mem 2 0) 8) "integer load of a pointer's bytes" slot
#guard fires (load 8 (.mem 2 0) 1) "integer load of a pointer's bytes" slot

-- Overwriting a byte of a stored callback also prevents an indirect call.
#guard runs (do storePtr (.fn "f") (.mem 2 0) 8
                callInd E (← loadPtr (.mem 2 0) 8) []) slot
#guard fires (do storePtr (.fn "f") (.mem 2 0) 8
                 store u8 (.mem 2 7) 1
                 callInd E (← loadPtr (.mem 2 0) 8) []) "invalid pointer" slot

/-! ### When an object's lifetime ends, every pointer to it is indeterminate -/

/-- `free` of object 2 (a heap block) in `slot`, then `x`. -/
def afterFree {α : Type} (x : M α) : M α := do
  Libc.free (.mem 2 0)
  x

#guard runs (Libc.free .null)
#guard runs (Libc.free (.mem 2 0)) slot
#guard fires (Libc.free (.mem 2 1)) "free" slot
#guard fires (do Libc.free (← alloca E 8)) "free"
#guard runs (do Libc.free (← Libc.malloc 8))
#guard runs (loadPtr (.mem 2 0) 8) slot
-- a dereference, arithmetic, a comparison, `ptrtoint`, a call, `free` after the free are UB ...
#guard fires (afterFree (load 8 (.mem 2 0) 1)) "dead object" slot
#guard fires (afterFree (gep (.mem 2 0) [1])) "dead object" slot
#guard fires (afterFree (ptrEq E (.mem 2 0) Ptr.null)) "lifetime ended" slot
#guard fires (afterFree (ptrLt (.mem 2 0) (.mem 2 1))) "lifetime ended" slot
#guard fires (afterFree (ptrtoint E 64 (.mem 2 0))) "lifetime ended" slot
#guard fires (afterFree (callExt E "f" [.ptr (.mem 2 0)])) "lifetime ended" slot
#guard fires (afterFree (Libc.free (.mem 2 0))) "free" slot
-- A copy stored before free is subject to the same lifetime check on return.
#guard runs (do handBackVal (.ptr (← loadPtr (.mem 2 0) 8))) slot
#guard fires (do Libc.free (.mem 0 0)
                 handBackVal (.ptr (← loadPtr (.mem 2 0) 8))) "lifetime ended" slot
#guard fires (handBackVal (.ptr .invalid)) "invalid pointer"
#guard fires (do handBackVal (.ptr (← inttoptr (i32 0)))) "without provenance"
#guard runs (handBackVal (.ptr .null))
-- ... but copying the pointer is not.
#guard runs (afterFree (do
  storePtr (.mem 2 0) (.mem 1 0) 8
  let p ← loadPtr (.mem 1 0) 8
  let _ ← select (Bits.ofBool true) p Ptr.null)) slot
-- Before the free, all of these are fine.
#guard runs (do
  let _ ← gep (.mem 2 0) [1]
  let _ ← ptrEq E (.mem 2 0) Ptr.null
  let _ ← ptrtoint E 64 (.mem 2 0)
  let _ ← callExt E "f" [.ptr (.mem 2 0)]) slot
-- A stack object ends with the function that made it (`frame`): its pointers become indeterminate.
#guard runs (do let p ← frame (do let p ← alloca E 4; store (i32 1) p 4
                                  let _ ← load 32 p 4; pure p)
                storePtr p (.mem 0 0) 8; pure ()) two
#guard fires (do let p ← frame (do let p ← alloca E 4; store (i32 1) p 4; pure p); load 32 p 4)
  "dead object" two
#guard fires (do let p ← frame (alloca E 4); gep p [0]) "dead object" two
#guard fires (do let p ← frame (alloca E 4); ptrEq E p Ptr.null) "lifetime ended" two
#guard fires (do let p ← frame (alloca E 4); callExt E "f" [.ptr p]) "lifetime ended" two
#guard fires (do let p ← frame (alloca E 4); ptrtoint E 64 p) "lifetime ended" two
#guard runs (frame (do let p ← alloca E 4; ptrtoint E 64 p)) two
#guard runs (do let p ← alloca E 4; let _ ← frame (alloca E 4); ptrtoint E 64 p) two

/-! ### A pointer's bytes copied one by one keep it valid; any other use of one is UB -/

/-- Copy the bytes at offsets `is` from `s` to `d`, one `i8` load and store at a time. -/
def copyBytes (s d : Ptr) (is : List Int) : M Unit :=
  is.forM fun i => do
    let b ← loadByte (← gep s [i]) 1
    storeByte b (← gep d [i]) 1

-- All eight in order: the copy holds the same pointer.
#guard (value (do copyBytes (.mem 2 0) (.mem 1 0) [0, 1, 2, 3, 4, 5, 6, 7]
                  loadPtr (.mem 1 0) 8) slot)
  == some (Ptr.mem 0 2)
-- Out of order, or with one missing: invalid.
#guard (value (do copyBytes (.mem 2 0) (.mem 1 0) [1, 0, 2, 3, 4, 5, 6, 7]
                  loadPtr (.mem 1 0) 8) slot)
  == some (Ptr.mem 0 2)             -- each byte goes to its own place: the order of copying is free
#guard (value (do copyBytes (.mem 2 0) (.mem 1 0) [0, 1, 2, 3, 4, 5, 6]; loadPtr (.mem 1 0) 8) slot)
  == some Ptr.invalid               -- the eighth byte is still the old integer
#guard (value (do let b ← loadByte (.mem 2 0) 1; storeByte b (.mem 1 1) 1
                  copyBytes (.mem 2 0) (.mem 1 0) [0, 2, 3, 4, 5, 6, 7]
                  loadPtr (.mem 1 0) 8) slot) == some Ptr.invalid  -- byte 0 copied to position 1
-- `memcpy` copies bytes as they are, fragments included.
#guard (value (do memcpy (.mem 1 0) (.mem 2 0) (Bits.ofBitVec 8); loadPtr (.mem 1 0) 8) slot)
  == some (Ptr.mem 0 2)
#guard (value (do memcpy (.mem 1 0) (.mem 2 0) (Bits.ofBitVec 7); loadPtr (.mem 1 0) 8) slot)
  == some Ptr.invalid
#guard fires (memcpy (.mem 1 0) (.mem 2 0) (Bits.undef 0)) "memcpy" slot
#guard fires (memcpy (.mem 2 0) (.mem 2 2) (Bits.ofBitVec 4)) "overlapping" slot
#guard runs (memcpy (.mem 2 0) (.mem 2 4) (Bits.ofBitVec 4)) slot
-- A second pointer with a different offset, even within the same object.
#guard value (do storePtr (.mem 0 3) (.mem 1 0) 8
                 storeByte (← loadByte (.mem 1 3) 1) (.mem 2 3) 1
                 loadPtr (.mem 2 0) 8) slot == some Ptr.invalid
#guard runs (do copyBytes (.mem 2 0) (.mem 1 0) [0, 1, 2, 3, 4, 5, 6, 7]
                load 8 (← loadPtr (.mem 1 0) 8) 1) slot

/-- Any use of the raw byte as an integer must first interpret it as one. -/
def useByte {α : Type} (b : Nat) (op : Bits 8 → M α) : M α := do
  op (← asInteger 8 [← loadByte (.mem b 0) 1])

-- Fragments cannot be operands, even of pure operations that would erase undefined bits.
#guard fires (useByte 2 (fun v => add false false v 1)) "fragment" slot
#guard runs (useByte 0 (fun v => add false false v 1)) slot
#guard fires (useByte 2 (fun v => sub false false v v)) "fragment" slot
#guard fires (useByte 2 (fun v => shl false false v 1)) "fragment" slot
#guard fires (useByte 2 (fun v => udiv 1 v)) "fragment" slot
#guard fires (useByte 2 (fun v => (Bits.eq v 0).branch)) "fragment" slot
#guard runs (useByte 0 (fun v => (Bits.eq v 0).branch)) slot
#guard fires (useByte 2 (fun v => pure (v &&& 0))) "fragment" slot
#guard value (useByte 0 (fun v => pure (v &&& 0))) slot == some 0
#guard fires (useByte 2 (fun v => pure (v.setWidth 32))) "fragment" slot
#guard value (useByte 0 (fun v => pure (v.setWidth 32))) slot == some 7
#guard fires (load 16 (.mem 2 0) 2) "integer load of a pointer's bytes" slot
#guard runs (load 16 (.mem 0 0) 2) slot
#guard value (loadByte (.mem 0 0) 1) two == some (.val 7)
#guard value (do let s ← object [.part 64 64, .undef]
                 memcpy (.mem 1 0) s 2
                 load 16 (.mem 1 0) 2) two == some ⟨64, 64, .none⟩

/-! ### Address integers and the gap after each object -/

/-- Store, byte-copy, and reload an address before subtracting another one. -/
def difference (b : Nat) : M (Bits 64) := do
  let a ← ptrtoint E 64 (.mem b 6)
  let s ← alloca E 16
  store a s 8
  let dst ← gep s [8]
  copyBytes s dst [0, 1, 2, 3, 4, 5, 6, 7]
  let a' ← load 64 dst 8
  let x ← ptrtoint E 64 (.mem 0 2)
  sub false false a' x

#guard fires (difference 1) "different objects" two
#guard value (difference 0) two == some 4
#guard fires (do let a ← ptrtoint E 64 .null; sub false false a a) "null pointer"
#guard fires (do let x ← ptrtoint E 64 (.mem 0 1)
                 let y ← ptrtoint E 64 (.mem 1 2)
                 let z ← Bits.select (Bits.ofBool false) x y
                 sub false false (Bits.phi z) x) "different objects" two
#guard runs (do let a ← ptrtoint E 64 (.mem 0 1)
                let s ← alloca E 8; store a s 8; handBack s 8) two
#guard fires (ptrtoint E 64 (.fn "f")) "function pointer"
#guard fires (ptrtoint E 64 (.mem 0 9)) "outside its object" two
#guard runs (ptrtoint E 64 (.mem 0 8)) two

/-- In particular an exact multiple of the alignment, even the old stride of 4096,
must leave room between a one-past pointer and the next allocation. -/
def gap (n : Nat) : M Bool := do
  let p ← Libc.malloc n
  let q ← Libc.malloc 1
  let last ← gep p [n]
  let hi ← ptrtoint E 64 last
  let lo ← ptrtoint E 64 q
  pure ((← (← ptrNe E last q).branch) && hi.val < lo.val)

/-- The same for stack objects (`alloca`, placed just above the live ones). -/
def gapStack (n : Nat) : M Bool := do
  let p ← alloca E n
  let q ← alloca E 1
  let last ← gep p [n]
  let hi ← ptrtoint E 64 last
  let lo ← ptrtoint E 64 q
  pure ((← (← ptrNe E last q).branch) && hi.val < lo.val)

#guard value (gap 0) == some true
#guard value (gap 4095) == some true
#guard value (gap 4096) == some true
#guard value (gap 4097) == some true
#guard value (gapStack 0) == some true
#guard value (gapStack 15) == some true
#guard value (gapStack 16) == some true
#guard value (gapStack 4096) == some true
#guard fires (ptrtoint { E with addrBase := 2 ^ 64 - 16 } 64 (.mem 1 0))
  "address space exhausted" two
#guard runs (ptrtoint { E with addrBase := 2 ^ 64 - 16 } 64 (.mem 0 0)) two

/-! ### The stack: `alloca` draws on `E.stack`, and a frame that returns gives its room back

`alloca E n` takes `Mem.reserve n` bytes of the `Env`'s stack (`E.stack`): the size rounded up to a
multiple of 16, with a gap of at least one byte. When `Mem.stackUse` plus that would pass
`E.stack`, the run stops with `Stop.stack`, a resource stop like `Stop.fuel` and never UB. A frame
that returns (`frame`) gives its bytes back: its objects are dead and take none, and the next
object takes the address of a dead one (`Placement.reuse`, the default: just above the live
objects; a placement that never reuses one is the contrast). -/

/-- `E` with `n` bytes of stack. -/
def Es (n : Nat) : Env := { E with stack := n }

/-- How the run stops, if it does. -/
def stops {α : Type} (x : M α) (m : Mem := #[]) : Option Stop :=
  match x.run m with
  | .error e => some e
  | .ok _ => none

/-- The stack in use after the run, if it returns. -/
def used {α : Type} (x : M α) (m : Mem := #[]) : Option Nat :=
  match x.run m with
  | .ok (_, m') => some (Mem.stackUse m')
  | .error _ => none

/-- The addresses the objects of the memory the run leaves carry, if it returns. -/
def addrs {α : Type} (x : M α) (m : Mem := #[]) : Option (List (Option Nat)) :=
  match x.run m with
  | .ok (_, m') => some (m'.toList.map (·.addr))
  | .error _ => none

-- What an object takes: its size rounded up to 16, and a gap of at least one byte.
#guard [0, 1, 15, 16, 17, 1040, 2064].map Mem.reserve == [16, 16, 16, 32, 32, 1056, 2080]
-- Success within `E.stack`: one object, and three that take all of 64 bytes (16 + 32 + 16).
#guard stops (alloca (Es 16) 4) == none
#guard used (alloca (Es 16) 4) == some 16
#guard stops (alloca (Es 16) 15) == none
#guard stops (do let _ ← alloca (Es 64) 4; let _ ← alloca (Es 64) 16; alloca (Es 64) 0) == none
#guard used (do let _ ← alloca (Es 64) 4; let _ ← alloca (Es 64) 16; alloca (Es 64) 0) == some 64
-- `Stop.stack` past it: with 16 bytes less room, with one more byte (16 bytes take 32), with no
-- stack at all (even an empty object takes its gap), and the second of two.
#guard stops (alloca (Es 15) 4) == some .stack
#guard stops (alloca (Es 16) 16) == some .stack
#guard stops (alloca (Es 0) 0) == some .stack
#guard stops (do let _ ← alloca (Es 48) 4; let _ ← alloca (Es 48) 16; alloca (Es 48) 0) ==
  some .stack
#guard stops (do let _ ← alloca (Es 16) 4; alloca (Es 16) 4) == some .stack
-- It is a resource stop: not UB (so nothing a `fires` would find), and not out of fuel.
#guard ubMsg (alloca (Es 0) 4) == none
#guard !fires (alloca (Es 0) 4) ""
#guard stops (alloca (Es 0) 4) != some .fuel
-- A frame that returns gives its bytes back: `stackUse` is the old value, and the room is there
-- for the next frame (and for a third object outside any frame) in the same 16 bytes.
#guard used (do let _ ← alloca (Es 1024) 4
                let _ ← frame (do let _ ← alloca (Es 1024) 8; alloca (Es 1024) 100)
                pure ()) == some 16
#guard value (do let _ ← alloca (Es 1024) 4
                 let inside ← frame (do let _ ← alloca (Es 1024) 8; let _ ← alloca (Es 1024) 100
                                        pure (Mem.stackUse (← get)))
                 pure (inside, Mem.stackUse (← get))) == some (16 + 16 + 112, 16)
#guard stops (do let _ ← frame (alloca (Es 16) 4); let _ ← frame (alloca (Es 16) 4)
                 alloca (Es 16) 4) == none
-- The frame's own objects are within the room, whatever the old ones: 16 + 16 > 16 stops.
#guard stops (do let _ ← alloca (Es 16) 4; frame (alloca (Es 16) 4)) == some .stack
-- Heap blocks and globals take none of it.
#guard used (do let _ ← Libc.malloc 4096; alloca (Es 16) 4) == some 16 &&
  stops (do let _ ← Libc.malloc 4096; alloca (Es 16) 4) == none
#guard used (alloca (Es 16) 4) two == some 16

-- The default placement is `Placement.reuse`: each stack object goes just above the live ones
-- (4096 is the first address; an object of 4 bytes takes 16, one of 40 bytes takes 48).
#guard addrs (do let _ ← alloca E 4; let _ ← alloca E 40; alloca E 4) ==
  some [some 4096, some 4112, some 4160]
-- A stack object that takes a dead frame's address: the second frame's object is where the
-- first's was (the dead one still carries its address) ...
#guard addrs (do let _ ← frame (alloca E 40); let _ ← frame (alloca E 40); pure ()) ==
  some [some 4096, some 4096]
#guard value (do let _ ← frame (alloca E 40)
                 let p ← alloca E 40
                 let a ← ptrtoint E 64 p
                 let m ← get
                 pure (a.val.toNat, E.addr m 0, E.addr m 1)) == some (4096, 4096, 4096)
-- ... and a live object keeps its address: a frame inside another goes above it, and the next
-- frame at that depth goes where the last one did.
#guard addrs (do let _ ← alloca E 4
                 let _ ← frame (alloca E 40)
                 let _ ← frame (alloca E 40); pure ()) == some [some 4096, some 4112, some 4112]
-- It is the same as `Placement.reuse` itself, and `Env.stackPlace` is that by default.
#guard E.stackPlace #[] 4 == Placement.reuse E.addrBase #[] 4
#guard E.stackPlace two 40 == Placement.reuse E.addrBase two 40
-- A placement that never reuses an address (the bump layout, `Placement.fresh`) is the contrast:
-- the room is the same, the addresses differ, and `Stop.stack` is the same.
/-- `E` with a stack placement that never reuses an address. -/
def Efresh : Env := { E with stackPlace := Placement.fresh E.addrBase }

#guard addrs (do let _ ← frame (alloca Efresh 40); let _ ← frame (alloca Efresh 40); pure ()) ==
  some [some 4096, some 4144]
#guard stops (alloca { Efresh with stack := 0 } 4) == some .stack
#guard stops (alloca { Efresh with stack := 16 } 4) == none
-- A stack object takes the address of a dead heap block, too.
#guard value (do let h ← Libc.malloc 16; Libc.free h
                 let p ← alloca E 4; let a ← ptrtoint E 64 p
                 let m ← get
                 pure (a.val.toNat, E.addr m 0, E.addr m 1)) == some (4096, 4096, 4096)

/-- The address the placement `E` gives an object of `n` bytes allocated on the stack now is one C
allows (`Placement.valid`: nonzero, a multiple of 16, within the 64-bit space, apart from every
live object), and the object is allocated there. -/
def legalAlloca (n : Nat) : M Bool := do
  let m ← get
  let p ← alloca E n
  let a ← ptrtoint E 64 p
  pure (Placement.valid E.addrBase m n (E.stackPlace m n) && a.val.toNat == E.stackPlace m n)

-- Legal in a memory with heap blocks, in nested frames, and after the frames returned.
#guard value (do let a ← legalAlloca 4; let b ← legalAlloca 40
                 let c ← frame (do let x ← legalAlloca 100; let y ← legalAlloca 0; pure (x && y))
                 let d ← legalAlloca 16; let e ← frame (legalAlloca 40)
                 pure (a && b && c && d && e)) two == some true
-- Whatever the heap holds: a block the allocator put anywhere, at the first address, in the middle
-- of the address space, near the top of it, or several blocks, live or freed; the stack object is
-- above every live one, and legal.
/-- A heap block placed at `a`, then a stack object, then the stack object is legal. -/
def legalAfterBlockAt (a : Nat) (n : Nat := 16) (free : Bool := false) : M (Bool × Nat) := do
  let h ← Libc.mallocAt (fun _ _ => a) 16
  if free then Libc.free h
  let ok ← legalAlloca n
  let m ← get
  pure (ok, E.addr m (m.size - 1))

#guard value (legalAfterBlockAt 4096) == some (true, 4128)
#guard value (legalAfterBlockAt 4096 4 true) == some (true, 4096)
#guard value (legalAfterBlockAt (2 ^ 40)) == some (true, 2 ^ 40 + 32)
#guard value (legalAfterBlockAt (2 ^ 61 + 2 ^ 40)) == some (true, 2 ^ 61 + 2 ^ 40 + 32)
#guard value (legalAfterBlockAt (2 ^ 62 - 16)) == some (true, 2 ^ 62 + 16)
#guard value (do let _ ← Libc.mallocAt (fun _ _ => 2 ^ 20) 16
                 let _ ← Libc.mallocAt (fun _ _ => 2 ^ 30) 16
                 let a ← legalAlloca 4
                 let b ← legalAlloca 4000
                 pure (a && b)) == some true
-- The heap block allocated after a stack object is above it (the bump goes above every address
-- used, the stack's included), and later stack objects are apart from it.
#guard value (do let _ ← alloca E 40; let p ← Libc.malloc 16; let a ← ptrtoint E 64 p
                 let ok ← legalAlloca 4; pure (a.val.toNat, ok)) == some (4144, true)

/-! ### Quirks: `cmpDeadPtr`, the equality with a pointer to a dead object

`E` has every quirk off, the strict semantics. `Eon` is `E` with the quirk `cmpDeadPtr` on
(`Bzip2/Bridge/Quirks.lean`): `==` and `!=` accept a pointer into an object whose lifetime ended and
compare addresses (the object's address, as `ptrtoint` computes it, plus the offset). It defines
that and nothing else: every other use of a dead pointer stays UB, and so does the comparison of a
pointer without provenance or of an invalid one. -/

/-- `E` with the quirk `cmpDeadPtr` on. -/
def Eon : Env := { E with quirks := { cmpDeadPtr := true } }

/-- `two` and a third object, a heap block whose lifetime ended. `a` is the address its allocator
had put it at (`none`: it has none recorded, so it is above the first two, at 4128). The first two
are at 4096 and 4112. -/
def deadAt (a : Option Nat) : Mem :=
  two.push { bytes := Array.replicate 8 (.val 9), kind := .heap, live := false, addr := a }

#guard E.quirks == Quirks.strict
#guard !E.quirks.cmpDeadPtr
#guard Eon.quirks.cmpDeadPtr
#guard (Quirks.strict).cmpDeadPtr == false
#guard (deadAt none).size == 3 && E.addr (deadAt none) 2 == 4128
#guard E.addr (deadAt (some 4096)) 2 == 4096 && E.addr (deadAt (some 4096)) 0 == 4096

-- The quirk off: a dead pointer in `==` or `!=` is UB, as it was, and the message names the quirk
-- that would define it. Either operand; a pointer with itself; whatever the address.
#guard fires (ptrEq E (.mem 2 0) Ptr.null) "cmpDeadPtr" (deadAt none)
#guard fires (ptrNe E (.mem 2 0) Ptr.null) "cmpDeadPtr" (deadAt none)
#guard fires (ptrEq E Ptr.null (.mem 2 0)) "cmpDeadPtr" (deadAt none)
#guard fires (ptrNe E (.fn "f") (.mem 2 0)) "cmpDeadPtr" (deadAt none)
#guard fires (ptrEq E (.mem 0 0) (.mem 2 0)) "cmpDeadPtr" (deadAt none)
#guard fires (ptrEq E (.mem 2 0) (.mem 2 0)) "cmpDeadPtr" (deadAt none)
#guard fires (ptrEq E (.mem 2 0) (.mem 0 0)) "cmpDeadPtr" (deadAt (some 4096))
#guard fires (ptrNe E (.mem 2 0) (.mem 0 0)) "cmpDeadPtr" (deadAt (some 4096))
#guard fires (ptrEq E (.mem 2 0) Ptr.null) "lifetime ended" (deadAt none)

-- The quirk on: a result. A dead pointer is unequal to null and to a function pointer.
#guard value (ptrEq Eon (.mem 2 0) Ptr.null) (deadAt none) == some (Bits.ofBool false)
#guard value (ptrNe Eon (.mem 2 0) Ptr.null) (deadAt none) == some (Bits.ofBool true)
#guard value (ptrEq Eon Ptr.null (.mem 2 0)) (deadAt none) == some (Bits.ofBool false)
#guard value (ptrNe Eon Ptr.null (.mem 2 0)) (deadAt none) == some (Bits.ofBool true)
#guard value (ptrEq Eon (.mem 2 0) (.fn "f")) (deadAt none) == some (Bits.ofBool false)
#guard value (ptrNe Eon (.fn "f") (.mem 2 0)) (deadAt none) == some (Bits.ofBool true)
-- ... whatever its address and offset (even a made-up address, 0, or a one-past offset).
#guard value (ptrEq Eon (.mem 2 8) Ptr.null) (deadAt (some 0)) == some (Bits.ofBool false)
#guard value (ptrEq Eon (.mem 2 0) Ptr.null) (deadAt (some 0)) == some (Bits.ofBool false)
#guard value (ptrEq Eon (.mem 2 0) (.fn "f")) (deadAt (some 0)) == some (Bits.ofBool false)

-- The quirk on, the dead pointer's address equals a live pointer's: equal. The address is the
-- object's, plus the offset.
#guard value (ptrEq Eon (.mem 2 0) (.mem 0 0)) (deadAt (some 4096)) == some (Bits.ofBool true)
#guard value (ptrNe Eon (.mem 2 0) (.mem 0 0)) (deadAt (some 4096)) == some (Bits.ofBool false)
#guard value (ptrEq Eon (.mem 0 0) (.mem 2 0)) (deadAt (some 4096)) == some (Bits.ofBool true)
#guard value (ptrNe Eon (.mem 0 0) (.mem 2 0)) (deadAt (some 4096)) == some (Bits.ofBool false)
#guard value (ptrEq Eon (.mem 2 4) (.mem 0 4)) (deadAt (some 4096)) == some (Bits.ofBool true)
#guard value (ptrEq Eon (.mem 2 5) (.mem 0 0)) (deadAt (some 4091)) == some (Bits.ofBool true)
#guard value (ptrEq Eon (.mem 2 0) (.mem 1 0)) (deadAt (some 4112)) == some (Bits.ofBool true)
-- ... differs: unequal.
#guard value (ptrEq Eon (.mem 2 0) (.mem 0 0)) (deadAt (some 8192)) == some (Bits.ofBool false)
#guard value (ptrNe Eon (.mem 2 0) (.mem 0 0)) (deadAt (some 8192)) == some (Bits.ofBool true)
#guard value (ptrEq Eon (.mem 2 0) (.mem 1 0)) (deadAt (some 4096)) == some (Bits.ofBool false)
#guard value (ptrEq Eon (.mem 2 4) (.mem 0 0)) (deadAt (some 4096)) == some (Bits.ofBool false)
#guard value (ptrEq Eon (.mem 2 0) (.mem 0 4)) (deadAt (some 4096)) == some (Bits.ofBool false)
#guard value (ptrEq Eon (.mem 2 0) (.mem 0 0)) (deadAt none) == some (Bits.ofBool false)
-- Two dead pointers compare by address as well.
#guard value (ptrEq Eon (.mem 2 0) (.mem 2 0)) (deadAt none) == some (Bits.ofBool true)
#guard value (ptrEq Eon (.mem 2 0) (.mem 2 1)) (deadAt none) == some (Bits.ofBool false)
#guard value (ptrEq Eon (.mem 2 0) (.mem 3 0))
    ((deadAt (some 4096)).push { bytes := #[], kind := .heap, live := false, addr := some 4096 })
  == some (Bits.ofBool true)
#guard value (ptrEq Eon (.mem 2 0) (.mem 3 0))
    ((deadAt (some 4096)).push { bytes := #[], kind := .heap, live := false, addr := some 4112 })
  == some (Bits.ofBool false)

-- Two usable pointers compare as before, the quirk on or off: by provenance and offset, not by
-- address (even for objects that a memory no placement makes give the same address).
#guard value (ptrEq Eon (.mem 0 1) (.mem 1 2)) two == value (ptrEq E (.mem 0 1) (.mem 1 2)) two
#guard value (ptrEq Eon (.mem 0 1) (.mem 0 1)) two == some (Bits.ofBool true)
#guard value (ptrEq Eon (.mem 0 0) Ptr.null) two == some (Bits.ofBool false)
#guard value (ptrEq Eon Ptr.null Ptr.null) == some (Bits.ofBool true)
#guard value (ptrEq Eon (.fn "f") (.fn "f")) == some (Bits.ofBool true)
#guard value (ptrEq Eon (.mem 0 0) (.mem 1 0))
    (#[{ bytes := Array.replicate 8 (.val 7), kind := .heap, addr := some 4096 },
       { bytes := Array.replicate 8 (.val 8), kind := .heap, addr := some 4096 }])
  == some (Bits.ofBool false)
#guard value (ptrEq E (.mem 0 0) (.mem 1 0))
    (#[{ bytes := Array.replicate 8 (.val 7), kind := .heap, addr := some 4096 },
       { bytes := Array.replicate 8 (.val 8), kind := .heap, addr := some 4096 }])
  == some (Bits.ofBool false)

-- The quirk on: every other use of a dead pointer is UB. A relational comparison (it does not take
-- the `Env`: no quirk changes it), `ptrtoint`, arithmetic, a load, a store, a call through it, an
-- argument of an external function, `free`.
#guard fires (ptrLt (.mem 2 0) (.mem 2 1)) "lifetime ended" (deadAt none)
#guard fires (ptrLe (.mem 2 0) (.mem 2 1)) "lifetime ended" (deadAt none)
#guard fires (ptrLt (.mem 2 0) (.mem 0 1)) "lifetime ended" (deadAt none)
#guard fires (ptrLt (.mem 0 1) (.mem 2 0)) "lifetime ended" (deadAt none)
#guard fires (ptrtoint Eon 64 (.mem 2 0)) "lifetime ended" (deadAt none)
#guard fires (ptrtoint Eon 64 (.mem 2 0)) "lifetime ended" (deadAt (some 4096))
#guard fires (gep (.mem 2 0) [1]) "dead object" (deadAt none)
#guard fires (load 8 (.mem 2 0) 1) "dead object" (deadAt none)
#guard fires (store (Bits.ofBitVec (0 : BitVec 8)) (.mem 2 0) 1) "dead object" (deadAt none)
#guard fires (callInd Eon (.mem 2 0) []) "no function's" (deadAt none)
#guard fires (callExt Eon "f" [.ptr (.mem 2 0)]) "lifetime ended" (deadAt none)
#guard fires (Libc.free (.mem 2 0)) "free" (deadAt none)
-- ... as they are with the quirk off.
#guard fires (ptrtoint E 64 (.mem 2 0)) "lifetime ended" (deadAt none)
#guard fires (callExt E "f" [.ptr (.mem 2 0)]) "lifetime ended" (deadAt none)
-- A copy is still allowed, the quirk on or off: it is the use that is UB.
#guard runs (do storePtr (.mem 2 0) (.mem 1 0) 8; let p ← loadPtr (.mem 1 0) 8
                let _ ← select (Bits.ofBool true) p Ptr.null; pure ()) (deadAt none)

-- The quirk on: a pointer without provenance or an invalid one is UB in a comparison, whatever
-- the other operand (and the quirk is not about them).
#guard fires (do let q ← inttoptr (i32 0); ptrEq Eon q Ptr.null) "without provenance" two
#guard fires (do let q ← inttoptr (i32 0); ptrNe Eon q Ptr.null) "without provenance" two
#guard fires (do let q ← inttoptr (i32 0); ptrEq Eon Ptr.null q) "without provenance" two
#guard fires (do let q ← inttoptr (i32 0); ptrNe Eon (.mem 2 0) q) "without provenance"
  (deadAt none)
#guard fires (do let q ← inttoptr (i32 0); ptrEq Eon q (.mem 2 0)) "without provenance"
  (deadAt none)
#guard fires (do store (Bits.ofBitVec (0 : BitVec 8)) (.mem 2 3) 1; let p ← loadPtr (.mem 2 0) 8
                 ptrEq Eon p Ptr.null) "invalid pointer" slot
#guard fires (do store (Bits.ofBitVec (0 : BitVec 8)) (.mem 2 3) 1; let p ← loadPtr (.mem 2 0) 8
                 ptrNe Eon p Ptr.null) "invalid pointer" slot
#guard fires (do store (Bits.ofBitVec (0 : BitVec 8)) (.mem 2 3) 1; let p ← loadPtr (.mem 2 0) 8
                 ptrEq Eon (.mem 0 0) p) "invalid pointer" slot
-- A pointer to no object is UB too, with or without the quirk.
#guard fires (ptrEq Eon (.mem 7 0) Ptr.null) "no object" two
#guard fires (ptrEq E (.mem 7 0) Ptr.null) "no object" two

/-! ### Placements: a new object may take the address of a dead one

`Libc.mallocAt P` puts a new heap block where the placement `P` says and records the address
(`Obj.addr`), which stays the block's after `free`. `Placement.fresh` is the bump layout (an address
is never reused), `Placement.reuse` puts a block just above the live ones, so a freed block's
address is the next block's. C guarantees nothing about dead objects' addresses; `Placement.Ok`
(proved for both in `Bzip2/Bridge/Proofs/Layout.lean`) is about the live ones. -/

/-- Allocate 16 bytes, take the address, free the block, allocate 16 bytes again, take the address:
the two addresses. -/
def reuseRun (P : Placement) : M (Nat × Nat) := do
  let p ← Libc.mallocAt P 16
  let a ← ptrtoint E 64 p
  Libc.free p
  let q ← Libc.mallocAt P 16
  let b ← ptrtoint E 64 q
  pure (a.val.toNat, b.val.toNat)

#guard value (reuseRun (Placement.reuse 4096)) == some (4096, 4096)
#guard value (reuseRun (Placement.fresh 4096)) == some (4096, 4128)
-- Standard malloc uses the checked bump placement.
#guard value (do let p ← Libc.malloc 16; let a ← ptrtoint E 64 p; Libc.free p
                 let q ← Libc.malloc 16; let b ← ptrtoint E 64 q; pure (a.val.toNat, b.val.toNat))
  == some (4096, 4128)
-- A live block is never given a live block's address, even with `reuse` (a block of 16 bytes
-- reserves 32, so that its one-past address is not the next block's).
#guard value (do let p ← Libc.mallocAt (Placement.reuse 4096) 16
                 let q ← Libc.mallocAt (Placement.reuse 4096) 16
                 let a ← ptrtoint E 64 p; let b ← ptrtoint E 64 q
                 pure (a.val.toNat, b.val.toNat)) == some (4096, 4128)
-- With `reuse`, the block freed last (the highest) is reused; a lower one is not, while a live
-- block is above it.
#guard value (do let p ← Libc.mallocAt (Placement.reuse 4096) 16
                 let q ← Libc.mallocAt (Placement.reuse 4096) 16
                 let b ← ptrtoint E 64 q
                 Libc.free q
                 let r ← Libc.mallocAt (Placement.reuse 4096) 16
                 let c ← ptrtoint E 64 r
                 let a ← ptrtoint E 64 p
                 pure (a.val.toNat, b.val.toNat, c.val.toNat)) == some (4096, 4128, 4128)
#guard value (do let p ← Libc.mallocAt (Placement.reuse 4096) 16
                 let q ← Libc.mallocAt (Placement.reuse 4096) 16
                 Libc.free p
                 let r ← Libc.mallocAt (Placement.reuse 4096) 16
                 let a ← ptrtoint E 64 q; let b ← ptrtoint E 64 r
                 pure (a.val.toNat, b.val.toNat)) == some (4128, 4160)
-- The quirk makes the dead block's pointer equal to the new block's, which is the hazard the
-- check of `BZ2_bzCompressEnd` runs into; without it the comparison is UB.
def staleRun (e : Env) : M (Bits 1) := do
  let p ← Libc.mallocAt (Placement.reuse 4096) 16
  Libc.free p
  let q ← Libc.mallocAt (Placement.reuse 4096) 16
  ptrEq e p q

#guard value (staleRun Eon) == some (Bits.ofBool true)
#guard fires (staleRun E) "cmpDeadPtr"
-- Live objects stay apart whatever the placement does with the dead ones: the one-past pointer of
-- the first block is not equal to the second's start.
#guard value (do let p ← Libc.mallocAt (Placement.reuse 4096) 16
                 let q ← Libc.mallocAt (Placement.reuse 4096) 16
                 let e ← gep p [16]
                 ptrNe E e q) == some (Bits.ofBool true)
-- `Libc.extAt` is `Libc.ext` with `malloc` placed by `P`.
#guard value (do let r ← (Libc.extAt (Placement.reuse 4096) (fun _ _ => pure .void)) "malloc"
                   [.int 64 (Bits.ofBitVec (16 : BitVec 64))]
                 match r with
                 | .ptr p => do let a ← ptrtoint E 64 p; pure (some a.val.toNat)
                 | _ => pure none) == some (some 4096)

-- Even outside `Placement.Room`, a successful allocation must satisfy all four guarantees.
def highDead : Mem := #[{ bytes := #[], kind := .heap, live := false, addr := some (2 ^ 62) }]

#guard ((Libc.mallocAt (fun _ _ => 0) 16).run highDead).toOption == some (.null, highDead)
#guard ((Libc.mallocAt (fun _ _ => 4097) 16).run #[]).toOption == some (.null, #[])
#guard ((Libc.mallocAt (fun _ _ => 2 ^ 64 - 16) 16).run #[]).toOption == some (.null, #[])
#guard value (do let _ ← Libc.malloc 16; Libc.mallocAt (fun _ _ => 4096) 16) == some .null
#guard value (do let _ ← Libc.malloc 16; Libc.mallocAt (fun _ _ => 4112) 16) == some .null
#guard value (Libc.mallocAt (fun _ _ => 4096) 16) highDead == some (.mem 1 0)

/-! ### Representation casts and floating-point masks -/

#guard Bits.bitcast hi8 == hi8
#guard Bits.bitcast (i32 7) == i32 7
#guard (sitofp32 hi8).mask == 0
#guard (sitofp32 (i32 1)) == Bits.ofFloat32 1
#guard (fpext (sitofp32 hi8)).mask == 0
#guard fptrunc (fpext (Bits.ofFloat32 1)) == Bits.ofFloat32 1
#guard value (fp32 true (· / ·) u32 (Bits.ofFloat32 1)) == some (Bits.undef 0)
#guard fires (fp32 true (· / ·) (Bits.ofFloat32 1) u32) "divisor"
#guard fires (fp64 true (· / ·) (Bits.ofFloat 1) (fpext u32)) "divisor"
#guard value (fp64 false (· * ·) (Bits.ofFloat 1) (fpext u32)) == some (Bits.undef 0)
#guard fires (callExt E "f" [.f64 (fpext u32)]) "undefined bit"
#guard runs (callExt E "f" [.f64 (fpext (i32 0))])
#guard fires (handBackVal (.f32 u32)) "undefined bit"
#guard runs (handBackVal (.f32 (i32 0)))

/-! ## 3. The rules the semantics had before

Poison is UB where it arises, a shift by the width or more, a division by zero or `INT_MIN / -1`,
an access to no object, out of bounds, misaligned, to a dead object or to a constant, and a call
with a value of the wrong type or through a pointer that is no function's. Each rule here has a
case that fires and the nearest one that does not. -/

-- `nsw`/`nuw` overflow of `add` ...
#guard fires (add true false (i32 0x7FFFFFFF) (i32 1)) "add nsw overflow"
#guard (value (add true false (i32 0x7FFFFFFE) (i32 1))) == some (i32 0x7FFFFFFF)
#guard fires (add false true (i32 0xFFFFFFFF) (i32 1)) "add nuw overflow"
-- ... which wraps without the flag.
#guard (value (add false false (i32 0xFFFFFFFF) (i32 1))) == some (i32 0)
-- `sub`
#guard fires (sub true false (i32 0x80000000) (i32 1)) "sub nsw overflow"
#guard (value (sub true false (i32 5) (i32 3))) == some (i32 2)
#guard fires (sub false true (i32 0) (i32 1)) "sub nuw overflow"
#guard (value (sub false false (i32 0) (i32 1))) == some (i32 0xFFFFFFFF)
-- `mul`
#guard fires (mul true false (i32 0x10000) (i32 0x10000)) "mul nsw overflow"
#guard fires (mul false true (i32 0x10000) (i32 0x10000)) "mul nuw overflow"
#guard (value (mul true true (i32 0x100) (i32 0x100))) == some (i32 0x10000)
-- `shl`: a bit shifted out that differs from the sign (`nsw`), or any set bit (`nuw`)
#guard fires (shl true false (i32 1) (i32 31)) "shl nsw overflow"
#guard fires (shl false true (i32 0x80000000) (i32 1)) "shl nuw overflow"
#guard (value (shl true true (i32 1) (i32 4))) == some (i32 16)
-- A shift by the width or more.
#guard fires (shl false false (i32 1) (i32 32)) "shl by the width or more"
#guard fires (lshr (i32 1) (i32 32)) "lshr by the width or more"
#guard fires (ashr (i32 1) (i32 32)) "ashr by the width or more"
#guard (value (shl false false (i32 1) (i32 31))) == some (i32 0x80000000)
#guard (value (lshr (i32 0x80000000) (i32 31))) == some (i32 1)
#guard (value (ashr (i32 0x80000000) (i32 31))) == some (i32 0xFFFFFFFF)
-- Division by zero, and `INT_MIN / -1`.
#guard fires (udiv (i32 1) (i32 0)) "udiv by zero"
#guard fires (urem (i32 1) (i32 0)) "urem by zero"
#guard fires (sdiv (i32 1) (i32 0)) "sdiv by zero"
#guard fires (srem (i32 1) (i32 0)) "srem by zero"
#guard fires (sdiv (i32 0x80000000) (i32 0xFFFFFFFF)) "sdiv overflow"
#guard fires (srem (i32 0x80000000) (i32 0xFFFFFFFF)) "srem overflow"
#guard (value (udiv (i32 7) (i32 2))) == some (i32 3)
#guard (value (urem (i32 7) (i32 2))) == some (i32 1)
#guard (value (sdiv (i32 0x80000000) (i32 1))) == some (i32 0x80000000)
#guard (value (srem (i32 0x80000000) (i32 1))) == some (i32 0)

/-! ### Overflow independent of the undefined bits -/

-- Each first case overflows for every completion. Its neighbour admits a safe completion.
#guard fires (add false true (part 0x80 0x80) 128) "add nuw overflow"
#guard value (add false true (part 0x80 0x80) 127) == some (Bits.undef 0)
#guard fires (add true false (part 0x40 0xC0) 64) "add nsw overflow"
#guard value (add true false (part 0x40 0xC0) 63) == some (Bits.undef 0)
#guard fires (sub false true (part 0 0x80) 128) "sub nuw overflow"
#guard value (sub false true (part 0 0x80) 127) == some (Bits.undef 0)
#guard fires (sub true false (part 0x80 0xC0) 64) "sub nsw overflow"
#guard value (sub true false (part 0x80 0xC0) 63) == some (Bits.undef 0)
#guard fires (mul false true 4 (part 64 64)) "mul nuw overflow"
#guard value (mul false true 3 (part 64 64)) == some (Bits.undef 0)
-- Either +64 or -64. Both signs overflow at 3, but -128 fits.
#guard fires (mul true false 3 (part 64 0x7F)) "mul nsw overflow"
#guard value (mul true false 2 (part 64 0x7F)) == some (Bits.undef 0)
#guard fires (mul true true 2 (part 64 0x7F)) "nsw/nuw overflow"
#guard fires (shl false true (part 0x80 0x80) 1) "shl nuw overflow"
#guard value (shl false true (part 0x40 0x40) 1) == some (part 0x80 0x81)
#guard fires (shl true false (part 0x80 0xC0) 1) "shl nsw overflow"
#guard value (shl true false (part 0x80 0x80) 1) == some (part 0 1)
#guard fires (shl true true (part 0x40 0x40) 1) "nsw/nuw overflow"
#guard value (shl true true (part 0x40 0x40) 0) == some (part 0x40 0x40)
#guard fires (shl true true u8 8) "width"
#guard value (shl true true u8 7) == some (part 0 127)
#guard fires (lshr u8 8) "width"
#guard fires (ashr u8 8) "width"
#guard value (ashr u8 7) == some (Bits.undef 0)
#guard value (lshr u8 7) == some (part 0 254)

-- The known nibble is usable after the phi or select, the other nibble still is not.
#guard value (Bits.switch (Bits.phi hi8 &&& 0xF0)) == some 0xA0
#guard fires (Bits.switch (Bits.phi hi8 &&& 0xF1)) "switch"
#guard value (do let b ← Bits.select (Bits.ofBool false) u8 hi8
                 Bits.switch (b &&& 0xF0)) == some 0xA0
#guard fires (do let b ← Bits.select (Bits.ofBool false) u8 hi8
                 Bits.switch (b &&& 0xF1)) "switch"

/-! ### Accesses -/

-- A pointer to an object that does not exist.
#guard fires (load 8 (.mem 5 0) 1) "to no object" two
#guard runs (load 8 (.mem 1 0) 1) two
#guard fires (gep (.mem 7 0) [1]) "to no object" two
#guard runs (gep (.mem 1 0) [1]) two
#guard fires (callExt E "f" [.ptr (.mem 7 0)]) "to no object" two
#guard runs (callExt E "f" [.ptr (.mem 1 0)]) two
-- An access that is not aligned.
#guard fires (load 32 (.mem 0 1) 4) "misaligned" two
#guard runs (load 32 (.mem 0 4) 4) two
-- A store to a constant (a string literal, a `const` global).
def constant (writable : Bool) : Mem :=
  #[{ bytes := Array.replicate 4 (.val 0), kind := .global, writable := writable }]
#guard fires (store (i32 1) (.mem 0 0) 4) "store to a constant" (constant false)
#guard runs (store (i32 1) (.mem 0 0) 4) (constant true)
#guard runs (load 32 (.mem 0 0) 4) (constant false)

/-! ### Calls -/

-- A value of the wrong type.
#guard fires (Val.asInt 32 (.int 8 (Bits.ofBitVec (1 : BitVec 8)))) "wrong width"
#guard runs (Val.asInt 32 (.int 32 (i32 1)))
#guard fires (Val.asInt 32 (.ptr .null)) "expected an integer"
#guard fires (Val.asPtr (.int 32 (i32 1))) "expected a pointer"
#guard runs (Val.asPtr (.ptr .null))
#guard fires (Val.asF32 (.int 32 (i32 1))) "expected a float"
#guard runs (Val.asF32 (.f32 (Bits.ofFloat32 1.5)))
#guard fires (Val.asF64 (.int 32 (i32 1))) "expected a double"
#guard runs (Val.asF64 (.f64 (Bits.ofFloat 1.5)))
-- A call through a pointer that is a function's, and one that is not.
#guard fires (callInd E (.mem 0 0) []) "is no function's" two
#guard runs (callInd E (.fn "g") [])

/-! ### `memset` -/

-- `n` copies of the byte, with its mask ...
#guard (value (do let p ← alloca E 4; memset p (Bits.ofBitVec (7 : BitVec 8)) (Bits.ofBitVec 4)
                  load 32 p 4)) == some (i32 0x07070707)
#guard (value (do let p ← alloca E 4; memset p hi8 (Bits.ofBitVec 4); load 8 (← gep p [2]) 1))
  == some hi8
-- ... the length may not have an undefined bit, and it is an access like any other.
#guard fires (do let p ← alloca E 4; memset p (Bits.ofBitVec (7 : BitVec 8)) (Bits.undef 0))
  "length of a memset"
#guard fires (do let p ← alloca E 4; memset p (Bits.ofBitVec (7 : BitVec 8)) (Bits.ofBitVec 5))
  "out of bounds"
-- A `memset` over a byte of a stored pointer changes the pointer in place; over none, it does not.
#guard (value (do memset (.mem 2 3) (Bits.ofBitVec (0 : BitVec 8)) (Bits.ofBitVec 1)
                  loadPtr (.mem 2 0) 8) slot) == some Ptr.invalid
#guard (value (do memset (.mem 2 3) (Bits.ofBitVec (0 : BitVec 8)) (Bits.ofBitVec 0)
                  loadPtr (.mem 2 0) 8) slot) == some (Ptr.mem 0 2)

end Bzip2.Bridge.Rules
