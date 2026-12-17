/-!
# The wire format of the unit harnesses' Lean calls

A unit harness (`fuzz/unit/NAME_diff.c`, with its Lean module `fuzz/ffi/Png/Ffi/Unit/<Name>.lean`)
calls the Lean side through `@[export]` functions that take and return `ByteArray`s and machine
numbers only, so that the C side needs no knowledge of Lean's object layout. This module is the
Lean side of the format; `fuzz/unit/unit.h` is the C side (`unit_words`, `unit_word`, `unit_bytes`).

## The format

* A byte string is a `ByteArray`.
* An array of numbers travels as a `ByteArray` of 32-bit little-endian words, one per number: a
  `Nat` modulo `2 ^ 32` (`ofNats`, `words`), an `Int` as its two's complement modulo `2 ^ 32`
  (`ofInts`). A number that is a byte (`ofSmallNats`) takes one byte.
* A call that takes several values takes them as one `ByteArray`, in an order and with lengths
  that the harness's header comment defines (counts as words, then the byte strings), or as
  several arguments; that is the harness's choice.
* A single number crosses the boundary as a `UInt32` or `UInt64` argument or result, unboxed, as
  the C's `uint32_t` and `uint64_t`.

`words` reads what `unit_words` writes: a trailing partial word is dropped, so that every
`ByteArray` is valid input.

## The exports

`png_unit_lean_words`, `png_unit_lean_ints` and `png_unit_lean_bytes` read a `ByteArray` as words
and write the numbers back in each of the three representations. They are not used by the
harnesses (which export their own functions); `fuzz/ffi_smoke.c` calls them to check that the C
helpers of `unit.h` and the Lean side of the format agree.
-/

namespace Png.Ffi.Unit.Bytes

/-- The 32-bit little-endian words of `b`, as `Nat`s; a trailing partial word is dropped. -/
def words (b : ByteArray) : Array Nat :=
  Array.ofFn (n := b.size / 4) fun i =>
    let j := 4 * i.val
    b[j]!.toNat ||| (b[j + 1]!.toNat <<< 8) ||| (b[j + 2]!.toNat <<< 16) |||
      (b[j + 3]!.toNat <<< 24)

/-- Appends `v` modulo `2^32` as a little-endian word. -/
def pushWord (out : ByteArray) (v : Nat) : ByteArray :=
  ((((out.push (v % 256).toUInt8).push ((v >>> 8) % 256).toUInt8).push
    ((v >>> 16) % 256).toUInt8).push ((v >>> 24) % 256).toUInt8)

/-- `vs` modulo `2^32`, as little-endian words. -/
def ofNats (vs : Array Nat) : ByteArray :=
  vs.foldl pushWord (ByteArray.emptyWithCapacity (4 * vs.size))

/-- `vs` in two's complement modulo `2^32` (`Int.toInt32` wraps), as little-endian words. Going
through `Int32` keeps clear of `Int`s outside the 32-bit range, which the runtime keeps as GMP
numbers. -/
def ofInts (vs : Array Int) : ByteArray :=
  vs.foldl (fun out v => pushWord out v.toInt32.toUInt32.toNat)
    (ByteArray.emptyWithCapacity (4 * vs.size))

/-- The bytes `vs`, each modulo 256. -/
def ofSmallNats (vs : Array Nat) : ByteArray :=
  vs.foldl (fun out v => out.push (v % 256).toUInt8) (ByteArray.emptyWithCapacity vs.size)

/-- The words of `b`, read as signed numbers: two's complement modulo `2 ^ 32`. -/
def ints (b : ByteArray) : Array Int :=
  (words b).map fun w => (w.toUInt32.toInt32).toInt

/-- The words of `b` written again as words: `b` without a trailing partial word. -/
@[export png_unit_lean_words]
def exportWords (b : ByteArray) : ByteArray :=
  ofNats (words b)

/-- The words of `b` read as signed numbers (`ints`) and written again, in two's complement. -/
@[export png_unit_lean_ints]
def exportInts (b : ByteArray) : ByteArray :=
  ofInts (ints b)

/-- The words of `b` as bytes, each modulo 256 (`ofSmallNats`). -/
@[export png_unit_lean_bytes]
def exportBytes (b : ByteArray) : ByteArray :=
  ofSmallNats (words b)

end Png.Ffi.Unit.Bytes
