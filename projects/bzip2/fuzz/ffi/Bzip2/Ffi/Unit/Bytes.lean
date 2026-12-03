/-!
The wire format of the unit harnesses' Lean calls (`fuzz/unit/`, `fuzz/unit/unit.h` on the C
side). A call takes and returns `ByteArray`s and machine numbers only, so the C side needs no
knowledge of Lean's object layout: an array of numbers travels as 32-bit little-endian words,
an `Int` as its two's complement modulo `2^32`.
-/

namespace Bzip2.Ffi.Unit.Bytes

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

end Bzip2.Ffi.Unit.Bytes
