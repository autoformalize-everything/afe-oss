import Bzip2.Bridge.Lifted.Library

/-!
# C-callable entry points of the lifted library

The lifted `BZ2_bzBuffToBuffDecompress` and `BZ2_bzBuffToBuffCompress`, run by the bridge's
semantics through `Library.link`, for the fuzz harnesses in `bridge/fuzz/`. Nothing of the
library or of the semantics is restated here: this module makes the memory the caller would
have (source, destination, `*destLen`), calls the function by name, and reads the memory back.
-/

open Bzip2.Bridge

namespace Bzip2.BridgeFfi

/-- What a run left. C reads the fields in `lifted.c`. -/
structure Result where
  /-- The destination buffer, all of it; 0 where `defined` is 0. -/
  dest : ByteArray
  /-- For each byte of `dest`, 1 if the run gave it a value and 0 if it is as `malloc` left it. -/
  defined : ByteArray
  /-- Why the run stopped, or empty if the function returned. -/
  stop : String
  /-- `*destLen` after the call. -/
  destLen : UInt32
  /-- The value returned (an `int`). -/
  ret : UInt32

/-- The globals and nothing else: the memory a program starts with. -/
def initial : Mem := globalMem Globals.all fun _ => .null

/-- The C library: `malloc` (whose new bytes have no defined bit), `free` and `exit`; no other
external function is called at verbosity 0. `stack` is the room for the stack objects. -/
def base (stack : Nat) : Env where
  glob := globalAddr Globals.all fun _ => .null
  call := Libc.ext fun f _ => ub s!"external function {f} called"
  arb := fun _ => 0xAA
  stack := stack

/-- A heap object holding `bytes`. -/
def object (bytes : Array Byte) : M Ptr := do
  let m ← get
  set (m.push { bytes, kind := .heap })
  pure (.mem m.size 0)

/-- The bytes of the object `p` points to the start of. -/
def contents (p : Ptr) : M (Array Byte) := do
  let (b, _, _) ← access p 0 1
  pure (← get)[b]!.bytes

/-- Call `f(dest, &destLen, source, sourceLen, args...)` with a destination of `cap` bytes. What
the function hands back (its result, `*destLen`, and on `BZ_OK` the output) must be fully
defined, as for any value that leaves the library (`handBackVal`, `handBack`). -/
def buffToBuff (f : String) (stack fuel : Nat) (source : ByteArray) (cap : UInt32)
    (args : List UInt32) : M Result := do
  let int (v : UInt32) : Val := .int 32 (Bits.ofBitVec v.toBitVec)
  let src ← object (source.data.map fun b => .val b.toBitVec)
  let dst ← object (Array.replicate cap.toNat .undef)
  let len ← object (encode 32 cap.toBitVec).toArray
  let E := Library.link (base stack) fuel
  let res ← E.call f
    ([.ptr dst, .ptr len, .ptr src, int (UInt32.ofNat source.size)] ++ args.map int)
  handBackVal res
  let ret := (← res.asInt 32).val
  handBack len 4
  let destLen := (← load 32 len 4).val
  if ret = 0 then handBack dst destLen.toNat
  let mut dest := ByteArray.emptyWithCapacity cap.toNat
  let mut defined := ByteArray.emptyWithCapacity cap.toNat
  for b in ← contents dst do
    match b with
    | .undef => dest := dest.push 0; defined := defined.push 0
    | .val v => dest := dest.push (UInt8.ofBitVec v); defined := defined.push 1
    | _ => ub "a byte of the destination is neither an integer nor untouched"
  pure ⟨dest, defined, "", .ofBitVec destLen, .ofBitVec ret⟩

/-- Run `x` from the initial memory. A stop is reported by its name and message. -/
def report (x : M Result) : Result :=
  match x.run initial with
  | .ok (r, _) => r
  | .error e =>
    let stop := match e with
      | .ub what => s!"Stop.ub: {what}"
      | .fuel => "Stop.fuel: the fuel ran out"
      | .stack => "Stop.stack: the stack ran out"
      | .exit status => s!"Stop.exit: exit({status}) called"
    ⟨.empty, .empty, stop, 0, 0⟩

/-- `BZ2_bzBuffToBuffDecompress(dest, &cap, source, sourceLen, small, 0)`. -/
@[export bzip2_lifted_lean_decompress]
def decompress (stack fuel : USize) (source : ByteArray) (cap small : UInt32) : Result :=
  report (buffToBuff "BZ2_bzBuffToBuffDecompress" stack.toNat fuel.toNat source cap [small, 0])

/-- `BZ2_bzBuffToBuffCompress(dest, &cap, source, sourceLen, level, 0, workFactor)`. -/
@[export bzip2_lifted_lean_compress]
def compress (stack fuel : USize) (source : ByteArray) (cap level workFactor : UInt32) : Result :=
  report (buffToBuff "BZ2_bzBuffToBuffCompress" stack.toNat fuel.toNat source cap
    [level, 0, workFactor])

end Bzip2.BridgeFfi
