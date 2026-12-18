import Bzip2.Bridge.Lifted.Library

/-!
# Running the lifted library

A differential test of the lifter and the semantics: run the lifted `BZ2_bzBuffToBuffCompress`
and `BZ2_bzBuffToBuffDecompress`, linked through `Library.link`, on a small input, and print
the compressed stream in hex, to compare with what the C library produces
(`bridge/tests/run-library.sh`). Run with `lake env lean bridge/tests/RunLibrary.lean`.
-/

open Bzip2.Bridge

namespace Bzip2.Bridge.RunLibrary

def gs : List Global := Globals.all

def glob : String → Ptr := globalAddr gs fun _ => .null

/-- The C library: `malloc` (whose new bytes have no defined bit), `free`, `exit`. -/
def base : Env where
  glob := glob
  call := Libc.ext fun f _ => ub s!"external {f} called"
  arb := fun _ => 0xAA

/-- `Library.link base`, with the name of each function a UB passes through added to its
message. -/
def link : Nat → Env
  | 0 => { base with call := fun _ _ => throw .fuel }
  | n + 1 => { base with
      call := fun f args => tryCatch ((Library.call (link n) n f args).getD (base.call f args))
        fun | .ub w => throw (.ub s!"{w} <- {f}") | e => throw e }

def env (fuel : Nat) : Env := link fuel

/-- Allocate an object holding `bs`. -/
def object (bs : List Byte) : M Ptr := do
  let m ← get
  set (m.push { bytes := bs.toArray, kind := .heap })
  pure (.mem m.size 0)

def bytesOf (s : List Nat) : List Byte := s.map fun c => .val (BitVec.ofNat 8 c)

/-- The test inputs; `run-library.c` makes the same. `n` bytes from an LCG, each `% k`. -/
def lcg (n k : Nat) : List Nat := Id.run do
  let mut x := 12345
  let mut out := #[]
  for _ in [0:n] do
    x := (x * 1103515245 + 12345) % 2147483648
    out := out.push ((x / 65536) % k)
  return out.toList

def inputs : List (String × List Nat) :=
  [("hello", "hello hello hello, bzip2 lifted to Lean\n".toUTF8.toList.map (·.toNat)),
   ("empty", []),
   ("run2000", List.replicate 2000 97),
   ("lcg3000mod256", lcg 3000 256),
   ("lcg20000mod4", lcg 20000 4)]

def hex (bs : List Byte) : String :=
  String.intercalate "" (bs.map fun
    | .val v =>
      let s := String.ofList (Nat.toDigits 16 v.toNat)
      if s.length < 2 then "0" ++ s else s
    | _ => "??")

def fuel : Nat := 100000000

/-- The outputs of a public function reach code outside the library (this test): its result, the
length it wrote and the bytes of the buffer up to it must be fully defined (`handBackVal`,
`handBack`: UB on an undefined bit). Returns the length. -/
def handBackOutputs (res : Val) (dst dlen : Ptr) : M Nat := do
  handBackVal res
  handBack dlen 4
  let n := (← load 32 dlen 4).val.toNat
  handBack dst n
  pure n

/-- Compress `input` at block size 1; the status, then the stream. -/
def compress (input : List Nat) : M (BitVec 32 × List Byte) := do
  let src ← object (bytesOf input)
  let cap := input.length + input.length / 100 + 600
  let dst ← object (List.replicate cap .undef)
  let dlen ← object (encode 32 (BitVec.ofNat 32 cap))
  let E := env fuel
  let res ← E.call "BZ2_bzBuffToBuffCompress"
    [.ptr dst, .ptr dlen, .ptr src, .int 32 (BitVec.ofNat 32 input.length), .int 32 1,
     .int 32 0, .int 32 0]
  let n ← handBackOutputs res dst dlen
  let r := (← res.asInt 32).val
  let .mem b _ := dst | ub "no"
  let m ← get
  pure (r, (m[b]!.bytes.toList.take n))

/-- Compress, then decompress with the lifted decompressor; the status and the output. -/
def roundTrip (input : List Nat) : M (BitVec 32 × BitVec 32 × List Byte × List Byte) := do
  let (r1, z) ← compress input
  let src ← object z
  let cap := input.length + 100
  let dst ← object (List.replicate cap .undef)
  let dlen ← object (encode 32 (BitVec.ofNat 32 cap))
  let E := env fuel
  let res ← E.call "BZ2_bzBuffToBuffDecompress"
    [.ptr dst, .ptr dlen, .ptr src, .int 32 (BitVec.ofNat 32 z.length), .int 32 0, .int 32 0]
  let n ← handBackOutputs res dst dlen
  let r2 := (← res.asInt 32).val
  let .mem b _ := dst | ub "no"
  let m ← get
  pure (r1, r2, z, m[b]!.bytes.toList.take n)

def report (name : String) (input : List Nat) : IO Unit := do
  match (roundTrip input).run (globalMem gs fun _ => .null) with
  | .ok ((r1, r2, z, out), _) =>
    IO.println s!"{name} {r1.toInt} {hex z}"
    IO.println s!"{name} decompress {r2.toInt} {if out == bytesOf input then "same" else "DIFFERS"}"
  | .error (.ub w) => IO.println s!"{name} UB: {w}"
  | .error .fuel => IO.println s!"{name} out of fuel"
  | .error .stack => IO.println s!"{name} out of stack"
  | .error (.exit s) => IO.println s!"{name} exit {s}"

def main : IO Unit := do
  for (name, input) in inputs do report name input

end Bzip2.Bridge.RunLibrary

#eval Bzip2.Bridge.RunLibrary.main
