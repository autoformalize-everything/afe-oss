import fn.BZ2_decompress.Stack

/-!
# The first two bytes of a stream, and the stack bound of 16 bytes is tight

`BZ2_decompress (s)` on a `DState` at the start of a stream (`state = BZ_X_MAGIC_1`, 10), with the
two bytes `"BZ"` of input: the function initialises the save area (`decompress.c:139-164`),
reads the two bytes of the magic (`decompress.c:197-201`, `GET_UCHAR`), and with no input left at
`BZ_X_MAGIC_3` (`decompress.c:203`) returns `BZ_OK` (0) from `GET_BITS`
(`decompress.c:54`, `if (s->strm->avail_in == 0) RETURN(BZ_OK)`), with `state = BZ_X_MAGIC_3`
(12). Object 0 is the `DState` (64144 bytes, `sizeof(DState)`: its last field, `save_gPerm`, is
the pointer at 64136; all 0 but `strm` at offset 0, object 1, and `state`
at offset 8), object 1 the `bz_stream` it points to (`next_in` at offset 0, object 2;
`avail_in` at offset 8, 2; the counters `total_in_lo32`/`total_in_hi32` at 12 and 16), object 2
the input. The `#guard`s run the lifted code on it.

The last section is the stack. The function's one stack object, `pos` (6 bytes), takes
`Mem.reserve 6 = 16` bytes as the layout reserves it, and that is the bound of
`BZ2_decompress_stack`. It is the least: the run returns with exactly that room, and stops with
`Stop.stack` with 16 bytes less, at the `alloca` of the entry block.
-/

namespace Bzip2.Bridge.Fn.BZ2_decompress.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.BZ2_decompress

/-- The `DState`: 64144 bytes, all 0 but `strm` (offset 0: object 1) and `state` (offset 8:
`BZ_X_MAGIC_1`, 10). -/
def dsBytes : Array Byte :=
  let z : Array Byte := Array.replicate 64144 (.val 0)
  let z := writeBytes z 0 (encodePtr (.mem 1 0))
  writeBytes z 8 (encode 32 (BitVec.ofNat 32 10))

/-- The `bz_stream`: 80 bytes, all 0 but `next_in` (offset 0: object 2) and `avail_in`
(offset 8: 2). -/
def zsBytes : Array Byte :=
  let z : Array Byte := Array.replicate 80 (.val 0)
  let z := writeBytes z 0 (encodePtr (.mem 2 0))
  writeBytes z 8 (encode 32 (BitVec.ofNat 32 2))

/-- The input: `"BZ"`. -/
def input : Array Byte := #[.val (BitVec.ofNat 8 0x42), .val (BitVec.ofNat 8 0x5a)]

/-- The memory: the `DState`, the stream, the input. -/
def mem : Mem :=
  #[{ bytes := dsBytes, kind := .heap }, { bytes := zsBytes, kind := .heap },
    { bytes := input, kind := .heap }]

/-- An `Env` to run with: no call is reached on this path. -/
def env : Env where
  glob _ := .null
  call _ _ := ub "no call"
  arb _ := 0

/-- The run of the lifted code on `s`, in `E`, with enough fuel. -/
def run (E : Env) : Except Stop (Bits 32 × Mem) :=
  (lifted E 1000 (.mem 0 0)).run mem

/-- What the run returns and the memory after it, if it returns. -/
def after? (E : Env) : Option (BitVec 32 × Mem) :=
  match run E with
  | .ok (r, m') => some (r.val, m')
  | .error _ => none

/-- How the run stops, if it does. -/
def stop? (E : Env) : Option Stop :=
  match run E with
  | .error e => some e
  | .ok _ => none

-- The run returns `BZ_OK`, at `BZ_X_MAGIC_3`, with the two bytes consumed: `next_in` past them,
-- `avail_in` 0, `total_in_lo32` 2.
#guard (after? env).map (·.1) == some 0
#guard (after? env).map (fun r => readBytes r.2[0]!.bytes 8 4) == some (encode 32 12)
#guard (after? env).map (fun r => readBytes r.2[1]!.bytes 0 8) == some (encodePtr (.mem 2 2))
#guard (after? env).map (fun r => readBytes r.2[1]!.bytes 8 4) == some (encode 32 0)
#guard (after? env).map (fun r => readBytes r.2[1]!.bytes 12 4) == some (encode 32 2)
-- After the caller's three objects, `pos`: a stack object of 6 bytes whose lifetime has ended.
#guard (after? env).map (fun r => r.2.toList.drop 3 |>.map fun o =>
    (decide (o.kind = .stack), o.live, o.bytes.size)) == some [(true, false, 6)]
#guard (after? env).map (fun r => Mem.stackUse r.2) == some (Mem.stackUse mem)

/-! ## The stack bound is tight -/

/-- An `Env` with exactly the room `BZ2_decompress_stack` asks: `StackRoom E mem 16` with nothing
to spare. -/
def exact : Env := { env with stack := Mem.stackUse mem + 16 }

/-- An `Env` with 16 bytes less room: none. -/
def short : Env := { env with stack := Mem.stackUse mem }

/-- The room is exactly 16 bytes. -/
theorem room_exact : StackRoom exact mem 16 ∧ Mem.stackUse mem + 16 = exact.stack :=
  ⟨by decide, rfl⟩

/-- With 16 bytes less there is no room for 16. -/
theorem room_short : ¬ StackRoom short mem 16 := by decide

/-- The call of `env` is undefined behaviour, whatever the function. -/
theorem call_ub (E : Env) (hE : E.call = env.call) (f : String) (args : List Val) (m : Mem) :
    (E.call f args).run m = .error (.ub "no call") := by
  rw [hE]; rfl

/-- Every call in `exact` fits: it is UB, so it neither stops with `Stop.stack` nor returns. -/
theorem fits : exact.CallsFit Calls :=
  Env.CallsFit.of_unchanged
    (fun f _ _ args m => by rw [call_ub exact rfl]; simp)
    (fun f _ _ args m r m' h => by rw [call_ub exact rfl] at h; cases h)

/-- What `BZ2_decompress_stack` says of any run from `mem` in `exact`. -/
theorem no_stop (args : List Val) (fuel : Nat) :
    (entry exact fuel args).run mem ≠ .error .stack ∧
      ∀ r m', (entry exact fuel args).run mem = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse mem ∧ Mem.Same mem m' :=
  BZ2_decompress_stack exact fits mem args fuel room_exact.1

-- With the room exactly, the run returns, the same as in `env`; with 16 bytes less it stops with
-- `Stop.stack` (never with UB), at the `alloca` of `pos`.
#guard (after? exact).isSome
#guard (after? exact).map (·.1) == (after? env).map (·.1)
#guard (after? exact).map (·.2) == (after? env).map (·.2)
#guard stop? short == some .stack

end Bzip2.Bridge.Fn.BZ2_decompress.Example
