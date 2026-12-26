import Bzip2.Bridge.Stdio.Codec

/-!
# A C library that meets the contract

`Stdio/Meets.lean` proves `Contract env lib` for the concrete environment `env` of this module,
so the theorems that assume the contract are about something. Its `hostIs_start` gives, for every
host of the oracle whose file to open is not closed, a memory in which that host is there.

Memory starts with the globals of libbz2, as `globalMem` lays them out, and then five objects of
the C library, which are its footprint:

* the variables `stdin` and `stdout`;
* the variable `__ctype_b_loc` points to, and the table it points to;
* the state: the streams and what the next open gives, as plain bytes (`Codec.state`).

A `FILE*` points into the state object, at the number of its stream, as in a C library that keeps
its `FILE`s in one table; `stdin` is stream 0 and `stdout` stream 1. The state stands for the
outside world too, so it has the bytes still to be read and grows with what is written. Every
source that is opened gives the same file, `State.next`. What the contract does not promise (two
pushbacks, output to an input stream) is not refused here; it has no meaning for a caller.
-/

namespace Bzip2.Bridge.Stdio.Model

open Bzip2.Oracle.Stdio (File Host)
open Codec (State)

/-! ## The objects -/

/-- The number of the first object of the C library. -/
def base : Nat := Globals.all.length

/-- A pointer to stream `k`. -/
def stream (k : Nat) : Ptr := .mem (base + 4) k

/-- An object of the C library with these bytes. -/
def owned (bs : List Byte) : Obj := { bytes := bs.toArray, kind := .global }

/-- Entry `c` of the table of `__ctype_b_loc`: only the bit for decimal digits. -/
def digitBit (c : Nat) : BitVec 16 := if 48 ≤ c ∧ c ≤ 57 then 2048 else 0

/-- The table of `__ctype_b_loc`, for `unsigned char`. -/
def table : Obj := owned ((List.range 256).flatMap fun c => encode 16 (digitBit c))

/-- The object that holds the state `S`. -/
def stateObj (S : State) : Obj := owned ((Codec.state.put S).map .val)

/-- The integer in a byte. -/
def valOf : Byte → Option (BitVec 8)
  | .val v => some v
  | _ => none

/-- The state an object holds. -/
def readState (x : Obj) : Option State :=
  (Codec.state.get (x.bytes.toList.filterMap valOf)).map Prod.fst

theorem readState_stateObj (S : State) : readState (stateObj S) = some S := by
  have h : ((Codec.state.put S).map Byte.val).filterMap valOf = Codec.state.put S := by
    rw [List.filterMap_map]
    exact List.filterMap_some
  have hg := Codec.state.get_put S []
  rw [List.append_nil] at hg
  simp only [readState, stateObj, owned, List.toList_toArray, h, hg, Option.map_some]

/-! ## The calls -/

/-- The state, the number of the stream and its entry, for a stream pointer. -/
def find (m : Mem) : Ptr → Option (State × Nat × Dir × File)
  | .mem b k => do
    let S ← (← m[b]?.map readState)
    let e ← S.streams[k.toNat]?
    pure (S, k.toNat, e)
  | _ => none

/-- The memory with `F` for stream `k`. -/
def store (m : Mem) (S : State) (k : Nat) (d : Dir) (F : File) : Mem :=
  m.set! (base + 4) (stateObj { S with streams := S.streams.set k (d, F) })

/-- A call on one stream: its result, and the file afterwards. -/
def onFile (p : Ptr) (op : File → Val × File) : M Val := do
  match find (← get) p with
  | some (S, k, d, F) => modify fun m => store m S k d (op F).2
                         pure (op F).1
  | none => ub "a stream that is not open"

/-- `m` with the bytes `bs` from offset `o` of object `b`. -/
def poke (m : Mem) (b o : Nat) (bs : List (BitVec 8)) : Mem :=
  match m[b]? with
  | some x => m.set! b { x with bytes := writeBytes x.bytes o (bs.map .val) }
  | none => m

/-- The bytes up to the first 0 or byte that is no integer. -/
def strOf : List Byte → List (BitVec 8)
  | .val v :: t => if v = 0 then [] else v :: strOf t
  | _ => []

/-- The C string at `o` in object `b`. -/
def strAt (m : Mem) (b o : Nat) : List (BitVec 8) :=
  match m[b]? with
  | some x => strOf (x.bytes.toList.drop o)
  | none => []

/-- `fread(buf, 1, n, p)`. -/
def fread (b : Nat) (o : Int) (n : Bits 64) (p : Ptr) : M Val := do
  match find (← get) p with
  | some (S, k, d, F) =>
    let r := F.fread n.val.toNat
    modify fun m => poke (store m S k d r.2) b o.toNat (bytesOf r.1)
    pure (.int 64 (BitVec.ofNat 64 r.1.size))
  | none => ub "fread of a stream that is not open"

/-- `n` bytes at `o` of object `b`, as an output call reads them. -/
def peek (m : Mem) (b o n : Nat) : ByteArray :=
  match m[b]? with
  | some x => ⟨((List.range n).map fun i =>
      UInt8.ofBitVec (((x.bytes[o + i]?.bind Byte.bits).map Prod.fst).getD 0)).toArray⟩
  | none => .empty

/-- `fwrite(buf, 1, n, p)`. -/
def fwrite (b : Nat) (o : Int) (n : Bits 64) (p : Ptr) : M Val := do
  let bs := peek (← get) b o.toNat n.val.toNat
  onFile p fun F => (.int 64 (BitVec.ofNat 64 (F.fwrite bs).1), (F.fwrite bs).2)

/-- `fopen` and `fdopen`: the next file, as a new stream, if there is one. -/
def openNext (mode : List (BitVec 8)) : M Val := do
  match (← get)[base + 4]?.bind readState with
  | some S =>
    match S.next with
    | none => pure (.ptr .null)
    | some F =>
      let d : Dir := if mode = Dir.mode .write then .write else .read
      let S' : State := { S with streams := S.streams ++ [(d, { F with std := false })] }
      modify fun m => m.set! (base + 4) (stateObj S')
      pure (.ptr (stream S.streams.length))
  | none => ub "the C library is not ready"

/-- `strcat(dst, src)`. -/
def strcat (b : Nat) (o : Int) (b₁ : Nat) (o₁ : Int) : M Val := do
  modify fun m => poke m b (o.toNat + (strAt m b o.toNat).length) (strAt m b₁ o₁.toNat ++ [0])
  pure (.ptr (.mem b o))

/-- `strcmp(a, b)`. -/
def strcmp (b : Nat) (o : Int) (b₁ : Nat) (o₁ : Int) : M Val := do
  let m ← get
  pure (.int 32 (Bits.ofBitVec (if strAt m b o.toNat = strAt m b₁ o₁.toNat then 0 else 1)))

/-- The C library: the calls of the contract, and `malloc`, `free` and `exit` of `Libc`. -/
def call : String → List Val → M Val
  | "ferror", [.ptr p] =>
    onFile p fun F => (.int 32 (Bits.ofBitVec (if F.ferror then 1 else 0)), F)
  | "fgetc", [.ptr p] => onFile p fun F => (.int 32 (Lib.charOrEof F.fgetc.1), F.fgetc.2)
  | "ungetc", [c, .ptr p] => do
    let c ← c.asInt 32
    onFile p fun F => (.int 32 c, F.ungetc (UInt8.ofBitVec (c.val.setWidth 8)))
  | "fread", [.ptr (.mem b o), _, n, .ptr p] => do fread b o (← n.asInt 64) p
  | "fwrite", [.ptr (.mem b o), _, n, .ptr p] => do fwrite b o (← n.asInt 64) p
  | "fflush", [.ptr p] => onFile p fun F => (.int 32 (0 : BitVec 32), F.fflush)
  | "fclose", [.ptr p] => onFile p fun F => (.int 32 (0 : BitVec 32), F.fclose)
  | "fopen", [_, .ptr (.mem b o)] => do openNext (strAt (← get) b o.toNat)
  | "fdopen", [_, .ptr (.mem b o)] => do openNext (strAt (← get) b o.toNat)
  | "strcat", [.ptr (.mem b o), .ptr (.mem b₁ o₁)] => strcat b o b₁ o₁
  | "strcmp", [.ptr (.mem b o), .ptr (.mem b₁ o₁)] => strcmp b o b₁ o₁
  | "__ctype_b_loc", [] => pure (.ptr (.mem (base + 2) 0))
  | f, args => Libc.ext (fun f _ => ub s!"{f}: not in this C library") f args

/-- Where `stdin` and `stdout` are. -/
def stdVar : String → Ptr
  | "stdin" => .mem base 0
  | "stdout" => .mem (base + 1) 0
  | _ => .null

/-- The environment. -/
def env : Env where
  glob := globalAddr Globals.all stdVar
  call := call
  arb _ := 0

/-! ## What memory means -/

/-- The number of the standard stream. -/
def stdIndex : Dir → Nat
  | .read => 0
  | .write => 1

/-- The five objects are there, and the last holds `S`, in which `stdin` and `stdout` are the
first two streams. -/
structure At (m : Mem) (S : State) : Prop where
  stdin : m[base]? = some (owned (encodePtr (stream 0)))
  stdout : m[base + 1]? = some (owned (encodePtr (stream 1)))
  ctype : m[base + 2]? = some (owned (encodePtr (.mem (base + 3) 0)))
  table : m[base + 3]? = some table
  state : m[base + 4]? = some (stateObj S)
  two : 2 ≤ S.streams.length

/-- The predicates of this C library. -/
def lib : Lib where
  Ready m := ∃ S, At m S
  Own _ b _ := base ≤ b ∧ b < base + 5
  Holds d f F m := ∃ S k, At m S ∧ f = stream k ∧ S.streams[k]? = some (d, F) ∧
    (F.closed = false → (F.std = true ↔ k < 2))
  Opens _ _ r m := ∃ S, At m S ∧ S.next = r ∧ ∀ F, r = some F → F.closed = false
  Std d f m := (∃ S, At m S) ∧ f = stream (stdIndex d)

end Bzip2.Bridge.Stdio.Model
