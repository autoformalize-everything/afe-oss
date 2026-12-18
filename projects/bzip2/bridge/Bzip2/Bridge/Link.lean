import Bzip2.Bridge.Semantics

/-!
# The C bridge: globals, the C library, linking

What a whole-library run needs beyond `Semantics`: the globals' initial memory
(`Lifted/Globals.lean` lists them), a meaning for the C library functions the library calls
that are not I/O (`Libc`), and the pieces `Lifted/Library.lean` links the lifted functions with.
-/

namespace Bzip2.Bridge

/-- Part of a global's initializer. -/
inductive Init where
  /-- Integers of width `w`, little-endian. -/
  | ints (w : Nat) (vs : List Nat)
  /-- The address of a global. -/
  | ptr (g : String)
  /-- A null pointer. -/
  | null
  /-- `n` zero bytes. -/
  | zeros (n : Nat)
  deriving Repr, Inhabited

/-- A global variable with its initializer. -/
structure Global where
  /-- The name `Env.glob` gives it (`file.c:name` for a file's private globals). -/
  name : String
  /-- Its size in bytes. -/
  size : Nat
  /-- `false` for constants. -/
  writable : Bool
  /-- Its initial bytes, in order. -/
  init : List Init
  deriving Repr, Inhabited

/-- The bytes an initializer part stands for, given the globals' addresses. -/
def Init.bytes (glob : String → Ptr) : Init → List Byte
  | .ints w vs => vs.flatMap fun v => encode w (BitVec.ofNat w v)
  | .ptr g => encodePtr (glob g)
  | .null => encodePtr .null
  | .zeros n => List.replicate n (.val 0)

/-- The object a global starts as. -/
def Global.obj (glob : String → Ptr) (g : Global) : Obj where
  bytes := (g.init.flatMap (Init.bytes glob)).toArray
  kind := .global
  writable := g.writable

/-- Where the globals `gs` are when they are the first objects of memory, in order; other names
are `ext`'s (the C library's `stderr`, `stdin`, `stdout`). -/
def globalAddr (gs : List Global) (ext : String → Ptr) (name : String) : Ptr :=
  match gs.findIdx? (·.name == name) with
  | some i => .mem i 0
  | none => ext name

/-- The memory holding just the globals `gs`, at `globalAddr gs ext`. -/
def globalMem (gs : List Global) (ext : String → Ptr) : Mem :=
  (gs.map (Global.obj (globalAddr gs ext))).toArray

namespace Libc

/-- `malloc(n)` that always succeeds: a fresh heap object of `n` bytes, no bit of which is
defined. Its address is the first free one above every object so far (`Mem.addrOf`: it records
none), so an address is never reused. A theorem that should also cover a failing `malloc` takes
the `Env`'s `malloc` as a hypothesis instead. -/
def malloc (n : BitVec 64) : M Ptr := do
  let m ← get
  set (m.push { bytes := Array.replicate n.toNat .undef, kind := .heap })
  pure (.mem m.size 0)

/-- `malloc(n)` as `malloc`, whose block lies where the placement `place` puts it: the block records
the address (`Obj.addr`), which stays its address after `free`. With a placement that reuses freed
memory (`Placement.reuse`), a later block may be given the address of a dead one. -/
def mallocAt (place : Placement) (n : BitVec 64) : M Ptr := do
  let m ← get
  set (m.push { bytes := Array.replicate n.toNat .undef, kind := .heap,
                addr := some (place m n.toNat) })
  pure (.mem m.size 0)

/-- `free(p)`: UB unless `p` is null or the start of a live heap object (C11 7.22.3.3p2; a
pointer into an object that was already freed is indeterminate, C11 6.2.4p2). -/
def free (p : Ptr) : M Unit :=
  match p with
  | .null => pure ()
  | .mem b o => do
    match (← get)[b]? with
    | some obj =>
      if o = 0 ∧ obj.kind = .heap ∧ obj.live then modify (·.set! b { obj with live := false })
      else ub "free of a pointer malloc did not return, or twice"
    | none => ub "free of a pointer to no object"
  | .fn _ => ub "free of a function pointer"
  | .noprov => ub "free of a pointer without provenance (inttoptr)"
  | .invalid => ub "free of an invalid pointer (changed in place)"

/-- `malloc`, `free` and `exit` as above; every other function is `other`'s. Their arguments must
be defined (`callExt` checks them before an `Env` sees them; a direct call is checked here). -/
def ext (other : String → List Val → M Val) : String → List Val → M Val
  | "malloc", [a] => do pure (.ptr (← malloc (← (← a.asInt 64).defd "malloc's size")))
  | "free", [a] => do free (← a.asPtr); pure .void
  | "exit", [a] => do throw (.exit (← (← a.asInt 32).defd "exit's status").toInt)
  | f, args => other f args

/-- `ext`, with `malloc` placing its blocks with `place` (`mallocAt`). -/
def extAt (place : Placement) (other : String → List Val → M Val) :
    String → List Val → M Val
  | "malloc", [a] => do
    pure (.ptr (← mallocAt place (← (← a.asInt 64).defd "malloc's size")))
  | f, args => ext other f args

end Libc

end Bzip2.Bridge
