import fn.BZ2_bzReadOpen.Spec
import fn.BZ2_bzReadOpen.Stack
import fn.BZ2_bzDecompressInit.Lifted
import fn.bz_config_ok.Lifted
import fn.default_bzalloc.Lifted
import Bzip2.Bridge.Stdio.Meets

/-!
# `BZ2_bzReadOpen` on `stdin`: the precondition can be met, and a run for each return

The C library is the one of `Bzip2/Bridge/Stdio/Model.lean`, which meets the contract of C's
stdio. The caller has two objects after the library's: an `int` for `bzerror`, and the bytes at
`unused`.

* `pre_stdin`: `Pre` holds there, for every host whose `stdin` is not closed, all values of
  `verbosity` and `small`, and any bytes at `unused` with an `nUnused` that is not more than their
  number. So `on_stdin` assumes only the `Spec` of `BZ2_bzDecompressInit`, and the room.
* The `#guard`s run the lifted code, with the lifted `BZ2_bzDecompressInit`, `bz_config_ok` and
  `default_bzalloc` as its callees, once for each way it returns.

`BZ2_bzReadOpen_stack` has the bound 0, the least a bound can be. The environment of the runs has
no stack at all (`stack := 0`), so they return with exactly that room.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzReadOpen.Example

open Bzip2.Bridge
open Bzip2.Bridge.Stdio
open Bzip2.Oracle.Stdio (File Host readOpen)
open Bzip2.Bridge.Fn.BZ2_decompress (At Reg)
open Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress (Heap block)

/-! ## The caller's memory -/

/-- The `int` for `bzerror`, not yet set. -/
def errObj : Obj := { bytes := Array.replicate 4 .undef, kind := .heap }

/-- The bytes at `unused`. -/
def unusedObj (u : ByteArray) : Obj :=
  { bytes := u.data.map fun x => .val x.toBitVec, kind := .heap }

/-- The C library's memory for the host `H`, then `bzerror` and `unused`. -/
def mem (H : Host) (u : ByteArray) : Mem := (Meets.start H).push errObj |>.push (unusedObj u)

/-- The number of the object of `bzerror`. That of `unused` is the next. -/
def eb : Nat := Model.base + 5

theorem start_size (H : Host) : (Meets.start H).size = eb := by
  simp [Meets.start, globalMem, eb, Model.base]

theorem get_err (H : Host) (u : ByteArray) : (mem H u)[eb]? = some errObj := by
  unfold mem
  rw [Array.getElem?_push, ite_eq_right (by rw [Array.size_push, start_size]; omega),
    Array.getElem?_push, ite_eq_left (start_size H).symm]

theorem get_unused (H : Host) (u : ByteArray) : (mem H u)[eb + 1]? = some (unusedObj u) := by
  unfold mem
  rw [Array.getElem?_push, ite_eq_left (by rw [Array.size_push, start_size])]

/-- The C library is there. -/
theorem at_mem (H : Host) (u : ByteArray) : Model.At (mem H u) (Meets.hostState H) := by
  have h := Meets.at_start H
  have keep : ∀ {b : Nat} {x : Obj}, (Meets.start H)[b]? = some x → (mem H u)[b]? = some x := by
    intro b x hb
    have := (Array.getElem?_eq_some_iff.mp hb).1
    unfold mem
    rw [Array.getElem?_push, ite_eq_right (by rw [Array.size_push]; omega),
      Array.getElem?_push, ite_eq_right (by omega), hb]
  exact ⟨keep h.stdin, keep h.stdout, keep h.ctype, keep h.table, keep h.state, h.two⟩

/-! ## `Pre` can be met -/

/-- The model's C library, with a `malloc` that always succeeds: it puts each block after all
the others and does not check that the address space has room for it. -/
def ample : Env :=
  { Model.env with call := fun
      | "malloc", [.int 64 n] => do
        let m ← get
        set (m.push (block n.val.toNat (Mem.top 4096 m m.size)))
        pure (.ptr (.mem m.size 0))
      | f, args => Model.env.call f args }

theorem ample_heap (m0 : Mem) : Heap ample m0 := by
  refine ⟨fun m n _ hn => ⟨Mem.top 4096 m m.size, ?_⟩, fun m b obj hb hk hl => ?_⟩
  · have hz : (BitVec.ofNat 64 n).toNat = n := by
      unfold BZ2_bzBuffToBuffDecompress.maxBlock at hn
      rw [BitVec.toNat_ofNat]
      omega
    show StateT.run (do
      let m ← get
      set (m.push (block (BitVec.ofNat 64 n).toNat (Mem.top 4096 m m.size)))
      pure (Val.ptr (.mem m.size 0)) : M Val) m = _
    rw [hz]
    rfl
  · exact default_bzfree.libc_free_live (fun f _ => ub s!"{f}: not in this C library") m b obj
      hb hk hl

/-- The part of the contract that the function uses. -/
theorem ample_callees : Callees ample Model.lib :=
  have h := Callees.of_contract Meets.contract
  ⟨h.ferror, h.holds_usable, h.own_lt, h.frame⟩

/-- A call on `stdin`, with `bzerror` and `unused` not null. -/
def args (H : Host) (u : ByteArray) (verbosity small nUnused : BitVec 32) : Args where
  err := some (eb, 0)
  file := Model.stream 0
  oracleFile := some { H.stdin with std := true }
  verbosity := verbosity
  small := small
  unused := .mem (eb + 1) 0
  ub := eb + 1
  uo := 0
  bytes := some u
  nUnused := nUnused
  alloc := {}

/-- **`Pre` holds** for such a call. -/
theorem pre_stdin (H : Host) (ho : H.stdin.closed = false) (u : ByteArray)
    (verbosity small nUnused : BitVec 32) (hn : 0 < nUnused.toInt → nUnused.toNat ≤ u.size) :
    Pre ample Model.lib (mem H u) (args H u verbosity small nUnused) where
  err := by
    rintro b o ⟨⟩
    refine ⟨⟨_, get_err H u, rfl, rfl, by simp [errObj]⟩, rfl, fun k _ _ h => ?_⟩
    have := h.2
    unfold eb at this
    omega
  ready := ⟨_, at_mem H u⟩
  null_file := by rintro ⟨⟩
  file := by
    rintro F ⟨⟩
    exact ⟨⟨_, 0, at_mem H u, rfl, rfl, fun _ => by simp⟩, ho⟩
  null_unused := by rintro ⟨⟩
  unused := by
    rintro _ ⟨⟩
    exact ⟨⟨_, get_unused H u, rfl⟩, by simp [args]⟩
  copied := by
    rintro _ ⟨⟩ pos -
    have le := hn pos
    refine ⟨rfl, le, ⟨_, get_unused H u, rfl⟩, fun k hk => ⟨?_, fun h => ?_, fun h => ?_⟩⟩
    · have lt : k < u.data.size := Nat.lt_of_lt_of_le hk le
      refine ⟨_, get_unused H u, ?_, fun j hj => ?_⟩
      · show 0 + k + 1 ≤ (u.data.map _).size
        rw [Array.size_map]
        omega
      · obtain rfl : j = 0 := by simpa using hj
        show (u.data.map _)[0 + k + 0]? = some (Byte.val (u.data[k]!).toBitVec)
        rw [Nat.add_zero, Nat.zero_add, Array.getElem?_map, Array.getElem?_eq_getElem lt,
          getElem!_pos u.data k lt]
        rfl
    · have := h.2
      simp only [args, eb] at this
      omega
    · have := h.1
      simp only [args] at this
      omega
  heap := fun _ _ m1 _ => Mallocs.of_heap (ample_heap m1) rfl

/-- **`BZ2_bzReadOpen` on `stdin`**, with nothing assumed of the C library: only the `Spec` of the
initializer, and the room. -/
theorem on_stdin (init : BZ2_bzDecompressInit.Spec ample (ample.call "BZ2_bzDecompressInit"))
    (H : Host) (ho : H.stdin.closed = false) (u : ByteArray)
    (verbosity small nUnused : BitVec 32) (hn : 0 < nUnused.toInt → nUnused.toNat ≤ u.size)
    (hs : StackRoom ample (mem H u) 0) :
    ∃ p m', (entry ample fuelBound (args H u verbosity small nUnused).vals).run (mem H u) =
        .ok (.ptr p, m') ∧
      Post ample Model.lib (mem H u) (args H u verbosity small nUnused)
        (readOpen (some { H.stdin with std := true }) verbosity.toInt small.toInt (some u)
          nUnused.toInt {}) p m' :=
  entry_spec ample init fuelBound (Nat.le_refl _) Model.lib ample_callees _ _ hs
    (pre_stdin H ho u verbosity small nUnused hn)

/-! ## A run for each return -/

/-- The model's C library with no stack at all, in which `malloc` of `fail` bytes fails. -/
def libc (fail : Nat) : Env :=
  { Model.env with
    stack := 0
    call := fun
      | "malloc", [.int 64 n] =>
        if n.val.toNat = fail then pure (.ptr .null) else Model.env.call "malloc" [.int 64 n]
      | f, args => Model.env.call f args }

/-- With the two functions that the initializer calls. -/
def leaves (E : Env) : Env :=
  { E with call := fun
      | "bz_config_ok", args => Fn.bz_config_ok.entry E 1 args
      | "default_bzalloc", args => Fn.default_bzalloc.entry E 1 args
      | f, args => E.call f args }

/-- And with the initializer: the environment that the function runs in. -/
def linked (E : Env) : Env :=
  { E with call := fun
      | "BZ2_bzDecompressInit", args => Fn.BZ2_bzDecompressInit.entry E 11 args
      | f, args => E.call f args }

/-- What a run leaves: the pointer, the integer at `bzerror`, and the numbers of the live objects
that are not the C library's. -/
structure Left where
  ptr : Ptr
  code : Option (BitVec 32)
  live : List Nat
  deriving BEq

/-- The run on a host whose `stdin` is `F`, with `u` at `unused`: what it leaves, and the memory. -/
def run (F : File) (u : List UInt8) (nUnused : Nat) (verbosity : BitVec 32 := 0)
    (small : BitVec 32 := 0) (fail : Nat := 0) (file : Ptr := Model.stream 0) :
    Option (Left × Mem) :=
  match (lifted (linked (leaves (libc fail))) 60 (.mem eb 0) file (Bits.ofBitVec verbosity)
      (Bits.ofBitVec small) (.mem (eb + 1) 0) (Bits.ofBitVec (BitVec.ofNat 32 nUnused))).run
      (mem { stdin := F } ⟨u.toArray⟩) with
  | .ok (p, m) => some (⟨p, decode 32 (readBytes m[eb]!.bytes 0 4),
      (List.range m.size).filter fun b => eb ≤ b && m[b]!.live⟩, m)
  | .error _ => none

/-- Null, with this code, and only the caller's two objects live. -/
def refused (code : Int) : Option Left := some ⟨.null, some (BitVec.ofInt 32 code), [eb, eb + 1]⟩

/-- There is no room to spare: the environment's stack is 0 bytes, and none is in use. -/
theorem room (fail : Nat) : (linked (leaves (libc fail))).stack = 0 := rfl

#guard Mem.stackUse (mem { stdin := {} } ⟨#[0x42, 0x5a]⟩) == 0

-- `BZ_OK` (`bzlib.c:1141`): the handle is a new object, and the `DState` is the one after it.
#guard (run {} [0x42, 0x5a] 2).map (·.1) == some ⟨.mem (eb + 2) 0, some 0, [eb, eb + 1, eb + 2,
  eb + 3]⟩
-- `buf` starts with the two bytes, and `bufN` and `avail_in` are 2 (`bzlib.c:1127-1138`).
#guard (run {} [0x42, 0x5a] 2).map (fun (_, m) =>
    let b := m[eb + 2]!.bytes
    (readBytes b 8 3, decode 32 (readBytes b 5008 4), decode 32 (readBytes b 5024 4))) ==
  some ([.val 0x42, .val 0x5a, .undef], some 2, some 2)
-- `BZ_PARAM_ERROR` (`bzlib.c:1103-1108`): a null `f`, `verbosity` 5, `small` 2, `nUnused` 5001.
#guard (run {} [] 0 (file := .null)).map (·.1) == refused (-2)
#guard (run {} [] 0 (verbosity := 5)).map (·.1) == refused (-2)
#guard (run {} [] 0 (small := 2)).map (·.1) == refused (-2)
#guard (run {} [] 5001).map (·.1) == refused (-2)
-- `BZ_IO_ERROR` (`bzlib.c:1110-1111`): the error indicator of `f` is set.
#guard (run { error := true } [] 0).map (·.1) == refused (-6)
-- `BZ_MEM_ERROR`: no `bzFile` (`bzlib.c:1114-1115`), or no `DState` (`bzlib.c:1134-1135`), and then
-- the `bzFile` is freed.
#guard (run {} [] 0 (fail := 5104)).map (·.1) == refused (-3)
#guard (run {} [] 0 (fail := 64144)).map (·.1) == refused (-3)

-- A null `bzerror` and a null `f`: six blocks, and memory is not touched.
#guard ((lifted (libc 0) 6 .null .null 0 0 .null 0).run (#[] : Mem)).toOption ==
  some (.null, (#[] : Mem))

end Bzip2.Bridge.Fn.BZ2_bzReadOpen.Example
