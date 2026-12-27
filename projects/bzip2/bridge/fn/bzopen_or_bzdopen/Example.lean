import fn.bzopen_or_bzdopen.Spec
import fn.bzopen_or_bzdopen.Stack
import fn.add_pair_to_block.CrcTable
import fn.BZ2_bzWriteOpen.Example
import fn.BZ2_bzReadOpen.Lifted
import fn.BZ2_bzDecompressInit.Lifted

/-!
# `bzopen_or_bzdopen`: the precondition can be met, a run for each return, and the stack

The C library is the one of `Bzip2/Bridge/Stdio/Model.lean`, with `Libc`'s `malloc` and `free`; for
chosen sizes `malloc` fails (`fn/BZ2_bzWriteOpen/Example.lean`). The caller has two objects after the
library's: the mode string and the path.

* `pre_model`: `Pre` holds there for every host whose files are not closed, every mode string and
  path (null, empty or not), every descriptor and `open_mode`, and whichever sizes `malloc` fails
  for. So `on_model` assumes only the `Spec`s of the two inner opens, and the room.
* The `#guard`s run the lifted code on the lifted inner opens and their lifted callees, for each way
  it returns, and compare what is left with the Oracle's `openMode`.
* The stack is exactly 5040 bytes, the bound of `bzopen_or_bzdopen_stack`. With 16 bytes less, the
  least step of the layout, the same run stops with `Stop.stack`.
-/

namespace Bzip2.Bridge.Fn.bzopen_or_bzdopen.Example

open Bzip2.Bridge
open Bzip2.Bridge.Stdio
open Bzip2.Oracle.Stdio (File Host openMode)
open Bzip2.Oracle.Stream (Alloc)

/-! ## The environment -/

/-- The C library, with `stack` bytes of stack and a `malloc` that fails for the sizes in `bad`. -/
def libc (stack : Nat) (bad : List Nat) : Env :=
  { BZ2_bzWriteOpen.Example.base bad with stack := stack }

/-- It meets the contract of C's stdio and that of the allocator. -/
theorem contracts (stack : Nat) (bad : List Nat) : Contract (libc stack bad) Model.lib ∧
    BZ2_bzWriteOpen.Heap (libc stack bad)
      (fun m n => Placement.valid 4096 m n (BZ2_bzWriteOpen.Example.place bad m n))
      fun m n => some (BZ2_bzWriteOpen.Example.place bad m n) := by
  obtain ⟨c, h⟩ := BZ2_bzWriteOpen.Example.contract_and_heap bad
  exact ⟨c.congr rfl fun _ _ _ => rfl, h.malloc, h.free⟩

/-! ## The caller's memory -/

/-- The object that holds the C string `s`. -/
def strObj (s : List (BitVec 8)) : Obj :=
  { bytes := ((s ++ [0]).map Byte.val).toArray, kind := .heap }

/-- The C library's memory for the host `H`, then the mode string and the path. -/
def mem (H : Host) (mode path : Option (List (BitVec 8))) : Mem :=
  (Meets.start H).push (strObj (mode.getD [])) |>.push (strObj (path.getD []))

/-- The number of the mode string's object. The path is the next. -/
def sb : Nat := Model.base + 5

/-- The arguments of a call there. -/
def args (H : Host) (mode path : Option (List (BitVec 8))) (fd openMode : BitVec 32)
    (alloc : Alloc) : Args where
  pathPtr := path.elim .null fun _ => .mem (sb + 1) 0
  path := path
  fd := fd
  modePtr := mode.elim .null fun _ => .mem sb 0
  mode := mode
  openMode := openMode
  host := H
  alloc := alloc

section
variable (H : Host) (mode path : Option (List (BitVec 8)))

theorem start_size : (Meets.start H).size = sb := by
  simp [Meets.start, globalMem, sb, Model.base]

theorem get_old {b : Nat} (hb : b < sb) : (mem H mode path)[b]? = (Meets.start H)[b]? := by
  have := start_size H
  unfold mem
  rw [Array.getElem?_push, ite_eq_right (by rw [Array.size_push]; omega), Array.getElem?_push,
    ite_eq_right (by omega)]

theorem get_mode : (mem H mode path)[sb]? = some (strObj (mode.getD [])) := by
  unfold mem
  rw [Array.getElem?_push, ite_eq_right (by rw [Array.size_push, start_size]; omega),
    Array.getElem?_push, ite_eq_left (start_size H).symm]

theorem get_path : (mem H mode path)[sb + 1]? = some (strObj (path.getD [])) := by
  unfold mem
  rw [Array.getElem?_push, ite_eq_left (by rw [Array.size_push, start_size])]

theorem at_mem : Model.At (mem H mode path) (Meets.hostState H) := by
  have h := Meets.at_start H
  have keep : ∀ {b : Nat} {x : Obj}, b < sb → (Meets.start H)[b]? = some x →
      (mem H mode path)[b]? = some x := fun hb e => (get_old H mode path hb).trans e
  unfold sb at keep
  exact ⟨keep (by omega) h.stdin, keep (by omega) h.stdout, keep (by omega) h.ctype,
    keep (by omega) h.table, keep (by omega) h.state, h.two⟩

/-- Global number `i` of the library is where the linker puts it. -/
theorem get_global {i : Nat} {g : Global} (h : Globals.all[i]? = some g) :
    (mem H mode path)[i]? = some (g.obj Model.env.glob) := by
  have lt : i < Globals.all.length := (List.getElem?_eq_some_iff.mp h).1
  rw [get_old H mode path (by unfold sb Model.base; omega)]
  unfold Meets.start globalMem
  rw [Array.getElem?_append_left (by simpa using lt), List.getElem?_toArray, List.getElem?_map, h]
  rfl

theorem bytes_str (s : List (BitVec 8)) : BytesAt (strObj s) 0 (s ++ [0]) := fun i hi => by
  unfold strObj
  rw [Nat.zero_add, List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hi]
  rfl

theorem cstr {b : Nat} {s : List (BitVec 8)} (hb : sb ≤ b) (nz : ∀ c ∈ s, c ≠ 0)
    (h : (mem H mode path)[b]? = some (strObj s)) :
    Model.lib.CStr (mem H mode path) b 0 (strObj s) s := by
  refine ⟨⟨h, rfl, by simp [strObj], fun i _ _ o => ?_⟩, bytes_str s, nz⟩
  have := o.2
  unfold sb at hb
  omega

theorem literal {stack : Nat} {bad : List Nat} {i : Nat} {g : Global} {s : List (BitVec 8)}
    (h : Globals.all[i]? = some g) (hg : Model.env.glob g.name = .mem i 0)
    (hs : (g.obj Model.env.glob).bytes = ((s ++ [0]).map Byte.val).toArray) :
    Literal (libc stack bad) (mem H mode path) g.name s := by
  refine ⟨i, 0, _, hg, get_global H mode path h, rfl, by rw [hs]; simp, fun k hk => ?_⟩
  rw [hs]
  exact bytes_str s k hk
end

/-! ## `Pre` can be met -/

/-- **`Pre` holds** for every host, mode string, path, descriptor and `open_mode`, and whichever
allocation fails. -/
theorem pre_model (stack : Nat) (bad : List Nat) (H : Host) (hi : H.stdin.closed = false)
    (ho : H.stdout.closed = false) (hn : ∀ F, H.opened = some F → F.closed = false)
    (mode path : Option (List (BitVec 8))) (hm : ∀ s, mode = some s → ∀ c ∈ s, c ≠ 0)
    (hp : ∀ s, path = some s → ∀ c ∈ s, c ≠ 0) (fd openMode : BitVec 32) :
    ∃ al, al.live = 0 ∧ Pre (libc stack bad) Model.lib
      (fun m n => Placement.valid 4096 m n (BZ2_bzWriteOpen.Example.place bad m n))
      (BZ2_bzWriteOpen.Example.place bad) (mem H mode path)
      (args H mode path fd openMode al) := by
  have hat := at_mem H mode path
  obtain ⟨al, live, pend⟩ := alloc_exists (libc stack bad)
    (fun m n => Placement.valid 4096 m n (BZ2_bzWriteOpen.Example.place bad m n))
    (BZ2_bzWriteOpen.Example.place bad) (mem H mode path) (args H mode path fd openMode {}) 0
    (if (args H mode path fd openMode {}).parsed.writing then 5 else 2)
  obtain ⟨std, stream, opens⟩ := streams_of_hostIs (L := Model.lib) (m := mem H mode path)
    (a := args H mode path fd openMode al)
    ⟨Model.stream 0, Model.stream 1, by simp [Model.stream], ⟨⟨_, hat⟩, rfl⟩, ⟨⟨_, hat⟩, rfl⟩,
      ⟨_, 0, hat, rfl, rfl, fun _ => by simp⟩, ⟨_, 1, hat, rfl, rfl, fun _ => by simp⟩,
      ⟨_, hat, rfl, hn⟩⟩ hi ho
  refine ⟨al, live, ⟨⟨_, hat⟩, ?_,
    fun _ _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_,
    fun _ => ?_, fun _ => std, fun _ => stream, fun _ => opens, fun _ _ _ => pend⟩⟩
  · cases mode with
    | none => exact rfl
    | some s => exact ⟨sb, 0, _, rfl, cstr H _ _ (Nat.le_refl _) (hm s rfl) (get_mode H _ _)⟩
  · cases path with
    | none => exact rfl
    | some s => exact ⟨sb + 1, 0, _, rfl, cstr H _ _ (by omega) (hp s rfl) (get_path H _ _)⟩
  · exact literal H mode path (i := 32) (g := Globals.bzlib__str_6) rfl (by decide +kernel) rfl
  · exact literal H mode path (i := 33) (g := Globals.bzlib__str_7) rfl (by decide +kernel) rfl
  · exact literal H mode path (i := 34) (g := Globals.bzlib__str_8) rfl (by decide +kernel) rfl
  · exact literal H mode path (i := 35) (g := Globals.bzlib__str_9) rfl (by decide +kernel) rfl
  · have size : (mem H mode path).size = sb + 2 := by
      unfold mem
      rw [Array.size_push, Array.size_push, start_size]
    refine ⟨10, 0, _, show Model.env.glob "BZ2_crc32Table" = _ by decide +kernel,
      get_global H mode path (i := 10) (g := Globals.BZ2_crc32Table) rfl, rfl,
      by rw [size]; unfold sb Model.base; decide, rfl, ?_, fun i hi => ?_⟩
    · rw [add_pair_to_block.crcTable_size]
    · rw [Nat.zero_add]
      exact add_pair_to_block.crcTable_entries _ i hi

/-- **`bzopen_or_bzdopen` on the model's C library**: only the `Spec`s of the two inner opens are
assumed, and the room. -/
theorem on_model (stack : Nat) (bad : List Nat)
    (readOpen : BZ2_bzReadOpen.Spec (libc stack bad) ((libc stack bad).call "BZ2_bzReadOpen"))
    (writeOpen : BZ2_bzWriteOpen.Spec (libc stack bad) ((libc stack bad).call "BZ2_bzWriteOpen"))
    (H : Host) (hi : H.stdin.closed = false) (ho : H.stdout.closed = false)
    (hn : ∀ F, H.opened = some F → F.closed = false) (mode path : Option (List (BitVec 8)))
    (hm : ∀ s, mode = some s → ∀ c ∈ s, c ≠ 0) (hp : ∀ s, path = some s → ∀ c ∈ s, c ≠ 0)
    (fd openMode_ : BitVec 32) (hs : StackRoom (libc stack bad) (mem H mode path) 5040) :
    ∃ al p m', al.live = 0 ∧
      (entry (libc stack bad) (5 * (mode.getD []).length + 13)
        (args H mode path fd openMode_ al).vals).run (mem H mode path) = .ok (.ptr p, m') ∧
      Post (libc stack bad) Model.lib (mem H mode path) (args H mode path fd openMode_ al)
        (openMode H (path.map text) (mode.map text) (openMode_ != 0) al) p m' := by
  obtain ⟨al, live, pre⟩ := pre_model stack bad H hi ho hn mode path hm hp fd openMode_
  obtain ⟨c, h⟩ := contracts stack bad
  obtain ⟨p, m', run, post⟩ := entry_spec (libc stack bad) readOpen writeOpen _ _ (Nat.le_refl _)
    Model.lib _ _ (.of_contract c) h _ _ (Nat.le_refl _) hs pre
  exact ⟨al, p, m', live, run, post⟩

/-! ## A run for each return -/

/-- The callees of the two initializers. -/
def leaves (E : Env) : Env :=
  { E with call := fun
      | "bz_config_ok", args => Fn.bz_config_ok.entry E 1 args
      | "default_bzalloc", args => Fn.default_bzalloc.entry E 1 args
      | "default_bzfree", args => Fn.default_bzfree.entry E 3 args
      | "init_RL", args => Fn.init_RL.entry E 1 args
      | "prepare_new_block", args => Fn.prepare_new_block.entry E 515 args
      | f, args => E.call f args }

/-- The two initializers, on top of them. -/
def inits (E : Env) : Env :=
  { E with call := fun
      | "BZ2_bzCompressInit", args => Fn.BZ2_bzCompressInit.entry (leaves E) 20 args
      | "BZ2_bzDecompressInit", args => Fn.BZ2_bzDecompressInit.entry (leaves E) 11 args
      | f, args => E.call f args }

/-- And the two inner opens: the environment that the function runs in. -/
def linked (E : Env) : Env :=
  { E with call := fun
      | "BZ2_bzWriteOpen", args => Fn.BZ2_bzWriteOpen.entry (inits E) 17 args
      | "BZ2_bzReadOpen", args => Fn.BZ2_bzReadOpen.entry (inits E) 60 args
      | f, args => E.call f args }

/-- The bytes of an ASCII string. -/
def bytes (s : String) : List (BitVec 8) := s.toList.map fun c => BitVec.ofNat 8 c.toNat

/-- What a run leaves: whether the pointer is null, the sizes of the live objects that are new, and
the streams: whether each is closed. -/
structure Left where
  null : Bool
  live : List Nat
  closed : List Bool
  deriving BEq

/-- The run of `BZ2_bzopen (path, mode)` (`open_mode` 0) or `BZ2_bzdopen (3, mode)` (1). -/
def exec (H : Host) (mode path : Option (List (BitVec 8))) (openMode : BitVec 32 := 0)
    (bad : List Nat := []) (stack : Nat := 5040) : Except Stop (Ptr × Mem) :=
  let a := args H mode path 3 openMode {}
  (lifted (linked (libc stack bad)) (fuelBound a) a.pathPtr (Bits.ofBitVec a.fd) a.modePtr
    (Bits.ofBitVec a.openMode)).run (mem H mode path)

/-- What it leaves. -/
def run (H : Host) (mode path : Option (List (BitVec 8))) (openMode : BitVec 32 := 0)
    (bad : List Nat := []) : Option Left :=
  match exec H mode path openMode bad with
  | .ok (p, m) => some
    { null := p == .null
      live := ((m.toList.drop (sb + 2)).filter (·.live)).map (·.bytes.size)
      closed := (m[Model.base + 4]?.bind Model.readState).elim [] fun S =>
        S.streams.map (·.2.closed) }
  | .error _ => none

/-- A handle that reads: the `bzFile` and the `DState`. One that writes, at level `k`: the `bzFile`,
the `EState` and its three workspaces. -/
def reads : List Nat := [5104, 64144]
def writes (k : Nat) : List Nat := [5104, 55768, 400000 * k, 400000 * k + 136, 262148]

/-- A host with a file to open. -/
def host : Host := { opened := some {} }

-- A null `mode` (`bzlib.c:1404`): null, and nothing is opened.
#guard run host none (some (bytes "f")) == some ⟨true, [], [false, false]⟩
-- `stdin` and `stdout`, for a null and an empty path (`bzlib.c:1424-1425`).
#guard run host (some (bytes "r")) none == some ⟨false, reads, [false, false]⟩
#guard run host (some (bytes "w1")) (some []) == some ⟨false, writes 1, [false, false]⟩
-- `fopen` (`bzlib.c:1428`) and `fdopen` (`bzlib.c:1434`): a third stream.
#guard run host (some (bytes "rs")) (some (bytes "f")) == some ⟨false, reads, [false, false, false]⟩
#guard run host (some (bytes "w1")) (some (bytes "f")) ==
  some ⟨false, writes 1, [false, false, false]⟩
#guard run host (some (bytes "w1")) none (openMode := 1) ==
  some ⟨false, writes 1, [false, false, false]⟩
-- They give null (`bzlib.c:1437`).
#guard run {} (some (bytes "r")) (some (bytes "f")) == some ⟨true, [], [false, false]⟩
#guard run {} (some (bytes "w")) none (openMode := 1) == some ⟨true, [], [false, false]⟩
-- The last digit and the last of `r` and `w` win, 0 is level 1 when writing, and other bytes, one
-- above 127 included, are ignored.
#guard run host (some (bytes "r9w31")) none == some ⟨false, writes 1, [false, false]⟩
#guard run host (some (bytes "w0")) none == some ⟨false, writes 1, [false, false]⟩
#guard run host (some (0xE9 :: bytes "wb2+")) none == some ⟨false, writes 2, [false, false]⟩
#guard run host (some (bytes "w1r")) none == some ⟨false, reads, [false, false]⟩
-- The inner open fails, on a file in error or for want of memory: null, nothing new is live, and
-- the file is closed (`bzlib.c:1449-1451`), but not `stdin` or `stdout`.
#guard run { opened := some { error := true } } (some (bytes "r")) (some (bytes "f")) ==
  some ⟨true, [], [false, false, true]⟩
#guard run host (some (bytes "r")) (some (bytes "f")) (bad := [64144]) ==
  some ⟨true, [], [false, false, true]⟩
#guard run host (some (bytes "w1")) none (openMode := 1) (bad := [262148]) ==
  some ⟨true, [], [false, false, true]⟩
#guard run { stdin := { error := true } } (some (bytes "r")) none == some ⟨true, [], [false, false]⟩
#guard run host (some (bytes "w1")) none (bad := [5104]) == some ⟨true, [], [false, false]⟩

/-- Whether a run leaves what the Oracle's `openMode` answers, for its allocator `al`: null or not,
as many new blocks live, and the file closed or not. -/
def agrees (H : Host) (mode path : Option (List (BitVec 8))) (openMode_ : BitVec 32 := 0)
    (bad : List Nat := []) (al : Alloc := {}) : Bool :=
  let r := openMode H (path.map text) (mode.map text) (openMode_ != 0) al
  match run H mode path openMode_ bad with
  | some l => l.null == r.handle.isNone && l.live.length == r.alloc.live &&
      l.closed == [false, false] ++
        (match r.file with
          | some F => if F.std then [] else [F.closed]
          | none => [])
  | none => false

#guard [none, some "", some "r", some "w", some "r9w31", some "w0", some "w1r", some "s1x"].all
  fun mode => [none, some "", some "f"].all fun path => [0, 1].all fun openMode =>
    [host, {}, { host with stdin := { error := true } }, { opened := some { error := true } }].all
      fun H => agrees H (mode.map bytes) (path.map bytes) openMode
-- And with each allocation failing in turn.
#guard ([(5104, 0), (64144, 1)].all fun (n, k) => [none, some "f"].all fun path =>
  agrees host (some (bytes "r")) (path.map bytes) (bad := [n]) (al := { failIn := some k })) &&
  [(5104, 0), (55768, 1), (400000, 2), (400136, 3), (262148, 4)].all fun (n, k) =>
    [none, some "f"].all fun path => agrees host (some (bytes "w1")) (path.map bytes) (bad := [n])
      (al := { failIn := some k })

/-- The mode string's length has no bound: `mode2` gets one letter and `b`, whatever it is. -/
def long : List (BitVec 8) := (List.replicate 300 (bytes "rw")).flatten ++ bytes "1"

#guard run host (some long) (some (bytes "f")) == some ⟨false, writes 1, [false, false, false]⟩

/-! ## The stack -/

/-- The caller's memory has no stack object, so there is room for 5040 bytes and no more. -/
theorem room (H : Host) (bad : List Nat) (mode path : Option (List (BitVec 8)))
    (h : Mem.stackUse (mem H mode path) = 0) :
    StackRoom (libc 5040 bad) (mem H mode path) 5040 ∧
      ¬ StackRoom (libc 5024 bad) (mem H mode path) 5040 := by
  unfold StackRoom
  rw [h]
  exact ⟨show 0 + 5040 ≤ 5040 by decide, show ¬ 0 + 5040 ≤ 5024 by decide⟩

#guard Mem.stackUse (mem host (some (bytes "r")) none) == 0

/-- Whether a run stops for want of stack. -/
def overflows (stack : Nat) (mode : Option (List (BitVec 8))) : Bool :=
  match exec host mode none (stack := stack) with
  | .error .stack => true
  | _ => false

-- 5040 bytes are enough, and 16 fewer are not: `mode2` has no room.
#guard !overflows 5040 (some (bytes "r")) && !overflows 5040 none
#guard overflows 5024 (some (bytes "r")) && overflows 5024 none

end Bzip2.Bridge.Fn.bzopen_or_bzdopen.Example
