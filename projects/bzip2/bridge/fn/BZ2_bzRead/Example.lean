import fn.BZ2_bzRead.Spec
import fn.BZ2_bzRead.HeaderHeap
import fn.BZ2_bzRead.Stack
import fn.BZ2_bzReadOpen.Example
import fn.BZ2_bzDecompress.Lifted
import fn.BZ2_decompress.Lifted
import fn.makeMaps_d.Lifted
import fn.BZ2_hbCreateDecodeTables.Lifted
import fn.BZ2_indexIntoF.Lifted
import fn.unRLE_obuf_to_output_FAST.Lifted
import fn.unRLE_obuf_to_output_SMALL.Lifted
import fn.myfeof.Lifted

/-!
# `BZ2_bzRead`: the precondition after `BZ2_bzReadOpen`, runs, and a tight stack bound

* `pre_first`: what `BZ2_bzReadOpen` leaves (`Post`, `fn/BZ2_bzReadOpen/Contract.lean`) is what
  the first `BZ2_bzRead` asks for. What is still assumed there is the caller's own part: the
  buffer, the tables, `Mallocs`, where the `bzFile` is, the size of the file, and a verbosity
  below 2.
* `pre_first_ordinary`: the same with the bridge's own `malloc` (`Ordinary`, `HeaderHeap.lean`) and
  nothing assumed of the block arrays' allocations. In place of `Mallocs` it asks that the memory
  that `BZ2_bzReadOpen` leaves ends below `2 ^ 60`. `ordinary_env`: the environment of the runs
  below is such a one, and so it is with any more fuel for the callees (`more`).
* The `#guard`s run the lifted code on `stdin`, with the C library of
  `Bzip2/Bridge/Stdio/Model.lean` and the lifted code of every callee: `BZ2_bzReadOpen`, and then
  one call or two of `BZ2_bzRead`. The first call is compared with the Oracle's `readOpen` and
  `read` (`agrees`), but for the run in which `malloc` fails.
* `BZ2_bzRead_stack` has the bound 16. The runs have exactly that room (`roomFor`), and with 16
  bytes less the call stops with `Stop.stack`, in `BZ2_decompress`.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzRead.Example

open Bzip2.Bridge
open Bzip2.Bridge.Stdio
open Bzip2.Oracle.Stdio (File Host Handle Reply maxUnused)
open Bzip2.Oracle (Crc.table)
open Bzip2.Bridge.Fn.BZ2_decompress (At Reg)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen (errBytes)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen.Example (eb)

/-! ## The first call after `BZ2_bzReadOpen` -/

/-- The arguments of a first call: `bzerror` and the stream are those of `BZ2_bzReadOpen`, whose
caller's memory was `m`, and the buffer is `len` bytes at byte `oo` of object `ob`. -/
def first (m : Mem) (a : BZ2_bzReadOpen.Args) (h : Handle) (hb ob oo : Nat) (len : BitVec 32)
    (al : Bzip2.Oracle.Stream.Alloc) : Args where
  err := a.err
  handle := some h
  hb := hb
  f := a.file
  verbosity := a.verbosity
  buf := .mem ob (oo : Int)
  ob := ob
  oo := oo
  len := len
  alloc := al
  mine := fun b _ => m.size ≤ b

/-- **`Given` holds for the first call**: all of `Pre` but the allocator. -/
theorem given_first {E : Env} {L : Lib} (hc : Callees E L) {m m' : Mem} {a : BZ2_bzReadOpen.Args}
    {R : Reply Unit} {p : Ptr} (open_ : BZ2_bzReadOpen.Pre E L m a)
    (post : BZ2_bzReadOpen.Post E L m a R p m') {h : Handle} (e : R.handle = some h)
    (quiet : a.verbosity.toInt < 2) {ob oo : Nat} {len : BitVec 32} (pos : 0 < len.toNat)
    -- the buffer is the caller's, and not `*bzerror`
    (buf : Reg m ob oo len.toNat) (apart : ∀ k, oo ≤ k → k < oo + len.toNat →
      ¬ L.Own m ob k ∧ ¬ errBytes a.err ob k)
    -- the tables are in the caller's memory
    (crc : ∀ hb, Table m (first m a h hb ob oo len R.alloc) (E.glob "BZ2_crc32Table") 256
      fun i => (Crc.table[i]!).toBitVec)
    (rnums : ∀ hb, Table m (first m a h hb ob oo len R.alloc) (E.glob "BZ2_rNums") 512
      fun i => BitVec.ofNat 32 Bzip2.Oracle.Decompress.Block.Rand.rNums[i]!)
    (size : 32 + 8 * (maxUnused + max h.file.pos h.file.data.size) ≤
      80 * (BitVec.intMax 32).toNat)
    -- and the `bzFile` is where C allows
    (placed : ∀ hb, p = .mem hb 0 → Placed hb m') :
    ∃ hb, p = .mem hb 0 ∧ Given E L m' (first m a h hb ob oo len R.alloc) := by
  obtain ⟨hb, _, _, ep, r, _⟩ := post.handleIn h e
  have S := post.step
  have reg' := step_reg' S buf pos fun k k1 k2 => (apart k k1 k2).1
  have table : ∀ {g : Global}, g ∈ Globals.all → ∀ {n entry},
      Table m (first m a h hb ob oo len R.alloc) (E.glob g.name) n entry →
      Table m' (first m a h hb ob oo len R.alloc) (E.glob g.name) n entry := by
    rintro g hg n entry ⟨b, o, e, al, ⟨x, hx, hl, hs, ent⟩, n1, n2, n3⟩
    exact ⟨b, o, e, al, ⟨x, S.object hx (hc.own_globals open_.ready g hg e) n3, hl, hs, ent⟩,
      n1, n2, n3⟩
  refine ⟨hb, ep,
    { ready := S.ready
      err := fun b o e => ?_
      usable := ?_
      placed := fun _ => placed hb ep
      read := ?_
      write := ?_
      loop := ?_ }⟩
  · obtain ⟨r, al, own⟩ := open_.err b o e
    have lt := BZ2_bzDecompress.lt_of_reg r
    exact ⟨step_reg' S r (by omega) own, al, fun k k1 k2 =>
      ⟨S.apart lt (own k k1 k2), fun c => Nat.not_le.mpr lt c⟩⟩
  · obtain ⟨x, hx, hl, -⟩ := reg'
    exact usable_mem hx hl
  · rintro _ s ⟨⟩ -
    exact ⟨r, quiet⟩
  · rintro _ w ⟨⟩ hs
    obtain ⟨Y, g, s, r, -⟩ := r
    rw [r.strm] at hs
    cases hs
  · rintro h' s ⟨eh, -, -, -⟩
    obtain rfl := Option.some.inj eh
    have lt := BZ2_bzDecompress.lt_of_reg buf
    exact
      { buf := ⟨rfl, reg'⟩
        buf_apart := fun k k1 k2 => ⟨S.apart lt (apart k k1 k2).1,
          fun c => Nat.not_le.mpr lt c, (apart k k1 k2).2⟩
        crc := table crc_mem (crc hb)
        rnums := table rnums_mem (rnums hb)
        size := size }

/-- **`Pre` holds for the first call.** -/
theorem pre_first {E : Env} {L : Lib} (hc : Callees E L) {m m' : Mem} {a : BZ2_bzReadOpen.Args}
    {R : Reply Unit} {p : Ptr} (open_ : BZ2_bzReadOpen.Pre E L m a)
    (post : BZ2_bzReadOpen.Post E L m a R p m') {h : Handle} (e : R.handle = some h)
    (quiet : a.verbosity.toInt < 2) {ob oo : Nat} {len : BitVec 32} (pos : 0 < len.toNat)
    (buf : Reg m ob oo len.toNat) (apart : ∀ k, oo ≤ k → k < oo + len.toNat →
      ¬ L.Own m ob k ∧ ¬ errBytes a.err ob k)
    (crc : ∀ hb, Table m (first m a h hb ob oo len R.alloc) (E.glob "BZ2_crc32Table") 256
      fun i => (Crc.table[i]!).toBitVec)
    (rnums : ∀ hb, Table m (first m a h hb ob oo len R.alloc) (E.glob "BZ2_rNums") 512
      fun i => BitVec.ofNat 32 Bzip2.Oracle.Decompress.Block.Rand.rNums[i]!)
    (size : 32 + 8 * (maxUnused + max h.file.pos h.file.data.size) ≤
      80 * (BitVec.intMax 32).toNat)
    (placed : ∀ hb, p = .mem hb 0 → Placed hb m')
    -- `malloc` for the block arrays, in the memories in which the call can ask for them
    (heap : ∀ hb, p = .mem hb 0 → ∀ m1 db, Reached E (first m a h hb ob oo len R.alloc) m' m1 →
      InHeader hb db m1 → Mallocs E db m1 R.alloc) :
    ∃ hb, p = .mem hb 0 ∧ Pre E L m' (first m a h hb ob oo len R.alloc) := by
  obtain ⟨hb, ep, given⟩ :=
    given_first hc open_ post e quiet pos buf apart crc rnums size placed
  exact ⟨hb, ep, given, fun _ => heap hb ep⟩

/-- **And with the bridge's own `malloc`**: nothing is assumed of the block arrays' allocations or
of the memories of the loop. The address space is asked of the memory `m'` that `BZ2_bzReadOpen`
leaves: its objects end below `2 ^ 60`. The Oracle's allocator lets no allocation fail. The
callees are assumed as `BZ2_bzRead_refines` assumes them. -/
theorem pre_first_ordinary {E : Env} (o : Ordinary E) (hc : Callees E Model.lib)
    (feof : myfeof.Spec E (E.call "myfeof"))
    (dec : BZ2_bzDecompress.Spec E (E.call "BZ2_bzDecompress")) {m m' : Mem}
    {a : BZ2_bzReadOpen.Args} {R : Reply Unit} {p : Ptr} (room : StackRoom E m' 16)
    (open_ : BZ2_bzReadOpen.Pre E Model.lib m a)
    (post : BZ2_bzReadOpen.Post E Model.lib m a R p m') {h : Handle} (e : R.handle = some h)
    (quiet : a.verbosity.toInt < 2) {ob oo : Nat} {len : BitVec 32} (pos : 0 < len.toNat)
    (buf : Reg m ob oo len.toNat) (apart : ∀ k, oo ≤ k → k < oo + len.toNat →
      ¬ Model.lib.Own m ob k ∧ ¬ errBytes a.err ob k)
    (crc : ∀ hb, Table m (first m a h hb ob oo len R.alloc) (E.glob "BZ2_crc32Table") 256
      fun i => (Crc.table[i]!).toBitVec)
    (rnums : ∀ hb, Table m (first m a h hb ob oo len R.alloc) (E.glob "BZ2_rNums") 512
      fun i => BitVec.ofNat 32 Bzip2.Oracle.Decompress.Block.Rand.rNums[i]!)
    (size : 32 + 8 * (maxUnused + max h.file.pos h.file.data.size) ≤
      80 * (BitVec.intMax 32).toNat)
    (placed : ∀ hb, p = .mem hb 0 → Placed hb m') (nf : R.alloc.failIn = none)
    (top : Mem.top E.addrBase m' m'.size ≤ 2 ^ 60) :
    ∃ hb, p = .mem hb 0 ∧ Pre E Model.lib m' (first m a h hb ob oo len R.alloc) := by
  obtain ⟨hb, ep, given⟩ :=
    given_first hc open_ post e quiet pos buf apart crc rnums size placed
  exact ⟨hb, ep, pre_of_top o hc feof dec room given nf top⟩

/-! ## The environment of the runs -/

/-- The model's C library with `room` bytes of stack, in which `malloc` of `tt` at level 1 fails
if `fail`. -/
def libc (room : Nat) (fail : Bool) : Env :=
  { Model.env with
    stack := room
    call := if fail then fun
      | "malloc", [.int 64 n] =>
        if n.val.toNat = 400000 then pure (.ptr .null)
        else Model.env.call "malloc" [.int 64 n]
      | f, args => Model.env.call f args
    else Model.env.call }

/-- With the functions that call none but the C library's. -/
def leaves (E : Env) (more : Nat) : Env :=
  { E with call := fun
      | "bz_config_ok", args => Fn.bz_config_ok.entry E (more + 1) args
      | "default_bzalloc", args => Fn.default_bzalloc.entry E (more + 1) args
      | "makeMaps_d", args => Fn.makeMaps_d.entry E (more + 2000) args
      | "BZ2_hbCreateDecodeTables", args =>
        Fn.BZ2_hbCreateDecodeTables.entry E (more + 20000) args
      | "BZ2_indexIntoF", args => Fn.BZ2_indexIntoF.entry E (more + 100) args
      | "myfeof", args => Fn.myfeof.entry E (more + 10) args
      | f, args => E.call f args }

/-- With the functions that call those. -/
def middle (E : Env) (more : Nat) : Env :=
  { E with call := fun
      | "BZ2_bzDecompressInit", args => Fn.BZ2_bzDecompressInit.entry E (more + 11) args
      | "BZ2_decompress", args => Fn.BZ2_decompress.entry E (more + 100000) args
      | "unRLE_obuf_to_output_FAST", args =>
        Fn.unRLE_obuf_to_output_FAST.entry E (more + 1000) args
      | "unRLE_obuf_to_output_SMALL", args =>
        Fn.unRLE_obuf_to_output_SMALL.entry E (more + 1000) args
      | f, args => E.call f args }

/-- And with `BZ2_bzDecompress`: the environment that the function runs in. `more` is fuel for the
callees beyond what the runs need; their `Spec`s ask for much more than that. -/
def env (room : Nat) (fail : Bool := false) (more : Nat := 0) : Env :=
  let E := middle (leaves (libc room fail) more) more
  { E with call := fun
      | "BZ2_bzDecompress", args => Fn.BZ2_bzDecompress.entry E (more + 100) args
      | f, args => E.call f args }

/-- **The environment of the runs is an ordinary one**, with any fuel for the callees. -/
theorem ordinary_env (room more : Nat) : Ordinary (env room false more) where
  heap := by
    refine ⟨Placement.fresh 4096, fun f _ => ub s!"{f}: not in this C library", .inl rfl, ?_⟩
    rintro f args (rfl | rfl)
    · rcases args with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> rfl
    · rfl
  stack := rfl
  addrBase := show 4096 < 2 ^ 60 by decide
  stdio := ⟨fun _ => rfl, fun _ => rfl, libc room false, more + 10, fun _ => rfl, fun _ => rfl,
    fun _ => rfl⟩

/-! ## The runs -/

/-- `BZ2_bzReadOpen(&bzerror, stdin, 0, 0, NULL, 0)`, with a buffer of 4 bytes, all 7, after
`bzerror`. -/
def opened (F : File) : Except Stop (Ptr × Mem) :=
  (Fn.BZ2_bzReadOpen.lifted (env 0) 60 (.mem eb 0) (Model.stream 0) 0 0 .null 0).run
    (Fn.BZ2_bzReadOpen.Example.mem { stdin := F } ⟨#[7, 7, 7, 7]⟩)

/-- What a call shows its caller: the return value, `*bzerror`, and the buffer. -/
abbrev Seen := Int × Option Int × List Byte

/-- Calls of `BZ2_bzRead(&bzerror, b, buf, len)`, one for each length, on the handle `p`. -/
def calls (E : Env) (p : Ptr) : List Int → Mem → Except Stop (List Seen × Mem)
  | [], m => .ok ([], m)
  | len :: rest, m => do
    let (r, m) ← (lifted E 200 (.mem eb 0) p (.mem (eb + 1) 0)
      (Bits.ofBitVec (BitVec.ofInt 32 len))).run m
    let (seen, last) ← calls E p rest m
    pure ((r.val.toInt, (decode 32 (readBytes m[eb]!.bytes 0 4)).map BitVec.toInt,
      m[eb + 1]!.bytes.toList) :: seen, last)

/-- `BZ2_bzReadOpen`, then the calls, with `room` bytes of stack left for them. -/
def run (F : File) (lens : List Int) (room : Nat := 16) (fail : Bool := false) :
    Except Stop (List Seen × Mem) := do
  let (p, m) ← opened F
  calls (env room fail) p lens m

/-- What the calls show. -/
def seen (F : File) (lens : List Int) (fail : Bool := false) : Option (List Seen) :=
  (run F lens 16 fail).toOption.map (·.1)

/-- How the run stops, if it does. -/
def stop? (F : File) (lens : List Int) (room : Nat) : Option Stop :=
  match run F lens room with
  | .error e => some e
  | .ok _ => none

/-- What the Oracle answers to the same call. -/
def oracle (F : File) (len : Int) : Option (Int × Option Int) :=
  let o := Bzip2.Oracle.Stdio.readOpen (some { F with std := true }) 0 0 none 0 {}
  let r := Bzip2.Oracle.Stdio.read o.handle true len o.alloc
  some (r.value.size, r.code.map (·.value))

/-- The first call and the Oracle agree on the return value and the code. -/
def agrees (F : File) (len : Int) : Bool :=
  (seen F [len]).bind (·.head?.map fun s => (s.1, s.2.1)) == oracle F len

/-- The empty stream at level 1. -/
def empty : File :=
  { data := ⟨#[0x42, 0x5a, 0x68, 0x31, 0x17, 0x72, 0x45, 0x38, 0x50, 0x90, 0, 0, 0, 0]⟩ }

/-- The two bytes `"hi"`, compressed by bzip2 at level 1. -/
def hi : File :=
  { data := ⟨#[66, 90, 104, 49, 49, 65, 89, 38, 83, 89, 154, 137, 180, 34, 0, 0, 0, 1, 0, 0, 96,
      32, 0, 33, 0, 130, 177, 119, 36, 83, 133, 9, 9, 168, 155, 66, 32]⟩ }

-- The bound of `pre_first_ordinary` on the memory that `BZ2_bzReadOpen` leaves.
#guard [hi, empty].all fun F =>
  (opened F).toOption.any fun (_, m) => decide (Mem.top 4096 m m.size ≤ 2 ^ 60)

/-- `hi` with one bit of the block's CRC (byte 10 on) changed. -/
def badCrc : File := { data := hi.data.set! 10 155 }

/-- A buffer with these bytes. -/
def bytes (l : List Nat) : List Byte := l.map fun b => .val (BitVec.ofNat 8 b)

-- `BZ_STREAM_END` with the two bytes (`bzlib.c:1211-1213`), or, one byte at a time, `BZ_OK` with a
-- full buffer (`bzlib.c:1214-1215`) and then `BZ_STREAM_END`.
#guard seen hi [4] == some [(2, some 4, bytes [0x68, 0x69, 7, 7])]
#guard seen hi [1, 4] ==
  some [(1, some 0, bytes [0x68, 7, 7, 7]), (1, some 4, bytes [0x69, 7, 7, 7])]
-- After `BZ_STREAM_END`, `BZ_SEQUENCE_ERROR` (`bzlib.c:818`).
#guard (seen hi [4, 4]).bind (·.getLast?.map (·.2.1)) == some (some (-1))
#guard seen empty [4] == some [(0, some 4, bytes [7, 7, 7, 7])]
-- `BZ_UNEXPECTED_EOF` (`bzlib.c:1207-1209`), `BZ_DATA_ERROR_MAGIC` and `BZ_MEM_ERROR`
-- (`bzlib.c:1204-1205`).
#guard seen { data := ⟨#[0x42, 0x5a]⟩ } [4] == some [(0, some (-7), bytes [7, 7, 7, 7])]
#guard seen { data := ⟨#[0x42, 0x42]⟩ } [4] == some [(0, some (-5), bytes [7, 7, 7, 7])]
-- `BZ_DATA_ERROR`: a wrong block CRC, after the two bytes were written to the buffer.
#guard seen badCrc [4] == some [(0, some (-4), bytes [0x68, 0x69, 7, 7])]
#guard seen empty [4] true == some [(0, some (-3), bytes [7, 7, 7, 7])]
-- `BZ_IO_ERROR`: `fread` fails after a byte (`bzlib.c:1195-1196`); and at the head of the next
-- call (`bzlib.c:1189-1190`).
#guard seen { data := ⟨#[0x42, 0x5a]⟩, failAt := some 1 } [4, 4] ==
  some [(0, some (-6), bytes [7, 7, 7, 7]), (0, some (-6), bytes [7, 7, 7, 7])]
-- `len` 0 and a negative `len` (`bzlib.c:1175-1182`).
#guard seen hi [0, -1] ==
  some [(0, some 0, bytes [7, 7, 7, 7]), (0, some (-2), bytes [7, 7, 7, 7])]
-- The Oracle's `readOpen` and `read` give the same.
#guard [4, 2, 1, 0, -1].all (agrees hi) && agrees empty 4
#guard agrees { data := ⟨#[0x42, 0x5a]⟩ } 4 && agrees { data := ⟨#[0x42, 0x42]⟩ } 4
#guard agrees { data := ⟨#[0x42, 0x5a]⟩, failAt := some 1 } 4 && agrees badCrc 4
-- A null `bzerror` and a null handle: five blocks, and memory is not touched.
#guard ((lifted (libc 0 false) 5 .null .null .null 0).run (#[] : Mem)).toOption ==
  some (Bits.ofBitVec 0, (#[] : Mem))
-- The `bzFile` is where `malloc` put it, as `Placed` has it.
#guard (opened hi).toOption.map (fun (p, m) => match p with
  | .mem b 0 => m[b]!.addr.any fun a => decide (0 < a ∧ a + m[b]!.bytes.size < 2 ^ 64)
  | _ => false) == some true

/-! ## The stack bound is tight -/

/-- `StackRoom` for the calls of a run: with `room` bytes of stack, in the memory that
`BZ2_bzReadOpen` leaves. -/
def roomFor (F : File) (room : Nat) : Option Bool :=
  (opened F).toOption.map fun (_, m) => decide (StackRoom (env room) m 16)

-- The room is exactly 16 bytes, and with 16 less there is no room for 16.
#guard (opened hi).toOption.map (fun (_, m) => Mem.stackUse m) == some 0
#guard roomFor hi 16 == some true && roomFor hi 15 == some false && roomFor hi 0 == some false
-- With exactly 16 bytes the runs above return. With 16 bytes less the call stops with
-- `Stop.stack`, in `BZ2_decompress`.
#guard stop? hi [4] 16 == none
#guard stop? hi [4] 0 == some .stack
#guard stop? empty [4] 0 == some .stack

end Bzip2.Bridge.Fn.BZ2_bzRead.Example
