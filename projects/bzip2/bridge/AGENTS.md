# The `bridge` track: notes for agents

You prove things about one function of libbz2 as our own lifter translates it from LLVM IR to
Lean. Read this file, then `RECIPES.md`, then the round-0 proof
`fn/BZ2_hbAssignCodes/Proof.lean`, before writing anything. The trial's rules are
`../trial/README.md` and `../trial/CONTRACT.md`.

## What you may touch

A task for function `<f>` writes only:
- files under `bridge/fn/<f>/`, except `Lifted.lean`;
- `bridge/results/<f>.toml`;
- `trial/bugs.toml`, only to add the entry for UB that you think a quirk should define
  ("Quirks", below).

Never edit:
- `bridge/fn/<f>/Lifted.lean`: it is generated, and `check-task.sh` regenerates it and
  compares;
- anything under `upstream/`, `bridge/tools/`, `bridge/Bzip2/`, or another function's
  directory. **A function task never adds a quirk** (`bridge/Bzip2/Bridge/Quirks.lean`), or
  changes what one defines: only a setup task does, by the user's decision. See "Quirks".

You may import a callee's modules (`import fn.<g>.Spec`), never edit them. A lemma that belongs
in the shared library (`bridge/Bzip2/Bridge/Proofs/`) goes in your own directory, and you name
it as a follow-up in the record's `notes`.

**When the toolchain cannot express something, stop.** Examples: the lifter or the semantics
gets an instruction wrong, an operation you need is missing from `Semantics.lean`, or the
check rejects a correct proof. Then:
1. set `blocked` in the results record to what is missing, with the evidence (the IR line, the
   Lean error);
2. keep the level you reached;
3. finish the task.

Do not work around the toolchain: no edits to the lifter, the semantics or the checks, no
hand-edited `Lifted.lean`, no axioms. Changing the toolchain is setup work, not a function
task.

## Layout

| Path | What it is |
|---|---|
| `bridge/fn/<f>/Lifted.lean` | `<f>` lifted (module `fn.<f>.Lifted`, namespace `Bzip2.Bridge.Fn.<f>`). Generated. |
| `bridge/fn/<f>/*.lean` | your proofs: `Proof.lean`, `Spec.lean` from L2 up, `Stack.lean` (the stack bound `<f>_stack`) and `Example.lean` (below). Same namespace. |
| `bridge/results/<f>.toml` | the results record (`trial/CONTRACT.md` §4). |
| `bridge/Bzip2/Bridge/Semantics.lean` | what the lifted code means: memory, UB, calls, fuel. Read it. |
| `bridge/Bzip2/Bridge/Quirks.lean` | the quirks: named opt-in definitions of specific UB (`cmpDeadPtr`). Read it before you state a precondition about a pointer to a dead object. |
| `bridge/Bzip2/Bridge/Link.lean` | globals' initial memory, `Libc` (`malloc`, `free`, `exit`; `mallocAt`, `extAt` for a placement). |
| `bridge/Bzip2/Bridge/Stdio.lean` | `Contract`: what is assumed of C's stdio and string functions ("A function that calls stdio"). `Stdio/Meets.lean` proves that it can be met. |
| `bridge/Bzip2/Bridge/Proofs/Layout.lean` | addresses: positional objects are laid out as the bump layout (`Env.addr_bump`); the placements `Placement.fresh`, `Placement.reuse` and `Placement.Ok`; `Placement.reuse_stackOk`: the default placement of stack objects is legal under `Placement.Room` for any heap layout. |
| `bridge/Bzip2/Bridge/Proofs/Stack.lean` | the stack: what the lifted code does to `Mem.stackUse` (`StackNeutral`, the tactic `stack_neutral`, `StackGrows`/`StackWithin` for a function with `alloca`s), `Env.CallsFit`, `alloca_legal`. |
| `bridge/Bzip2/Bridge/Proofs/Ops.lean` | the shared lemmas: one `run_` lemma per operation, `run_step_succ`, the byte views `enc8`/`enc32`. |
| `bridge/Bzip2/Bridge/Lifted/Globals.lean` | every global of libbz2 (CRC table, `BZ2_rNums`, strings), generated. |
| `bridge/Bzip2/Bridge/Lifted/Library.lean` | all 64 functions linked through an `Env` (`Library.link`), generated. |
| `bridge/tools/lift_llvm.py` | the lifter. |
| `bridge/tests/` | `Rules.lean`: a case for each rule of the semantics, the quirks and the placements included; `DeadOwner.lean`: the UB the rules found in the library (`trial/bugs.toml`), on the four functions that have it, with the quirk off and on; `run-checks.sh`: the check's rules about quirks and the stack; the differential test: the lifted library run in Lean against the C library. |
| `oracle/`, `proofs/`, `spec/` | the Lean Oracle, `Oracle ⊑ Spec` proofs, the Spec. |

## Commands

All in the image (`afe-bzip2-bridge:dev`), from `projects/bzip2`, after
`tools/use-image-packages.sh` (the fleet's `prepare` runs it).

| Command | What it does |
|---|---|
| `lake build +fn.<f>.Proof` | build your module (and what it imports) |
| `bridge/check-task.sh <f>` | the task's check: what the reviewer and the trial run. It must pass. |
| `python3 bridge/tools/lift_llvm.py <f> --check` | is `Lifted.lean` what the lifter generates? |
| `lake env lean bridge/build/scratch.lean` | try something; `bridge/build/` is not committed |
| `bridge/verify.sh` | the whole track (all records, the rules' tests, the differential test); slow, not needed for a task |

A cold build of a small function's directory takes a few seconds; `Bzip2.Proofs.*` and
Mathlib come prebuilt or are built once. `BZ2_decompress`'s `Lifted.lean` alone takes about a
minute, `sendMTFValues`'s a minute and a half.

## Reading the lifted code

`Lifted.lean` starts with the IR it was lifted from. Then, in namespace `Bzip2.Bridge.Fn.<f>`:

- `inductive Label`: one constructor per basic block, carrying the block's phi values and then
  the values live into it, in the IR's names (`%i12` is `i12`, `%.0` is `x_0`, `%arg` is `arg`).
  Past 200 blocks (`BZ2_decompress`), `Label` has one constructor per group (`.g0 l`, `.g1 l`),
  each group an inductive `Label0`, `Label1`, ...
- one `def` per block, `bbN (E : Env) ... : M (Step Label R)`: the block's instructions in a
  `do`, ending in `pure (.jump (.bbK ...))`, an `if` of two jumps, a chain of `if`s for a
  `switch`, `pure (.ret v)`, or `ub "unreachable"`;
- `step E : Label → M (Step Label R)`, the dispatch;
- `lifted (E : Env) (fuel : Nat) args : M R`: `Step.run (step E) fuel (entry label)`, under
  `frame` if the function has `alloca`s (its stack objects die when it returns);
- `entry E fuel : List Val → M Val`: the same with arguments and result as `Val`s; this is what
  `Env.call` runs for `<f>` in the linked library.

What the operations mean (`Semantics.lean`; the rules, in `README.md`, "The semantics"):
- **Values:** `iN` is `Bits N` (`i1` too): a value, a mask of its defined bits and a tag.
  `Bits.ofBitVec v`, written `↑v`, is the fully defined `Bits N` of a `BitVec N`, and Lean
  inserts it where a `Bits N` is expected, so a theorem can say `(BitVec.ofNat 32 n)` for a
  label argument or a result. Every pointer is `Ptr` (`.null`, `.mem obj off` with a byte offset,
  `.fn name`, and `.noprov` and `.invalid`, which can only be copied).
- **Memory.** An `Obj` has bytes, a kind, `live` and `writable`. A `Byte` is `.val` (defined),
  `.part` (masked), `.undef`, `.address` (a byte of a tagged address integer) or `.frag` (a pointer
  fragment). Integers are little-endian. New stack and heap objects start all `.undef`.
  Loads and stores preserve masks. An integer load rejects pointer fragments. A raw `Byte`
  can carry them unchanged from `loadByte` to `storeByte`.
- **Accesses:** `gep p [offsets]` adds byte offsets the lifter computed from the types; struct
  fields are constants, array indices `i.index * size` (`index` is UB for an undefined bit).
  `load w p align`, `store v p align`, `loadPtr`, `storePtr`, `loadByte` (an `i8` load that is
  only copied) check liveness, bounds and alignment.
- **Calls:** `E.call "g" [args]` for every library call. You never see a callee's code, only what
  you assume of `E.call "g"`. A call of an external function (`malloc`, `free`, `fprintf`, ...)
  or through a function pointer (`bzalloc`, `bzfree`: `callInd E fp args`) is `callExt E "g"
  args`, which first checks that no argument has an undefined bit and that a pointer argument is
  usable (live, valid): a theorem about such a function assumes that of its arguments (`Usable m
  p`). `E.glob "name"` is a global's address (`file.c:name` for a file's private one). `E.arb`
  gives `undef` operands their value (no bit of it is defined).

UB is `Stop.ub msg`, running out of fuel `Stop.fuel`, `exit` is `Stop.exit`.

## The statement for each level

`E`, `m` and the arguments are universally quantified; the preconditions are hypotheses. Write
each one in the record's `preconditions`, in words. Name the theorems `<f>_safe`,
`<f>_refines`, ... in namespace `Bzip2.Bridge.Fn.<f>`, and list them in `theorems`, fully
qualified. `check-task.sh` requires each theorem to mention `Bzip2.Bridge.Fn.<f>.lifted` (or
`entry`), and allows only the axioms `propext`, `Classical.choice` and `Quot.sound`.

**L0, ingested.** Done by the setup: `Lifted.lean` regenerates and builds. Record
`level = "L0"`, `theorems = []`.

**L1, safe.** No UB, and termination, under stated preconditions:

```lean
theorem <f>_safe (E : Env) (hcallees : ...) (m : Mem) (args ...) (hs : StackRoom E m X) (hpre : ...) :
    ∃ k, ∀ fuel, ∃ r m', (lifted E (fuel + k) args).run m = .ok (r, m') := ...
```

- `hcallees` says what you assume of `E.call "g"` for each function `g` it calls, external
  ones included. An assumption about a library callee should be one its own task can prove.
- A function that exits on purpose (`BZ2_bz__AssertH__fail`) states `= .error (.exit 3)`
  instead.
- The memory hypotheses say which objects the pointers point into, their sizes, `live` and
  `writable`, and what they hold, where the function reads it.

**L2, functional.** It refines the Oracle function: the result, and the memory it leaves, are
the Oracle's.
- The memory after the run is given exactly: `m.set! b { o with bytes := ... }`, or an
  equivalent description that also says what is unchanged.
- Set `oracle` to the Oracle function's full name; the statement must mention it (the round
  0's `hbAssignCodes_refines` mentions `Bzip2.Oracle.Compress.Huffman.assignCodes`).
- From L2 up, also export what a caller may assume, in `fn/<f>/Spec.lean`:

  ```lean
  /-- What a caller may assume of `E.call "<f>"`. -/
  def Spec (E : Env) (call : List Val → M Val) : Prop :=
    ∀ args m, StackRoom E m X → Pre args m → ∃ r m', (call args).run m = .ok (r, m') ∧ Post args m r m'
  ```

  with `X` the function's stack bound ("The stack"). Prove that `entry` meets it, given enough
  fuel, under your own `hcallees`.

**L3, modular.** Every hypothesis about a library callee `g` is exactly `Fn.g.Spec E (E.call "g")`,
imported from `fn/g/Spec.lean`, and nothing else about `g`.
- List those functions in `uses`.
- `check-task.sh` checks that each has a record at L2 or above, or at L1 for a callee with no
  Oracle function in `trial/oracle-map.tsv`, such as `BZ2_bz__AssertH__fail`.
- Your proof must meet `g`'s precondition at every call: this is what L3 measures.
- If `g` has no `Spec` yet, the task depends on `g`'s task: report it as the blocker, do not
  write the spec yourself.

**L4, end to end.** Chain the L2/L3 theorem with an existing `Oracle ⊑ Spec` theorem in
`proofs/` (`Bzip2.Proofs.*`), so that the statement mentions a `Bzip2.Spec` constant. For
`BZ2_hbAssignCodes` that is `Bzip2.Proofs.Huffman.Codes.assignCodes_eq_spec`. If there is no such
theorem for the Oracle function, the function stops at L3; say so in `blocked`.

## Linking specifications

`Bzip2/Bridge/Linked/<f>.lean` proves `linked_spec` for the functions listed in the README's
"Linking proofs". These theorems discharge the corresponding callee hypotheses of L3 proofs
in `Library.link base n` from a stated bound on.

Work in callee order for follow-up linking tasks.

1. Check which fields the existing `Spec` reads, including its preconditions and postconditions.
   `Linked/Basic.lean` shows that linking preserves every field except `call` at every depth.
   For an external name whose `Library.call` branch is `none`, use `callExt_link_succ` at positive
   depth. If the spec uses `E.call` directly, `call_link_eq` compares two positive depths
   (see `Linked/default_bzalloc.lean`). Check indirect targets too. A user callback outside
   the dispatcher goes to `base`, and an internal target such as `default_bzfree` goes through
   the dispatcher.
2. Take the maximum of the `entry_spec` fuel bound and the linked bounds of the callees whose
   specs it requires. Add one for dispatch. With `linked_of_entry`, the call at depth `fuel + 1`
   uses `entry (Library.link base fuel) fuel`. Use each callee's `linked_spec` at that predecessor
   depth. State external call hypotheses on `base` and carry them across with `callExt_link_succ`.
   Include 1 in the maximum when the predecessor needs to forward external calls.
3. Transport the entry specification to the successor environment using the fields checked in
   step 1. See `Linked/BZ2_bzlibVersion.lean` for a leaf and
   `Linked/BZ2_bz__AssertH__fail.lean` for a caller. Add the module and run
   `tests/linked-specs.sh`, which discovers and audits every linked theorem, then run
   `bridge/verify.sh`.

## The stack

A stack object (`alloca`) takes room from `E.stack`, and an `alloca` past it stops with
`Stop.stack` (`README.md`, "The stack"). So every statement says how much room it needs:

- **`<f>_stack`**, in `fn/<f>/Stack.lean`, for every function with a record (L1 up), listed in the
  record's `theorems` with `stack = X` (bytes). `X` is a numeral: the sum of `Mem.reserve n` over
  the `alloca E n` of `Lifted.lean` (`Mem.reserve n = 16 * (n / 16 + 1)`), plus the largest bound
  of any callee at any call site. A function with no `alloca` and no call has `X = 0`. A C name
  with `__` draws Mathlib's naming linter in a declaration name, so such a function uses a stem of
  its own (`assertHFail_stack` for `BZ2_bz__AssertH__fail`; `STEMS` in `tools/check_task.py`).

  ```lean
  theorem <f>_stack (E : Env) (m : Mem) (args : List Val) (fuel : Nat) (hs : StackRoom E m X) :
      (entry E fuel args).run m ≠ .error .stack ∧
        ∀ r m', (entry E fuel args).run m = .ok (r, m') →
          Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m'
  ```

  It has no hypothesis about the arguments or the memory: on every input, undefined behaviour
  included, and with any fuel. Copy `fn/BZ2_hbAssignCodes/Stack.lean` (no `alloca`: every block is
  `StackNeutral`, proved by `stack_neutral`) or `fn/BZ2_hbMakeCodeLengths/Stack.lean` (three
  `alloca`s in the entry block: `StackGrows`).
  If the function makes calls, add exactly one assumption to `<f>_stack` alone,
  `(hc : E.CallsFit B)`. Write `B` as a literal list of pairs, one per distinct lifted callee,
  e.g. `[("BZ2_bzlibVersion", 0), ("fprintf", 0), ("exit", 0)]`. Use the library callee's
  `stack`, zero for external functions, and one `("*", 0)` for all `callInd` targets (an
  assumption on callback code). The checker compares these names with `Lifted.lean` and
  checks the budgets and total. Use `stack_neutral_calls hc` for zero bounds, and
  `StackWithin.call` and `StackGrows.bind_within` for positive ones. See `RECIPES.md` and
  `tests/StackLink.lean` for how the callees' stack theorems compose through `Library.link`.
- **Every theorem of the record** (the ones the record lists, `Spec`'s conjuncts included) takes
  `StackRoom E m X`, once, for the function's `X`: `StackRoom E m X →` before the preconditions,
  and nothing else about the stack. Where a postcondition gives the final memory exactly, the
  stack objects the run allocated are in it, dead (`live := false`), at the addresses the placement
  gave them, `E.stackPlace` of the memory each was placed in (`after` in
  `fn/BZ2_hbMakeCodeLengths/Init.lean`): the theorem holds for every placement that meets C's
  guarantees, reuse included. Never assume anything of `E.stackPlace` but what C guarantees.
- **`Example.lean`** shows that `X` is tight. Exhibit the specified outcome with exactly
  `X` bytes free (a return, or a specified stop such as `exit(3)` for the assertion handler).
  For `X > 0` also show `Stop.stack` with 16 fewer bytes, as in
  `fn/BZ2_hbMakeCodeLengths/Example.lean`.
- `check-task.sh` checks the record's `stack`, `<f>_stack`, and the `StackRoom` of each theorem
  (`tests/run-checks.sh` tests the check).

## A function that calls stdio

Assume `Contract E L` (`Bzip2/Bridge/Stdio.lean`; `README.md`, "C's stdio") and nothing else about
the calls it covers. `fn/myfeof/Proof.lean` is the example.

1. **State it** for every `L : Lib` with `Contract E L`: the hypotheses are `L.Holds d f F m`,
   `F.closed = false`, and for each object `b` of the function's own `∀ i, ¬ L.Own m b i`. The
   conclusion has `L.Holds` of the oracle's next file, and what is unchanged. In a `Spec`, ask
   only for the clauses the function uses, spelled with `callExt` (`Callees` of `myfeof`), so that
   `linked_spec` can carry them to the base; `Contract` gives them. `Contract.congr` carries the
   whole contract to `Library.link base (n + 1)`, with `callExt_link_succ` for each name.
2. **At a call**, take the clause: `obtain ⟨m', hrun, hholds, hstep, hothers⟩ := hc.fgetc f F m ..`.
   Then `hstep.object` says that an object of yours is the same in `m'`, `hstep.apart` that it is
   still apart from the footprint, `hstep.written` what `fread` or `strcat` made of it, and
   `hstep.stack` that there is as much room (`StackRoom.of_same`). `hstep.trans` chains two calls.
3. **At a store, `alloca`, `malloc` or `free` of yours**, `hc.frame` keeps the streams, from
   `AgreeOn.write`, `AgreeOn.push` or `AgreeOn.set!`. A new object is apart by `hc.own_lt`. What
   `fopen` will answer survives new stack objects but not new heap blocks (`frame_opens`).
4. **`fp != stdin`**: `hc.std_load` for the two loads, from hypotheses `L.Std .read i m` and
   `L.Std .write o m`, and `hc.std_iff` for `File.std`.

`<f>_stack` still assumes `Env.CallsFit`: it is about every input, and the contract is not.

## Quirks

The semantics is strict: a pointer into a dead object cannot be compared, `ptrEq E`/`ptrNe E`
stop with UB (C11 6.2.4p2). A **quirk** (`bridge/Bzip2/Bridge/Quirks.lean`, `README.md`
"Quirks") is a named, opt-in definition of one such UB: a `Bool` field of `Quirks`, `false` by
default, in `E.quirks`. The one quirk is `cmpDeadPtr`: with `E.quirks.cmpDeadPtr = true`,
`ptrEq`/`ptrNe` accept a dead pointer and compare addresses (the object's address plus the
offset); everything else on a dead pointer stays UB. Read its doc string: it gives the C clause,
the definition, why it is reasonable, the libbz2 code that needs it and the `bugs.toml` entry.

**You never add a quirk.** If you meet UB that you think a quirk should define:
1. prove the strict theorem with the narrower precondition (the pointer is `Usable`, as
   `BZ2_bzCompressEnd`'s owner is), under every `E.quirks`;
2. record the UB in `trial/bugs.toml` (one entry: where, the C clause, what you ran, the
   code), if it has none;
3. propose the quirk in the record's `followups`: what it would define, the UB, the code that
   needs it. The setup task that adds it, and the theorems under it, come after.

**Stating a theorem that uses a quirk.** A theorem that does not name a quirk is about strict C
and holds for every `E.quirks`: write `E` universally quantified and never add `E.quirks =
Quirks.strict` or a quirk `= false` as a hypothesis (the check rejects it). A theorem that needs
the quirk `q` has the hypothesis `(hq : E.quirks.q = true)` and no other assumption about
quirks, one such hypothesis for each quirk it needs:

```lean
theorem <f>_<case> (E : Env) (hq : E.quirks.cmpDeadPtr = true) (m : Mem) ... : ...
```

Keep the strict theorems as they are (the narrower precondition stays); the theorems under the
quirk are extra results, in their own lemmas, in your own directory (`fn/<f>/Proof.lean` or a
module of its own). `BZ2_bzCompressEnd` is the example: `BZ2_bzCompressEnd_param_error_dead_owner`
(a dead owner at another address than the stream's: `BZ_PARAM_ERROR`, memory unchanged) and
`BZ2_bzCompressEnd_dead_owner_passes` (at the same address the check passes, and the theorem says
what the function then does: the objects it frees), with their premises in
`fn/BZ2_bzCompressEnd/CmpDeadPtr.lean`. A quirk theorem must also say what the quirk lets
through, not only the good case: where the quirk makes a check pass that the strict reading
rejects, state what the function does then.

**The record.** `theorems` lists the strict theorems first, then the ones under a quirk.
`quirks = ["cmpDeadPtr"]` lists exactly the quirks the statements of its theorems mention
(through the constant `Bzip2.Bridge.Quirks.<name>`): `check-task.sh` fails if a theorem needs one
the record does not list, if the record lists one that no theorem needs or a name that is not a
field of `Quirks`, if a theorem states a quirk in any way but `E.quirks.<name> = true`, or if a
strict theorem comes after one under a quirk. The `level` is the strict theorems' level: the
oracle, the `Bzip2.Spec` constant and the first theorem the level asks for must be in strict
theorems. A theorem under a quirk is extra, never a substitute. Describe each in `preconditions`
(the addresses it assumes) and `notes`.

**Addresses.** The address of an object is `E.addr m b`: the one its allocator recorded in it
(`Obj.addr`, from `Libc.mallocAt`, or from `alloca`: `E.stackPlace`), or else its place in the
bump layout. A dead object's
address may be a live object's: C's guarantees about addresses (nonzero, 16-aligned, no overlap,
no adjacency) are about live objects only. So state what you need of addresses as a hypothesis
on the memory (`(Ptr.mem b o).addr? E m ≠ ...`, `Ptr.addr?`), never that a new object cannot take
an old address; a theorem is about the memory it is given, so it holds for every placement.

## Recipes and pitfalls (round 0)

The full recipe is `RECIPES.md`. In short:

1. **Fix the memory shape.** Write the memory as a base with the objects the function writes
   replaced (`mk base cb oc c := base.set! cb { oc with bytes := enc32 c }`). Prove the
   specialised op lemmas once (`gep_len`, `load_len`, `gep_code`, `store_code` in the round-0
   proof), so that the loop proofs rewrite with facts that carry no side conditions.
2. **Name the loops in the Oracle's terms:** a fold over `List.range'` of the Oracle's own
   step. Reuse `Bzip2.Proofs`' step functions where they exist.
3. **One lemma per loop, head to exit, by induction on the iterations left:**
   `∃ k, ∀ fuel, (Step.run (step E) (fuel + k) (.head ...)).run m = (Step.run (step E) fuel (.exit ...)).run m'`.
   - Write `fuel + (k + 4)` as `fuel + k + 1 + 1 + 1 + 1`, one `+ 1` per block the iteration
     passes through.
   - Then `simp only [run_step_succ, step, bbN, run_bind, run_pure, <op lemmas>, <BitVec facts>, ↓reduceIte, ...]`
     steps through the iteration, and `rw [ih]` closes.
4. **BitVec facts as Nat facts:** state values as `BitVec.ofNat 32 n` with `n < 2 ^ 31`, and
   prove each comparison and overflow check once from `toInt_ofNat32`, ending in `omega`.
5. **Relate to the Oracle function** by running the folds from two starting states side by side
   when the Oracle starts from its own initial values.

Pitfalls:
- `rw [h]` with `h : ∀ c, …` instantiates once: rewrite each occurrence.
- `simp` turns `Array.set!` into `setIfInBounds`: rewrite with `getElem!_set!` (or
  `Ops.get!_set!`) first.
- `(0 : BitVec 32)` in the lifted code is not syntactically `BitVec.ofNat 32 0`: rewrite with
  `zero32` first. In a statement, write a label argument or a result that is a numeral with its
  type, `(0 : BitVec 32)`: a bare `0` where a `Bits 32` is expected is `OfNat`'s, which no
  `rw` or `simp` lemma matches.
- A value is `Bits.ofBitVec v` in every `store` and `.ok (↑v, m')`: the lemmas of `Ops.lean`
  (`run_load`, `run_store`, `run_add`, ...) are stated that way. `simp only [bits_simp, ...]`
  (the `bits_simp` attribute collects the lemmas about `and`, `or`, `signExtend`, `slt`, ... of
  `Bits.ofBitVec`) steps through a block; add `Bits.run_branch`, `Bits.run_index`,
  `Bits.run_switch`, `Bits.run_select` and `run_bind` for the branches, indices and selects.
- A load of memory the function wrote itself needs the proof that every word it reads was
  written: model an array of words as `Nat → Option Nat` (`some v`: stored; `none`: four
  undefined bytes), as `BZ2_hbMakeCodeLengths/Mem.lean` does for its three local arrays.
- A `gep` result is `.mem b (o + ds.sum)`: state it in the form you will load from, e.g.
  `.mem cb ((j : Int) * 4)`, and prove the lemma with `simp`.
- A struct field is a constant byte offset (`gep arg [51640]`); the IR in the header says which
  field. The C struct is in `upstream/bzlib_private.h`.
- Big functions: `Lifted.lean` sets `maxRecDepth` and `maxHeartbeats` where a block has more
  than 150 instructions; your proof may need the same.
