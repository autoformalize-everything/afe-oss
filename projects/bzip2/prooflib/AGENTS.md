# The `prooflib` track: notes for agents

You prove things about libbz2's functions **as AArch64 machine code**: the bytes clang emits for
them, with Google DeepMind's code-verification engine (its trusted `Arm64` ISA semantics and its
untrusted `ProofLib` separation logic, Lean 4.35). Read this file, then `README.md` (round 0:
`BZ2_hbAssignCodes`, the worked example), then the engine's own guides, in the image under
`/opt/code-verification/arm64-semantics/`:

- `ProofLib/VDec/V2/AGENT_MEMORY.md` (one page: decision tree, tactics, sharp edges);
- `ProofLib/VDec/V2/COOKBOOK.md` (five recipes: callees, byte slices, loops, dead blocks, GOT);
- `ProofLib/VDec/V2/Sound.lean` (the bridges from a proof over the blocks to `AbiCallOk`);
- `ProofLib/Logic/ABI.lean` (`AbiCallOk`), `ProofLib/ABI/V2/` (`CallSpec`, `FnSpecAt`);
- `VerifiedLibraries/Musl/Proofs/` (C functions proved the same way: `Memset.lean`, ...).

Your task is one function `<f>` (a name from `../trial/targets.tsv`). You take it from the level
in `results/<f>.toml` as high as you can, writing only `fn/<f>/` and `results/<f>.toml`.

## Layout

| Path | What | Who writes it |
|---|---|---|
| `objects/build.sh`, `objects/SHA256SUMS` | compiles the seven objects of libbz2.a with the pinned clang 22.1.8 and flags; their pinned hashes | setup |
| `objects/<obj>.toml` | `rust-obj2lean` configuration of each object | setup |
| `Bzip2ProofLib/Atoms/<Obj>.lean` (+ `.bin`) | generated: each function and data section of `<obj>.o` as an `AtomSep.ObjLink.CodeAtom`/`ObjDataAtom` (bytes and relocations), e.g. `Bzip2ProofLib.Atoms.Huffman.bZ2_hbAssignCodesAtom` | setup |
| `fn/<f>/decompile.toml` | `arm64-decompile` configuration of `<f>`: atom, ABI, callee signatures, dead blocks | setup; you may edit it (below) |
| `fn/<f>/Decomp.lean` | generated: `<f>`'s LowIR blocks and the kernel-checked certificate that they are the bytes (`Bzip2ProofLib.Decomp.<f>.<fn>_decompiled`); for `BZ2_decompress` split into `Decomp/Meta.lean` and eight `Decomp/Shard<i>.lean` that build in parallel (`shards = 8`) | setup; regenerated from `decompile.toml` |
| `fn/<f>/*.lean` | your spec and proofs (modules `fn.<f>.<Name>`) | you |
| `results/<f>.toml` | the record: level, theorems, oracle, preconditions, uses, blocked, notes (`../trial/CONTRACT.md` §4) | you |
| `../oracle/` | the Lean Oracle, unchanged, built here with Lean 4.35 (`lean_lib Bzip2Oracle`): `import Bzip2.Oracle.Compress.Huffman` works | nobody (read only) |
| `../upstream/` | the C sources (read only; `objects/SOURCES.sha256`) | nobody |
| `vendor/code-verification` | symlink to the engine, prebuilt and read-only in the image (`/opt/code-verification`) | `scripts/use-image-packages.sh` |

`<fn>` in theorem names is `<f>` without its `BZ2_` prefix (`hbAssignCodes`, `mainGtU`).
You may `import` your callees' modules (`fn.<callee>.*`); never edit them. A lemma that belongs
in the shared library goes in your own directory and is reported in `notes` as a follow-up.

## Commands

All from `projects/bzip2/prooflib/`, in the `afe-bzip2-prooflib` image (no network needed):

```sh
scripts/use-image-packages.sh             # once per checkout (the fleet's prepare does it)
./check-task.sh <f>                       # the acceptance check; must print `check-task: <f>: ok`
lake build fn.<f>.Proof                   # build one of your modules (and what it imports)
lake env lean fn/<f>/Scratch.lean         # elaborate one file (delete scratch files after)
objects/build.sh                          # rebuild the objects (needed by the commands below)
llvm-objdump -d -r --no-show-raw-insn objects/build/<obj>.o --section=.text.<f>   # the code
arm64-decompile --inspect --atoms Bzip2ProofLib/Atoms/<Obj>.lean --atom <atom>   # ABI, callees
python3 scripts/prooflib.py decomp <f>    # regenerate fn/<f>/Decomp.lean after editing decompile.toml
python3 scripts/prooflib.py facts <f>     # size, blocks, relocations, callees, data, indirect calls
./verify.sh -j 4                          # check-task for every record (setup and review use it)
```

`check-task.sh <f>` deletes `<f>`'s build outputs and checks, in order: the record; the C
sources; that `<f>`'s object recompiles to the pinned bytes; that the atoms and `Decomp.lean`
regenerate to what is committed; that every module under `fn/<f>/` builds; no `sorry`, `admit`
or `axiom`; and that each theorem in `theorems` is declared under `fn/<f>/`, rests only on
`propext`, `Classical.choice` and `Quot.sound`, mentions `<f>`'s code atom, has the form its
level needs (below), involves `oracle` from L2, and that `uses` are at L2+ from L3 (L1+ for a callee with no Oracle
function in `trial/oracle-map.tsv`). It takes
15 to 30 s for most functions (most of it is `lake build`); `BZ2_decompress`'s blocks take
about 90 s (eight shards in parallel).

## What each level states

All statements are about the code atom of `<f>` placed anywhere (`pl : LinkPlacement`) and called
by the AAPCS64 rules. Write the spec as a ProofLib V2 `CallSpec` (`.fn1` .. `.fn8`, `.fn1_void`
..; arguments are 64-bit register values `BitVec 64`, so an `Int32` argument is the low 32 bits:
`minLen.setWidth 32 = BitVec.ofNat 32 mn`), put it in `fn/<f>/Spec.lean`, and prove the main
theorem in `fn/<f>/Proof.lean`, namespace `Bzip2ProofLib.Fn.<f>` (round 0 predates this:
`BZ2_hbAssignCodes`'s are `Bzip2ProofLib.Spec`, `.Bytes` and `.HbAssignCodes`).

- **L0, ingested** (done by setup for every function that has one): `fn/<f>/Decomp.lean`,
  theorem `Bzip2ProofLib.Decomp.<f>.<fn>_decompiled : checkFnDecompiled <atom> <fn>MachCFG
  <fn>Hints <fn>IR = true`, proved by `decide +kernel` block by block: the blocks are the bytes.
- **L1, safe**: `theorem <f>_safe ... : AbiCallOk onExit (pl.atomAddr <atom>.id) ctx
  spec.toAbiSpec` (or `ctx ⊢ FnSpecAt onExit (pl.atomAddr <atom>.id) spec`), where `spec`'s
  precondition is the stated preconditions (pure facts, `⌜...⌝`) and ownership (`ptsTo p .full
  bs`, or a fraction `dq` for read-only memory) of exactly the memory the function touches, and
  its postcondition gives that memory back, with **no claim about the values computed**: new
  contents are existential (`∃ₛ bs', ⌜bs'.length = n⌝ ∗ ptsTo p .full bs'`), read-only memory
  unchanged. `AbiCallOk` is total correctness: no fault, termination, return to `x30`, callee-
  saved registers and `sp` preserved, all other memory unchanged. That is the "safe" level.
- **L2, functional**: `theorem <f>_refines`: the same, with the postcondition stating the result
  as the Oracle's: memory and the return register hold the encoding of the Oracle function
  applied to the decoded inputs (`ptsTo code .full (codeBytes (Bzip2.Oracle.Compress.Huffman.
  assignCodes L mn mx))`). `oracle` in the record names that Oracle function; check-task checks
  the statement reaches it through your definitions. Where the C has no Oracle counterpart (the
  M8 stdio layer), L1 is the target.
- **L3, modular**: callees. A caller's proof always takes its callees as hypotheses
  `ctx ⊢ FnSpecAt onExit (pl.symAddr "callee") calleeSpec` (or `pl.atomAddr calleeAtom.id` for a
  static callee called through `.atom`); at L1 and L2 these are assumptions listed in
  `preconditions`. At L3 every libbz2 callee's hypothesis is discharged by that callee's own L2
  theorem, or its L1 theorem for a callee with no Oracle function in `trial/oracle-map.tsv` (import
  `fn.<callee>.Proof`; `fnSpecAt_of_abiCallOk_*`), so your proof meets the
  callee's preconditions at each call, and `uses` lists those callees. C library callees
  (`memset`, `malloc`, `fprintf`, ...) have no code here: they stay hypotheses with a spec you
  write, listed in `preconditions`.
- **L4, end to end**: the Oracle function of your L2 theorem has an `Oracle ⊑ Spec` theorem in
  `../proofs/` (Lean 4.36 + Mathlib). That project cannot be imported here (Lean 4.35), so the
  chain is by name, not one kernel check: put the `Oracle ⊑ Spec` theorem's name in `notes`.

Bridges from a proof over the blocks (`FnV2Ok ... <fn>IR spec`) to `AbiCallOk`
(`VDec.V2.liftFn_abiCallOk_decompiled*`, `Sound.lean`): `_noRelocs` (no relocations at all),
`_noCallRelocs` (data relocations only), the plain one for callers and tail callers (with
`atomVeneersLoaded_of_relocs`), `_deadBlocks` when blocks are lifted as unreachable, `_got`
(never needed here: the objects are not PIC).

## Recipes (round 0 and the engine's guides)

- **Start from the blocks.** Read `Decomp.lean`'s block comments (`-- Block 3 (%0=x8, %1=x2,
  ...)`): each block's parameters are the live registers. Write one lemma per loop.
- **Loops without wands** (round 0): each loop lemma takes, as an ordinary Lean hypothesis, what
  holds where the loop exits (for every value of the exit registers, the resources entail the
  weakest precondition there); prove the loop by induction on the iterations left (plain
  structural recursion or `Nat.strongRecOn`, not `termination_by` on IPM goals); compose with
  `iApply`. The engine's alternative is `wp_nat_loop Inv with measure` for a single loop.
- **Invariants tie registers to the Oracle's variables**: pointers walk (`x11 = length + j`,
  `x12 = code + 4 j`) while counters count down (`x10 = a - j`).
- **32-bit words**: an `Int32` lives in a `w` register; state values mod `2 ^ 32` on both sides
  rather than bounding them. Signed compares (`b.lt`, `b.le`) need `< 2 ^ 31` bounds:
  `AtomSep.conditionHolds_*_subPState` are `@[simp]`, then `BitVec.toInt` facts.
- **Arrays in memory**: `fn/BZ2_hbAssignCodes/Spec.lean` and `Bytes.lean` lay out `Int32[]`
  (`codeBytes`) and `UChar[]` (`lengthBytes`) and slice them (`iFocus h at off, len as [hSub
  hBack]`, `iFocusRo` for read-only). Copy what you need into your directory.
- **Structs** (`EState`, `DState`, `bz_stream`): fields are byte offsets you read off the code
  (`ldr w8, [x0, #0x6c]`) or from the DWARF layout: compile the object with `-g` into `/tmp` and
  run `rust-obj2lean layout /tmp/<obj>.o EState`. Own the struct as one `ptsTo` and focus the
  fields you touch.
- **Read-only data** (string constants, `incs` in blocksort.o): `ObjDataAtom`s;
  `roDataAtomLoaded_realizes_bytes` and `iFocusRo #h` (COOKBOOK recipe 2). `BZ2_crc32Table` and
  `BZ2_rNums` are **writable** `.data` (not `const` in the C): the spec must own them (or a
  fraction) like any memory.
- **Tactics**: `v2_start as [#hctx hpre]`, `wp_steps`, `wp_branch hbr`, `wp_jump`, `wp_call spec`,
  `wp_tail_call spec`, `wp_ret`; `iFrame!`, `iSplit`, `iDestruct ... as ...`
  (`AGENT_MEMORY.md` §3). Round 0 needed 25 `lake build` runs for 25 instructions; budget accordingly.

## Pitfalls specific to this track

- **The proof is about these bytes.** Never change `objects/`, the flags, the clang version or
  `Bzip2ProofLib/Atoms/`: check-task fails, and so would every other function's proof.
- **`decompile.toml` is yours to edit**, then `python3 scripts/prooflib.py decomp <f>` and commit
  the regenerated `Decomp.lean` (check-task regenerates it and compares). Change `call_sigs`
  when a callee's signature is wrong for your proof; mark a block `unreachable_blocks` only if
  you will prove it is not reached (its weakest precondition is `False`), and say so in `notes`.
  Global callees' signatures are the C prototypes; static callees' (`atom:...`) are what clang
  emitted, which can drop unused arguments.
- **Dead blocks already marked**: `BZ2_blockSort` block 11 (the `verbosity >= 2` report, floating
  point): its proof needs `s->verbosity < 2`.
- **Indirect calls** (`blr`): `strm->bzalloc`/`bzfree` in the stream API, called through function
  pointers loaded from memory. The decompiler gives them `indirect_sigs`; the proof needs a
  `FnSpecAt` at the loaded address, i.e. a precondition that the pointer points to code meeting
  an allocator spec.
- **`fprintf`/`fwrite`/`exit` on `stderr`** in the verbose and assertion paths: C library calls
  with your own specs as hypotheses (fprintf is variadic: its signature takes all eight argument
  registers). `BZ2_bz__AssertH__fail` does not return (`exit`).

## When the toolchain cannot do it

If the decompiler, the tactics or ProofLib cannot express or prove what the function needs (an
unsupported instruction, a lifting error, a missing rule, a tactic that cannot make progress for
a reason in the engine), **stop**:

1. set `blocked` in `results/<f>.toml` to the reason, with the evidence (the instruction and its
   offset, the error message, the goal), and keep `level` at the highest level you reached;
2. do not work around it: do not edit `vendor/`, the objects, the flags, the atoms, other
   functions' directories or the checks, and do not weaken the statement below its level's form
   to get past it;
3. make `check-task.sh <f>` pass with what you have, and finish.

Changing the toolchain is setup work, not a function task. Already blocked at L0, for these
reasons (`results/`): `sendMTFValues` (scalar floating point on its main path),
`generateMTFValues` (a 32-bit view of a stack address), `bz_config_ok` (no code: clang folds it).
