# The `prooflib` track: notes for agents

You prove things about libbz2's functions **as AArch64 machine code**: the bytes clang emits for
them, with Google DeepMind's code-verification engine (its trusted `Arm64` ISA semantics and its
untrusted `ProofLib` separation logic) at commit `48b00ab3053da848c7e93f90d643757b3cb93936`,
taken from our fork `autoformalize-everything/code-verification` (branch `afe`), on
Lean 4.36, the version of the bzip2 project's Oracle, Spec and
proofs. Read this file, then `README.md` (round 0: `BZ2_hbAssignCodes`, the worked example), then
the engine's own guides, in the image under `/opt/code-verification/arm64-semantics/`:

- `ProofLib/VDec/V2/README.md` (one page: the proof's shape, which bridge for which function);
- `ProofLib/VDec/V2/COOKBOOK.md` (five recipes: the workflow and callees, byte slices, loops and
  dead blocks, floating point and the hybrid `sym_*` route, V1 patterns);
- `ProofLib/IPM/README.md` (the proof-mode tactics, `ipm <verb>`: see "Moving to `d0650dd`" below);
- `ProofLib/VDec/V2/Sound.lean` (the bridges from a proof over the blocks to `AbiCallOk`);
- `ProofLib/Logic/ABI.lean` (`AbiCallOk`), `ProofLib/ABI/V2/` (`CallSpec`, `FnSpecAt`);
- `CaseStudies/Hashbrown/Proofs/V2/` (functions proved the same way, from blocks to `AbiCallOk`:
  `Len.lean`, `Insert.lean`, ...; Rust, but the route is the same), and
  `VerifiedLibraries/Musl/Proofs/` (C library functions; their contracts, e.g. `memsetUninitSpec`
  in `Interfaces.lean`, are what a callee hypothesis can match). The proofs there take two routes:
  most, `Memset.lean` among them, are ProofLib V4 (not this track's V2); `Exit.lean` and several
  other start-up and exit proofs (`ExitFini.lean`, `UnderExit.lean`, `Start.lean`, ...) run the
  `sym_*` tactics on `Reaches` (`ProofLib/SymExec`), the route `BZ2_bz__AssertH__fail`'s proof
  follows.

The engine's guides also cite `ProofLib/VDec/V2/AGENT_MEMORY.md`, which the fork does not ship.

Your task is one function `<f>` (a name from `../trial/targets.tsv`). You take it from the level
in `results/<f>.toml` as high as you can, writing only `fn/<f>/` and `results/<f>.toml`.

## Layout

| Path | What | Who writes it |
|---|---|---|
| `objects/build.sh`, `objects/SHA256SUMS` | compiles the seven objects of libbz2.a with the pinned clang 22.1.8 and flags; their pinned hashes | setup |
| `objects/<obj>.toml` | `elf2lean` configuration of each object | setup |
| `Bzip2ProofLib/Atoms/<Obj>.lean` (+ `.bin`) | generated: each function and data section of `<obj>.o` as an `AtomSep.ObjLink.CodeAtom`/`ObjDataAtom` (bytes and relocations), e.g. `Bzip2ProofLib.Atoms.Huffman.bZ2_hbAssignCodesAtom` | setup |
| `Bzip2ProofLib/StrictABI.lean` | strict call contracts and the compatibility lemmas for the old execution anchor | setup |
| `fn/<f>/decompile.toml` | `arm64-decompile` configuration of `<f>`: atom, ABI, callee signatures, dead blocks | setup; you may edit it (below) |
| `fn/<f>/Decomp.lean` | generated: `<f>`'s LowIR blocks and the kernel-checked certificate that they are the bytes (`Bzip2ProofLib.Decomp.<f>.<fn>_decompiled`); `BZ2_decompress` and `sendMTFValues` also have `Decomp/Meta.lean` and eight `Decomp/Shard<i>.lean` that build in parallel (`shards = 8`) | setup; regenerated from `decompile.toml` |
| `fn/<f>/*.lean` | your spec and proofs (modules `fn.<f>.<Name>`) | you |
| `results/<f>.toml` | the record: level, theorems, oracle, preconditions, uses, blocked, notes (`../trial/CONTRACT.md` §4) | you |
| `../oracle/` | the Lean Oracle, unchanged, built here (`lean_lib Bzip2Oracle`) with its own Lean, 4.36: `import Bzip2.Oracle.Compress.Huffman` works | nobody (read only) |
| `../upstream/` | the C sources (read only; `objects/SOURCES.sha256`) | nobody |
| `vendor/code-verification` | symlink to the engine, prebuilt and read-only in the image (`/opt/code-verification`) | `scripts/use-image-packages.sh` |

`<fn>` in theorem names is `<f>` without its `BZ2_` prefix (`hbAssignCodes`, `mainGtU`).
You may `import` your callees' modules (`fn.<callee>.*`); never edit them. A lemma that belongs
in the shared library goes in your own directory and is reported in `notes` as a follow-up.

## Commands

All from `projects/bzip2/prooflib/`, in the `afe-bzip2-prooflib` image (no network needed):

```sh
scripts/use-image-packages.sh             # once per checkout (the fleet's prepare makes the same link)
./check-task.sh <f>                       # the acceptance check; must print `check-task: <f>: ok`
lake build fn.<f>.Proof                   # build one of your modules (and what it imports)
lake lean fn/<f>/Scratch.lean             # elaborate one file (delete scratch files after);
                                          # not `lake env lean`, which cannot find ProofLib here
                                          # (two engine packages build modules under ProofLib/)
objects/build.sh                          # rebuild the objects (needed by the commands below)
llvm-objdump -d -r --no-show-raw-insn objects/build/<obj>.o --section=.text.<f>   # the code
arm64-decompile --inspect --atoms Bzip2ProofLib/Atoms/<Obj>.lean --atom <atom>   # ABI, callees
python3 scripts/prooflib.py decomp <f>    # regenerate fn/<f>/Decomp.lean after editing decompile.toml
python3 scripts/prooflib.py facts <f>     # size, blocks, relocations, callees, data, indirect calls
./verify.sh -j 4                          # check-task for every record (setup and review use it)
tests/run-checks.sh                       # after changing how objects or sources are checked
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
  spec.toAbiSpec` (or `ctx ⊢ FnSpecAt onExit (pl.atomAddr <atom>.id) spec`). Existing proofs
  with strict-only callee contracts use `StrictAbiCallOk` in the same form (see below). The `spec`'s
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
- **L3, modular**. The V2 call rules use `ctx ⊢ FnSpecAt onExit entry calleeSpec`, with
  `entry := pl.symAddr "callee"` for a symbol call or `pl.atomAddr calleeAtom.id` for a static
  callee called through `.atom`. At L1 and L2, the callee contracts are assumptions listed in
  `preconditions`. At L3 import each libbz2 callee's proof module and discharge its contract
  using its L2 theorem, or its L1 theorem if it has no Oracle function in
  `trial/oracle-map.tsv`. For a callee theorem concluding `AbiCallOk`, use
  `fnSpecAt_of_abiCallOk` when the specification matches `calleeSpec.toAbiSpec`, or the
  engine's `_c`, `_sret` or `_ofAbiSpec` variants to adapt its `AbiSpec`. For a theorem
  concluding `StrictAbiCallOk`, follow [Composing a strict callee](#composing-a-strict-callee).
  Prove the callee's preconditions at each call and list the proved callees in `uses`. C
  library callees (`memset`, `malloc`, `fprintf`, ...) stay hypotheses in `preconditions`.
- **L4, end to end**: the Oracle function of your L2 theorem has an `Oracle ⊑ Spec` theorem in
  `../proofs/` (Lean 4.36 + Mathlib). This package is on Lean 4.36 too, but it does not require
  Mathlib (and the image holds none), so `../proofs` cannot be imported here and the chain is by
  name, not one kernel check: put the `Oracle ⊑ Spec` theorem's name in `notes`.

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
  weakest precondition there). Prove the loop by induction on the iterations left using
  structural recursion or `Nat.strongRecOn` and compose with `ipm goal apply by <lemma>`.
  The engine's alternative is `wp_nat_loop Inv with measure` for a single loop.
- **Invariants tie registers to the Oracle's variables**: pointers walk (`x11 = length + j`,
  `x12 = code + 4 j`) while counters count down (`x10 = a - j`).
- **32-bit words**: an `Int32` lives in a `w` register; state values mod `2 ^ 32` on both sides
  rather than bounding them. Signed compares (`b.lt`, `b.le`) need `< 2 ^ 31` bounds:
  `AtomSep.conditionHolds_*_subPState` are `@[simp]`, then `BitVec.toInt` facts.
- **Arrays in memory**: `fn/BZ2_hbAssignCodes/Spec.lean` and `Bytes.lean` lay out `Int32[]`
  (`codeBytes`) and `UChar[]` (`lengthBytes`) and slice them (`ipm have [hSub, hBack] consuming h
  by ptsTo_slice off len`, `ptsTo_slice_ro` for read-only: `ProofLib/IPM/Memory.lean`; the
  committed proofs write the deprecated `iFocus h at off, len as [hSub hBack]` and `iFocusRo`).
  Copy what you need into your directory.
- **Structs** (`EState`, `DState`, `bz_stream`): fields are byte offsets you read off the code
  (`ldr w8, [x0, #0x6c]`) or from the DWARF layout: compile the object with `-g` into `/tmp` and
  run `elf2lean layout /tmp/<obj>.o EState`. Own the struct as one `ptsTo` and focus the fields
  you touch.
- **Read-only data** (string constants, `incs` in blocksort.o): `ObjDataAtom`s;
  `roDataAtomLoaded_realizes_bytes` and `ipm have pers hSub borrowing h by ptsTo_slice_ro_pers off
  len` (COOKBOOK recipe 2; formerly `iFocusRo #h`). `BZ2_crc32Table` and `BZ2_rNums` are
  **writable** `.data` (not `const` in the C): the spec must own them (or a fraction) like any
  memory.
- **Tactics**: `v2_start as [#hctx hpre]`, `wp_steps`, `wp_branch hbr`, `wp_jump`, `wp_call spec`,
  `wp_tail_call spec`, `wp_ret` (`ProofLib/VDec/V2/README.md`); in the proof mode `ipm frame!`,
  `ipm goal split`, `ipm have <pat> from hyp <h>`, `ipm have <pat> by <e>`
  (`ProofLib/IPM/README.md`). Round 0 needed 25 `lake build` runs for 25 instructions; budget
  accordingly.

### Composing a strict callee

`BZ2_bzRead` calls `myfeof` through its atom. Import the recorded theorem `myfeof_safe` and
supply its code, veneer and strict libc contracts from the caller's persistent context. The
example packages that theorem's `StrictWpAt` guarantee as `StrictFnSpecAt`, then obtains the
`FnSpecAt` that the V2 call rules can use in `strictMode ∗ ctx`.

```lean
module

import fn.myfeof.Proof
import ProofLib.IPM

open AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open Bzip2ProofLib Bzip2ProofLib.Atoms.Bzlib Bzip2ProofLib.Fn.myfeof

example (pl : LinkPlacement) (fileOwn : BitVec 64 → SepProp) (stdioStack : Nat)
    (ctx : SepProp) [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded myfeofAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded myfeofAtom pl)
    (hgetc : ctx ⊢
      StrictFnSpecAt (fun _ => False) (pl.symAddr "fgetc") (fgetcSpec fileOwn stdioStack))
    (hungetc : ctx ⊢
      StrictFnSpecAt (fun _ => False) (pl.symAddr "ungetc") (ungetcSpec fileOwn stdioStack)) :
    strictMode ∗ ctx ⊢
      FnSpecAt (fun _ => False) (pl.atomAddr myfeofAtom.id) (myfeofSpec fileOwn stdioStack) := by
  have hok := myfeof_safe pl fileOwn stdioStack ctx hcode hven hgetc hungetc
  have hstrict : ctx ⊢
      StrictFnSpecAt (fun _ => False) (pl.atomAddr myfeofAtom.id)
        (myfeofSpec fileOwn stdioStack) := by
    unfold StrictFnSpecAt
    ipm enter as pers hctx
    ipm update intro
    ipm intro rb, cap, pure halign, hregs, hstack, hpre
    have hcall := hok rb cap halign.1 halign.2
    simp only [CallSpec.toAbiSpec] at hcall
    ipm goal apply by hcall
    ipm frame
  exact fn_spec_at_of_strict_context hstrict
```

In the caller's block proof, borrow this contract from the persistent `strictMode ∗ ctx`
hypothesis and pass `myfeofSpec fileOwn stdioStack` to `wp_call`. Once the caller's
`AbiCallOk` proof is established under that context, use `strict_abi_call_ok_of_context`
to conclude `StrictAbiCallOk` under `ctx`.

## Pitfalls specific to this track

- **The proof is about these bytes.** Never change `objects/`, the flags, the clang version or
  `Bzip2ProofLib/Atoms/`: check-task fails, and so would every other function's proof.
- **`decompile.toml` is yours to edit**, then `python3 scripts/prooflib.py decomp <f>` and commit
  the regenerated `Decomp.lean` (check-task regenerates it and compares). Change `call_sigs`
  when a callee's signature is wrong for your proof; mark a block `unreachable_blocks` only if
  you will prove it is not reached (its weakest precondition is `False`), and say so in `notes`.
  Global callees' signatures are the C prototypes; static callees' (`atom:...`) are what clang
  emitted, which can drop unused arguments.
- **Dead blocks already marked.** The committed `BZ2_blockSort` certificate prunes block 11
  (the `verbosity >= 3` report). A proof using it needs to exclude that path, for example with
  `s->verbosity < 3`. The new engine lifts the report with `fprintf = [8, 0, 1, 0]` and the
  pruning can be removed in a function task.
- **Indirect calls** (`blr`): `strm->bzalloc`/`bzfree` in the stream API, called through function
  pointers loaded from memory. The decompiler gives them `indirect_sigs`; the proof needs a
  `FnSpecAt` at the loaded address, i.e. a precondition that the pointer points to code meeting
  an allocator spec.
- **`fprintf`/`fwrite`/`exit` on `stderr`** in the verbose and assertion paths: C library calls
  with your own specs as hypotheses. The track declares all eight GPR arguments to `fprintf`.
  Reports with a double add V0, as in `sendMTFValues`. `BZ2_bz__AssertH__fail` exits the process.

### Scalar FP, variadic calls and stack words in VDec V2

- V2 certifies single- and double-precision scalar conversions and arithmetic with
  `FPCR = 0`, including `SCVTF`/`UCVTF` from W/X and SIMD scalar operands, `FCVT` between S
  and D, and scalar `FMUL` and `FDIV`. The engine's `ProofLib/VDec/V2/README.md` lists
  the supported forms. FP16 is rejected.
- Built-in variadic targets such as `fprintf` share a signature across sites. Prepared FP
  values are passed and absent slots get undefined values. Use `variadic = true` in a
  `call_sigs` table entry for other variadic targets. Make forwarded inputs explicit in
  `args` and declare an FP count in `call_sigs` when inference misses it, for example if a
  store consumes the tracked FP write before a call. `[8, 0, 1, 0]` adds V0 after X0–X7
  and declares no results. Fixed signatures require their FP operands on every path.
- Stack-address word reads use an alloca address or `entrySp64` and truncate at the read.
  The V2 bridge supplies entry SP for `entrySp64`. The standalone pure and state-passing
  extractors reject it. A 64-bit variable shift or rotate can still fail if the shift count
  is a symbolic address outside the allocas. See the engine's `ProofLib/VDec/V2/COOKBOOK.md`
  and `tools/arm64-decompile/README.md` for the supported forms.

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

Changing the toolchain is setup work, not a function task. `sendMTFValues` and
`generateMTFValues` have L0 certificates with `48b00ab3`. Of the 64 targets, only
`bz_config_ok` is below L0, since clang folds it and emits no code atom for it.

## Moving to `d0650dd`: what became what

The track moved from google-deepmind/code-verification `72cffaef` (Lean 4.35) to `d0650dd` (Lean
4.36) from our fork (task `bzip2/toolchain/prooflib-upgrade`; `../trial/setup/prooflib.md` has the
account). Callers that relied on strict callee contracts retain those contracts through the
compatibility lemmas below. Regeneration redistributed `BZ2_decompress`'s blocks across its eight shards. For anything written against
the old engine:

- **Engine statement vocabulary.** `AbiCallOk` (`ProofLib/Logic/ABI.lean`), `FnSpecAt`
  (`ProofLib/ABI/V2/FnSpecAt.lean`), `CallSpec` and `CallSpec.toAbiSpec`, `CodeAtomLoaded`,
  `AtomVeneersLoaded`, `checkFnDecompiled` and the bridges `liftFn_abiCallOk_decompiled`,
  `_noRelocs`, `_noCallRelocs`, `_deadBlocks`, `_withMaxCalleeStack`, `_got` keep their names
  and outer signatures. `ExecAt` affects the meaning of the call contracts. `CallSpec` is
  `GenericCallSpec CallSig SepProp` (the structure is now in `ProofLib/ABI/V2/Generic.lean`, same
  fields); `Reaches`, `ptsTo`, `regsOwn`, `codeAt` and `ExecAt` are the AArch64 instances of
  generic definitions (`ProofLib/Logic/CoreGeneric.lean`, `ProofLib/Core/ModelCore.lean`);
  `FnV2Ok` is `FnV2OkWith (AllocaBaseBoundsOk fn.allocas)`, whose body is the old `FnV2Ok`'s.
- **The bridges' side conditions** default to `by decide +kernel` (were `by decide`), and
  `hchkSpec` to `by v2_chk_spec`, which also closes a `checkFnCallSpec` goal whose `stackNeed` is
  symbolic. New: `liftFn_abiCallOk_decompiled_mod16` (and `liftFn_sound_*_mod16`), from
  `FnV2OkMod16`, for a proof that needs each alloca's 16-byte alignment.
- **What `ExecAt` means.** It is now three anchors at once (`ExecAtRawCore`,
  `ProofLib/Core/ModelCore.lean:1205-1209`): the strict one, `ExecAtStrictRawCore`
  (`ModelCore.lean:1162-1169`: the old `ExecAt`'s body, in generic form), and two that also let a
  run end in out-of-memory (`ExecAtOomRawCore`, total, and `ExecAtOomPartialRawCore`, partial).
  `AbiCallOk` uses `Reaches` and `FnSpecAt` uses `WpAt` (`ProofLib/IPM/Arm64.lean:145-147`).
  Each uses `ExecAt` for both the entry and the continuation. A callee hypothesis written with
  `FnSpecAt` now needs a continuation and guarantee interpreted with the three anchors.
- **Strict contracts from `72cffaef`.** `Bzip2ProofLib/StrictABI.lean` uses `StrictWpAt` with
  `StrictExecAt` on both sides of the continuation wand. `StrictFnSpecAt` and `StrictAbiCallOk`
  use that weakest precondition with the original ABI resources, arguments and return values.
  `Bzip2ProofLib/StrictExec.lean` uses the pinned engine's `stateInterpCore_mint_strictMode`
  (`ProofLib/Core/WorldCore.lean:2073`) to mint a persistent token when interpreting the strict
  entry anchor. The token contradicts the machine premise of both OOM-tolerant anchors
  (`WorldCore.lean:2125`). This lets `fn_spec_at_of_strict` supply a current callee contract
  inside the strict proof. `strict_abi_call_ok_of_abi_call_ok` supplies the current return
  continuation using the same token and recovers the strict guarantee with the original
  precondition, stack budget and postcondition. `StrictExec.lean` uses `import all` to access the
  sealed `SepProp` representation from the pinned engine. Caller proofs import `StrictABI.lean`.
- **Using the compatibility lemmas.** For a callee in `ctx`, use
  `fn_spec_at_of_strict_context` with `ctx ⊢ StrictFnSpecAt onExit entry spec`, and apply the
  current caller proof with context `strictMode ∗ ctx`. `strict_abi_call_ok_of_context` then
  gives the original theorem over `ctx`. This is how both `hbMakeCodeLengths_refines` theorems
  use `memset`, how `myfeof_safe` uses `fgetc` and `ungetc`, and how `bz__AssertH__fail_safe`
  uses `fprintf`, `fwrite` and `exit`. `bzCompressEnd_refines` uses `fn_spec_at_of_strict` for
  the four `bzfree` contracts in `closePre` on the valid-stream path and has the same allocator
  postcondition. For a proof already established with its original precondition and current
  `AbiCallOk`, `strict_abi_call_ok` gives the strict guarantee directly.
- **The proof mode.** The `i*` tactics (`iStart`, `iDestruct`, `iFrame`, `iSplit`, `iFocus`,
  `iFocusRo`, ...) are deprecated: they still work, and warn (most of `lake build`'s warnings
  here: the committed proofs use them). The `ipm <verb>` language replaces them
  (`ProofLib/IPM/README.md`); each deprecation names its replacement
  (`ProofLib/IPM/Tactics.lean:2299-2340`), e.g. `iStart` is `ipm enter`, `iDestruct h as p` is
  `ipm have p from hyp h`, `iSplit` is `ipm goal split`, `iFrame` is `ipm frame`, `iFocus h at
  off, len as [hSub hBack]` is `ipm have [hSub, hBack] consuming h by ptsTo_slice off len`
  (`iFocusRo`: `ptsTo_slice_ro`), and `iFocusRo #h at off, len as #hSub` is `ipm have pers hSub
  borrowing h by ptsTo_slice_ro_pers off len`. Write new proofs in `ipm`.
- **Tools and packages.** `rust-obj2lean` is `elf2lean` (same options; `elf2lean layout` for
  struct layouts). The engine is layered packages (`asm-core`, `arm64`, `prooflib-core`,
  `prooflib-arm64` with `VDec`): this package requires `«prooflib-arm64»` from
  `vendor/code-verification/arm64-semantics/ProofLib/Arm64` (was `prooflib` from `.../ProofLib`);
  module names (`ProofLib.VDec.V2.Sound`, ...) are unchanged. Elaborate a single file with
  `lake lean`, not `lake env lean` (above).
- **The guides.** `ProofLib/VDec/V2/AGENT_MEMORY.md` is gone (start from `VDec/V2/README.md`).
  Not all of the Musl proofs moved. `Memset.lean`, round 0's model (`README.md`), is now a
  ProofLib V4 proof (it imports `ProofLib.Arm64.V4.Upper` and `ProofLib.Core.V4.Tactics`), as are
  most of the others: take their contracts (`Interfaces.lean`), not their tactics, and use
  Hashbrown's `Proofs/V2/` as the V2 example. `Exit.lean` still proves musl's `exit` with
  `sym_stack_alloc`, `sym_steps` and `sym_call` on `Reaches`, as do several other start-up and exit
  proofs (`ExitFini.lean`, `UnderExit.lean`, `Start.lean`, ...): it is the current example of the
  symbolic-execution route, for a function that ends in a call that does not return
  (`BZ2_bz__AssertH__fail`'s proof follows it).
