module

public import fn.mainGtU.Round
public import fn.mainGtU.First
public import fn.mainGtU.Arith
public import fn.mainGtU.Model
public import fn.mainGtU.Decomp
public import Bzip2ProofLib.Atoms.Blocksort
public import ProofLib.VDec.V2
public import ProofLib.ABI.V2
import ProofLib.IPM

/-!
# `mainGtU` (`blocksort.c:345-469`) over its AArch64 machine code, model level

`mainGtU_model` is `AbiCallOk` for the 684 bytes clang emits for the function (`.text.mainGtU`
of `blocksort.o`, 171 instructions, no relocation) with `Model.modelSpec` as contract: `x0` is
`gtRun`'s answer on the reads of `block` and `quadrant`, and `*budget` holds the budget `gtRun`
returns, mod `2 ^ 32`. `Proof.lean` shows that `gtRun` is the Oracle's `gt` and so derives the
result for `Spec.mainGtUSpec`. (The Oracle is not a Lean `module`, so it cannot be imported here.)

The blocks, in `First.lean` (0 to 11, 30, 31), here (12) and in `Round.lean` (13 to 29):

* 0 to 11 (`0x0 .. 0x114`): the twelve byte comparisons of `blocksort.c:359-406`;
* 12 (`0x118`): `add w9, w0, #0xc; add w10, w1, #0xc` (`i1++; i2++` of `blocksort.c:406`),
  `add w8, w4, #0x10` (`k = nblock + 8`, `blocksort.c:408`, kept as `w8 = k + 8`), then the loop;
* 13 to 29 (`0x124 .. 0x29c`): the loop of `blocksort.c:410-466`;
* 30 (`0x2a0`, `ret`) and 31 (`0x2a4`, `cset w0, hi; ret`): the returns.

Preconditions (`mainGtU_model`'s hypotheses): `8 ≤ n` and `n + 8 < 2 ^ 31` (`k = nblock + 8` is a
non-negative `Int32`, and the places come back below `n + 27` after each round), `a, b ≤ n + 14`,
and `block`, `quadrant` with at least `n + 34` entries each (the `BZ_N_OVERSHOOT` copies). Then
every place read is below `n + 34`.
-/

public section

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.mainGtU

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open VDec.IR VDec.Lift VDec.V2
open Bzip2ProofLib.Atoms.Blocksort Bzip2ProofLib.Decomp.mainGtU

/-- Block 12 (`0x118`): `i1++; i2++` (`blocksort.c:406`) and `k = nblock + 8` (`blocksort.c:408`),
as `x9 = i1 + 12`, `x10 = i2 + 12`, `x8 = nblock + 16 = k + 8`; then the top of the loop. -/
theorem blk12 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 a1 a2 a3 a4 a5 : BitVec 64) (a b n : Nat)
    (ha : a0.setWidth 32 = BitVec.ofNat 32 a) (hb : a1.setWidth 32 = BitVec.ofNat 32 b)
    (h4 : a4.setWidth 32 = BitVec.ofNat 32 n)
    (ha32 : a + 12 < 2 ^ 32) (hb32 : b + 12 < 2 ^ 32) (hn : n + 16 < 2 ^ 32) (P : SepProp)
    (hk : P ⊢ wpBlock onExit cfg mainGtUIR allocaBase post 13
      [.i64 (BitVec.ofNat 64 (a + 12)), .i64 (BitVec.ofNat 64 (b + 12)), .i64 a2, .i64 a3, .i64 a5,
        .i64 a4, .i64 (BitVec.ofNat 64 (n + 16))] tailPost) :
    P ⊢ wpBlock onExit cfg mainGtUIR allocaBase post 12
      [.i64 a0, .i64 a1, .i64 a4, .i64 a2, .i64 a3, .i64 a5] tailPost := by
  iStart as hP
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, ha, hb, h4, zext_add32 a 12 ha32, zext_add32 b 12 hb32,
    zext_add32 n 16 hn]
  wp_jump
  iApply (hk)
  iExact hP

/-- From the entry (block 0) to the return, for any postcondition that `gtRun`'s answer meets. -/
theorem from0 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 a1 a2 a3 a4 a5 : BitVec 64) (B : List (BitVec 8)) (Q : List (BitVec 16))
    (dqB dqQ : Dfrac) (a b n : Nat) (bud : Int)
    (ha : a0.setWidth 32 = BitVec.ofNat 32 a) (hb : a1.setWidth 32 = BitVec.ofNat 32 b)
    (h4 : a4.setWidth 32 = BitVec.ofNat 32 n)
    (hn8 : 8 ≤ n) (hn : n + 8 < 2 ^ 31) (han : a ≤ n + 14) (hbn : b ≤ n + 14)
    (hB : n + 34 ≤ B.length) (hQ : n + 34 ≤ Q.length)
    (hk : (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗
        ptsTo a5 .full (leBytes32 (BitVec.ofInt 32 (gtRun (bAt B) (qAt Q) n a b bud).2))) ⊢
      post [.i64 (boolRet (gtRun (bAt B) (qAt Q) n a b bud).1)]) :
    (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ ptsTo a5 .full (leBytes32 (BitVec.ofInt 32 bud))) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 0
        [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] tailPost := by
  apply first12 a0 a1 a2 a3 a4 a5 B dqB a b ha hb (by omega) (by omega) (by omega) (by omega) _
  · intro v hv
    rw [gtRun_some _ _ _ _ _ _ _ hv] at hk
    exact hk
  · intro hv
    rw [gtRun_none _ _ _ _ _ _ hv] at hk
    apply blk12 a0 a1 a2 a3 a4 a5 a b n ha hb h4 (by omega) (by omega) (by omega)
    have hr : n + 16 = n % 8 + 8 * (n / 8 + 1 + 1) := by omega
    rw [hr]
    exact rounds_loop a2 a3 a4 a5 B Q dqB dqQ n h4 hn8 hn hB hQ _ hk (n / 8 + 1) (a + 12) (b + 12)
      bud (by omega) (by omega) (by omega) rfl

private theorem mainGtU_fnV2Ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (B : List (BitVec 8)) (Q : List (BitVec 16)) (a b n : Nat) (bud : Int) (dqB dqQ : Dfrac)
    (hn8 : 8 ≤ n) (hn : n + 8 < 2 ^ 31) (han : a ≤ n + 14) (hbn : b ≤ n + 14)
    (hB : n + 34 ≤ B.length) (hQ : n + 34 ≤ Q.length) :
    FnV2Ok onExit (CallCfg.ofFn pl mainGtUMachCFG mainGtUHints 0 .sysv)
      (CodeAtomLoaded mainGtUAtom pl) mainGtUIR (modelSpec B Q a b n bud dqB dqQ) := by
  unfold modelSpec
  v2_start as [#hctx [%hargs [hB [hQ hbud]]]]
  obtain ⟨h0, h1, h4⟩ := hargs
  iApply (from0 a0 a1 a2 a3 a4 a5 B Q dqB dqQ a b n bud h0 h1 h4 hn8 hn han hbn hB hQ (by
    iStart as ⟨hB, hQ, hK⟩
    iFrame!))
  iFrame

/-- **`mainGtU`, as compiled by clang -O2 for AArch64, computes `gtRun`.** For every placement
of its code atom and every input with `8 ≤ nblock`, `nblock + 8 < 2 ^ 31`, `i1, i2 ≤ nblock + 14`
and at least `nblock + 34` entries in `block` and `quadrant`, a call that follows AAPCS64 returns
to `x30` with the callee-saved registers and `sp` preserved, all other memory unchanged, `block`
and `quadrant` unchanged, `x0` the C `Bool` of `gtRun`'s answer and `*budget` its budget (mod
`2 ^ 32`). `AbiCallOk` is total: the call does return. -/
theorem mainGtU_model (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (B : List (BitVec 8)) (Q : List (BitVec 16)) (a b n : Nat) (bud : Int) (dqB dqQ : Dfrac)
    (hn8 : 8 ≤ n) (hn : n + 8 < 2 ^ 31) (han : a ≤ n + 14) (hbn : b ≤ n + 14)
    (hB : n + 34 ≤ B.length) (hQ : n + 34 ≤ Q.length) :
    AbiCallOk onExit (pl.atomAddr mainGtUAtom.id) (CodeAtomLoaded mainGtUAtom pl)
      (modelSpec B Q a b n bud dqB dqQ).toAbiSpec :=
  liftFn_abiCallOk_decompiled_noRelocs mainGtUAtom mainGtUMachCFG mainGtUHints mainGtUIR
    (modelSpec B Q a b n bud dqB dqQ) Entails.rfl mainGtU_decompiled
    (mainGtU_fnV2Ok onExit pl B Q a b n bud dqB dqQ hn8 hn han hbn hB hQ)
    (hchkSpec := by dsimp only [modelSpec, CallSpec.fn6]; decide)

end Bzip2ProofLib.Fn.mainGtU

end
