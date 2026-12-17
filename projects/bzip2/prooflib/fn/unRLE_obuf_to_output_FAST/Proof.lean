module

public import fn.unRLE_obuf_to_output_FAST.Return
public import fn.unRLE_obuf_to_output_FAST.Entry
public import fn.unRLE_obuf_to_output_FAST.RandomWalk
public import fn.unRLE_obuf_to_output_FAST.RandomMore
public import fn.unRLE_obuf_to_output_FAST.RandomWrite
public import fn.unRLE_obuf_to_output_FAST.PlainWrite
public import fn.unRLE_obuf_to_output_FAST.PlainWalk
import ProofLib.IPM

public section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Bzip2ProofLib.Fn.unRLE_obuf_to_output_FAST

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open VDec.IR VDec.Lift VDec.V2
open Bzip2ProofLib.Atoms.Bzlib Bzip2ProofLib.Decomp.unRLE_obuf_to_output_FAST

/-- Randomised blocks (bzlib.c:540-587). A trip back to block 4
passes through block 31, which consumes one byte of output space.
The number of symbols left in the transform need not be trusted. -/
theorem randomLoop (c : Context) (n : Nat) : At4 c n := by
  induction n using Nat.strongRecOn with
  | ind n b4 =>
    have b61 := step61 c
    have b66 := step66 c
    have b67 := step67 c
    have b3 := step3 c n b61 b4
    have b32 := step32 c n b3
    have b31 := step31 c n b3 b32
    have b30 := step30 c n b66 b31
    have b34 := step34 c n b30
    have b33 := step33 c n b30
    have b29 := step29 c n b30
    have b28 := step28 c n b30
    have b27 := step27 c n b28
    have b26 := step26 c n b28 b27
    have b25 := step25 c n b67 b26
    have b24 := step24 c n b25
    have b23 := step23 c n b25 b24
    have b22 := step22 c n b67 b23
    have b21 := step21 c n b34 b22
    have b20 := step20 c n b30 b21
    have b19 := step19 c n b20
    have b18 := step18 c n b20 b19
    have b17 := step17 c n b67 b18
    have b16 := step16 c n b33 b17
    have b15 := step15 c n b30 b16
    have b14 := step14 c n b15
    have b13 := step13 c n b15 b14
    have b12 := step12 c n b67 b13
    have b11 := step11 c n b29 b12
    have b10 := step10 c n b30 b11
    have b9 := step9 c n b10
    have b8 := step8 c n b10 b9
    have b7 := step7 c n b66 b8
    have b6 := step6 c n b66 b7
    have b5 := step5 c n b61 b6
    exact step4 c n b31 b5

/-- Plain blocks (bzlib.c:608-661). The outer induction starts at the
new-run check, block 44. The inner one starts at the compare in 39.
The fast single-byte path also consumes space before revisiting 44. -/
theorem plainLoop (c : Context) (n : Nat) : At36 c n ∧ At44 c n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have smaller : ∀ m < n, At44 c m := fun m lt => (ih m lt).2
    have b66 := step66 c
    have b67 := step67 c
    have b65 := step65 c b66
    have b64 := step64 c b65
    have b63 := step63 c b65 b64
    have b68 := step68 c b63
    have b69 := step69 c b63
    have b62 := step62 c b63
    have b41 := step41 c b62
    have b51 := step51 c b68
    have b43 := step43 c n smaller
    have b42 := step42 c n b68 b43
    have b39 : ∀ k, At39 c n k := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k prev => exact step39 c n k b42 (step40 c n k prev b41)
    have b38 := step38 c n b39
    have b37 := step37 c n b63 b38
    have b36 := step36 c n smaller b37
    have b60 := step60 c n b36
    have b59 := step59 c n b67 b60
    have b58 := step58 c n b67 b59
    have b57 := step57 c n b36 b58
    have b56 := step56 c n b36 b57
    have b55 := step55 c n b67 b56
    have b54 := step54 c n b36 b55
    have b53 := step53 c n b36 b54
    have b52 := step52 c n b67 b53
    have b50 := step50 c n b43 b51
    have b49 := step49 c n b50
    have b48 := step48 c n b52 b49
    have b47 := step47 c n b50 b48
    have b46 := step46 c n b67 b47
    have b45 := step45 c n b69 b46
    have b44 := step44 c n b67 b45
    exact ⟨b36, b44⟩

theorem whole (c : Context) : At0 c :=
  step0 c (step35 c (fun n => (plainLoop c n).1))
    (step1 c (step66 c) (step2 c (randomLoop c)))

abbrev config (pl : LinkPlacement) :=
  CallCfg.ofFn pl unRLE_obuf_to_output_FASTMachCFG unRLE_obuf_to_output_FASTHints 0 .sysv

theorem fnSafe (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (u : Input) :
    FnV2Ok onExit (config pl) (CodeAtomLoaded unRLE_obuf_to_output_FASTAtom pl)
      unRLE_obuf_to_output_FASTIR (safeSpec pl u) := by
  unfold safeSpec
  v2_start as [#hctx hm]
  have ok := whole ⟨a0, u, config pl, onExit, allocaBase⟩
  unfold At0 initial go done mem at ok
  dsimp only at ok
  rw [show (config pl).symAddr 0 = pl.symAddr "BZ2_rNums" from rfl,
    show (config pl).symAddr 1 = pl.symAddr "BZ2_crc32Table" from rfl] at ok
  have emptyFrame (P : SepProp) : (fun _ : List Val => P ∗ emp) = (fun _ => P) :=
    funext fun _ => sepConj_emp _
  rw [emptyFrame]
  iApply (ok)
  iFrame

/-- The FAST output routine returns without fault, for either value of
the randomisation flag and arbitrary contents of the transform. -/
theorem unRLE_obuf_to_output_FAST_safe (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (u : Input) :
    AbiCallOk onExit (pl.atomAddr unRLE_obuf_to_output_FASTAtom.id)
      (CodeAtomLoaded unRLE_obuf_to_output_FASTAtom pl) (safeSpec pl u).toAbiSpec :=
  liftFn_abiCallOk_decompiled_noCallRelocs unRLE_obuf_to_output_FASTAtom
    unRLE_obuf_to_output_FASTMachCFG unRLE_obuf_to_output_FASTHints unRLE_obuf_to_output_FASTIR
    (safeSpec pl u) Entails.rfl unRLE_obuf_to_output_FAST_decompiled (fnSafe onExit pl u)
    (hchkSpec := by dsimp only [safeSpec, CallSpec.fn1]; decide)

end Bzip2ProofLib.Fn.unRLE_obuf_to_output_FAST
