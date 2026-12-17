import unRLE_obuf_to_output_FAST.Sym

/-!
# `unRLE_obuf_to_output_FAST`: runs that finish

`Ends env n st s Q`: the run from node `n`, with slots `st`, on memory `s`, returns, and `Q`
holds of what it returns and of the memory then. A step that goes on to node `n'` reduces
`Ends n` to `Ends n'` (`Ends.of_step`); `ret` (node 68) ends it (`Ends.ret`); `Ends env 0` from
the entry state is `sem` returning (`sem_of_ends`). The loops are proved by induction with `Ends`
at their heads.

`nd n` is node `n` of `fn` (`Program.lean`), for `Fn.step_code`.
-/

namespace Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST

open LeanMLIR Bzip2LeanMLIR.CFG

/-- What the function returns: slot 61, the `Bool` as a byte. -/
abbrev Ret := HVector TyDenote.toType fn.retTys

section
variable (env : Env)

/-- The run from node `n` with slots `st` on memory `s` returns, and `Q` holds of the result
and the memory. -/
def Ends (n : Nat) (st : St) (s : GlobalState) (Q : Ret → GlobalState → Prop) : Prop :=
  ∃ k r s', (fn.runFuel env k n st : StateT GlobalState PoisonOr _) s = .value (some r, s') ∧
    Q r s'

variable {env}

/-- A step to node `n'`. -/
theorem Ends.step {n n' : Nat} {st st' : St} {s s' : GlobalState} {Q : Ret → GlobalState → Prop}
    (h : (fn.step env n st : StateT GlobalState PoisonOr _) s = .value (.inl (n', st'), s'))
    (hE : Ends env n' st' s' Q) : Ends env n st s Q := by
  obtain ⟨k, r, s'', h1, h2⟩ := hE
  refine ⟨k + 1, r, s'', ?_, h2⟩
  rw [Fn.runFuel_succ]
  simp only [EffectM.bind_eq]
  rw [h]
  exact h1

/-- A step, with the next node and state left to `simp`: the goal becomes the `Ends` of what
the step gives. -/
theorem Ends.of_step {n : Nat} {st : St} {s : GlobalState} {Q : Ret → GlobalState → Prop}
    (h : match (fn.step env n st : StateT GlobalState PoisonOr _) s with
      | .value (.inl (n', st'), s') => Ends env n' st' s' Q
      | _ => False) : Ends env n st s Q := by
  split at h
  · rename_i n' st' s' hs
    exact Ends.step hs h
  · exact h.elim

/-- The `ret` (node 68): the run returns slot 61. -/
theorem Ends.ret {st : St} {s : GlobalState} {Q : Ret → GlobalState → Prop}
    (hQ : Q (pick st [61]) s) : Ends env 68 st s Q := by
  refine ⟨1, pick st [61], s, ?_, hQ⟩
  rw [Fn.runFuel_succ]
  simp only [EffectM.bind_eq]
  rw [Fn.step_ret env fn (show fn.nodes[68]? = some .ret from rfl)]
  rfl

/-- `sem` returns what a finishing run from the entry returns. -/
theorem sem_of_ends {X : Env} {args : HVector TyDenote.toType fn.argTys} {s : GlobalState}
    {Q : Ret → GlobalState → Prop} (h : Ends X 0 (Fn.init X fn args) s Q) :
    ∃ r s', (sem X args : StateT GlobalState PoisonOr _) s = .value (r, s') ∧ Q r s' := by
  obtain ⟨k, r, s', h1, h2⟩ := h
  exact ⟨r, s', Fn.run_of_runFuel X fn args s s' k r h1, h2⟩

end

theorem pure_st {α : Type} (a : α) (s : GlobalState) :
    (pure a : StateT GlobalState PoisonOr α) s = .value (a, s) := rfl

/-! ### The nodes -/

theorem nd0 : fn.nodes[0]? = some (.code [0] [] node0) := rfl
theorem nd1 : fn.nodes[1]? = some (.code [] [] node1) := rfl
theorem nd2 : fn.nodes[2]? = some (.code [0, 35] [35] node2) := rfl
theorem nd3 : fn.nodes[3]? = some (.code [0] [] node3) := rfl
theorem nd4 : fn.nodes[4]? = some (.code [0, 62] [36] node4) := rfl
theorem nd5 : fn.nodes[5]? = some (.code [36] [] node5) := rfl
theorem nd6 : fn.nodes[6]? = some (.code [0] [] node6) := rfl
theorem nd7 : fn.nodes[7]? = some (.code [] [] node7) := rfl
theorem nd8 : fn.nodes[8]? = some (.code [0, 35] [35] node8) := rfl
theorem nd9 : fn.nodes[9]? = some (.code [0, 35] [35] node9) := rfl
theorem nd10 : fn.nodes[10]? = some (.code [0, 35] [35] node10) := rfl
theorem nd11 : fn.nodes[11]? = some (.code [0] [37] node11) := rfl
theorem nd12 : fn.nodes[12]? = some (.code [0, 63] [] node12) := rfl
theorem nd13 : fn.nodes[13]? = some (.code [0] [] node13) := rfl
theorem nd14 : fn.nodes[14]? = some (.code [0, 37] [38] node14) := rfl
theorem nd15 : fn.nodes[15]? = some (.code [38, 0] [] node15) := rfl
theorem nd16 : fn.nodes[16]? = some (.code [38, 0] [] node16) := rfl
theorem nd17 : fn.nodes[17]? = some (.code [0, 35] [35] node17) := rfl
theorem nd18 : fn.nodes[18]? = some (.code [0] [39] node18) := rfl
theorem nd19 : fn.nodes[19]? = some (.code [0, 63] [] node19) := rfl
theorem nd20 : fn.nodes[20]? = some (.code [0] [] node20) := rfl
theorem nd21 : fn.nodes[21]? = some (.code [0, 39] [40] node21) := rfl
theorem nd22 : fn.nodes[22]? = some (.code [40, 0] [] node22) := rfl
theorem nd23 : fn.nodes[23]? = some (.code [40, 0] [] node23) := rfl
theorem nd24 : fn.nodes[24]? = some (.code [0, 35] [35] node24) := rfl
theorem nd25 : fn.nodes[25]? = some (.code [0] [41] node25) := rfl
theorem nd26 : fn.nodes[26]? = some (.code [0, 63] [] node26) := rfl
theorem nd27 : fn.nodes[27]? = some (.code [0] [] node27) := rfl
theorem nd28 : fn.nodes[28]? = some (.code [0, 41] [42] node28) := rfl
theorem nd29 : fn.nodes[29]? = some (.code [42, 0] [] node29) := rfl
theorem nd30 : fn.nodes[30]? = some (.code [42, 0] [] node30) := rfl
theorem nd31 : fn.nodes[31]? = some (.code [0, 35] [35] node31) := rfl
theorem nd32 : fn.nodes[32]? = some (.code [0] [43] node32) := rfl
theorem nd33 : fn.nodes[33]? = some (.code [0, 63] [] node33) := rfl
theorem nd34 : fn.nodes[34]? = some (.code [0] [] node34) := rfl
theorem nd35 : fn.nodes[35]? = some (.code [0, 43, 35] [35] node35) := rfl
theorem nd36 : fn.nodes[36]? = some (.code [0] [] node36) := rfl
theorem nd37 : fn.nodes[37]? = some (.code [0, 63] [] node37) := rfl
theorem nd38 : fn.nodes[38]? = some (.code [0] [] node38) := rfl
theorem nd39 : fn.nodes[39]? = some (.code [0] [] node39) := rfl
theorem nd40 : fn.nodes[40]? = some (.code [0] [1, 2, 3, 4, 5, 6, 7, 8, 46, 58, 45, 44] node40) := rfl
theorem nd41 : fn.nodes[41]? = some (.code [5, 9, 2, 10, 11, 7, 12, 8, 20, 1, 21, 22, 3, 23, 4, 24, 6, 25, 26] [9, 10, 11, 12, 20, 21, 22, 23, 24, 25, 26] node41) := rfl
theorem nd42 : fn.nodes[42]? = some (.code [12, 27, 1, 28, 9, 29, 3, 30, 4, 31, 10, 32, 6, 33, 11, 34] [27, 28, 29, 30, 31, 32, 33, 34] node42) := rfl
theorem nd43 : fn.nodes[43]? = some (.code [10, 13, 1, 14, 9, 15, 3, 16, 4, 17, 6, 18, 11, 19, 12] [13, 14, 15, 16, 17, 18, 19] node43) := rfl
theorem nd44 : fn.nodes[44]? = some (.code [6, 9, 11, 62, 10, 12] [9, 10, 11, 12] node44) := rfl
theorem nd45 : fn.nodes[45]? = some (.code [19, 27, 13, 28, 14, 29, 15, 30, 16, 31, 32, 17, 33, 18, 34] [27, 28, 29, 30, 31, 32, 33, 34] node45) := rfl
theorem nd46 : fn.nodes[46]? = some (.code [17, 14, 18, 62, 19, 13, 15, 16] [20, 21, 22, 23, 24, 25, 26] node46) := rfl
theorem nd47 : fn.nodes[47]? = some (.code [44, 23, 35] [35] node47) := rfl
theorem nd48 : fn.nodes[48]? = some (.code [44, 23, 27, 20, 28, 21, 29, 22, 30, 31, 32, 24, 33, 25, 34, 26] [27, 28, 29, 30, 31, 32, 33, 34] node48) := rfl
theorem nd49 : fn.nodes[49]? = some (.code [22, 45, 20, 35] [35, 60] node49) := rfl
theorem nd50 : fn.nodes[50]? = some (.code [20, 46, 23, 22] [47, 49, 48] node50) := rfl
theorem nd51 : fn.nodes[51]? = some (.code [47, 49, 21, 48, 60, 25, 26] [13, 14, 15, 16, 17, 18, 19] node51) := rfl
theorem nd52 : fn.nodes[52]? = some (.code [44, 48, 13, 49, 14, 21, 15, 22, 16, 17, 60, 18, 25, 19, 26] [13, 14, 15, 16, 17, 18, 19] node52) := rfl
theorem nd53 : fn.nodes[53]? = some (.code [45, 49, 35] [35] node53) := rfl
theorem nd54 : fn.nodes[54]? = some (.code [49, 46, 48, 44, 1, 2, 21, 3, 22, 4, 5, 6, 60, 7, 25, 8, 26] [1, 2, 3, 4, 5, 6, 7, 8, 51, 52, 50] node54) := rfl
theorem nd55 : fn.nodes[55]? = some (.code [51, 22] [] node55) := rfl
theorem nd56 : fn.nodes[56]? = some (.code [51, 52, 21, 50, 60, 25, 26] [1, 2, 3, 4, 5, 6, 7, 8] node56) := rfl
theorem nd57 : fn.nodes[57]? = some (.code [45, 52, 35] [35] node57) := rfl
theorem nd58 : fn.nodes[58]? = some (.code [52, 46, 50, 44, 1, 2, 21, 3, 22, 4, 5, 6, 60, 7, 25, 8, 26] [1, 2, 3, 4, 5, 6, 7, 8, 54, 55, 53] node58) := rfl
theorem nd59 : fn.nodes[59]? = some (.code [54, 22] [] node59) := rfl
theorem nd60 : fn.nodes[60]? = some (.code [54, 55, 21, 53, 60, 25, 26] [1, 2, 3, 4, 5, 6, 7, 8] node60) := rfl
theorem nd61 : fn.nodes[61]? = some (.code [45, 55, 35] [35] node61) := rfl
theorem nd62 : fn.nodes[62]? = some (.code [55, 46, 53, 45, 35] [35, 56, 57, 59] node62) := rfl
theorem nd63 : fn.nodes[63]? = some (.code [56, 46, 57, 21, 59, 60, 25, 26] [1, 2, 3, 4, 5, 6, 7, 8] node63) := rfl
theorem nd64 : fn.nodes[64]? = some (.code [0, 34, 58] [] node64) := rfl
theorem nd65 : fn.nodes[65]? = some (.code [0] [] node65) := rfl
theorem nd66 : fn.nodes[66]? = some (.code [0, 33, 32, 31, 30, 29, 46, 27, 28, 34] [35] node66) := rfl
theorem nd67 : fn.nodes[67]? = some (.code [35] [61] node67) := rfl
theorem nd68 : fn.nodes[68]? = some (.ret) := rfl

/-- Run node `n`'s code on the goal `Ends env n st s Q`: unfold it, then `un_denote`. What is
left is a chain of `PoisonOr` binds for `un_run`. -/
macro "un_node" n:num : tactic => do
  let nd := Lean.mkIdent (Lean.Name.mkSimple s!"nd{n.getNat}")
  let node := Lean.mkIdent (Lean.Name.mkSimple s!"node{n.getNat}")
  `(tactic| (
    apply Ends.of_step
    rw [Fn.step_code _ fn $nd]
    simp only [pick_cons, pick_nil]
    simp only [$node:ident, op]
    un_denote))

/-- Run the loads and stores of a node's code on a memory `M c rb s0 s f` (`hM`), with
`c.Ok` (`hc`): the fields read are `f`'s, the stores are `wrB`. -/
macro "un_run" hc:term "," hM:term : tactic => `(tactic|
  simp (disch := un_disch $hc, $hM) only [PoisonOr.value_bind, ptradd_val, hvector_head_cons,
    hvector_tail_cons, getOrUB_value, write_nil, load_ps, load_add, store_add, rd_wr_same,
    rd_wr_disj, pure_st, intToPtr_enc ($hc).ez, intToPtr_enc ($hc).et, ($hM).k.strm,
    ($hM).k.ttp, ($hM).k.rnd, ($hM).k.bs, ($hM).k.nb, ($hM).ch, ($hM).len, ($hM).rn, ($hM).rp,
    ($hM).tp, ($hM).k0, ($hM).used, ($hM).crc, ($hM).next, ($hM).avail, ($hM).lo, ($hM).hi,
    BitVec.toNat_ofInt, Int.reducePow, Int.reduceMod, Int.reduceToNat])

/-- Read slots after writes: `write` is `Function.update`s. -/
macro "un_slots" : tactic => `(tactic|
  simp (config := { decide := true }) only [write_cons, write_nil, Function.update_self,
    ne_eq, not_false_eq_true, Function.update_of_ne])

end Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST
