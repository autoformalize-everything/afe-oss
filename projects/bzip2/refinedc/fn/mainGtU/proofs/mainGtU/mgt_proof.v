(** The typing proof of [mainGtU] (upstream/blocksort.c:345-469).

    The spec in mainGtU.c names this lemma with [rc::manual_proof]: refinedc check then
    generates [type_mainGtU] (generated_proof_mainGtU.v) with the statement it generates from
    that spec, [⊢ typed_function impl_mainGtU type_of_mainGtU], and proves it with
    [refine mgt_type_mainGtU]. [mgt_type_mainGtU] has that statement too.

    The script is the one refinedc check generates for a loop invariant written on the
    do-while, with one more block invariant. RefinedC's frontend puts the invariant of a
    do-while at its condition ([while (k >= 0)], blocksort.c:466, block "#13" of
    generated_code.v) and enters the loop by a [goto] to the body's first block ("#14",
    blocksort.c:412-413), so without more, Lithium checks the body twice: once after the
    twelve comparisons of blocksort.c:359-406, which reach it without passing the condition,
    and once from the condition. An invariant on "#14" too makes each path end at the next
    block with an invariant: the twelve comparisons end at "#14", the body at "#13", and the
    condition at "#14" again or at [return False] (blocksort.c:468). The two invariants are
    the same but for the state they give [main_gt]: at "#13" the rest of the Oracle from the
    condition, [mgt_cond], at "#14" the rest from the body, [mgt_loop], with [k >= 0].

    The generated script with the invariant on "#13" alone took 1:22:44 in a cold check (with
    attempt 2's tactics); with the tactics of mgt_tac.v and mgt_rc.v it had not finished its
    first block, the path from the function's start through the body, after 12 minutes. This
    one takes about 6 minutes in all (results/mainGtU.toml gives the measurements). The code
    ([impl_mainGtU]) and the spec ([type_of_mainGtU]) are the generated ones, imported, not
    copied. *)
From refinedc.typing Require Import typing.
From caesium Require Import builtins_specs.
From bzip2rc.fn.mainGtU.mainGtU Require Import generated_code generated_spec mgt_rc.
Set Default Proof Using "Type".

Section proof_mainGtU.
  Context `{!typeG Σ} `{!globalG Σ}.

  Lemma mgt_type_mainGtU :
    ⊢ typed_function impl_mainGtU (type_of_mainGtU ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "mainGtU" ([[[[[[[[B Q] n] a] b] bv] blk] qd] bp]) => arg_i1 arg_i2 arg_block arg_quadrant arg_nblock arg_budget local_s2 local_s1 local_c1 local_c2 local_k.
    prepare_parameters (B Q n a b bv blk qd bp).
    split_blocks ((
      (* [while (k >= 0)] (blocksort.c:466) *)
      <[ "#13" :=
        ∃ iv : Z,
        ∃ jv : Z,
        ∃ kv : Z,
        ∃ bc : Z,
        arg_block ◁ₗ (blk @ (&own (array (u8) (B `at_type` int u8)))) ∗
        arg_quadrant ◁ₗ (qd @ (&own (array (u16) (Q `at_type` int u16)))) ∗
        arg_nblock ◁ₗ (n @ (int (u32))) ∗
        local_s2 ◁ₗ uninit (it_layout u16) ∗
        local_s1 ◁ₗ uninit (it_layout u16) ∗
        local_c1 ◁ₗ uninit (it_layout u8) ∗
        local_c2 ◁ₗ uninit (it_layout u8) ∗
        arg_i1 ◁ₗ (iv @ (int (u32))) ∗
        arg_i2 ◁ₗ (jv @ (int (u32))) ∗
        local_k ◁ₗ (kv @ (int (i32))) ∗
        arg_budget ◁ₗ (bp @ (&own (bc @ (int (i32))))) ∗
        ⌜main_gt B Q n a b bv = mgt_cond B Q n iv jv kv bc⌝ ∗
        ⌜0 ≤ iv ≤ n + 26⌝ ∗
        ⌜0 ≤ jv ≤ n + 26⌝ ∗
        ⌜min_int i32 ≤ (main_gt B Q n a b bv).2⌝ ∗
        ⌜8 ≤ n⌝ ∗
        ⌜n + 8 ≤ max_int i32⌝ ∗
        ⌜n + 34 ≤ length B⌝ ∗
        ⌜n + 34 ≤ length Q⌝
    ]> $
      (* [c1 = block[i1]; c2 = block[i2];], the body's first statement (blocksort.c:412) *)
      <[ "#14" :=
        ∃ iv : Z,
        ∃ jv : Z,
        ∃ kv : Z,
        ∃ bc : Z,
        arg_block ◁ₗ (blk @ (&own (array (u8) (B `at_type` int u8)))) ∗
        arg_quadrant ◁ₗ (qd @ (&own (array (u16) (Q `at_type` int u16)))) ∗
        arg_nblock ◁ₗ (n @ (int (u32))) ∗
        local_s2 ◁ₗ uninit (it_layout u16) ∗
        local_s1 ◁ₗ uninit (it_layout u16) ∗
        local_c1 ◁ₗ uninit (it_layout u8) ∗
        local_c2 ◁ₗ uninit (it_layout u8) ∗
        arg_i1 ◁ₗ (iv @ (int (u32))) ∗
        arg_i2 ◁ₗ (jv @ (int (u32))) ∗
        local_k ◁ₗ (kv @ (int (i32))) ∗
        arg_budget ◁ₗ (bp @ (&own (bc @ (int (i32))))) ∗
        ⌜main_gt B Q n a b bv = mgt_loop B Q n iv jv kv bc⌝ ∗
        ⌜0 ≤ kv⌝ ∗
        ⌜0 ≤ iv ≤ n + 26⌝ ∗
        ⌜0 ≤ jv ≤ n + 26⌝ ∗
        ⌜min_int i32 ≤ (main_gt B Q n a b bv).2⌝ ∗
        ⌜8 ≤ n⌝ ∗
        ⌜n + 8 ≤ max_int i32⌝ ∗
        ⌜n + 34 ≤ length B⌝ ∗
        ⌜n + 34 ≤ length Q⌝
    ]> $
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "mainGtU" "#0".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "mainGtU" "#13".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "mainGtU" "#14".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try mgt_solve.
    all: print_sidecondition_goal "mainGtU".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "mainGtU".
  Qed.
End proof_mainGtU.
