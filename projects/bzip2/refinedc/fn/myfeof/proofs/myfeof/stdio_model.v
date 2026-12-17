(* The specs that stdio.v assumes of fgetc and ungetc can be met, so myfeof's theorem is not
   vacuous: an in-memory stdio meets them, and linked with it myfeof is safe with no assumption
   about its callees left (myfeof_linked).

   Its streams hold at most one character. The FILE object is one int: the character that waits to
   be read, or EOF if there is none. Both functions take both of their branches: fgetc returns a
   character or EOF, ungetc succeeds or, when a character is waiting already, fails. *)
From refinedc.typing Require Import typing.
From bzip2rc.fn.myfeof.myfeof Require Import generated_code generated_spec generated_proof_myfeof.
From bzip2rc.fn.myfeof.myfeof Require Import stdio.
Set Default Proof Using "Type".

(* int one_fgetc(int *stream) { int c = *stream; *stream = EOF; return c; } *)
Definition impl_one_fgetc : function := {|
  f_args := [("stream", void*)];
  f_local_vars := [("c", it_layout i32)];
  f_init := "#0";
  f_code := (
    <[ "#0" :=
      "c" <-{ IntOp i32 } use{IntOp i32} (!{PtrOp} "stream") ;
      !{PtrOp} "stream" <-{ IntOp i32 } UnOp NegOp (IntOp i32) (i2v 1 i32) ;
      Return (use{IntOp i32} "c")
    ]> $∅)%E
|}.

(* int one_ungetc(int c, int *stream) { if ( *stream != EOF ) return EOF; *stream = c; return c; } *)
Definition impl_one_ungetc : function := {|
  f_args := [("c", it_layout i32); ("stream", void*)];
  f_local_vars := [];
  f_init := "#0";
  f_code := (
    <[ "#0" :=
      if{IntOp i32, None}:
        use{IntOp i32} (!{PtrOp} "stream")
          !={IntOp i32, IntOp i32, i32} UnOp NegOp (IntOp i32) (i2v 1 i32)
      then Goto "#1" else Goto "#2"
    ]> $
    <[ "#1" := Return (UnOp NegOp (IntOp i32) (i2v 1 i32)) ]> $
    <[ "#2" :=
      !{PtrOp} "stream" <-{ IntOp i32 } use{IntOp i32} "c" ;
      Return (use{IntOp i32} "c")
    ]> $∅)%E
|}.

Section model.
  Context `{!typeG Σ}.

  Local Instance one_char_stdio : stdioG Σ := {|
    open_for_input l := (∃ c : Z, ⌜c = EOF ∨ 0 ≤ c ≤ 255⌝ ∗ l ◁ₗ c @ int i32)%I
  |}.

  Lemma one_char_own (l : loc) :
    (l ◁ₗ input_stream)%I = (∃ c : Z, ⌜c = EOF ∨ 0 ≤ c ≤ 255⌝ ∗ l ◁ₗ c @ int i32)%I.
  Proof. reflexivity. Qed.

  (* RefinedC opens and closes the FILE object by these two rules. *)
  Lemma one_char_open l M T :
    (∀ c : Z, ⌜c = EOF ∨ 0 ≤ c ≤ 255⌝ -∗ l ◁ₗ c @ int i32 -∗ ‖M‖ T)
    ⊢ simplify_hyp (l ◁ₗ input_stream) M T.
  Proof. rw one_char_own. iIntros "HT (%c & % & Hl)". by iApply ("HT" with "[//] Hl"). Qed.
  Definition one_char_open_inst := [instance one_char_open with 0%N].
  Local Existing Instance one_char_open_inst.

  Lemma one_char_close l M T :
    (∃ c : Z, l ◁ₗ c @ int i32 ∗ ⌜c = EOF ∨ 0 ≤ c ≤ 255⌝ ∗ T)
    ⊢ simplify_goal M (l ◁ₗ input_stream) T.
  Proof. rw one_char_own. iIntros "(%c & Hl & % & $) !>". iExists c. by iFrame. Qed.
  Definition one_char_close_inst := [instance one_char_close with 0%N].
  Local Existing Instance one_char_close_inst.

  (* The two proofs follow the script that RefinedC generates for a function (as in
     generated_proof_myfeof.v); this is its last step, for the side conditions. *)
  Local Ltac solve_sideconds :=
    unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal;
    try solve_goal; unsolved_sidecond_hook.

  Lemma one_fgetc_ok : ⊢ typed_function impl_one_fgetc type_of_fgetc.
  Proof.
    start_function "one_fgetc" (p) => arg_stream local_c.
    prepare_parameters (p).
    split_blocks (∅ : gmap label (iProp Σ)) (@nil Prop).
    - repeat liRStep; liShow.
    Unshelve. all: solve_sideconds.
  Qed.

  Lemma one_ungetc_ok : ⊢ typed_function impl_one_ungetc type_of_ungetc.
  Proof.
    start_function "one_ungetc" ([c p]) => arg_c arg_stream.
    prepare_parameters (c p).
    split_blocks (∅ : gmap label (iProp Σ)) (@nil Prop).
    - repeat liRStep; liShow.
    Unshelve. all: solve_sideconds.
  Qed.

  (** With the two functions above in the program as fgetc and ungetc, [myfeof] meets its spec. *)
  Theorem myfeof_linked (lg lu : loc) :
    fntbl_entry lg impl_one_fgetc -∗
    fntbl_entry lu impl_one_ungetc -∗
    typed_function (impl_myfeof lg lu) type_of_myfeof.
  Proof.
    iIntros "Hg Hu". iApply (type_myfeof with "[Hg] [Hu]").
    - iExists impl_one_fgetc. iFrame. iSplit; [done|]. iApply one_fgetc_ok.
    - iExists impl_one_ungetc. iFrame. iSplit; [done|]. iApply one_ungetc_ok.
  Qed.
End model.
