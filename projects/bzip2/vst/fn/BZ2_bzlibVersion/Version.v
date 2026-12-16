(** What [BZ2_bzlibVersion] returns the address of. Its funspec (Spec.v) gives the result as
    [gv ___stringlit_6]: the global that clightgen makes of the string literal [BZ_VERSION],
    "1.0.8, 13-Jul-2019" (upstream/bzlib_private.h:39), which the function returns
    (bzlib.c:1371). These lemmas say what that global is, in [Bzip2VST.Clight.bzlib.prog], for
    a caller that reads the string (BZ2_bz__AssertH__fail prints it with fprintf's %s,
    bzlib.c:43-54):
    - [stringlit_6_in_prog_vars]: it is a global variable of the program, so VST's [main_pre]
      gives its [globvar2pred] (one for each entry of [prog_vars prog]);
    - [stringlit_6_is_BZ_VERSION]: it is a read-only, non-volatile array of
      [Zlength BZ_VERSION + 1] [char]s holding the bytes of [BZ_VERSION] and a NUL;
    - [stringlit_6_cstring]: so that [globvar2pred] gives VST's C string predicate,
      [cstring Ers BZ_VERSION] at its address. [Ers] is the share VST gives read-only globals:
      readable ([readable_Ers], veric/shares.v), with CompCert's permission [Readable], not
      [Writable] ([perm_of_Ers], veric/juicy_mem.v). *)
Require Import VST.floyd.proofauto.
Require Import Bzip2VST.Clight.bzlib_env.
From Stdlib Require Strings.String Strings.Ascii.

(** The bytes of a Rocq string, as C [char]s. *)
Definition bytes_of_string (s : String.string) : list byte :=
  map (fun c => Byte.repr (Z.of_nat (Ascii.nat_of_ascii c))) (String.list_ascii_of_string s).

(** [BZ_VERSION] (bzlib_private.h:39), without its terminating NUL. *)
Definition BZ_VERSION : list byte := bytes_of_string "1.0.8, 13-Jul-2019"%string.

Lemma stringlit_6_in_prog_vars : In (___stringlit_6, v___stringlit_6) (prog_vars prog).
Proof. apply initial_world.find_id_e. vm_compute. reflexivity. Qed.

Lemma stringlit_6_is_BZ_VERSION :
  v___stringlit_6 =
    {| gvar_info := tarray tschar (Zlength BZ_VERSION + 1);
       gvar_init := map (fun b => Init_int8 (Int.repr (Byte.unsigned b))) (BZ_VERSION ++ [Byte.zero]);
       gvar_readonly := true;
       gvar_volatile := false |}.
Proof. vm_compute. reflexivity. Qed.

(** [headptr]: the address is the start of a block, as a global's is (in a VST proof with
    [gvars gv] in [LOCAL], VST's [gvars_denote_HP], floyd/go_lower.v, gives [headptr (gv i)]
    for every global [i] of [Vprog]). VST's [globvar2pred_cstring] (floyd/globals_lemmas.v)
    does the work; what is left is to compute the bytes and the share of this global. *)
Lemma stringlit_6_cstring (gv : globals) :
  headptr (gv ___stringlit_6) ->
  globvar2pred gv (___stringlit_6, v___stringlit_6) |-- cstring Ers BZ_VERSION (gv ___stringlit_6).
Proof.
  intros H.
  assert (E : map init_data2byte (sublist 0 (Zlength (gvar_init v___stringlit_6) - 1)
                                    (gvar_init v___stringlit_6)) = BZ_VERSION)
    by (vm_compute; reflexivity).
  rewrite <- E.
  change Ers with (readonly2share (gvar_readonly v___stringlit_6)).
  apply globvar2pred_cstring; [exact H | split | ..]; vm_compute; reflexivity.
Qed.
