(* The stdio environment of myfeof (bzlib.c:906-912): what its proof assumes of fgetc and ungetc.

   Both are libc's, not bzip2's. Their prototypes are in <stdio.h>, where a function's task cannot
   put annotations, so their specs are written here in Rocq: for a callee g, the proof script that
   RefinedC generates asks for the constant type_of_g. N1570 is the last public draft of C11. *)
From refinedc.typing Require Import typing.
From refinedc.typing Require Import type_options.

(** [open_for_input l]: [l] is the address of the FILE object of a stream to which the program may
    apply a byte input function now. For the C standard that is an open stream (N1570 7.21.3p4),
    open for input (7.21.7.1p2), not wide-oriented (7.21.2p5) and, if it is open for update, not
    last written to without an fflush or a file positioning call since (7.21.5.3p7).

    The predicate is abstract: [myfeof]'s theorem holds for every choice of it under which [fgetc]
    and [ungetc] meet the two specs below. [stdio_model.v] gives one choice and two functions that
    do. RefinedC models malloc in the same way (class [mallocG], theories/typing/malloc.v). *)
Class stdioG (Σ : gFunctors) := StdioG {
  open_for_input : loc → iProp Σ;
}.

Section stdio.
  Context `{!typeG Σ} `{!stdioG Σ}.

  (** The type of that FILE object. C code outside libc only passes its address on: no read, write
      or copy of a FILE is typed ([ty_has_op_type] is [False]). *)
  Program Definition input_stream : type := {|
    ty_has_op_type ot mt := False;
    ty_own β l := (if β is Own then open_for_input l else True)%I;
    ty_own_val v := True%I;
  |}.
  Solve Obligations with try done.
  Next Obligation. by iIntros (???) "_". Qed.

  (** EOF is -1 in the <stdio.h> that RefinedC compiles against (Cerberus's), as in glibc's. *)
  Definition EOF : Z := -1.

  (** int fgetc(FILE *stream) returns the next character as an unsigned char converted to an int,
      or EOF at the end of the file or on a read error (N1570 7.21.7.1p2-3). In annotations:
      [[rc::parameters("p : loc")]]
      [[rc::args("p @ &own<input_stream>")]]
      [[rc::exists("c : Z")]]
      [[rc::returns("c @ int<i32>")]]
      [[rc::ensures("{c = EOF ∨ 0 ≤ c ≤ 255}", "own p : input_stream")]] *)
  Definition type_of_fgetc :=
    fn(∀ p : loc; (p @ (&own (input_stream))); True)
      → ∃ c : Z, (c @ (int (i32))); ⌜c = EOF ∨ 0 ≤ c ≤ 255⌝ ∗ (p ◁ₗ (input_stream)).

  (** int ungetc(int c, FILE *stream) pushes c, converted to an unsigned char, back onto the
      stream, and returns it, or EOF if that fails (N1570 7.21.7.10p2-6). The standard allows any
      c; this asks for a character, so less is assumed of ungetc. Nothing is said about its result
      or about whether the pushback worked. In annotations:
      [[rc::parameters("c : Z", "p : loc")]]
      [[rc::args("c @ int<i32>", "p @ &own<input_stream>")]]
      [[rc::requires("{0 ≤ c ≤ 255}")]]
      [[rc::returns("int<i32>")]]
      [[rc::ensures("own p : input_stream")]] *)
  Definition type_of_ungetc :=
    fn(∀ (c, p) : Z * loc; (c @ (int (i32))), (p @ (&own (input_stream))); ⌜0 ≤ c ≤ 255⌝)
      → ∃ () : (), (int (i32)); (p ◁ₗ (input_stream)).
End stdio.
Global Typeclasses Opaque input_stream.
