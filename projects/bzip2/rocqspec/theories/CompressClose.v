(** The Rocq copy of [Bzip2.Oracle.Stream.Compress.close]
    (oracle/Bzip2/Oracle/Stream/Compress.lean:250-253), the allocator part of
    [BZ2_bzCompressEnd] (upstream/bzlib.c:468-484).

    [compress_close a] is the Oracle function itself. The Oracle ignores its [State]
    argument, so the allocator is the only input here. The successful C path with
    all three buffers present frees arr1, arr2, ftab, and the EState in that order.
    A proof can use [alloc_give] to state each callback's allocator postcondition
    and [compress_close] to state the final one. The C proof obligations also
    cover [BZ_OK], clearing [strm->state], and the parameter checks.

    [alloc_give] copies [Alloc.give] (oracle/Bzip2/Oracle/Stream.lean:114-115).
    There is no earlier Rocq copy of that operation. Both Lean [Nat] fields use
    Rocq's binary naturals [N], with no fixed width. Subtraction saturates at zero. *)
From Stdlib Require Import NArith.

(** The Oracle allocator (Stream.lean:94-101): its live allocations and the number
    of allocations before a pending failure, if any. *)
Record alloc := mk_alloc {
  alloc_live : N;
  alloc_fail_in : option N;
}.

(** The allocator after one free. The pending allocation failure stays scheduled. *)
Definition alloc_give (a : alloc) : alloc :=
  {| alloc_live := (alloc_live a - 1)%N;
     alloc_fail_in := alloc_fail_in a |}.

(** The allocator after the four frees of [Compress.close]. *)
Definition compress_close (a : alloc) : alloc :=
  alloc_give (alloc_give (alloc_give (alloc_give a))).
