From Coq Require Import String List ZArith.
From compcert Require Import Coqlib Integers Floats AST Ctypes Cop Clight Clightdefs.
Import Clightdefs.ClightNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope clight_scope.

Module Info.
  Definition version := "3.17".
  Definition build_number := "".
  Definition build_tag := "".
  Definition build_branch := "".
  Definition arch := "x86".
  Definition model := "64".
  Definition abi := "standard".
  Definition bitsize := 64.
  Definition big_endian := false.
  Definition source_file := "huffman.c".
  Definition normalized := true.
End Info.

Definition _BZ2_bz__AssertH__fail : ident := $"BZ2_bz__AssertH__fail".
Definition _BZ2_hbAssignCodes : ident := $"BZ2_hbAssignCodes".
Definition _BZ2_hbCreateDecodeTables : ident := $"BZ2_hbCreateDecodeTables".
Definition _BZ2_hbMakeCodeLengths : ident := $"BZ2_hbMakeCodeLengths".
Definition ___builtin_ais_annot : ident := $"__builtin_ais_annot".
Definition ___builtin_annot : ident := $"__builtin_annot".
Definition ___builtin_annot_intval : ident := $"__builtin_annot_intval".
Definition ___builtin_bswap : ident := $"__builtin_bswap".
Definition ___builtin_bswap16 : ident := $"__builtin_bswap16".
Definition ___builtin_bswap32 : ident := $"__builtin_bswap32".
Definition ___builtin_bswap64 : ident := $"__builtin_bswap64".
Definition ___builtin_clz : ident := $"__builtin_clz".
Definition ___builtin_clzl : ident := $"__builtin_clzl".
Definition ___builtin_clzll : ident := $"__builtin_clzll".
Definition ___builtin_ctz : ident := $"__builtin_ctz".
Definition ___builtin_ctzl : ident := $"__builtin_ctzl".
Definition ___builtin_ctzll : ident := $"__builtin_ctzll".
Definition ___builtin_debug : ident := $"__builtin_debug".
Definition ___builtin_expect : ident := $"__builtin_expect".
Definition ___builtin_fabs : ident := $"__builtin_fabs".
Definition ___builtin_fabsf : ident := $"__builtin_fabsf".
Definition ___builtin_fmadd : ident := $"__builtin_fmadd".
Definition ___builtin_fmax : ident := $"__builtin_fmax".
Definition ___builtin_fmin : ident := $"__builtin_fmin".
Definition ___builtin_fmsub : ident := $"__builtin_fmsub".
Definition ___builtin_fnmadd : ident := $"__builtin_fnmadd".
Definition ___builtin_fnmsub : ident := $"__builtin_fnmsub".
Definition ___builtin_fsqrt : ident := $"__builtin_fsqrt".
Definition ___builtin_membar : ident := $"__builtin_membar".
Definition ___builtin_memcpy_aligned : ident := $"__builtin_memcpy_aligned".
Definition ___builtin_read16_reversed : ident := $"__builtin_read16_reversed".
Definition ___builtin_read32_reversed : ident := $"__builtin_read32_reversed".
Definition ___builtin_sel : ident := $"__builtin_sel".
Definition ___builtin_sqrt : ident := $"__builtin_sqrt".
Definition ___builtin_unreachable : ident := $"__builtin_unreachable".
Definition ___builtin_va_arg : ident := $"__builtin_va_arg".
Definition ___builtin_va_copy : ident := $"__builtin_va_copy".
Definition ___builtin_va_end : ident := $"__builtin_va_end".
Definition ___builtin_va_start : ident := $"__builtin_va_start".
Definition ___builtin_write16_reversed : ident := $"__builtin_write16_reversed".
Definition ___builtin_write32_reversed : ident := $"__builtin_write32_reversed".
Definition ___compcert_i64_dtos : ident := $"__compcert_i64_dtos".
Definition ___compcert_i64_dtou : ident := $"__compcert_i64_dtou".
Definition ___compcert_i64_sar : ident := $"__compcert_i64_sar".
Definition ___compcert_i64_sdiv : ident := $"__compcert_i64_sdiv".
Definition ___compcert_i64_shl : ident := $"__compcert_i64_shl".
Definition ___compcert_i64_shr : ident := $"__compcert_i64_shr".
Definition ___compcert_i64_smod : ident := $"__compcert_i64_smod".
Definition ___compcert_i64_smulh : ident := $"__compcert_i64_smulh".
Definition ___compcert_i64_stod : ident := $"__compcert_i64_stod".
Definition ___compcert_i64_stof : ident := $"__compcert_i64_stof".
Definition ___compcert_i64_udiv : ident := $"__compcert_i64_udiv".
Definition ___compcert_i64_umod : ident := $"__compcert_i64_umod".
Definition ___compcert_i64_umulh : ident := $"__compcert_i64_umulh".
Definition ___compcert_i64_utod : ident := $"__compcert_i64_utod".
Definition ___compcert_i64_utof : ident := $"__compcert_i64_utof".
Definition ___compcert_va_composite : ident := $"__compcert_va_composite".
Definition ___compcert_va_float64 : ident := $"__compcert_va_float64".
Definition ___compcert_va_int32 : ident := $"__compcert_va_int32".
Definition ___compcert_va_int64 : ident := $"__compcert_va_int64".
Definition _alphaSize : ident := $"alphaSize".
Definition _base : ident := $"base".
Definition _code : ident := $"code".
Definition _freq : ident := $"freq".
Definition _heap : ident := $"heap".
Definition _i : ident := $"i".
Definition _j : ident := $"j".
Definition _k : ident := $"k".
Definition _len : ident := $"len".
Definition _length : ident := $"length".
Definition _limit : ident := $"limit".
Definition _main : ident := $"main".
Definition _maxLen : ident := $"maxLen".
Definition _minLen : ident := $"minLen".
Definition _n : ident := $"n".
Definition _n1 : ident := $"n1".
Definition _n2 : ident := $"n2".
Definition _nHeap : ident := $"nHeap".
Definition _nNodes : ident := $"nNodes".
Definition _parent : ident := $"parent".
Definition _perm : ident := $"perm".
Definition _pp : ident := $"pp".
Definition _tmp : ident := $"tmp".
Definition _tmp__1 : ident := $"tmp__1".
Definition _tmp__2 : ident := $"tmp__2".
Definition _tmp__3 : ident := $"tmp__3".
Definition _tooLong : ident := $"tooLong".
Definition _vec : ident := $"vec".
Definition _weight : ident := $"weight".
Definition _yy : ident := $"yy".
Definition _yy__1 : ident := $"yy__1".
Definition _zz : ident := $"zz".
Definition _zz__1 : ident := $"zz__1".
Definition _zz__2 : ident := $"zz__2".
Definition _zz__3 : ident := $"zz__3".
Definition _t'1 : ident := 128%positive.
Definition _t'10 : ident := 137%positive.
Definition _t'11 : ident := 138%positive.
Definition _t'12 : ident := 139%positive.
Definition _t'13 : ident := 140%positive.
Definition _t'14 : ident := 141%positive.
Definition _t'15 : ident := 142%positive.
Definition _t'16 : ident := 143%positive.
Definition _t'17 : ident := 144%positive.
Definition _t'18 : ident := 145%positive.
Definition _t'19 : ident := 146%positive.
Definition _t'2 : ident := 129%positive.
Definition _t'20 : ident := 147%positive.
Definition _t'21 : ident := 148%positive.
Definition _t'22 : ident := 149%positive.
Definition _t'23 : ident := 150%positive.
Definition _t'24 : ident := 151%positive.
Definition _t'25 : ident := 152%positive.
Definition _t'26 : ident := 153%positive.
Definition _t'27 : ident := 154%positive.
Definition _t'28 : ident := 155%positive.
Definition _t'29 : ident := 156%positive.
Definition _t'3 : ident := 130%positive.
Definition _t'30 : ident := 157%positive.
Definition _t'31 : ident := 158%positive.
Definition _t'32 : ident := 159%positive.
Definition _t'33 : ident := 160%positive.
Definition _t'34 : ident := 161%positive.
Definition _t'35 : ident := 162%positive.
Definition _t'36 : ident := 163%positive.
Definition _t'37 : ident := 164%positive.
Definition _t'38 : ident := 165%positive.
Definition _t'39 : ident := 166%positive.
Definition _t'4 : ident := 131%positive.
Definition _t'40 : ident := 167%positive.
Definition _t'41 : ident := 168%positive.
Definition _t'5 : ident := 132%positive.
Definition _t'6 : ident := 133%positive.
Definition _t'7 : ident := 134%positive.
Definition _t'8 : ident := 135%positive.
Definition _t'9 : ident := 136%positive.

Definition f_BZ2_hbMakeCodeLengths := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_len, (tptr tuchar)) :: (_freq, (tptr tint)) ::
                (_alphaSize, tint) :: (_maxLen, tint) :: nil);
  fn_vars := ((_heap, (tarray tint 260)) :: (_weight, (tarray tint 516)) ::
              (_parent, (tarray tint 516)) :: nil);
  fn_temps := ((_nNodes, tint) :: (_nHeap, tint) :: (_n1, tint) ::
               (_n2, tint) :: (_i, tint) :: (_j, tint) :: (_k, tint) ::
               (_tooLong, tuchar) :: (_zz, tint) :: (_tmp, tint) ::
               (_zz__1, tint) :: (_yy, tint) :: (_tmp__1, tint) ::
               (_zz__2, tint) :: (_yy__1, tint) :: (_tmp__2, tint) ::
               (_zz__3, tint) :: (_tmp__3, tint) :: (_t'5, tint) ::
               (_t'4, tint) :: (_t'3, tint) :: (_t'2, tint) ::
               (_t'1, tint) :: (_t'41, tint) :: (_t'40, tint) ::
               (_t'39, tint) :: (_t'38, tint) :: (_t'37, tint) ::
               (_t'36, tint) :: (_t'35, tint) :: (_t'34, tint) ::
               (_t'33, tint) :: (_t'32, tint) :: (_t'31, tint) ::
               (_t'30, tint) :: (_t'29, tint) :: (_t'28, tint) ::
               (_t'27, tint) :: (_t'26, tint) :: (_t'25, tint) ::
               (_t'24, tint) :: (_t'23, tint) :: (_t'22, tint) ::
               (_t'21, tint) :: (_t'20, tint) :: (_t'19, tint) ::
               (_t'18, tint) :: (_t'17, tint) :: (_t'16, tint) ::
               (_t'15, tint) :: (_t'14, tint) :: (_t'13, tint) ::
               (_t'12, tint) :: (_t'11, tint) :: (_t'10, tint) ::
               (_t'9, tint) :: (_t'8, tint) :: (_t'7, tint) ::
               (_t'6, tint) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _i (Econst_int (Int.repr 0) tint))
    (Sloop
      (Ssequence
        (Sifthenelse (Ebinop Olt (Etempvar _i tint)
                       (Etempvar _alphaSize tint) tint)
          Sskip
          Sbreak)
        (Ssequence
          (Ssequence
            (Sset _t'40
              (Ederef
                (Ebinop Oadd (Etempvar _freq (tptr tint)) (Etempvar _i tint)
                  (tptr tint)) tint))
            (Sifthenelse (Ebinop Oeq (Etempvar _t'40 tint)
                           (Econst_int (Int.repr 0) tint) tint)
              (Sset _t'1 (Ecast (Econst_int (Int.repr 1) tint) tint))
              (Ssequence
                (Sset _t'41
                  (Ederef
                    (Ebinop Oadd (Etempvar _freq (tptr tint))
                      (Etempvar _i tint) (tptr tint)) tint))
                (Sset _t'1 (Ecast (Etempvar _t'41 tint) tint)))))
          (Sassign
            (Ederef
              (Ebinop Oadd (Evar _weight (tarray tint 516))
                (Ebinop Oadd (Etempvar _i tint)
                  (Econst_int (Int.repr 1) tint) tint) (tptr tint)) tint)
            (Ebinop Oshl (Etempvar _t'1 tint) (Econst_int (Int.repr 8) tint)
              tint))))
      (Sset _i
        (Ebinop Oadd (Etempvar _i tint) (Econst_int (Int.repr 1) tint) tint))))
  (Sloop
    (Ssequence
      Sskip
      (Ssequence
        (Sset _nNodes (Etempvar _alphaSize tint))
        (Ssequence
          (Sset _nHeap (Econst_int (Int.repr 0) tint))
          (Ssequence
            (Sassign
              (Ederef
                (Ebinop Oadd (Evar _heap (tarray tint 260))
                  (Econst_int (Int.repr 0) tint) (tptr tint)) tint)
              (Econst_int (Int.repr 0) tint))
            (Ssequence
              (Sassign
                (Ederef
                  (Ebinop Oadd (Evar _weight (tarray tint 516))
                    (Econst_int (Int.repr 0) tint) (tptr tint)) tint)
                (Econst_int (Int.repr 0) tint))
              (Ssequence
                (Sassign
                  (Ederef
                    (Ebinop Oadd (Evar _parent (tarray tint 516))
                      (Econst_int (Int.repr 0) tint) (tptr tint)) tint)
                  (Eunop Oneg (Econst_int (Int.repr 2) tint) tint))
                (Ssequence
                  (Ssequence
                    (Sset _i (Econst_int (Int.repr 1) tint))
                    (Sloop
                      (Ssequence
                        (Sifthenelse (Ebinop Ole (Etempvar _i tint)
                                       (Etempvar _alphaSize tint) tint)
                          Sskip
                          Sbreak)
                        (Ssequence
                          (Sassign
                            (Ederef
                              (Ebinop Oadd (Evar _parent (tarray tint 516))
                                (Etempvar _i tint) (tptr tint)) tint)
                            (Eunop Oneg (Econst_int (Int.repr 1) tint) tint))
                          (Ssequence
                            (Sset _nHeap
                              (Ebinop Oadd (Etempvar _nHeap tint)
                                (Econst_int (Int.repr 1) tint) tint))
                            (Ssequence
                              (Sassign
                                (Ederef
                                  (Ebinop Oadd (Evar _heap (tarray tint 260))
                                    (Etempvar _nHeap tint) (tptr tint)) tint)
                                (Etempvar _i tint))
                              (Ssequence
                                (Sset _zz (Etempvar _nHeap tint))
                                (Ssequence
                                  (Sset _tmp
                                    (Ederef
                                      (Ebinop Oadd
                                        (Evar _heap (tarray tint 260))
                                        (Etempvar _zz tint) (tptr tint))
                                      tint))
                                  (Ssequence
                                    (Sloop
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'37
                                            (Ederef
                                              (Ebinop Oadd
                                                (Evar _weight (tarray tint 516))
                                                (Etempvar _tmp tint)
                                                (tptr tint)) tint))
                                          (Ssequence
                                            (Sset _t'38
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Evar _heap (tarray tint 260))
                                                  (Ebinop Oshr
                                                    (Etempvar _zz tint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tint) (tptr tint)) tint))
                                            (Ssequence
                                              (Sset _t'39
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Evar _weight (tarray tint 516))
                                                    (Etempvar _t'38 tint)
                                                    (tptr tint)) tint))
                                              (Sifthenelse (Ebinop Olt
                                                             (Etempvar _t'37 tint)
                                                             (Etempvar _t'39 tint)
                                                             tint)
                                                Sskip
                                                Sbreak))))
                                        (Ssequence
                                          (Ssequence
                                            (Sset _t'36
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Evar _heap (tarray tint 260))
                                                  (Ebinop Oshr
                                                    (Etempvar _zz tint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tint) (tptr tint)) tint))
                                            (Sassign
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Evar _heap (tarray tint 260))
                                                  (Etempvar _zz tint)
                                                  (tptr tint)) tint)
                                              (Etempvar _t'36 tint)))
                                          (Sset _zz
                                            (Ebinop Oshr (Etempvar _zz tint)
                                              (Econst_int (Int.repr 1) tint)
                                              tint))))
                                      Sskip)
                                    (Sassign
                                      (Ederef
                                        (Ebinop Oadd
                                          (Evar _heap (tarray tint 260))
                                          (Etempvar _zz tint) (tptr tint))
                                        tint) (Etempvar _tmp tint)))))))))
                      (Sset _i
                        (Ebinop Oadd (Etempvar _i tint)
                          (Econst_int (Int.repr 1) tint) tint))))
                  (Ssequence
                    (Sifthenelse (Eunop Onotbool
                                   (Ebinop Olt (Etempvar _nHeap tint)
                                     (Ebinop Oadd
                                       (Econst_int (Int.repr 258) tint)
                                       (Econst_int (Int.repr 2) tint) tint)
                                     tint) tint)
                      (Scall None
                        (Evar _BZ2_bz__AssertH__fail (Tfunction (tint :: nil)
                                                       tvoid cc_default))
                        ((Econst_int (Int.repr 2001) tint) :: nil))
                      Sskip)
                    (Ssequence
                      (Swhile
                        (Ebinop Ogt (Etempvar _nHeap tint)
                          (Econst_int (Int.repr 1) tint) tint)
                        (Ssequence
                          (Sset _n1
                            (Ederef
                              (Ebinop Oadd (Evar _heap (tarray tint 260))
                                (Econst_int (Int.repr 1) tint) (tptr tint))
                              tint))
                          (Ssequence
                            (Ssequence
                              (Sset _t'35
                                (Ederef
                                  (Ebinop Oadd (Evar _heap (tarray tint 260))
                                    (Etempvar _nHeap tint) (tptr tint)) tint))
                              (Sassign
                                (Ederef
                                  (Ebinop Oadd (Evar _heap (tarray tint 260))
                                    (Econst_int (Int.repr 1) tint)
                                    (tptr tint)) tint) (Etempvar _t'35 tint)))
                            (Ssequence
                              (Sset _nHeap
                                (Ebinop Osub (Etempvar _nHeap tint)
                                  (Econst_int (Int.repr 1) tint) tint))
                              (Ssequence
                                (Ssequence
                                  (Sset _zz__1
                                    (Econst_int (Int.repr 1) tint))
                                  (Ssequence
                                    (Sset _tmp__1
                                      (Ederef
                                        (Ebinop Oadd
                                          (Evar _heap (tarray tint 260))
                                          (Etempvar _zz__1 tint) (tptr tint))
                                        tint))
                                    (Ssequence
                                      (Sloop
                                        (Ssequence
                                          Sskip
                                          (Ssequence
                                            (Sset _yy
                                              (Ebinop Oshl
                                                (Etempvar _zz__1 tint)
                                                (Econst_int (Int.repr 1) tint)
                                                tint))
                                            (Ssequence
                                              (Sifthenelse (Ebinop Ogt
                                                             (Etempvar _yy tint)
                                                             (Etempvar _nHeap tint)
                                                             tint)
                                                Sbreak
                                                Sskip)
                                              (Ssequence
                                                (Ssequence
                                                  (Sifthenelse (Ebinop Olt
                                                                 (Etempvar _yy tint)
                                                                 (Etempvar _nHeap tint)
                                                                 tint)
                                                    (Ssequence
                                                      (Sset _t'31
                                                        (Ederef
                                                          (Ebinop Oadd
                                                            (Evar _heap (tarray tint 260))
                                                            (Ebinop Oadd
                                                              (Etempvar _yy tint)
                                                              (Econst_int (Int.repr 1) tint)
                                                              tint)
                                                            (tptr tint))
                                                          tint))
                                                      (Ssequence
                                                        (Sset _t'32
                                                          (Ederef
                                                            (Ebinop Oadd
                                                              (Evar _weight (tarray tint 516))
                                                              (Etempvar _t'31 tint)
                                                              (tptr tint))
                                                            tint))
                                                        (Ssequence
                                                          (Sset _t'33
                                                            (Ederef
                                                              (Ebinop Oadd
                                                                (Evar _heap (tarray tint 260))
                                                                (Etempvar _yy tint)
                                                                (tptr tint))
                                                              tint))
                                                          (Ssequence
                                                            (Sset _t'34
                                                              (Ederef
                                                                (Ebinop Oadd
                                                                  (Evar _weight (tarray tint 516))
                                                                  (Etempvar _t'33 tint)
                                                                  (tptr tint))
                                                                tint))
                                                            (Sset _t'2
                                                              (Ecast
                                                                (Ebinop Olt
                                                                  (Etempvar _t'32 tint)
                                                                  (Etempvar _t'34 tint)
                                                                  tint)
                                                                tbool))))))
                                                    (Sset _t'2
                                                      (Econst_int (Int.repr 0) tint)))
                                                  (Sifthenelse (Etempvar _t'2 tint)
                                                    (Sset _yy
                                                      (Ebinop Oadd
                                                        (Etempvar _yy tint)
                                                        (Econst_int (Int.repr 1) tint)
                                                        tint))
                                                    Sskip))
                                                (Ssequence
                                                  (Ssequence
                                                    (Sset _t'28
                                                      (Ederef
                                                        (Ebinop Oadd
                                                          (Evar _weight (tarray tint 516))
                                                          (Etempvar _tmp__1 tint)
                                                          (tptr tint)) tint))
                                                    (Ssequence
                                                      (Sset _t'29
                                                        (Ederef
                                                          (Ebinop Oadd
                                                            (Evar _heap (tarray tint 260))
                                                            (Etempvar _yy tint)
                                                            (tptr tint))
                                                          tint))
                                                      (Ssequence
                                                        (Sset _t'30
                                                          (Ederef
                                                            (Ebinop Oadd
                                                              (Evar _weight (tarray tint 516))
                                                              (Etempvar _t'29 tint)
                                                              (tptr tint))
                                                            tint))
                                                        (Sifthenelse 
                                                          (Ebinop Olt
                                                            (Etempvar _t'28 tint)
                                                            (Etempvar _t'30 tint)
                                                            tint)
                                                          Sbreak
                                                          Sskip))))
                                                  (Ssequence
                                                    (Ssequence
                                                      (Sset _t'27
                                                        (Ederef
                                                          (Ebinop Oadd
                                                            (Evar _heap (tarray tint 260))
                                                            (Etempvar _yy tint)
                                                            (tptr tint))
                                                          tint))
                                                      (Sassign
                                                        (Ederef
                                                          (Ebinop Oadd
                                                            (Evar _heap (tarray tint 260))
                                                            (Etempvar _zz__1 tint)
                                                            (tptr tint))
                                                          tint)
                                                        (Etempvar _t'27 tint)))
                                                    (Sset _zz__1
                                                      (Etempvar _yy tint))))))))
                                        Sskip)
                                      (Sassign
                                        (Ederef
                                          (Ebinop Oadd
                                            (Evar _heap (tarray tint 260))
                                            (Etempvar _zz__1 tint)
                                            (tptr tint)) tint)
                                        (Etempvar _tmp__1 tint)))))
                                (Ssequence
                                  (Sset _n2
                                    (Ederef
                                      (Ebinop Oadd
                                        (Evar _heap (tarray tint 260))
                                        (Econst_int (Int.repr 1) tint)
                                        (tptr tint)) tint))
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'26
                                        (Ederef
                                          (Ebinop Oadd
                                            (Evar _heap (tarray tint 260))
                                            (Etempvar _nHeap tint)
                                            (tptr tint)) tint))
                                      (Sassign
                                        (Ederef
                                          (Ebinop Oadd
                                            (Evar _heap (tarray tint 260))
                                            (Econst_int (Int.repr 1) tint)
                                            (tptr tint)) tint)
                                        (Etempvar _t'26 tint)))
                                    (Ssequence
                                      (Sset _nHeap
                                        (Ebinop Osub (Etempvar _nHeap tint)
                                          (Econst_int (Int.repr 1) tint)
                                          tint))
                                      (Ssequence
                                        (Ssequence
                                          (Sset _zz__2
                                            (Econst_int (Int.repr 1) tint))
                                          (Ssequence
                                            (Sset _tmp__2
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Evar _heap (tarray tint 260))
                                                  (Etempvar _zz__2 tint)
                                                  (tptr tint)) tint))
                                            (Ssequence
                                              (Sloop
                                                (Ssequence
                                                  Sskip
                                                  (Ssequence
                                                    (Sset _yy__1
                                                      (Ebinop Oshl
                                                        (Etempvar _zz__2 tint)
                                                        (Econst_int (Int.repr 1) tint)
                                                        tint))
                                                    (Ssequence
                                                      (Sifthenelse (Ebinop Ogt
                                                                    (Etempvar _yy__1 tint)
                                                                    (Etempvar _nHeap tint)
                                                                    tint)
                                                        Sbreak
                                                        Sskip)
                                                      (Ssequence
                                                        (Ssequence
                                                          (Sifthenelse 
                                                            (Ebinop Olt
                                                              (Etempvar _yy__1 tint)
                                                              (Etempvar _nHeap tint)
                                                              tint)
                                                            (Ssequence
                                                              (Sset _t'22
                                                                (Ederef
                                                                  (Ebinop Oadd
                                                                    (Evar _heap (tarray tint 260))
                                                                    (Ebinop Oadd
                                                                    (Etempvar _yy__1 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (tptr tint))
                                                                  tint))
                                                              (Ssequence
                                                                (Sset _t'23
                                                                  (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _weight (tarray tint 516))
                                                                    (Etempvar _t'22 tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                (Ssequence
                                                                  (Sset _t'24
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _heap (tarray tint 260))
                                                                    (Etempvar _yy__1 tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                  (Ssequence
                                                                    (Sset _t'25
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _weight (tarray tint 516))
                                                                    (Etempvar _t'24 tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                    (Sset _t'3
                                                                    (Ecast
                                                                    (Ebinop Olt
                                                                    (Etempvar _t'23 tint)
                                                                    (Etempvar _t'25 tint)
                                                                    tint)
                                                                    tbool))))))
                                                            (Sset _t'3
                                                              (Econst_int (Int.repr 0) tint)))
                                                          (Sifthenelse (Etempvar _t'3 tint)
                                                            (Sset _yy__1
                                                              (Ebinop Oadd
                                                                (Etempvar _yy__1 tint)
                                                                (Econst_int (Int.repr 1) tint)
                                                                tint))
                                                            Sskip))
                                                        (Ssequence
                                                          (Ssequence
                                                            (Sset _t'19
                                                              (Ederef
                                                                (Ebinop Oadd
                                                                  (Evar _weight (tarray tint 516))
                                                                  (Etempvar _tmp__2 tint)
                                                                  (tptr tint))
                                                                tint))
                                                            (Ssequence
                                                              (Sset _t'20
                                                                (Ederef
                                                                  (Ebinop Oadd
                                                                    (Evar _heap (tarray tint 260))
                                                                    (Etempvar _yy__1 tint)
                                                                    (tptr tint))
                                                                  tint))
                                                              (Ssequence
                                                                (Sset _t'21
                                                                  (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _weight (tarray tint 516))
                                                                    (Etempvar _t'20 tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                (Sifthenelse 
                                                                  (Ebinop Olt
                                                                    (Etempvar _t'19 tint)
                                                                    (Etempvar _t'21 tint)
                                                                    tint)
                                                                  Sbreak
                                                                  Sskip))))
                                                          (Ssequence
                                                            (Ssequence
                                                              (Sset _t'18
                                                                (Ederef
                                                                  (Ebinop Oadd
                                                                    (Evar _heap (tarray tint 260))
                                                                    (Etempvar _yy__1 tint)
                                                                    (tptr tint))
                                                                  tint))
                                                              (Sassign
                                                                (Ederef
                                                                  (Ebinop Oadd
                                                                    (Evar _heap (tarray tint 260))
                                                                    (Etempvar _zz__2 tint)
                                                                    (tptr tint))
                                                                  tint)
                                                                (Etempvar _t'18 tint)))
                                                            (Sset _zz__2
                                                              (Etempvar _yy__1 tint))))))))
                                                Sskip)
                                              (Sassign
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Evar _heap (tarray tint 260))
                                                    (Etempvar _zz__2 tint)
                                                    (tptr tint)) tint)
                                                (Etempvar _tmp__2 tint)))))
                                        (Ssequence
                                          (Sset _nNodes
                                            (Ebinop Oadd
                                              (Etempvar _nNodes tint)
                                              (Econst_int (Int.repr 1) tint)
                                              tint))
                                          (Ssequence
                                            (Ssequence
                                              (Ssequence
                                                (Sset _t'4
                                                  (Ecast
                                                    (Etempvar _nNodes tint)
                                                    tint))
                                                (Sassign
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Evar _parent (tarray tint 516))
                                                      (Etempvar _n2 tint)
                                                      (tptr tint)) tint)
                                                  (Etempvar _t'4 tint)))
                                              (Sassign
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Evar _parent (tarray tint 516))
                                                    (Etempvar _n1 tint)
                                                    (tptr tint)) tint)
                                                (Etempvar _t'4 tint)))
                                            (Ssequence
                                              (Ssequence
                                                (Ssequence
                                                  (Sset _t'14
                                                    (Ederef
                                                      (Ebinop Oadd
                                                        (Evar _weight (tarray tint 516))
                                                        (Etempvar _n1 tint)
                                                        (tptr tint)) tint))
                                                  (Ssequence
                                                    (Sset _t'15
                                                      (Ederef
                                                        (Ebinop Oadd
                                                          (Evar _weight (tarray tint 516))
                                                          (Etempvar _n2 tint)
                                                          (tptr tint)) tint))
                                                    (Sifthenelse (Ebinop Ogt
                                                                   (Ebinop Oand
                                                                    (Etempvar _t'14 tint)
                                                                    (Econst_int (Int.repr 255) tint)
                                                                    tint)
                                                                   (Ebinop Oand
                                                                    (Etempvar _t'15 tint)
                                                                    (Econst_int (Int.repr 255) tint)
                                                                    tint)
                                                                   tint)
                                                      (Ssequence
                                                        (Sset _t'17
                                                          (Ederef
                                                            (Ebinop Oadd
                                                              (Evar _weight (tarray tint 516))
                                                              (Etempvar _n1 tint)
                                                              (tptr tint))
                                                            tint))
                                                        (Sset _t'5
                                                          (Ecast
                                                            (Ebinop Oand
                                                              (Etempvar _t'17 tint)
                                                              (Econst_int (Int.repr 255) tint)
                                                              tint) tint)))
                                                      (Ssequence
                                                        (Sset _t'16
                                                          (Ederef
                                                            (Ebinop Oadd
                                                              (Evar _weight (tarray tint 516))
                                                              (Etempvar _n2 tint)
                                                              (tptr tint))
                                                            tint))
                                                        (Sset _t'5
                                                          (Ecast
                                                            (Ebinop Oand
                                                              (Etempvar _t'16 tint)
                                                              (Econst_int (Int.repr 255) tint)
                                                              tint) tint))))))
                                                (Ssequence
                                                  (Sset _t'12
                                                    (Ederef
                                                      (Ebinop Oadd
                                                        (Evar _weight (tarray tint 516))
                                                        (Etempvar _n1 tint)
                                                        (tptr tint)) tint))
                                                  (Ssequence
                                                    (Sset _t'13
                                                      (Ederef
                                                        (Ebinop Oadd
                                                          (Evar _weight (tarray tint 516))
                                                          (Etempvar _n2 tint)
                                                          (tptr tint)) tint))
                                                    (Sassign
                                                      (Ederef
                                                        (Ebinop Oadd
                                                          (Evar _weight (tarray tint 516))
                                                          (Etempvar _nNodes tint)
                                                          (tptr tint)) tint)
                                                      (Ebinop Oor
                                                        (Ebinop Oadd
                                                          (Ebinop Oand
                                                            (Etempvar _t'12 tint)
                                                            (Econst_int (Int.repr (-256)) tuint)
                                                            tuint)
                                                          (Ebinop Oand
                                                            (Etempvar _t'13 tint)
                                                            (Econst_int (Int.repr (-256)) tuint)
                                                            tuint) tuint)
                                                        (Ebinop Oadd
                                                          (Econst_int (Int.repr 1) tint)
                                                          (Etempvar _t'5 tint)
                                                          tint) tuint)))))
                                              (Ssequence
                                                (Sassign
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Evar _parent (tarray tint 516))
                                                      (Etempvar _nNodes tint)
                                                      (tptr tint)) tint)
                                                  (Eunop Oneg
                                                    (Econst_int (Int.repr 1) tint)
                                                    tint))
                                                (Ssequence
                                                  (Sset _nHeap
                                                    (Ebinop Oadd
                                                      (Etempvar _nHeap tint)
                                                      (Econst_int (Int.repr 1) tint)
                                                      tint))
                                                  (Ssequence
                                                    (Sassign
                                                      (Ederef
                                                        (Ebinop Oadd
                                                          (Evar _heap (tarray tint 260))
                                                          (Etempvar _nHeap tint)
                                                          (tptr tint)) tint)
                                                      (Etempvar _nNodes tint))
                                                    (Ssequence
                                                      (Sset _zz__3
                                                        (Etempvar _nHeap tint))
                                                      (Ssequence
                                                        (Sset _tmp__3
                                                          (Ederef
                                                            (Ebinop Oadd
                                                              (Evar _heap (tarray tint 260))
                                                              (Etempvar _zz__3 tint)
                                                              (tptr tint))
                                                            tint))
                                                        (Ssequence
                                                          (Sloop
                                                            (Ssequence
                                                              (Ssequence
                                                                (Sset _t'9
                                                                  (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _weight (tarray tint 516))
                                                                    (Etempvar _tmp__3 tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                (Ssequence
                                                                  (Sset _t'10
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _heap (tarray tint 260))
                                                                    (Ebinop Oshr
                                                                    (Etempvar _zz__3 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                  (Ssequence
                                                                    (Sset _t'11
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _weight (tarray tint 516))
                                                                    (Etempvar _t'10 tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _t'9 tint)
                                                                    (Etempvar _t'11 tint)
                                                                    tint)
                                                                    Sskip
                                                                    Sbreak))))
                                                              (Ssequence
                                                                (Ssequence
                                                                  (Sset _t'8
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _heap (tarray tint 260))
                                                                    (Ebinop Oshr
                                                                    (Etempvar _zz__3 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                  (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _heap (tarray tint 260))
                                                                    (Etempvar _zz__3 tint)
                                                                    (tptr tint))
                                                                    tint)
                                                                    (Etempvar _t'8 tint)))
                                                                (Sset _zz__3
                                                                  (Ebinop Oshr
                                                                    (Etempvar _zz__3 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint))))
                                                            Sskip)
                                                          (Sassign
                                                            (Ederef
                                                              (Ebinop Oadd
                                                                (Evar _heap (tarray tint 260))
                                                                (Etempvar _zz__3 tint)
                                                                (tptr tint))
                                                              tint)
                                                            (Etempvar _tmp__3 tint))))))))))))))))))))
                      (Ssequence
                        (Sifthenelse (Eunop Onotbool
                                       (Ebinop Olt (Etempvar _nNodes tint)
                                         (Ebinop Omul
                                           (Econst_int (Int.repr 258) tint)
                                           (Econst_int (Int.repr 2) tint)
                                           tint) tint) tint)
                          (Scall None
                            (Evar _BZ2_bz__AssertH__fail (Tfunction
                                                           (tint :: nil)
                                                           tvoid cc_default))
                            ((Econst_int (Int.repr 2002) tint) :: nil))
                          Sskip)
                        (Ssequence
                          (Sset _tooLong
                            (Ecast
                              (Ecast (Econst_int (Int.repr 0) tint) tuchar)
                              tuchar))
                          (Ssequence
                            (Ssequence
                              (Sset _i (Econst_int (Int.repr 1) tint))
                              (Sloop
                                (Ssequence
                                  (Sifthenelse (Ebinop Ole (Etempvar _i tint)
                                                 (Etempvar _alphaSize tint)
                                                 tint)
                                    Sskip
                                    Sbreak)
                                  (Ssequence
                                    (Sset _j (Econst_int (Int.repr 0) tint))
                                    (Ssequence
                                      (Sset _k (Etempvar _i tint))
                                      (Ssequence
                                        (Sloop
                                          (Ssequence
                                            (Ssequence
                                              (Sset _t'7
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Evar _parent (tarray tint 516))
                                                    (Etempvar _k tint)
                                                    (tptr tint)) tint))
                                              (Sifthenelse (Ebinop Oge
                                                             (Etempvar _t'7 tint)
                                                             (Econst_int (Int.repr 0) tint)
                                                             tint)
                                                Sskip
                                                Sbreak))
                                            (Ssequence
                                              (Sset _k
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Evar _parent (tarray tint 516))
                                                    (Etempvar _k tint)
                                                    (tptr tint)) tint))
                                              (Sset _j
                                                (Ebinop Oadd
                                                  (Etempvar _j tint)
                                                  (Econst_int (Int.repr 1) tint)
                                                  tint))))
                                          Sskip)
                                        (Ssequence
                                          (Sassign
                                            (Ederef
                                              (Ebinop Oadd
                                                (Etempvar _len (tptr tuchar))
                                                (Ebinop Osub
                                                  (Etempvar _i tint)
                                                  (Econst_int (Int.repr 1) tint)
                                                  tint) (tptr tuchar))
                                              tuchar) (Etempvar _j tint))
                                          (Sifthenelse (Ebinop Ogt
                                                         (Etempvar _j tint)
                                                         (Etempvar _maxLen tint)
                                                         tint)
                                            (Sset _tooLong
                                              (Ecast
                                                (Ecast
                                                  (Econst_int (Int.repr 1) tint)
                                                  tuchar) tuchar))
                                            Sskip))))))
                                (Sset _i
                                  (Ebinop Oadd (Etempvar _i tint)
                                    (Econst_int (Int.repr 1) tint) tint))))
                            (Ssequence
                              (Sifthenelse (Eunop Onotbool
                                             (Etempvar _tooLong tuchar) tint)
                                Sbreak
                                Sskip)
                              (Ssequence
                                (Sset _i (Econst_int (Int.repr 1) tint))
                                (Sloop
                                  (Ssequence
                                    (Sifthenelse (Ebinop Ole
                                                   (Etempvar _i tint)
                                                   (Etempvar _alphaSize tint)
                                                   tint)
                                      Sskip
                                      Sbreak)
                                    (Ssequence
                                      (Ssequence
                                        (Sset _t'6
                                          (Ederef
                                            (Ebinop Oadd
                                              (Evar _weight (tarray tint 516))
                                              (Etempvar _i tint) (tptr tint))
                                            tint))
                                        (Sset _j
                                          (Ebinop Oshr (Etempvar _t'6 tint)
                                            (Econst_int (Int.repr 8) tint)
                                            tint)))
                                      (Ssequence
                                        (Sset _j
                                          (Ebinop Oadd
                                            (Econst_int (Int.repr 1) tint)
                                            (Ebinop Odiv (Etempvar _j tint)
                                              (Econst_int (Int.repr 2) tint)
                                              tint) tint))
                                        (Sassign
                                          (Ederef
                                            (Ebinop Oadd
                                              (Evar _weight (tarray tint 516))
                                              (Etempvar _i tint) (tptr tint))
                                            tint)
                                          (Ebinop Oshl (Etempvar _j tint)
                                            (Econst_int (Int.repr 8) tint)
                                            tint)))))
                                  (Sset _i
                                    (Ebinop Oadd (Etempvar _i tint)
                                      (Econst_int (Int.repr 1) tint) tint)))))))))))))))))
    Sskip))
|}.

Definition f_BZ2_hbAssignCodes := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_code, (tptr tint)) :: (_length, (tptr tuchar)) ::
                (_minLen, tint) :: (_maxLen, tint) :: (_alphaSize, tint) ::
                nil);
  fn_vars := nil;
  fn_temps := ((_n, tint) :: (_vec, tint) :: (_i, tint) :: (_t'1, tuchar) ::
               nil);
  fn_body :=
(Ssequence
  (Sset _vec (Econst_int (Int.repr 0) tint))
  (Ssequence
    (Sset _n (Etempvar _minLen tint))
    (Sloop
      (Ssequence
        (Sifthenelse (Ebinop Ole (Etempvar _n tint) (Etempvar _maxLen tint)
                       tint)
          Sskip
          Sbreak)
        (Ssequence
          (Ssequence
            (Sset _i (Econst_int (Int.repr 0) tint))
            (Sloop
              (Ssequence
                (Sifthenelse (Ebinop Olt (Etempvar _i tint)
                               (Etempvar _alphaSize tint) tint)
                  Sskip
                  Sbreak)
                (Ssequence
                  (Sset _t'1
                    (Ederef
                      (Ebinop Oadd (Etempvar _length (tptr tuchar))
                        (Etempvar _i tint) (tptr tuchar)) tuchar))
                  (Sifthenelse (Ebinop Oeq (Etempvar _t'1 tuchar)
                                 (Etempvar _n tint) tint)
                    (Ssequence
                      (Sassign
                        (Ederef
                          (Ebinop Oadd (Etempvar _code (tptr tint))
                            (Etempvar _i tint) (tptr tint)) tint)
                        (Etempvar _vec tint))
                      (Sset _vec
                        (Ebinop Oadd (Etempvar _vec tint)
                          (Econst_int (Int.repr 1) tint) tint)))
                    Sskip)))
              (Sset _i
                (Ebinop Oadd (Etempvar _i tint)
                  (Econst_int (Int.repr 1) tint) tint))))
          (Sset _vec
            (Ebinop Oshl (Etempvar _vec tint) (Econst_int (Int.repr 1) tint)
              tint))))
      (Sset _n
        (Ebinop Oadd (Etempvar _n tint) (Econst_int (Int.repr 1) tint) tint)))))
|}.

Definition f_BZ2_hbCreateDecodeTables := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_limit, (tptr tint)) :: (_base, (tptr tint)) ::
                (_perm, (tptr tint)) :: (_length, (tptr tuchar)) ::
                (_minLen, tint) :: (_maxLen, tint) :: (_alphaSize, tint) ::
                nil);
  fn_vars := nil;
  fn_temps := ((_pp, tint) :: (_i, tint) :: (_j, tint) :: (_vec, tint) ::
               (_t'10, tuchar) :: (_t'9, tint) :: (_t'8, tuchar) ::
               (_t'7, tuchar) :: (_t'6, tint) :: (_t'5, tint) ::
               (_t'4, tint) :: (_t'3, tint) :: (_t'2, tint) ::
               (_t'1, tint) :: nil);
  fn_body :=
(Ssequence
  (Sset _pp (Econst_int (Int.repr 0) tint))
  (Ssequence
    (Ssequence
      (Sset _i (Etempvar _minLen tint))
      (Sloop
        (Ssequence
          (Sifthenelse (Ebinop Ole (Etempvar _i tint) (Etempvar _maxLen tint)
                         tint)
            Sskip
            Sbreak)
          (Ssequence
            (Sset _j (Econst_int (Int.repr 0) tint))
            (Sloop
              (Ssequence
                (Sifthenelse (Ebinop Olt (Etempvar _j tint)
                               (Etempvar _alphaSize tint) tint)
                  Sskip
                  Sbreak)
                (Ssequence
                  (Sset _t'10
                    (Ederef
                      (Ebinop Oadd (Etempvar _length (tptr tuchar))
                        (Etempvar _j tint) (tptr tuchar)) tuchar))
                  (Sifthenelse (Ebinop Oeq (Etempvar _t'10 tuchar)
                                 (Etempvar _i tint) tint)
                    (Ssequence
                      (Sassign
                        (Ederef
                          (Ebinop Oadd (Etempvar _perm (tptr tint))
                            (Etempvar _pp tint) (tptr tint)) tint)
                        (Etempvar _j tint))
                      (Sset _pp
                        (Ebinop Oadd (Etempvar _pp tint)
                          (Econst_int (Int.repr 1) tint) tint)))
                    Sskip)))
              (Sset _j
                (Ebinop Oadd (Etempvar _j tint)
                  (Econst_int (Int.repr 1) tint) tint)))))
        (Sset _i
          (Ebinop Oadd (Etempvar _i tint) (Econst_int (Int.repr 1) tint)
            tint))))
    (Ssequence
      (Ssequence
        (Sset _i (Econst_int (Int.repr 0) tint))
        (Sloop
          (Ssequence
            (Sifthenelse (Ebinop Olt (Etempvar _i tint)
                           (Econst_int (Int.repr 23) tint) tint)
              Sskip
              Sbreak)
            (Sassign
              (Ederef
                (Ebinop Oadd (Etempvar _base (tptr tint)) (Etempvar _i tint)
                  (tptr tint)) tint) (Econst_int (Int.repr 0) tint)))
          (Sset _i
            (Ebinop Oadd (Etempvar _i tint) (Econst_int (Int.repr 1) tint)
              tint))))
      (Ssequence
        (Ssequence
          (Sset _i (Econst_int (Int.repr 0) tint))
          (Sloop
            (Ssequence
              (Sifthenelse (Ebinop Olt (Etempvar _i tint)
                             (Etempvar _alphaSize tint) tint)
                Sskip
                Sbreak)
              (Ssequence
                (Sset _t'7
                  (Ederef
                    (Ebinop Oadd (Etempvar _length (tptr tuchar))
                      (Etempvar _i tint) (tptr tuchar)) tuchar))
                (Ssequence
                  (Sset _t'8
                    (Ederef
                      (Ebinop Oadd (Etempvar _length (tptr tuchar))
                        (Etempvar _i tint) (tptr tuchar)) tuchar))
                  (Ssequence
                    (Sset _t'9
                      (Ederef
                        (Ebinop Oadd (Etempvar _base (tptr tint))
                          (Ebinop Oadd (Etempvar _t'8 tuchar)
                            (Econst_int (Int.repr 1) tint) tint) (tptr tint))
                        tint))
                    (Sassign
                      (Ederef
                        (Ebinop Oadd (Etempvar _base (tptr tint))
                          (Ebinop Oadd (Etempvar _t'7 tuchar)
                            (Econst_int (Int.repr 1) tint) tint) (tptr tint))
                        tint)
                      (Ebinop Oadd (Etempvar _t'9 tint)
                        (Econst_int (Int.repr 1) tint) tint))))))
            (Sset _i
              (Ebinop Oadd (Etempvar _i tint) (Econst_int (Int.repr 1) tint)
                tint))))
        (Ssequence
          (Ssequence
            (Sset _i (Econst_int (Int.repr 1) tint))
            (Sloop
              (Ssequence
                (Sifthenelse (Ebinop Olt (Etempvar _i tint)
                               (Econst_int (Int.repr 23) tint) tint)
                  Sskip
                  Sbreak)
                (Ssequence
                  (Sset _t'5
                    (Ederef
                      (Ebinop Oadd (Etempvar _base (tptr tint))
                        (Etempvar _i tint) (tptr tint)) tint))
                  (Ssequence
                    (Sset _t'6
                      (Ederef
                        (Ebinop Oadd (Etempvar _base (tptr tint))
                          (Ebinop Osub (Etempvar _i tint)
                            (Econst_int (Int.repr 1) tint) tint) (tptr tint))
                        tint))
                    (Sassign
                      (Ederef
                        (Ebinop Oadd (Etempvar _base (tptr tint))
                          (Etempvar _i tint) (tptr tint)) tint)
                      (Ebinop Oadd (Etempvar _t'5 tint) (Etempvar _t'6 tint)
                        tint)))))
              (Sset _i
                (Ebinop Oadd (Etempvar _i tint)
                  (Econst_int (Int.repr 1) tint) tint))))
          (Ssequence
            (Ssequence
              (Sset _i (Econst_int (Int.repr 0) tint))
              (Sloop
                (Ssequence
                  (Sifthenelse (Ebinop Olt (Etempvar _i tint)
                                 (Econst_int (Int.repr 23) tint) tint)
                    Sskip
                    Sbreak)
                  (Sassign
                    (Ederef
                      (Ebinop Oadd (Etempvar _limit (tptr tint))
                        (Etempvar _i tint) (tptr tint)) tint)
                    (Econst_int (Int.repr 0) tint)))
                (Sset _i
                  (Ebinop Oadd (Etempvar _i tint)
                    (Econst_int (Int.repr 1) tint) tint))))
            (Ssequence
              (Sset _vec (Econst_int (Int.repr 0) tint))
              (Ssequence
                (Ssequence
                  (Sset _i (Etempvar _minLen tint))
                  (Sloop
                    (Ssequence
                      (Sifthenelse (Ebinop Ole (Etempvar _i tint)
                                     (Etempvar _maxLen tint) tint)
                        Sskip
                        Sbreak)
                      (Ssequence
                        (Ssequence
                          (Sset _t'3
                            (Ederef
                              (Ebinop Oadd (Etempvar _base (tptr tint))
                                (Ebinop Oadd (Etempvar _i tint)
                                  (Econst_int (Int.repr 1) tint) tint)
                                (tptr tint)) tint))
                          (Ssequence
                            (Sset _t'4
                              (Ederef
                                (Ebinop Oadd (Etempvar _base (tptr tint))
                                  (Etempvar _i tint) (tptr tint)) tint))
                            (Sset _vec
                              (Ebinop Oadd (Etempvar _vec tint)
                                (Ebinop Osub (Etempvar _t'3 tint)
                                  (Etempvar _t'4 tint) tint) tint))))
                        (Ssequence
                          (Sassign
                            (Ederef
                              (Ebinop Oadd (Etempvar _limit (tptr tint))
                                (Etempvar _i tint) (tptr tint)) tint)
                            (Ebinop Osub (Etempvar _vec tint)
                              (Econst_int (Int.repr 1) tint) tint))
                          (Sset _vec
                            (Ebinop Oshl (Etempvar _vec tint)
                              (Econst_int (Int.repr 1) tint) tint)))))
                    (Sset _i
                      (Ebinop Oadd (Etempvar _i tint)
                        (Econst_int (Int.repr 1) tint) tint))))
                (Ssequence
                  (Sset _i
                    (Ebinop Oadd (Etempvar _minLen tint)
                      (Econst_int (Int.repr 1) tint) tint))
                  (Sloop
                    (Ssequence
                      (Sifthenelse (Ebinop Ole (Etempvar _i tint)
                                     (Etempvar _maxLen tint) tint)
                        Sskip
                        Sbreak)
                      (Ssequence
                        (Sset _t'1
                          (Ederef
                            (Ebinop Oadd (Etempvar _limit (tptr tint))
                              (Ebinop Osub (Etempvar _i tint)
                                (Econst_int (Int.repr 1) tint) tint)
                              (tptr tint)) tint))
                        (Ssequence
                          (Sset _t'2
                            (Ederef
                              (Ebinop Oadd (Etempvar _base (tptr tint))
                                (Etempvar _i tint) (tptr tint)) tint))
                          (Sassign
                            (Ederef
                              (Ebinop Oadd (Etempvar _base (tptr tint))
                                (Etempvar _i tint) (tptr tint)) tint)
                            (Ebinop Osub
                              (Ebinop Oshl
                                (Ebinop Oadd (Etempvar _t'1 tint)
                                  (Econst_int (Int.repr 1) tint) tint)
                                (Econst_int (Int.repr 1) tint) tint)
                              (Etempvar _t'2 tint) tint)))))
                    (Sset _i
                      (Ebinop Oadd (Etempvar _i tint)
                        (Econst_int (Int.repr 1) tint) tint))))))))))))
|}.

Definition composites : list composite_definition :=
nil.

Definition global_definitions : list (ident * globdef fundef type) :=
((___compcert_va_int32,
   Gfun(External (EF_runtime "__compcert_va_int32"
                   (mksignature (AST.Xptr :: nil) AST.Xint cc_default))
     ((tptr tvoid) :: nil) tuint cc_default)) ::
 (___compcert_va_int64,
   Gfun(External (EF_runtime "__compcert_va_int64"
                   (mksignature (AST.Xptr :: nil) AST.Xlong cc_default))
     ((tptr tvoid) :: nil) tulong cc_default)) ::
 (___compcert_va_float64,
   Gfun(External (EF_runtime "__compcert_va_float64"
                   (mksignature (AST.Xptr :: nil) AST.Xfloat cc_default))
     ((tptr tvoid) :: nil) tdouble cc_default)) ::
 (___compcert_va_composite,
   Gfun(External (EF_runtime "__compcert_va_composite"
                   (mksignature (AST.Xptr :: AST.Xlong :: nil) AST.Xptr
                     cc_default)) ((tptr tvoid) :: tulong :: nil)
     (tptr tvoid) cc_default)) ::
 (___compcert_i64_dtos,
   Gfun(External (EF_runtime "__compcert_i64_dtos"
                   (mksignature (AST.Xfloat :: nil) AST.Xlong cc_default))
     (tdouble :: nil) tlong cc_default)) ::
 (___compcert_i64_dtou,
   Gfun(External (EF_runtime "__compcert_i64_dtou"
                   (mksignature (AST.Xfloat :: nil) AST.Xlong cc_default))
     (tdouble :: nil) tulong cc_default)) ::
 (___compcert_i64_stod,
   Gfun(External (EF_runtime "__compcert_i64_stod"
                   (mksignature (AST.Xlong :: nil) AST.Xfloat cc_default))
     (tlong :: nil) tdouble cc_default)) ::
 (___compcert_i64_utod,
   Gfun(External (EF_runtime "__compcert_i64_utod"
                   (mksignature (AST.Xlong :: nil) AST.Xfloat cc_default))
     (tulong :: nil) tdouble cc_default)) ::
 (___compcert_i64_stof,
   Gfun(External (EF_runtime "__compcert_i64_stof"
                   (mksignature (AST.Xlong :: nil) AST.Xsingle cc_default))
     (tlong :: nil) tfloat cc_default)) ::
 (___compcert_i64_utof,
   Gfun(External (EF_runtime "__compcert_i64_utof"
                   (mksignature (AST.Xlong :: nil) AST.Xsingle cc_default))
     (tulong :: nil) tfloat cc_default)) ::
 (___compcert_i64_sdiv,
   Gfun(External (EF_runtime "__compcert_i64_sdiv"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___compcert_i64_udiv,
   Gfun(External (EF_runtime "__compcert_i64_udiv"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tulong :: tulong :: nil) tulong
     cc_default)) ::
 (___compcert_i64_smod,
   Gfun(External (EF_runtime "__compcert_i64_smod"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___compcert_i64_umod,
   Gfun(External (EF_runtime "__compcert_i64_umod"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tulong :: tulong :: nil) tulong
     cc_default)) ::
 (___compcert_i64_shl,
   Gfun(External (EF_runtime "__compcert_i64_shl"
                   (mksignature (AST.Xlong :: AST.Xint :: nil) AST.Xlong
                     cc_default)) (tlong :: tint :: nil) tlong cc_default)) ::
 (___compcert_i64_shr,
   Gfun(External (EF_runtime "__compcert_i64_shr"
                   (mksignature (AST.Xlong :: AST.Xint :: nil) AST.Xlong
                     cc_default)) (tulong :: tint :: nil) tulong cc_default)) ::
 (___compcert_i64_sar,
   Gfun(External (EF_runtime "__compcert_i64_sar"
                   (mksignature (AST.Xlong :: AST.Xint :: nil) AST.Xlong
                     cc_default)) (tlong :: tint :: nil) tlong cc_default)) ::
 (___compcert_i64_smulh,
   Gfun(External (EF_runtime "__compcert_i64_smulh"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___compcert_i64_umulh,
   Gfun(External (EF_runtime "__compcert_i64_umulh"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tulong :: tulong :: nil) tulong
     cc_default)) ::
 (___builtin_ais_annot,
   Gfun(External (EF_builtin "__builtin_ais_annot"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid
                     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
     ((tptr tschar) :: nil) tvoid
     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|})) ::
 (___builtin_bswap64,
   Gfun(External (EF_builtin "__builtin_bswap64"
                   (mksignature (AST.Xlong :: nil) AST.Xlong cc_default))
     (tulong :: nil) tulong cc_default)) ::
 (___builtin_bswap,
   Gfun(External (EF_builtin "__builtin_bswap"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tuint cc_default)) ::
 (___builtin_bswap32,
   Gfun(External (EF_builtin "__builtin_bswap32"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tuint cc_default)) ::
 (___builtin_bswap16,
   Gfun(External (EF_builtin "__builtin_bswap16"
                   (mksignature (AST.Xint16unsigned :: nil)
                     AST.Xint16unsigned cc_default)) (tushort :: nil) tushort
     cc_default)) ::
 (___builtin_clz,
   Gfun(External (EF_builtin "__builtin_clz"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tint cc_default)) ::
 (___builtin_clzl,
   Gfun(External (EF_builtin "__builtin_clzl"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tulong :: nil) tint cc_default)) ::
 (___builtin_clzll,
   Gfun(External (EF_builtin "__builtin_clzll"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tulong :: nil) tint cc_default)) ::
 (___builtin_ctz,
   Gfun(External (EF_builtin "__builtin_ctz"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tint cc_default)) ::
 (___builtin_ctzl,
   Gfun(External (EF_builtin "__builtin_ctzl"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tulong :: nil) tint cc_default)) ::
 (___builtin_ctzll,
   Gfun(External (EF_builtin "__builtin_ctzll"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tulong :: nil) tint cc_default)) ::
 (___builtin_fabs,
   Gfun(External (EF_builtin "__builtin_fabs"
                   (mksignature (AST.Xfloat :: nil) AST.Xfloat cc_default))
     (tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fabsf,
   Gfun(External (EF_builtin "__builtin_fabsf"
                   (mksignature (AST.Xsingle :: nil) AST.Xsingle cc_default))
     (tfloat :: nil) tfloat cc_default)) ::
 (___builtin_fsqrt,
   Gfun(External (EF_builtin "__builtin_fsqrt"
                   (mksignature (AST.Xfloat :: nil) AST.Xfloat cc_default))
     (tdouble :: nil) tdouble cc_default)) ::
 (___builtin_sqrt,
   Gfun(External (EF_builtin "__builtin_sqrt"
                   (mksignature (AST.Xfloat :: nil) AST.Xfloat cc_default))
     (tdouble :: nil) tdouble cc_default)) ::
 (___builtin_memcpy_aligned,
   Gfun(External (EF_builtin "__builtin_memcpy_aligned"
                   (mksignature
                     (AST.Xptr :: AST.Xptr :: AST.Xlong :: AST.Xlong :: nil)
                     AST.Xvoid cc_default))
     ((tptr tvoid) :: (tptr tvoid) :: tulong :: tulong :: nil) tvoid
     cc_default)) ::
 (___builtin_sel,
   Gfun(External (EF_builtin "__builtin_sel"
                   (mksignature (AST.Xbool :: nil) AST.Xvoid
                     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
     (tbool :: nil) tvoid
     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|})) ::
 (___builtin_annot,
   Gfun(External (EF_builtin "__builtin_annot"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid
                     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
     ((tptr tschar) :: nil) tvoid
     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|})) ::
 (___builtin_annot_intval,
   Gfun(External (EF_builtin "__builtin_annot_intval"
                   (mksignature (AST.Xptr :: AST.Xint :: nil) AST.Xint
                     cc_default)) ((tptr tschar) :: tint :: nil) tint
     cc_default)) ::
 (___builtin_membar,
   Gfun(External (EF_builtin "__builtin_membar"
                   (mksignature nil AST.Xvoid cc_default)) nil tvoid
     cc_default)) ::
 (___builtin_va_start,
   Gfun(External (EF_builtin "__builtin_va_start"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid cc_default))
     ((tptr tvoid) :: nil) tvoid cc_default)) ::
 (___builtin_va_arg,
   Gfun(External (EF_builtin "__builtin_va_arg"
                   (mksignature (AST.Xptr :: AST.Xint :: nil) AST.Xvoid
                     cc_default)) ((tptr tvoid) :: tuint :: nil) tvoid
     cc_default)) ::
 (___builtin_va_copy,
   Gfun(External (EF_builtin "__builtin_va_copy"
                   (mksignature (AST.Xptr :: AST.Xptr :: nil) AST.Xvoid
                     cc_default)) ((tptr tvoid) :: (tptr tvoid) :: nil) tvoid
     cc_default)) ::
 (___builtin_va_end,
   Gfun(External (EF_builtin "__builtin_va_end"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid cc_default))
     ((tptr tvoid) :: nil) tvoid cc_default)) ::
 (___builtin_unreachable,
   Gfun(External (EF_builtin "__builtin_unreachable"
                   (mksignature nil AST.Xvoid cc_default)) nil tvoid
     cc_default)) ::
 (___builtin_expect,
   Gfun(External (EF_builtin "__builtin_expect"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___builtin_fmax,
   Gfun(External (EF_builtin "__builtin_fmax"
                   (mksignature (AST.Xfloat :: AST.Xfloat :: nil) AST.Xfloat
                     cc_default)) (tdouble :: tdouble :: nil) tdouble
     cc_default)) ::
 (___builtin_fmin,
   Gfun(External (EF_builtin "__builtin_fmin"
                   (mksignature (AST.Xfloat :: AST.Xfloat :: nil) AST.Xfloat
                     cc_default)) (tdouble :: tdouble :: nil) tdouble
     cc_default)) ::
 (___builtin_fmadd,
   Gfun(External (EF_builtin "__builtin_fmadd"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fmsub,
   Gfun(External (EF_builtin "__builtin_fmsub"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fnmadd,
   Gfun(External (EF_builtin "__builtin_fnmadd"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fnmsub,
   Gfun(External (EF_builtin "__builtin_fnmsub"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_read16_reversed,
   Gfun(External (EF_builtin "__builtin_read16_reversed"
                   (mksignature (AST.Xptr :: nil) AST.Xint16unsigned
                     cc_default)) ((tptr tushort) :: nil) tushort
     cc_default)) ::
 (___builtin_read32_reversed,
   Gfun(External (EF_builtin "__builtin_read32_reversed"
                   (mksignature (AST.Xptr :: nil) AST.Xint cc_default))
     ((tptr tuint) :: nil) tuint cc_default)) ::
 (___builtin_write16_reversed,
   Gfun(External (EF_builtin "__builtin_write16_reversed"
                   (mksignature (AST.Xptr :: AST.Xint16unsigned :: nil)
                     AST.Xvoid cc_default))
     ((tptr tushort) :: tushort :: nil) tvoid cc_default)) ::
 (___builtin_write32_reversed,
   Gfun(External (EF_builtin "__builtin_write32_reversed"
                   (mksignature (AST.Xptr :: AST.Xint :: nil) AST.Xvoid
                     cc_default)) ((tptr tuint) :: tuint :: nil) tvoid
     cc_default)) ::
 (___builtin_debug,
   Gfun(External (EF_external "__builtin_debug"
                   (mksignature (AST.Xint :: nil) AST.Xvoid
                     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
     (tint :: nil) tvoid
     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|})) ::
 (_BZ2_bz__AssertH__fail,
   Gfun(External (EF_external "BZ2_bz__AssertH__fail"
                   (mksignature (AST.Xint :: nil) AST.Xvoid cc_default))
     (tint :: nil) tvoid cc_default)) ::
 (_BZ2_hbMakeCodeLengths, Gfun(Internal f_BZ2_hbMakeCodeLengths)) ::
 (_BZ2_hbAssignCodes, Gfun(Internal f_BZ2_hbAssignCodes)) ::
 (_BZ2_hbCreateDecodeTables, Gfun(Internal f_BZ2_hbCreateDecodeTables)) ::
 nil).

Definition public_idents : list ident :=
(_BZ2_hbCreateDecodeTables :: _BZ2_hbAssignCodes :: _BZ2_hbMakeCodeLengths ::
 _BZ2_bz__AssertH__fail :: ___builtin_debug :: ___builtin_write32_reversed ::
 ___builtin_write16_reversed :: ___builtin_read32_reversed ::
 ___builtin_read16_reversed :: ___builtin_fnmsub :: ___builtin_fnmadd ::
 ___builtin_fmsub :: ___builtin_fmadd :: ___builtin_fmin ::
 ___builtin_fmax :: ___builtin_expect :: ___builtin_unreachable ::
 ___builtin_va_end :: ___builtin_va_copy :: ___builtin_va_arg ::
 ___builtin_va_start :: ___builtin_membar :: ___builtin_annot_intval ::
 ___builtin_annot :: ___builtin_sel :: ___builtin_memcpy_aligned ::
 ___builtin_sqrt :: ___builtin_fsqrt :: ___builtin_fabsf ::
 ___builtin_fabs :: ___builtin_ctzll :: ___builtin_ctzl :: ___builtin_ctz ::
 ___builtin_clzll :: ___builtin_clzl :: ___builtin_clz ::
 ___builtin_bswap16 :: ___builtin_bswap32 :: ___builtin_bswap ::
 ___builtin_bswap64 :: ___builtin_ais_annot :: ___compcert_i64_umulh ::
 ___compcert_i64_smulh :: ___compcert_i64_sar :: ___compcert_i64_shr ::
 ___compcert_i64_shl :: ___compcert_i64_umod :: ___compcert_i64_smod ::
 ___compcert_i64_udiv :: ___compcert_i64_sdiv :: ___compcert_i64_utof ::
 ___compcert_i64_stof :: ___compcert_i64_utod :: ___compcert_i64_stod ::
 ___compcert_i64_dtou :: ___compcert_i64_dtos :: ___compcert_va_composite ::
 ___compcert_va_float64 :: ___compcert_va_int64 :: ___compcert_va_int32 ::
 nil).

Definition prog : Clight.program := 
  mkprogram composites global_definitions public_idents _main Logic.I.


