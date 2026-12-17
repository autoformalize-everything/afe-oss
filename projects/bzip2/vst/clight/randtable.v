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
  Definition source_file := "randtable.c".
  Definition normalized := true.
End Info.

Definition _BZ2_rNums : ident := $"BZ2_rNums".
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
Definition _main : ident := $"main".

Definition v_BZ2_rNums := {|
  gvar_info := (tarray tint 512);
  gvar_init := (Init_int32 (Int.repr 619) :: Init_int32 (Int.repr 720) ::
                Init_int32 (Int.repr 127) :: Init_int32 (Int.repr 481) ::
                Init_int32 (Int.repr 931) :: Init_int32 (Int.repr 816) ::
                Init_int32 (Int.repr 813) :: Init_int32 (Int.repr 233) ::
                Init_int32 (Int.repr 566) :: Init_int32 (Int.repr 247) ::
                Init_int32 (Int.repr 985) :: Init_int32 (Int.repr 724) ::
                Init_int32 (Int.repr 205) :: Init_int32 (Int.repr 454) ::
                Init_int32 (Int.repr 863) :: Init_int32 (Int.repr 491) ::
                Init_int32 (Int.repr 741) :: Init_int32 (Int.repr 242) ::
                Init_int32 (Int.repr 949) :: Init_int32 (Int.repr 214) ::
                Init_int32 (Int.repr 733) :: Init_int32 (Int.repr 859) ::
                Init_int32 (Int.repr 335) :: Init_int32 (Int.repr 708) ::
                Init_int32 (Int.repr 621) :: Init_int32 (Int.repr 574) ::
                Init_int32 (Int.repr 73) :: Init_int32 (Int.repr 654) ::
                Init_int32 (Int.repr 730) :: Init_int32 (Int.repr 472) ::
                Init_int32 (Int.repr 419) :: Init_int32 (Int.repr 436) ::
                Init_int32 (Int.repr 278) :: Init_int32 (Int.repr 496) ::
                Init_int32 (Int.repr 867) :: Init_int32 (Int.repr 210) ::
                Init_int32 (Int.repr 399) :: Init_int32 (Int.repr 680) ::
                Init_int32 (Int.repr 480) :: Init_int32 (Int.repr 51) ::
                Init_int32 (Int.repr 878) :: Init_int32 (Int.repr 465) ::
                Init_int32 (Int.repr 811) :: Init_int32 (Int.repr 169) ::
                Init_int32 (Int.repr 869) :: Init_int32 (Int.repr 675) ::
                Init_int32 (Int.repr 611) :: Init_int32 (Int.repr 697) ::
                Init_int32 (Int.repr 867) :: Init_int32 (Int.repr 561) ::
                Init_int32 (Int.repr 862) :: Init_int32 (Int.repr 687) ::
                Init_int32 (Int.repr 507) :: Init_int32 (Int.repr 283) ::
                Init_int32 (Int.repr 482) :: Init_int32 (Int.repr 129) ::
                Init_int32 (Int.repr 807) :: Init_int32 (Int.repr 591) ::
                Init_int32 (Int.repr 733) :: Init_int32 (Int.repr 623) ::
                Init_int32 (Int.repr 150) :: Init_int32 (Int.repr 238) ::
                Init_int32 (Int.repr 59) :: Init_int32 (Int.repr 379) ::
                Init_int32 (Int.repr 684) :: Init_int32 (Int.repr 877) ::
                Init_int32 (Int.repr 625) :: Init_int32 (Int.repr 169) ::
                Init_int32 (Int.repr 643) :: Init_int32 (Int.repr 105) ::
                Init_int32 (Int.repr 170) :: Init_int32 (Int.repr 607) ::
                Init_int32 (Int.repr 520) :: Init_int32 (Int.repr 932) ::
                Init_int32 (Int.repr 727) :: Init_int32 (Int.repr 476) ::
                Init_int32 (Int.repr 693) :: Init_int32 (Int.repr 425) ::
                Init_int32 (Int.repr 174) :: Init_int32 (Int.repr 647) ::
                Init_int32 (Int.repr 73) :: Init_int32 (Int.repr 122) ::
                Init_int32 (Int.repr 335) :: Init_int32 (Int.repr 530) ::
                Init_int32 (Int.repr 442) :: Init_int32 (Int.repr 853) ::
                Init_int32 (Int.repr 695) :: Init_int32 (Int.repr 249) ::
                Init_int32 (Int.repr 445) :: Init_int32 (Int.repr 515) ::
                Init_int32 (Int.repr 909) :: Init_int32 (Int.repr 545) ::
                Init_int32 (Int.repr 703) :: Init_int32 (Int.repr 919) ::
                Init_int32 (Int.repr 874) :: Init_int32 (Int.repr 474) ::
                Init_int32 (Int.repr 882) :: Init_int32 (Int.repr 500) ::
                Init_int32 (Int.repr 594) :: Init_int32 (Int.repr 612) ::
                Init_int32 (Int.repr 641) :: Init_int32 (Int.repr 801) ::
                Init_int32 (Int.repr 220) :: Init_int32 (Int.repr 162) ::
                Init_int32 (Int.repr 819) :: Init_int32 (Int.repr 984) ::
                Init_int32 (Int.repr 589) :: Init_int32 (Int.repr 513) ::
                Init_int32 (Int.repr 495) :: Init_int32 (Int.repr 799) ::
                Init_int32 (Int.repr 161) :: Init_int32 (Int.repr 604) ::
                Init_int32 (Int.repr 958) :: Init_int32 (Int.repr 533) ::
                Init_int32 (Int.repr 221) :: Init_int32 (Int.repr 400) ::
                Init_int32 (Int.repr 386) :: Init_int32 (Int.repr 867) ::
                Init_int32 (Int.repr 600) :: Init_int32 (Int.repr 782) ::
                Init_int32 (Int.repr 382) :: Init_int32 (Int.repr 596) ::
                Init_int32 (Int.repr 414) :: Init_int32 (Int.repr 171) ::
                Init_int32 (Int.repr 516) :: Init_int32 (Int.repr 375) ::
                Init_int32 (Int.repr 682) :: Init_int32 (Int.repr 485) ::
                Init_int32 (Int.repr 911) :: Init_int32 (Int.repr 276) ::
                Init_int32 (Int.repr 98) :: Init_int32 (Int.repr 553) ::
                Init_int32 (Int.repr 163) :: Init_int32 (Int.repr 354) ::
                Init_int32 (Int.repr 666) :: Init_int32 (Int.repr 933) ::
                Init_int32 (Int.repr 424) :: Init_int32 (Int.repr 341) ::
                Init_int32 (Int.repr 533) :: Init_int32 (Int.repr 870) ::
                Init_int32 (Int.repr 227) :: Init_int32 (Int.repr 730) ::
                Init_int32 (Int.repr 475) :: Init_int32 (Int.repr 186) ::
                Init_int32 (Int.repr 263) :: Init_int32 (Int.repr 647) ::
                Init_int32 (Int.repr 537) :: Init_int32 (Int.repr 686) ::
                Init_int32 (Int.repr 600) :: Init_int32 (Int.repr 224) ::
                Init_int32 (Int.repr 469) :: Init_int32 (Int.repr 68) ::
                Init_int32 (Int.repr 770) :: Init_int32 (Int.repr 919) ::
                Init_int32 (Int.repr 190) :: Init_int32 (Int.repr 373) ::
                Init_int32 (Int.repr 294) :: Init_int32 (Int.repr 822) ::
                Init_int32 (Int.repr 808) :: Init_int32 (Int.repr 206) ::
                Init_int32 (Int.repr 184) :: Init_int32 (Int.repr 943) ::
                Init_int32 (Int.repr 795) :: Init_int32 (Int.repr 384) ::
                Init_int32 (Int.repr 383) :: Init_int32 (Int.repr 461) ::
                Init_int32 (Int.repr 404) :: Init_int32 (Int.repr 758) ::
                Init_int32 (Int.repr 839) :: Init_int32 (Int.repr 887) ::
                Init_int32 (Int.repr 715) :: Init_int32 (Int.repr 67) ::
                Init_int32 (Int.repr 618) :: Init_int32 (Int.repr 276) ::
                Init_int32 (Int.repr 204) :: Init_int32 (Int.repr 918) ::
                Init_int32 (Int.repr 873) :: Init_int32 (Int.repr 777) ::
                Init_int32 (Int.repr 604) :: Init_int32 (Int.repr 560) ::
                Init_int32 (Int.repr 951) :: Init_int32 (Int.repr 160) ::
                Init_int32 (Int.repr 578) :: Init_int32 (Int.repr 722) ::
                Init_int32 (Int.repr 79) :: Init_int32 (Int.repr 804) ::
                Init_int32 (Int.repr 96) :: Init_int32 (Int.repr 409) ::
                Init_int32 (Int.repr 713) :: Init_int32 (Int.repr 940) ::
                Init_int32 (Int.repr 652) :: Init_int32 (Int.repr 934) ::
                Init_int32 (Int.repr 970) :: Init_int32 (Int.repr 447) ::
                Init_int32 (Int.repr 318) :: Init_int32 (Int.repr 353) ::
                Init_int32 (Int.repr 859) :: Init_int32 (Int.repr 672) ::
                Init_int32 (Int.repr 112) :: Init_int32 (Int.repr 785) ::
                Init_int32 (Int.repr 645) :: Init_int32 (Int.repr 863) ::
                Init_int32 (Int.repr 803) :: Init_int32 (Int.repr 350) ::
                Init_int32 (Int.repr 139) :: Init_int32 (Int.repr 93) ::
                Init_int32 (Int.repr 354) :: Init_int32 (Int.repr 99) ::
                Init_int32 (Int.repr 820) :: Init_int32 (Int.repr 908) ::
                Init_int32 (Int.repr 609) :: Init_int32 (Int.repr 772) ::
                Init_int32 (Int.repr 154) :: Init_int32 (Int.repr 274) ::
                Init_int32 (Int.repr 580) :: Init_int32 (Int.repr 184) ::
                Init_int32 (Int.repr 79) :: Init_int32 (Int.repr 626) ::
                Init_int32 (Int.repr 630) :: Init_int32 (Int.repr 742) ::
                Init_int32 (Int.repr 653) :: Init_int32 (Int.repr 282) ::
                Init_int32 (Int.repr 762) :: Init_int32 (Int.repr 623) ::
                Init_int32 (Int.repr 680) :: Init_int32 (Int.repr 81) ::
                Init_int32 (Int.repr 927) :: Init_int32 (Int.repr 626) ::
                Init_int32 (Int.repr 789) :: Init_int32 (Int.repr 125) ::
                Init_int32 (Int.repr 411) :: Init_int32 (Int.repr 521) ::
                Init_int32 (Int.repr 938) :: Init_int32 (Int.repr 300) ::
                Init_int32 (Int.repr 821) :: Init_int32 (Int.repr 78) ::
                Init_int32 (Int.repr 343) :: Init_int32 (Int.repr 175) ::
                Init_int32 (Int.repr 128) :: Init_int32 (Int.repr 250) ::
                Init_int32 (Int.repr 170) :: Init_int32 (Int.repr 774) ::
                Init_int32 (Int.repr 972) :: Init_int32 (Int.repr 275) ::
                Init_int32 (Int.repr 999) :: Init_int32 (Int.repr 639) ::
                Init_int32 (Int.repr 495) :: Init_int32 (Int.repr 78) ::
                Init_int32 (Int.repr 352) :: Init_int32 (Int.repr 126) ::
                Init_int32 (Int.repr 857) :: Init_int32 (Int.repr 956) ::
                Init_int32 (Int.repr 358) :: Init_int32 (Int.repr 619) ::
                Init_int32 (Int.repr 580) :: Init_int32 (Int.repr 124) ::
                Init_int32 (Int.repr 737) :: Init_int32 (Int.repr 594) ::
                Init_int32 (Int.repr 701) :: Init_int32 (Int.repr 612) ::
                Init_int32 (Int.repr 669) :: Init_int32 (Int.repr 112) ::
                Init_int32 (Int.repr 134) :: Init_int32 (Int.repr 694) ::
                Init_int32 (Int.repr 363) :: Init_int32 (Int.repr 992) ::
                Init_int32 (Int.repr 809) :: Init_int32 (Int.repr 743) ::
                Init_int32 (Int.repr 168) :: Init_int32 (Int.repr 974) ::
                Init_int32 (Int.repr 944) :: Init_int32 (Int.repr 375) ::
                Init_int32 (Int.repr 748) :: Init_int32 (Int.repr 52) ::
                Init_int32 (Int.repr 600) :: Init_int32 (Int.repr 747) ::
                Init_int32 (Int.repr 642) :: Init_int32 (Int.repr 182) ::
                Init_int32 (Int.repr 862) :: Init_int32 (Int.repr 81) ::
                Init_int32 (Int.repr 344) :: Init_int32 (Int.repr 805) ::
                Init_int32 (Int.repr 988) :: Init_int32 (Int.repr 739) ::
                Init_int32 (Int.repr 511) :: Init_int32 (Int.repr 655) ::
                Init_int32 (Int.repr 814) :: Init_int32 (Int.repr 334) ::
                Init_int32 (Int.repr 249) :: Init_int32 (Int.repr 515) ::
                Init_int32 (Int.repr 897) :: Init_int32 (Int.repr 955) ::
                Init_int32 (Int.repr 664) :: Init_int32 (Int.repr 981) ::
                Init_int32 (Int.repr 649) :: Init_int32 (Int.repr 113) ::
                Init_int32 (Int.repr 974) :: Init_int32 (Int.repr 459) ::
                Init_int32 (Int.repr 893) :: Init_int32 (Int.repr 228) ::
                Init_int32 (Int.repr 433) :: Init_int32 (Int.repr 837) ::
                Init_int32 (Int.repr 553) :: Init_int32 (Int.repr 268) ::
                Init_int32 (Int.repr 926) :: Init_int32 (Int.repr 240) ::
                Init_int32 (Int.repr 102) :: Init_int32 (Int.repr 654) ::
                Init_int32 (Int.repr 459) :: Init_int32 (Int.repr 51) ::
                Init_int32 (Int.repr 686) :: Init_int32 (Int.repr 754) ::
                Init_int32 (Int.repr 806) :: Init_int32 (Int.repr 760) ::
                Init_int32 (Int.repr 493) :: Init_int32 (Int.repr 403) ::
                Init_int32 (Int.repr 415) :: Init_int32 (Int.repr 394) ::
                Init_int32 (Int.repr 687) :: Init_int32 (Int.repr 700) ::
                Init_int32 (Int.repr 946) :: Init_int32 (Int.repr 670) ::
                Init_int32 (Int.repr 656) :: Init_int32 (Int.repr 610) ::
                Init_int32 (Int.repr 738) :: Init_int32 (Int.repr 392) ::
                Init_int32 (Int.repr 760) :: Init_int32 (Int.repr 799) ::
                Init_int32 (Int.repr 887) :: Init_int32 (Int.repr 653) ::
                Init_int32 (Int.repr 978) :: Init_int32 (Int.repr 321) ::
                Init_int32 (Int.repr 576) :: Init_int32 (Int.repr 617) ::
                Init_int32 (Int.repr 626) :: Init_int32 (Int.repr 502) ::
                Init_int32 (Int.repr 894) :: Init_int32 (Int.repr 679) ::
                Init_int32 (Int.repr 243) :: Init_int32 (Int.repr 440) ::
                Init_int32 (Int.repr 680) :: Init_int32 (Int.repr 879) ::
                Init_int32 (Int.repr 194) :: Init_int32 (Int.repr 572) ::
                Init_int32 (Int.repr 640) :: Init_int32 (Int.repr 724) ::
                Init_int32 (Int.repr 926) :: Init_int32 (Int.repr 56) ::
                Init_int32 (Int.repr 204) :: Init_int32 (Int.repr 700) ::
                Init_int32 (Int.repr 707) :: Init_int32 (Int.repr 151) ::
                Init_int32 (Int.repr 457) :: Init_int32 (Int.repr 449) ::
                Init_int32 (Int.repr 797) :: Init_int32 (Int.repr 195) ::
                Init_int32 (Int.repr 791) :: Init_int32 (Int.repr 558) ::
                Init_int32 (Int.repr 945) :: Init_int32 (Int.repr 679) ::
                Init_int32 (Int.repr 297) :: Init_int32 (Int.repr 59) ::
                Init_int32 (Int.repr 87) :: Init_int32 (Int.repr 824) ::
                Init_int32 (Int.repr 713) :: Init_int32 (Int.repr 663) ::
                Init_int32 (Int.repr 412) :: Init_int32 (Int.repr 693) ::
                Init_int32 (Int.repr 342) :: Init_int32 (Int.repr 606) ::
                Init_int32 (Int.repr 134) :: Init_int32 (Int.repr 108) ::
                Init_int32 (Int.repr 571) :: Init_int32 (Int.repr 364) ::
                Init_int32 (Int.repr 631) :: Init_int32 (Int.repr 212) ::
                Init_int32 (Int.repr 174) :: Init_int32 (Int.repr 643) ::
                Init_int32 (Int.repr 304) :: Init_int32 (Int.repr 329) ::
                Init_int32 (Int.repr 343) :: Init_int32 (Int.repr 97) ::
                Init_int32 (Int.repr 430) :: Init_int32 (Int.repr 751) ::
                Init_int32 (Int.repr 497) :: Init_int32 (Int.repr 314) ::
                Init_int32 (Int.repr 983) :: Init_int32 (Int.repr 374) ::
                Init_int32 (Int.repr 822) :: Init_int32 (Int.repr 928) ::
                Init_int32 (Int.repr 140) :: Init_int32 (Int.repr 206) ::
                Init_int32 (Int.repr 73) :: Init_int32 (Int.repr 263) ::
                Init_int32 (Int.repr 980) :: Init_int32 (Int.repr 736) ::
                Init_int32 (Int.repr 876) :: Init_int32 (Int.repr 478) ::
                Init_int32 (Int.repr 430) :: Init_int32 (Int.repr 305) ::
                Init_int32 (Int.repr 170) :: Init_int32 (Int.repr 514) ::
                Init_int32 (Int.repr 364) :: Init_int32 (Int.repr 692) ::
                Init_int32 (Int.repr 829) :: Init_int32 (Int.repr 82) ::
                Init_int32 (Int.repr 855) :: Init_int32 (Int.repr 953) ::
                Init_int32 (Int.repr 676) :: Init_int32 (Int.repr 246) ::
                Init_int32 (Int.repr 369) :: Init_int32 (Int.repr 970) ::
                Init_int32 (Int.repr 294) :: Init_int32 (Int.repr 750) ::
                Init_int32 (Int.repr 807) :: Init_int32 (Int.repr 827) ::
                Init_int32 (Int.repr 150) :: Init_int32 (Int.repr 790) ::
                Init_int32 (Int.repr 288) :: Init_int32 (Int.repr 923) ::
                Init_int32 (Int.repr 804) :: Init_int32 (Int.repr 378) ::
                Init_int32 (Int.repr 215) :: Init_int32 (Int.repr 828) ::
                Init_int32 (Int.repr 592) :: Init_int32 (Int.repr 281) ::
                Init_int32 (Int.repr 565) :: Init_int32 (Int.repr 555) ::
                Init_int32 (Int.repr 710) :: Init_int32 (Int.repr 82) ::
                Init_int32 (Int.repr 896) :: Init_int32 (Int.repr 831) ::
                Init_int32 (Int.repr 547) :: Init_int32 (Int.repr 261) ::
                Init_int32 (Int.repr 524) :: Init_int32 (Int.repr 462) ::
                Init_int32 (Int.repr 293) :: Init_int32 (Int.repr 465) ::
                Init_int32 (Int.repr 502) :: Init_int32 (Int.repr 56) ::
                Init_int32 (Int.repr 661) :: Init_int32 (Int.repr 821) ::
                Init_int32 (Int.repr 976) :: Init_int32 (Int.repr 991) ::
                Init_int32 (Int.repr 658) :: Init_int32 (Int.repr 869) ::
                Init_int32 (Int.repr 905) :: Init_int32 (Int.repr 758) ::
                Init_int32 (Int.repr 745) :: Init_int32 (Int.repr 193) ::
                Init_int32 (Int.repr 768) :: Init_int32 (Int.repr 550) ::
                Init_int32 (Int.repr 608) :: Init_int32 (Int.repr 933) ::
                Init_int32 (Int.repr 378) :: Init_int32 (Int.repr 286) ::
                Init_int32 (Int.repr 215) :: Init_int32 (Int.repr 979) ::
                Init_int32 (Int.repr 792) :: Init_int32 (Int.repr 961) ::
                Init_int32 (Int.repr 61) :: Init_int32 (Int.repr 688) ::
                Init_int32 (Int.repr 793) :: Init_int32 (Int.repr 644) ::
                Init_int32 (Int.repr 986) :: Init_int32 (Int.repr 403) ::
                Init_int32 (Int.repr 106) :: Init_int32 (Int.repr 366) ::
                Init_int32 (Int.repr 905) :: Init_int32 (Int.repr 644) ::
                Init_int32 (Int.repr 372) :: Init_int32 (Int.repr 567) ::
                Init_int32 (Int.repr 466) :: Init_int32 (Int.repr 434) ::
                Init_int32 (Int.repr 645) :: Init_int32 (Int.repr 210) ::
                Init_int32 (Int.repr 389) :: Init_int32 (Int.repr 550) ::
                Init_int32 (Int.repr 919) :: Init_int32 (Int.repr 135) ::
                Init_int32 (Int.repr 780) :: Init_int32 (Int.repr 773) ::
                Init_int32 (Int.repr 635) :: Init_int32 (Int.repr 389) ::
                Init_int32 (Int.repr 707) :: Init_int32 (Int.repr 100) ::
                Init_int32 (Int.repr 626) :: Init_int32 (Int.repr 958) ::
                Init_int32 (Int.repr 165) :: Init_int32 (Int.repr 504) ::
                Init_int32 (Int.repr 920) :: Init_int32 (Int.repr 176) ::
                Init_int32 (Int.repr 193) :: Init_int32 (Int.repr 713) ::
                Init_int32 (Int.repr 857) :: Init_int32 (Int.repr 265) ::
                Init_int32 (Int.repr 203) :: Init_int32 (Int.repr 50) ::
                Init_int32 (Int.repr 668) :: Init_int32 (Int.repr 108) ::
                Init_int32 (Int.repr 645) :: Init_int32 (Int.repr 990) ::
                Init_int32 (Int.repr 626) :: Init_int32 (Int.repr 197) ::
                Init_int32 (Int.repr 510) :: Init_int32 (Int.repr 357) ::
                Init_int32 (Int.repr 358) :: Init_int32 (Int.repr 850) ::
                Init_int32 (Int.repr 858) :: Init_int32 (Int.repr 364) ::
                Init_int32 (Int.repr 936) :: Init_int32 (Int.repr 638) ::
                nil);
  gvar_readonly := false;
  gvar_volatile := false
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
 (_BZ2_rNums, Gvar v_BZ2_rNums) :: nil).

Definition public_idents : list ident :=
(_BZ2_rNums :: ___builtin_debug :: ___builtin_write32_reversed ::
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


