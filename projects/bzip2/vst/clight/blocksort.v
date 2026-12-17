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
  Definition source_file := "blocksort.c".
  Definition normalized := true.
End Info.

Definition _BZ2_blockSort : ident := $"BZ2_blockSort".
Definition _BZ2_bz__AssertH__fail : ident := $"BZ2_bz__AssertH__fail".
Definition _H : ident := $"H".
Definition __1173 : ident := $"_1173".
Definition __1293 : ident := $"_1293".
Definition __IO_FILE : ident := $"_IO_FILE".
Definition __IO_backup_base : ident := $"_IO_backup_base".
Definition __IO_buf_base : ident := $"_IO_buf_base".
Definition __IO_buf_end : ident := $"_IO_buf_end".
Definition __IO_codecvt : ident := $"_IO_codecvt".
Definition __IO_marker : ident := $"_IO_marker".
Definition __IO_read_base : ident := $"_IO_read_base".
Definition __IO_read_end : ident := $"_IO_read_end".
Definition __IO_read_ptr : ident := $"_IO_read_ptr".
Definition __IO_save_base : ident := $"_IO_save_base".
Definition __IO_save_end : ident := $"_IO_save_end".
Definition __IO_wide_data : ident := $"_IO_wide_data".
Definition __IO_write_base : ident := $"_IO_write_base".
Definition __IO_write_end : ident := $"_IO_write_end".
Definition __IO_write_ptr : ident := $"_IO_write_ptr".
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
Definition ___pad5 : ident := $"__pad5".
Definition ___stringlit_1 : ident := $"__stringlit_1".
Definition ___stringlit_2 : ident := $"__stringlit_2".
Definition ___stringlit_3 : ident := $"__stringlit_3".
Definition ___stringlit_4 : ident := $"__stringlit_4".
Definition ___stringlit_5 : ident := $"__stringlit_5".
Definition ___stringlit_6 : ident := $"__stringlit_6".
Definition ___stringlit_7 : ident := $"__stringlit_7".
Definition ___stringlit_8 : ident := $"__stringlit_8".
Definition ___stringlit_9 : ident := $"__stringlit_9".
Definition __chain : ident := $"_chain".
Definition __codecvt : ident := $"_codecvt".
Definition __cur_column : ident := $"_cur_column".
Definition __fileno : ident := $"_fileno".
Definition __flags : ident := $"_flags".
Definition __flags2 : ident := $"_flags2".
Definition __freeres_buf : ident := $"_freeres_buf".
Definition __freeres_list : ident := $"_freeres_list".
Definition __lock : ident := $"_lock".
Definition __markers : ident := $"_markers".
Definition __mode : ident := $"_mode".
Definition __offset : ident := $"_offset".
Definition __old_offset : ident := $"_old_offset".
Definition __shortbuf : ident := $"_shortbuf".
Definition __unused2 : ident := $"_unused2".
Definition __vtable_offset : ident := $"_vtable_offset".
Definition __wide_data : ident := $"_wide_data".
Definition _a : ident := $"a".
Definition _a2update : ident := $"a2update".
Definition _arr1 : ident := $"arr1".
Definition _arr2 : ident := $"arr2".
Definition _avail_in : ident := $"avail_in".
Definition _avail_in_expect : ident := $"avail_in_expect".
Definition _avail_out : ident := $"avail_out".
Definition _b : ident := $"b".
Definition _bbSize : ident := $"bbSize".
Definition _bbStart : ident := $"bbStart".
Definition _bhtab : ident := $"bhtab".
Definition _bigDone : ident := $"bigDone".
Definition _bigN : ident := $"bigN".
Definition _block : ident := $"block".
Definition _blockCRC : ident := $"blockCRC".
Definition _blockNo : ident := $"blockNo".
Definition _blockSize100k : ident := $"blockSize100k".
Definition _bsBuff : ident := $"bsBuff".
Definition _bsLive : ident := $"bsLive".
Definition _budget : ident := $"budget".
Definition _budgetInit : ident := $"budgetInit".
Definition _bzalloc : ident := $"bzalloc".
Definition _bzfree : ident := $"bzfree".
Definition _c : ident := $"c".
Definition _c1 : ident := $"c1".
Definition _c2 : ident := $"c2".
Definition _cc : ident := $"cc".
Definition _cc1 : ident := $"cc1".
Definition _code : ident := $"code".
Definition _combinedCRC : ident := $"combinedCRC".
Definition _copyEnd : ident := $"copyEnd".
Definition _copyStart : ident := $"copyStart".
Definition _d : ident := $"d".
Definition _dSt : ident := $"dSt".
Definition _ec_tmp : ident := $"ec_tmp".
Definition _eclass : ident := $"eclass".
Definition _eclass8 : ident := $"eclass8".
Definition _fallbackQSort3 : ident := $"fallbackQSort3".
Definition _fallbackSimpleSort : ident := $"fallbackSimpleSort".
Definition _fallbackSort : ident := $"fallbackSort".
Definition _fmap : ident := $"fmap".
Definition _fprintf : ident := $"fprintf".
Definition _ftab : ident := $"ftab".
Definition _ftabCopy : ident := $"ftabCopy".
Definition _gtHi : ident := $"gtHi".
Definition _h : ident := $"h".
Definition _hi : ident := $"hi".
Definition _hiSt : ident := $"hiSt".
Definition _hp : ident := $"hp".
Definition _i : ident := $"i".
Definition _i1 : ident := $"i1".
Definition _i2 : ident := $"i2".
Definition _inUse : ident := $"inUse".
Definition _incs : ident := $"incs".
Definition _j : ident := $"j".
Definition _k : ident := $"k".
Definition _l : ident := $"l".
Definition _len : ident := $"len".
Definition _len_pack : ident := $"len_pack".
Definition _lo : ident := $"lo".
Definition _loSt : ident := $"loSt".
Definition _ltLo : ident := $"ltLo".
Definition _m : ident := $"m".
Definition _main : ident := $"main".
Definition _mainGtU : ident := $"mainGtU".
Definition _mainQSort3 : ident := $"mainQSort3".
Definition _mainSimpleSort : ident := $"mainSimpleSort".
Definition _mainSort : ident := $"mainSort".
Definition _med : ident := $"med".
Definition _mmed3 : ident := $"mmed3".
Definition _mode : ident := $"mode".
Definition _mtfFreq : ident := $"mtfFreq".
Definition _mtfv : ident := $"mtfv".
Definition _n : ident := $"n".
Definition _nBhtab : ident := $"nBhtab".
Definition _nInUse : ident := $"nInUse".
Definition _nMTF : ident := $"nMTF".
Definition _nNotDone : ident := $"nNotDone".
Definition _nblock : ident := $"nblock".
Definition _nblockMAX : ident := $"nblockMAX".
Definition _nextD : ident := $"nextD".
Definition _nextHi : ident := $"nextHi".
Definition _nextLo : ident := $"nextLo".
Definition _next_in : ident := $"next_in".
Definition _next_out : ident := $"next_out".
Definition _numQSorted : ident := $"numQSorted".
Definition _numZ : ident := $"numZ".
Definition _opaque : ident := $"opaque".
Definition _origPtr : ident := $"origPtr".
Definition _ptr : ident := $"ptr".
Definition _qVal : ident := $"qVal".
Definition _quadrant : ident := $"quadrant".
Definition _r : ident := $"r".
Definition _r3 : ident := $"r3".
Definition _rNToGo : ident := $"rNToGo".
Definition _rTPos : ident := $"rTPos".
Definition _rfreq : ident := $"rfreq".
Definition _runningOrder : ident := $"runningOrder".
Definition _s : ident := $"s".
Definition _s1 : ident := $"s1".
Definition _s2 : ident := $"s2".
Definition _sb : ident := $"sb".
Definition _selector : ident := $"selector".
Definition _selectorMtf : ident := $"selectorMtf".
Definition _shifts : ident := $"shifts".
Definition _sp : ident := $"sp".
Definition _ss : ident := $"ss".
Definition _stackD : ident := $"stackD".
Definition _stackHi : ident := $"stackHi".
Definition _stackLo : ident := $"stackLo".
Definition _state : ident := $"state".
Definition _state_in_ch : ident := $"state_in_ch".
Definition _state_in_len : ident := $"state_in_len".
Definition _state_out_pos : ident := $"state_out_pos".
Definition _stderr : ident := $"stderr".
Definition _strm : ident := $"strm".
Definition _t : ident := $"t".
Definition _tmp : ident := $"tmp".
Definition _total_in_hi32 : ident := $"total_in_hi32".
Definition _total_in_lo32 : ident := $"total_in_lo32".
Definition _total_out_hi32 : ident := $"total_out_hi32".
Definition _total_out_lo32 : ident := $"total_out_lo32".
Definition _tz : ident := $"tz".
Definition _tz__1 : ident := $"tz__1".
Definition _tz__2 : ident := $"tz__2".
Definition _unHi : ident := $"unHi".
Definition _unLo : ident := $"unLo".
Definition _unseqToSeq : ident := $"unseqToSeq".
Definition _v : ident := $"v".
Definition _verb : ident := $"verb".
Definition _verbosity : ident := $"verbosity".
Definition _vv : ident := $"vv".
Definition _wfact : ident := $"wfact".
Definition _workFactor : ident := $"workFactor".
Definition _yyn : ident := $"yyn".
Definition _yyn__1 : ident := $"yyn__1".
Definition _yyp1 : ident := $"yyp1".
Definition _yyp1__1 : ident := $"yyp1__1".
Definition _yyp2 : ident := $"yyp2".
Definition _yyp2__1 : ident := $"yyp2__1".
Definition _zbits : ident := $"zbits".
Definition _zero : ident := $"zero".
Definition _zztmp : ident := $"zztmp".
Definition _zztmp__1 : ident := $"zztmp__1".
Definition _zztmp__2 : ident := $"zztmp__2".
Definition _zztmp__3 : ident := $"zztmp__3".
Definition _zztmp__4 : ident := $"zztmp__4".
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
Definition _t'42 : ident := 169%positive.
Definition _t'43 : ident := 170%positive.
Definition _t'44 : ident := 171%positive.
Definition _t'45 : ident := 172%positive.
Definition _t'46 : ident := 173%positive.
Definition _t'47 : ident := 174%positive.
Definition _t'48 : ident := 175%positive.
Definition _t'49 : ident := 176%positive.
Definition _t'5 : ident := 132%positive.
Definition _t'50 : ident := 177%positive.
Definition _t'51 : ident := 178%positive.
Definition _t'52 : ident := 179%positive.
Definition _t'53 : ident := 180%positive.
Definition _t'54 : ident := 181%positive.
Definition _t'55 : ident := 182%positive.
Definition _t'56 : ident := 183%positive.
Definition _t'57 : ident := 184%positive.
Definition _t'58 : ident := 185%positive.
Definition _t'59 : ident := 186%positive.
Definition _t'6 : ident := 133%positive.
Definition _t'60 : ident := 187%positive.
Definition _t'61 : ident := 188%positive.
Definition _t'62 : ident := 189%positive.
Definition _t'63 : ident := 190%positive.
Definition _t'64 : ident := 191%positive.
Definition _t'7 : ident := 134%positive.
Definition _t'8 : ident := 135%positive.
Definition _t'9 : ident := 136%positive.

Definition v___stringlit_1 := {|
  gvar_info := (tarray tschar 28);
  gvar_init := (Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 98) :: Init_int8 (Int.repr 117) ::
                Init_int8 (Int.repr 99) :: Init_int8 (Int.repr 107) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 110) :: Init_int8 (Int.repr 103) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 46) ::
                Init_int8 (Int.repr 46) :: Init_int8 (Int.repr 46) ::
                Init_int8 (Int.repr 10) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_8 := {|
  gvar_info := (tarray tschar 38);
  gvar_init := (Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 37) :: Init_int8 (Int.repr 100) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 119) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 107) :: Init_int8 (Int.repr 44) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 37) ::
                Init_int8 (Int.repr 100) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 98) :: Init_int8 (Int.repr 108) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 99) ::
                Init_int8 (Int.repr 107) :: Init_int8 (Int.repr 44) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 37) ::
                Init_int8 (Int.repr 53) :: Init_int8 (Int.repr 46) ::
                Init_int8 (Int.repr 50) :: Init_int8 (Int.repr 102) ::
                Init_int8 (Int.repr 10) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_7 := {|
  gvar_info := (tarray tschar 44);
  gvar_init := (Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 37) :: Init_int8 (Int.repr 100) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 112) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 110) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 44) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 37) ::
                Init_int8 (Int.repr 100) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 100) ::
                Init_int8 (Int.repr 44) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 37) :: Init_int8 (Int.repr 100) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 99) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 110) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 100) ::
                Init_int8 (Int.repr 10) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_3 := {|
  gvar_info := (tarray tschar 24);
  gvar_init := (Init_int8 (Int.repr 37) :: Init_int8 (Int.repr 54) ::
                Init_int8 (Int.repr 100) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 117) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 108) :: Init_int8 (Int.repr 118) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 100) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 103) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 10) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_4 := {|
  gvar_info := (tarray tschar 34);
  gvar_init := (Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 99) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 110) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 117) :: Init_int8 (Int.repr 99) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 110) :: Init_int8 (Int.repr 103) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 98) ::
                Init_int8 (Int.repr 108) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 99) :: Init_int8 (Int.repr 107) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 46) ::
                Init_int8 (Int.repr 46) :: Init_int8 (Int.repr 46) ::
                Init_int8 (Int.repr 10) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_2 := {|
  gvar_info := (tarray tschar 23);
  gvar_init := (Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 100) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 112) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 104) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 37) :: Init_int8 (Int.repr 54) ::
                Init_int8 (Int.repr 100) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 104) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_6 := {|
  gvar_info := (tarray tschar 48);
  gvar_init := (Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 113) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 91) :: Init_int8 (Int.repr 48) ::
                Init_int8 (Int.repr 120) :: Init_int8 (Int.repr 37) ::
                Init_int8 (Int.repr 120) :: Init_int8 (Int.repr 44) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 48) ::
                Init_int8 (Int.repr 120) :: Init_int8 (Int.repr 37) ::
                Init_int8 (Int.repr 120) :: Init_int8 (Int.repr 93) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 100) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 37) :: Init_int8 (Int.repr 100) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 104) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 37) :: Init_int8 (Int.repr 100) ::
                Init_int8 (Int.repr 10) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_5 := {|
  gvar_info := (tarray tschar 34);
  gvar_init := (Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 109) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 108) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 46) ::
                Init_int8 (Int.repr 46) :: Init_int8 (Int.repr 46) ::
                Init_int8 (Int.repr 10) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_9 := {|
  gvar_info := (tarray tschar 54);
  gvar_init := (Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 112) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 118) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 59) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 117) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 103) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 102) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 108) :: Init_int8 (Int.repr 108) ::
                Init_int8 (Int.repr 98) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 99) :: Init_int8 (Int.repr 107) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 110) :: Init_int8 (Int.repr 103) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 108) :: Init_int8 (Int.repr 103) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 104) :: Init_int8 (Int.repr 109) ::
                Init_int8 (Int.repr 10) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v_stderr := {|
  gvar_info := (tptr (Tstruct __IO_FILE noattr));
  gvar_init := nil;
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition f_fallbackSimpleSort := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_fmap, (tptr tuint)) :: (_eclass, (tptr tuint)) ::
                (_lo, tint) :: (_hi, tint) :: nil);
  fn_vars := nil;
  fn_temps := ((_i, tint) :: (_j, tint) :: (_tmp, tint) ::
               (_ec_tmp, tuint) :: (_t'2, tint) :: (_t'1, tint) ::
               (_t'8, tuint) :: (_t'7, tuint) :: (_t'6, tuint) ::
               (_t'5, tuint) :: (_t'4, tuint) :: (_t'3, tuint) :: nil);
  fn_body :=
(Ssequence
  (Sifthenelse (Ebinop Oeq (Etempvar _lo tint) (Etempvar _hi tint) tint)
    (Sreturn None)
    Sskip)
  (Ssequence
    (Sifthenelse (Ebinop Ogt
                   (Ebinop Osub (Etempvar _hi tint) (Etempvar _lo tint) tint)
                   (Econst_int (Int.repr 3) tint) tint)
      (Ssequence
        (Sset _i
          (Ebinop Osub (Etempvar _hi tint) (Econst_int (Int.repr 4) tint)
            tint))
        (Sloop
          (Ssequence
            (Sifthenelse (Ebinop Oge (Etempvar _i tint) (Etempvar _lo tint)
                           tint)
              Sskip
              Sbreak)
            (Ssequence
              (Sset _tmp
                (Ederef
                  (Ebinop Oadd (Etempvar _fmap (tptr tuint))
                    (Etempvar _i tint) (tptr tuint)) tuint))
              (Ssequence
                (Sset _ec_tmp
                  (Ederef
                    (Ebinop Oadd (Etempvar _eclass (tptr tuint))
                      (Etempvar _tmp tint) (tptr tuint)) tuint))
                (Ssequence
                  (Ssequence
                    (Sset _j
                      (Ebinop Oadd (Etempvar _i tint)
                        (Econst_int (Int.repr 4) tint) tint))
                    (Sloop
                      (Ssequence
                        (Ssequence
                          (Sifthenelse (Ebinop Ole (Etempvar _j tint)
                                         (Etempvar _hi tint) tint)
                            (Ssequence
                              (Sset _t'7
                                (Ederef
                                  (Ebinop Oadd (Etempvar _fmap (tptr tuint))
                                    (Etempvar _j tint) (tptr tuint)) tuint))
                              (Ssequence
                                (Sset _t'8
                                  (Ederef
                                    (Ebinop Oadd
                                      (Etempvar _eclass (tptr tuint))
                                      (Etempvar _t'7 tuint) (tptr tuint))
                                    tuint))
                                (Sset _t'1
                                  (Ecast
                                    (Ebinop Ogt (Etempvar _ec_tmp tuint)
                                      (Etempvar _t'8 tuint) tint) tbool))))
                            (Sset _t'1 (Econst_int (Int.repr 0) tint)))
                          (Sifthenelse (Etempvar _t'1 tint) Sskip Sbreak))
                        (Ssequence
                          (Sset _t'6
                            (Ederef
                              (Ebinop Oadd (Etempvar _fmap (tptr tuint))
                                (Etempvar _j tint) (tptr tuint)) tuint))
                          (Sassign
                            (Ederef
                              (Ebinop Oadd (Etempvar _fmap (tptr tuint))
                                (Ebinop Osub (Etempvar _j tint)
                                  (Econst_int (Int.repr 4) tint) tint)
                                (tptr tuint)) tuint) (Etempvar _t'6 tuint))))
                      (Sset _j
                        (Ebinop Oadd (Etempvar _j tint)
                          (Econst_int (Int.repr 4) tint) tint))))
                  (Sassign
                    (Ederef
                      (Ebinop Oadd (Etempvar _fmap (tptr tuint))
                        (Ebinop Osub (Etempvar _j tint)
                          (Econst_int (Int.repr 4) tint) tint) (tptr tuint))
                      tuint) (Etempvar _tmp tint))))))
          (Sset _i
            (Ebinop Osub (Etempvar _i tint) (Econst_int (Int.repr 1) tint)
              tint))))
      Sskip)
    (Ssequence
      (Sset _i
        (Ebinop Osub (Etempvar _hi tint) (Econst_int (Int.repr 1) tint) tint))
      (Sloop
        (Ssequence
          (Sifthenelse (Ebinop Oge (Etempvar _i tint) (Etempvar _lo tint)
                         tint)
            Sskip
            Sbreak)
          (Ssequence
            (Sset _tmp
              (Ederef
                (Ebinop Oadd (Etempvar _fmap (tptr tuint)) (Etempvar _i tint)
                  (tptr tuint)) tuint))
            (Ssequence
              (Sset _ec_tmp
                (Ederef
                  (Ebinop Oadd (Etempvar _eclass (tptr tuint))
                    (Etempvar _tmp tint) (tptr tuint)) tuint))
              (Ssequence
                (Ssequence
                  (Sset _j
                    (Ebinop Oadd (Etempvar _i tint)
                      (Econst_int (Int.repr 1) tint) tint))
                  (Sloop
                    (Ssequence
                      (Ssequence
                        (Sifthenelse (Ebinop Ole (Etempvar _j tint)
                                       (Etempvar _hi tint) tint)
                          (Ssequence
                            (Sset _t'4
                              (Ederef
                                (Ebinop Oadd (Etempvar _fmap (tptr tuint))
                                  (Etempvar _j tint) (tptr tuint)) tuint))
                            (Ssequence
                              (Sset _t'5
                                (Ederef
                                  (Ebinop Oadd
                                    (Etempvar _eclass (tptr tuint))
                                    (Etempvar _t'4 tuint) (tptr tuint))
                                  tuint))
                              (Sset _t'2
                                (Ecast
                                  (Ebinop Ogt (Etempvar _ec_tmp tuint)
                                    (Etempvar _t'5 tuint) tint) tbool))))
                          (Sset _t'2 (Econst_int (Int.repr 0) tint)))
                        (Sifthenelse (Etempvar _t'2 tint) Sskip Sbreak))
                      (Ssequence
                        (Sset _t'3
                          (Ederef
                            (Ebinop Oadd (Etempvar _fmap (tptr tuint))
                              (Etempvar _j tint) (tptr tuint)) tuint))
                        (Sassign
                          (Ederef
                            (Ebinop Oadd (Etempvar _fmap (tptr tuint))
                              (Ebinop Osub (Etempvar _j tint)
                                (Econst_int (Int.repr 1) tint) tint)
                              (tptr tuint)) tuint) (Etempvar _t'3 tuint))))
                    (Sset _j
                      (Ebinop Oadd (Etempvar _j tint)
                        (Econst_int (Int.repr 1) tint) tint))))
                (Sassign
                  (Ederef
                    (Ebinop Oadd (Etempvar _fmap (tptr tuint))
                      (Ebinop Osub (Etempvar _j tint)
                        (Econst_int (Int.repr 1) tint) tint) (tptr tuint))
                    tuint) (Etempvar _tmp tint))))))
        (Sset _i
          (Ebinop Osub (Etempvar _i tint) (Econst_int (Int.repr 1) tint)
            tint))))))
|}.

Definition f_fallbackQSort3 := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_fmap, (tptr tuint)) :: (_eclass, (tptr tuint)) ::
                (_loSt, tint) :: (_hiSt, tint) :: nil);
  fn_vars := ((_stackLo, (tarray tint 100)) ::
              (_stackHi, (tarray tint 100)) :: nil);
  fn_temps := ((_unLo, tint) :: (_unHi, tint) :: (_ltLo, tint) ::
               (_gtHi, tint) :: (_n, tint) :: (_m, tint) :: (_sp, tint) ::
               (_lo, tint) :: (_hi, tint) :: (_med, tuint) :: (_r, tuint) ::
               (_r3, tuint) :: (_zztmp, tint) :: (_zztmp__1, tint) ::
               (_zztmp__2, tint) :: (_yyp1, tint) :: (_yyp2, tint) ::
               (_yyn, tint) :: (_zztmp__3, tint) :: (_yyp1__1, tint) ::
               (_yyp2__1, tint) :: (_yyn__1, tint) :: (_zztmp__4, tint) ::
               (_t'4, tint) :: (_t'3, tint) :: (_t'2, tint) ::
               (_t'1, tint) :: (_t'16, tuint) :: (_t'15, tuint) ::
               (_t'14, tuint) :: (_t'13, tuint) :: (_t'12, tuint) ::
               (_t'11, tuint) :: (_t'10, tuint) :: (_t'9, tuint) ::
               (_t'8, tuint) :: (_t'7, tuint) :: (_t'6, tuint) ::
               (_t'5, tuint) :: nil);
  fn_body :=
(Ssequence
  (Sset _r (Econst_int (Int.repr 0) tint))
  (Ssequence
    (Sset _sp (Econst_int (Int.repr 0) tint))
    (Ssequence
      (Ssequence
        (Sassign
          (Ederef
            (Ebinop Oadd (Evar _stackLo (tarray tint 100))
              (Etempvar _sp tint) (tptr tint)) tint) (Etempvar _loSt tint))
        (Ssequence
          (Sassign
            (Ederef
              (Ebinop Oadd (Evar _stackHi (tarray tint 100))
                (Etempvar _sp tint) (tptr tint)) tint) (Etempvar _hiSt tint))
          (Sset _sp
            (Ebinop Oadd (Etempvar _sp tint) (Econst_int (Int.repr 1) tint)
              tint))))
      (Swhile
        (Ebinop Ogt (Etempvar _sp tint) (Econst_int (Int.repr 0) tint) tint)
        (Ssequence
          (Sifthenelse (Eunop Onotbool
                         (Ebinop Olt (Etempvar _sp tint)
                           (Ebinop Osub (Econst_int (Int.repr 100) tint)
                             (Econst_int (Int.repr 1) tint) tint) tint) tint)
            (Scall None
              (Evar _BZ2_bz__AssertH__fail (Tfunction (tint :: nil) tvoid
                                             cc_default))
              ((Econst_int (Int.repr 1004) tint) :: nil))
            Sskip)
          (Ssequence
            (Ssequence
              (Sset _sp
                (Ebinop Osub (Etempvar _sp tint)
                  (Econst_int (Int.repr 1) tint) tint))
              (Ssequence
                (Sset _lo
                  (Ederef
                    (Ebinop Oadd (Evar _stackLo (tarray tint 100))
                      (Etempvar _sp tint) (tptr tint)) tint))
                (Sset _hi
                  (Ederef
                    (Ebinop Oadd (Evar _stackHi (tarray tint 100))
                      (Etempvar _sp tint) (tptr tint)) tint))))
            (Ssequence
              (Sifthenelse (Ebinop Olt
                             (Ebinop Osub (Etempvar _hi tint)
                               (Etempvar _lo tint) tint)
                             (Econst_int (Int.repr 10) tint) tint)
                (Ssequence
                  (Scall None
                    (Evar _fallbackSimpleSort (Tfunction
                                                ((tptr tuint) ::
                                                 (tptr tuint) :: tint ::
                                                 tint :: nil) tvoid
                                                cc_default))
                    ((Etempvar _fmap (tptr tuint)) ::
                     (Etempvar _eclass (tptr tuint)) ::
                     (Etempvar _lo tint) :: (Etempvar _hi tint) :: nil))
                  Scontinue)
                Sskip)
              (Ssequence
                (Sset _r
                  (Ebinop Omod
                    (Ebinop Oadd
                      (Ebinop Omul (Etempvar _r tuint)
                        (Econst_int (Int.repr 7621) tint) tuint)
                      (Econst_int (Int.repr 1) tint) tuint)
                    (Econst_int (Int.repr 32768) tint) tuint))
                (Ssequence
                  (Sset _r3
                    (Ebinop Omod (Etempvar _r tuint)
                      (Econst_int (Int.repr 3) tint) tuint))
                  (Ssequence
                    (Sifthenelse (Ebinop Oeq (Etempvar _r3 tuint)
                                   (Econst_int (Int.repr 0) tint) tint)
                      (Ssequence
                        (Sset _t'16
                          (Ederef
                            (Ebinop Oadd (Etempvar _fmap (tptr tuint))
                              (Etempvar _lo tint) (tptr tuint)) tuint))
                        (Sset _med
                          (Ederef
                            (Ebinop Oadd (Etempvar _eclass (tptr tuint))
                              (Etempvar _t'16 tuint) (tptr tuint)) tuint)))
                      (Sifthenelse (Ebinop Oeq (Etempvar _r3 tuint)
                                     (Econst_int (Int.repr 1) tint) tint)
                        (Ssequence
                          (Sset _t'15
                            (Ederef
                              (Ebinop Oadd (Etempvar _fmap (tptr tuint))
                                (Ebinop Oshr
                                  (Ebinop Oadd (Etempvar _lo tint)
                                    (Etempvar _hi tint) tint)
                                  (Econst_int (Int.repr 1) tint) tint)
                                (tptr tuint)) tuint))
                          (Sset _med
                            (Ederef
                              (Ebinop Oadd (Etempvar _eclass (tptr tuint))
                                (Etempvar _t'15 tuint) (tptr tuint)) tuint)))
                        (Ssequence
                          (Sset _t'14
                            (Ederef
                              (Ebinop Oadd (Etempvar _fmap (tptr tuint))
                                (Etempvar _hi tint) (tptr tuint)) tuint))
                          (Sset _med
                            (Ederef
                              (Ebinop Oadd (Etempvar _eclass (tptr tuint))
                                (Etempvar _t'14 tuint) (tptr tuint)) tuint)))))
                    (Ssequence
                      (Ssequence
                        (Ssequence
                          (Sset _t'1 (Ecast (Etempvar _lo tint) tint))
                          (Sset _ltLo (Etempvar _t'1 tint)))
                        (Sset _unLo (Etempvar _t'1 tint)))
                      (Ssequence
                        (Ssequence
                          (Ssequence
                            (Sset _t'2 (Ecast (Etempvar _hi tint) tint))
                            (Sset _gtHi (Etempvar _t'2 tint)))
                          (Sset _unHi (Etempvar _t'2 tint)))
                        (Ssequence
                          (Sloop
                            (Ssequence
                              Sskip
                              (Ssequence
                                (Sloop
                                  (Ssequence
                                    Sskip
                                    (Ssequence
                                      (Sifthenelse (Ebinop Ogt
                                                     (Etempvar _unLo tint)
                                                     (Etempvar _unHi tint)
                                                     tint)
                                        Sbreak
                                        Sskip)
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'12
                                            (Ederef
                                              (Ebinop Oadd
                                                (Etempvar _fmap (tptr tuint))
                                                (Etempvar _unLo tint)
                                                (tptr tuint)) tuint))
                                          (Ssequence
                                            (Sset _t'13
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Etempvar _eclass (tptr tuint))
                                                  (Etempvar _t'12 tuint)
                                                  (tptr tuint)) tuint))
                                            (Sset _n
                                              (Ebinop Osub
                                                (Ecast (Etempvar _t'13 tuint)
                                                  tint)
                                                (Ecast (Etempvar _med tuint)
                                                  tint) tint))))
                                        (Ssequence
                                          (Sifthenelse (Ebinop Oeq
                                                         (Etempvar _n tint)
                                                         (Econst_int (Int.repr 0) tint)
                                                         tint)
                                            (Ssequence
                                              (Ssequence
                                                (Sset _zztmp
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Etempvar _fmap (tptr tuint))
                                                      (Etempvar _unLo tint)
                                                      (tptr tuint)) tuint))
                                                (Ssequence
                                                  (Ssequence
                                                    (Sset _t'11
                                                      (Ederef
                                                        (Ebinop Oadd
                                                          (Etempvar _fmap (tptr tuint))
                                                          (Etempvar _ltLo tint)
                                                          (tptr tuint))
                                                        tuint))
                                                    (Sassign
                                                      (Ederef
                                                        (Ebinop Oadd
                                                          (Etempvar _fmap (tptr tuint))
                                                          (Etempvar _unLo tint)
                                                          (tptr tuint))
                                                        tuint)
                                                      (Etempvar _t'11 tuint)))
                                                  (Sassign
                                                    (Ederef
                                                      (Ebinop Oadd
                                                        (Etempvar _fmap (tptr tuint))
                                                        (Etempvar _ltLo tint)
                                                        (tptr tuint)) tuint)
                                                    (Etempvar _zztmp tint))))
                                              (Ssequence
                                                (Sset _ltLo
                                                  (Ebinop Oadd
                                                    (Etempvar _ltLo tint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tint))
                                                (Ssequence
                                                  (Sset _unLo
                                                    (Ebinop Oadd
                                                      (Etempvar _unLo tint)
                                                      (Econst_int (Int.repr 1) tint)
                                                      tint))
                                                  Scontinue)))
                                            Sskip)
                                          (Ssequence
                                            (Sifthenelse (Ebinop Ogt
                                                           (Etempvar _n tint)
                                                           (Econst_int (Int.repr 0) tint)
                                                           tint)
                                              Sbreak
                                              Sskip)
                                            (Sset _unLo
                                              (Ebinop Oadd
                                                (Etempvar _unLo tint)
                                                (Econst_int (Int.repr 1) tint)
                                                tint)))))))
                                  Sskip)
                                (Ssequence
                                  (Sloop
                                    (Ssequence
                                      Sskip
                                      (Ssequence
                                        (Sifthenelse (Ebinop Ogt
                                                       (Etempvar _unLo tint)
                                                       (Etempvar _unHi tint)
                                                       tint)
                                          Sbreak
                                          Sskip)
                                        (Ssequence
                                          (Ssequence
                                            (Sset _t'9
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Etempvar _fmap (tptr tuint))
                                                  (Etempvar _unHi tint)
                                                  (tptr tuint)) tuint))
                                            (Ssequence
                                              (Sset _t'10
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Etempvar _eclass (tptr tuint))
                                                    (Etempvar _t'9 tuint)
                                                    (tptr tuint)) tuint))
                                              (Sset _n
                                                (Ebinop Osub
                                                  (Ecast
                                                    (Etempvar _t'10 tuint)
                                                    tint)
                                                  (Ecast
                                                    (Etempvar _med tuint)
                                                    tint) tint))))
                                          (Ssequence
                                            (Sifthenelse (Ebinop Oeq
                                                           (Etempvar _n tint)
                                                           (Econst_int (Int.repr 0) tint)
                                                           tint)
                                              (Ssequence
                                                (Ssequence
                                                  (Sset _zztmp__1
                                                    (Ederef
                                                      (Ebinop Oadd
                                                        (Etempvar _fmap (tptr tuint))
                                                        (Etempvar _unHi tint)
                                                        (tptr tuint)) tuint))
                                                  (Ssequence
                                                    (Ssequence
                                                      (Sset _t'8
                                                        (Ederef
                                                          (Ebinop Oadd
                                                            (Etempvar _fmap (tptr tuint))
                                                            (Etempvar _gtHi tint)
                                                            (tptr tuint))
                                                          tuint))
                                                      (Sassign
                                                        (Ederef
                                                          (Ebinop Oadd
                                                            (Etempvar _fmap (tptr tuint))
                                                            (Etempvar _unHi tint)
                                                            (tptr tuint))
                                                          tuint)
                                                        (Etempvar _t'8 tuint)))
                                                    (Sassign
                                                      (Ederef
                                                        (Ebinop Oadd
                                                          (Etempvar _fmap (tptr tuint))
                                                          (Etempvar _gtHi tint)
                                                          (tptr tuint))
                                                        tuint)
                                                      (Etempvar _zztmp__1 tint))))
                                                (Ssequence
                                                  (Sset _gtHi
                                                    (Ebinop Osub
                                                      (Etempvar _gtHi tint)
                                                      (Econst_int (Int.repr 1) tint)
                                                      tint))
                                                  (Ssequence
                                                    (Sset _unHi
                                                      (Ebinop Osub
                                                        (Etempvar _unHi tint)
                                                        (Econst_int (Int.repr 1) tint)
                                                        tint))
                                                    Scontinue)))
                                              Sskip)
                                            (Ssequence
                                              (Sifthenelse (Ebinop Olt
                                                             (Etempvar _n tint)
                                                             (Econst_int (Int.repr 0) tint)
                                                             tint)
                                                Sbreak
                                                Sskip)
                                              (Sset _unHi
                                                (Ebinop Osub
                                                  (Etempvar _unHi tint)
                                                  (Econst_int (Int.repr 1) tint)
                                                  tint)))))))
                                    Sskip)
                                  (Ssequence
                                    (Sifthenelse (Ebinop Ogt
                                                   (Etempvar _unLo tint)
                                                   (Etempvar _unHi tint)
                                                   tint)
                                      Sbreak
                                      Sskip)
                                    (Ssequence
                                      (Ssequence
                                        (Sset _zztmp__2
                                          (Ederef
                                            (Ebinop Oadd
                                              (Etempvar _fmap (tptr tuint))
                                              (Etempvar _unLo tint)
                                              (tptr tuint)) tuint))
                                        (Ssequence
                                          (Ssequence
                                            (Sset _t'7
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Etempvar _fmap (tptr tuint))
                                                  (Etempvar _unHi tint)
                                                  (tptr tuint)) tuint))
                                            (Sassign
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Etempvar _fmap (tptr tuint))
                                                  (Etempvar _unLo tint)
                                                  (tptr tuint)) tuint)
                                              (Etempvar _t'7 tuint)))
                                          (Sassign
                                            (Ederef
                                              (Ebinop Oadd
                                                (Etempvar _fmap (tptr tuint))
                                                (Etempvar _unHi tint)
                                                (tptr tuint)) tuint)
                                            (Etempvar _zztmp__2 tint))))
                                      (Ssequence
                                        (Sset _unLo
                                          (Ebinop Oadd (Etempvar _unLo tint)
                                            (Econst_int (Int.repr 1) tint)
                                            tint))
                                        (Sset _unHi
                                          (Ebinop Osub (Etempvar _unHi tint)
                                            (Econst_int (Int.repr 1) tint)
                                            tint))))))))
                            Sskip)
                          (Ssequence
                            (Sifthenelse (Ebinop Olt (Etempvar _gtHi tint)
                                           (Etempvar _ltLo tint) tint)
                              Scontinue
                              Sskip)
                            (Ssequence
                              (Ssequence
                                (Sifthenelse (Ebinop Olt
                                               (Ebinop Osub
                                                 (Etempvar _ltLo tint)
                                                 (Etempvar _lo tint) tint)
                                               (Ebinop Osub
                                                 (Etempvar _unLo tint)
                                                 (Etempvar _ltLo tint) tint)
                                               tint)
                                  (Sset _t'3
                                    (Ecast
                                      (Ebinop Osub (Etempvar _ltLo tint)
                                        (Etempvar _lo tint) tint) tint))
                                  (Sset _t'3
                                    (Ecast
                                      (Ebinop Osub (Etempvar _unLo tint)
                                        (Etempvar _ltLo tint) tint) tint)))
                                (Sset _n (Etempvar _t'3 tint)))
                              (Ssequence
                                (Ssequence
                                  (Sset _yyp1 (Etempvar _lo tint))
                                  (Ssequence
                                    (Sset _yyp2
                                      (Ebinop Osub (Etempvar _unLo tint)
                                        (Etempvar _n tint) tint))
                                    (Ssequence
                                      (Sset _yyn (Etempvar _n tint))
                                      (Swhile
                                        (Ebinop Ogt (Etempvar _yyn tint)
                                          (Econst_int (Int.repr 0) tint)
                                          tint)
                                        (Ssequence
                                          (Ssequence
                                            (Sset _zztmp__3
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Etempvar _fmap (tptr tuint))
                                                  (Etempvar _yyp1 tint)
                                                  (tptr tuint)) tuint))
                                            (Ssequence
                                              (Ssequence
                                                (Sset _t'6
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Etempvar _fmap (tptr tuint))
                                                      (Etempvar _yyp2 tint)
                                                      (tptr tuint)) tuint))
                                                (Sassign
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Etempvar _fmap (tptr tuint))
                                                      (Etempvar _yyp1 tint)
                                                      (tptr tuint)) tuint)
                                                  (Etempvar _t'6 tuint)))
                                              (Sassign
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Etempvar _fmap (tptr tuint))
                                                    (Etempvar _yyp2 tint)
                                                    (tptr tuint)) tuint)
                                                (Etempvar _zztmp__3 tint))))
                                          (Ssequence
                                            (Sset _yyp1
                                              (Ebinop Oadd
                                                (Etempvar _yyp1 tint)
                                                (Econst_int (Int.repr 1) tint)
                                                tint))
                                            (Ssequence
                                              (Sset _yyp2
                                                (Ebinop Oadd
                                                  (Etempvar _yyp2 tint)
                                                  (Econst_int (Int.repr 1) tint)
                                                  tint))
                                              (Sset _yyn
                                                (Ebinop Osub
                                                  (Etempvar _yyn tint)
                                                  (Econst_int (Int.repr 1) tint)
                                                  tint)))))))))
                                (Ssequence
                                  (Ssequence
                                    (Sifthenelse (Ebinop Olt
                                                   (Ebinop Osub
                                                     (Etempvar _hi tint)
                                                     (Etempvar _gtHi tint)
                                                     tint)
                                                   (Ebinop Osub
                                                     (Etempvar _gtHi tint)
                                                     (Etempvar _unHi tint)
                                                     tint) tint)
                                      (Sset _t'4
                                        (Ecast
                                          (Ebinop Osub (Etempvar _hi tint)
                                            (Etempvar _gtHi tint) tint) tint))
                                      (Sset _t'4
                                        (Ecast
                                          (Ebinop Osub (Etempvar _gtHi tint)
                                            (Etempvar _unHi tint) tint) tint)))
                                    (Sset _m (Etempvar _t'4 tint)))
                                  (Ssequence
                                    (Ssequence
                                      (Sset _yyp1__1 (Etempvar _unLo tint))
                                      (Ssequence
                                        (Sset _yyp2__1
                                          (Ebinop Oadd
                                            (Ebinop Osub (Etempvar _hi tint)
                                              (Etempvar _m tint) tint)
                                            (Econst_int (Int.repr 1) tint)
                                            tint))
                                        (Ssequence
                                          (Sset _yyn__1 (Etempvar _m tint))
                                          (Swhile
                                            (Ebinop Ogt
                                              (Etempvar _yyn__1 tint)
                                              (Econst_int (Int.repr 0) tint)
                                              tint)
                                            (Ssequence
                                              (Ssequence
                                                (Sset _zztmp__4
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Etempvar _fmap (tptr tuint))
                                                      (Etempvar _yyp1__1 tint)
                                                      (tptr tuint)) tuint))
                                                (Ssequence
                                                  (Ssequence
                                                    (Sset _t'5
                                                      (Ederef
                                                        (Ebinop Oadd
                                                          (Etempvar _fmap (tptr tuint))
                                                          (Etempvar _yyp2__1 tint)
                                                          (tptr tuint))
                                                        tuint))
                                                    (Sassign
                                                      (Ederef
                                                        (Ebinop Oadd
                                                          (Etempvar _fmap (tptr tuint))
                                                          (Etempvar _yyp1__1 tint)
                                                          (tptr tuint))
                                                        tuint)
                                                      (Etempvar _t'5 tuint)))
                                                  (Sassign
                                                    (Ederef
                                                      (Ebinop Oadd
                                                        (Etempvar _fmap (tptr tuint))
                                                        (Etempvar _yyp2__1 tint)
                                                        (tptr tuint)) tuint)
                                                    (Etempvar _zztmp__4 tint))))
                                              (Ssequence
                                                (Sset _yyp1__1
                                                  (Ebinop Oadd
                                                    (Etempvar _yyp1__1 tint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tint))
                                                (Ssequence
                                                  (Sset _yyp2__1
                                                    (Ebinop Oadd
                                                      (Etempvar _yyp2__1 tint)
                                                      (Econst_int (Int.repr 1) tint)
                                                      tint))
                                                  (Sset _yyn__1
                                                    (Ebinop Osub
                                                      (Etempvar _yyn__1 tint)
                                                      (Econst_int (Int.repr 1) tint)
                                                      tint)))))))))
                                    (Ssequence
                                      (Sset _n
                                        (Ebinop Osub
                                          (Ebinop Osub
                                            (Ebinop Oadd (Etempvar _lo tint)
                                              (Etempvar _unLo tint) tint)
                                            (Etempvar _ltLo tint) tint)
                                          (Econst_int (Int.repr 1) tint)
                                          tint))
                                      (Ssequence
                                        (Sset _m
                                          (Ebinop Oadd
                                            (Ebinop Osub (Etempvar _hi tint)
                                              (Ebinop Osub
                                                (Etempvar _gtHi tint)
                                                (Etempvar _unHi tint) tint)
                                              tint)
                                            (Econst_int (Int.repr 1) tint)
                                            tint))
                                        (Sifthenelse (Ebinop Ogt
                                                       (Ebinop Osub
                                                         (Etempvar _n tint)
                                                         (Etempvar _lo tint)
                                                         tint)
                                                       (Ebinop Osub
                                                         (Etempvar _hi tint)
                                                         (Etempvar _m tint)
                                                         tint) tint)
                                          (Ssequence
                                            (Ssequence
                                              (Sassign
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Evar _stackLo (tarray tint 100))
                                                    (Etempvar _sp tint)
                                                    (tptr tint)) tint)
                                                (Etempvar _lo tint))
                                              (Ssequence
                                                (Sassign
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Evar _stackHi (tarray tint 100))
                                                      (Etempvar _sp tint)
                                                      (tptr tint)) tint)
                                                  (Etempvar _n tint))
                                                (Sset _sp
                                                  (Ebinop Oadd
                                                    (Etempvar _sp tint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tint))))
                                            (Ssequence
                                              (Sassign
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Evar _stackLo (tarray tint 100))
                                                    (Etempvar _sp tint)
                                                    (tptr tint)) tint)
                                                (Etempvar _m tint))
                                              (Ssequence
                                                (Sassign
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Evar _stackHi (tarray tint 100))
                                                      (Etempvar _sp tint)
                                                      (tptr tint)) tint)
                                                  (Etempvar _hi tint))
                                                (Sset _sp
                                                  (Ebinop Oadd
                                                    (Etempvar _sp tint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tint)))))
                                          (Ssequence
                                            (Ssequence
                                              (Sassign
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Evar _stackLo (tarray tint 100))
                                                    (Etempvar _sp tint)
                                                    (tptr tint)) tint)
                                                (Etempvar _m tint))
                                              (Ssequence
                                                (Sassign
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Evar _stackHi (tarray tint 100))
                                                      (Etempvar _sp tint)
                                                      (tptr tint)) tint)
                                                  (Etempvar _hi tint))
                                                (Sset _sp
                                                  (Ebinop Oadd
                                                    (Etempvar _sp tint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tint))))
                                            (Ssequence
                                              (Sassign
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Evar _stackLo (tarray tint 100))
                                                    (Etempvar _sp tint)
                                                    (tptr tint)) tint)
                                                (Etempvar _lo tint))
                                              (Ssequence
                                                (Sassign
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Evar _stackHi (tarray tint 100))
                                                      (Etempvar _sp tint)
                                                      (tptr tint)) tint)
                                                  (Etempvar _n tint))
                                                (Sset _sp
                                                  (Ebinop Oadd
                                                    (Etempvar _sp tint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tint))))))))))))))))))))))))))
|}.

Definition f_fallbackSort := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_fmap, (tptr tuint)) :: (_eclass, (tptr tuint)) ::
                (_bhtab, (tptr tuint)) :: (_nblock, tint) :: (_verb, tint) ::
                nil);
  fn_vars := ((_ftab, (tarray tint 257)) :: (_ftabCopy, (tarray tint 256)) ::
              nil);
  fn_temps := ((_H, tint) :: (_i, tint) :: (_j, tint) :: (_k, tint) ::
               (_l, tint) :: (_r, tint) :: (_cc, tint) :: (_cc1, tint) ::
               (_nNotDone, tint) :: (_nBhtab, tint) ::
               (_eclass8, (tptr tuchar)) :: (_t'3, tint) :: (_t'2, tint) ::
               (_t'1, tint) :: (_t'35, (tptr (Tstruct __IO_FILE noattr))) ::
               (_t'34, tint) :: (_t'33, tuchar) :: (_t'32, tuchar) ::
               (_t'31, tint) :: (_t'30, tint) :: (_t'29, tint) ::
               (_t'28, tint) :: (_t'27, tint) :: (_t'26, tuint) ::
               (_t'25, tint) :: (_t'24, tint) :: (_t'23, tuint) ::
               (_t'22, tuint) ::
               (_t'21, (tptr (Tstruct __IO_FILE noattr))) ::
               (_t'20, tuint) :: (_t'19, tuint) :: (_t'18, tuint) ::
               (_t'17, tuint) :: (_t'16, tuint) :: (_t'15, tuint) ::
               (_t'14, tuint) :: (_t'13, tuint) :: (_t'12, tuint) ::
               (_t'11, tuint) :: (_t'10, tuint) :: (_t'9, tuint) ::
               (_t'8, (tptr (Tstruct __IO_FILE noattr))) ::
               (_t'7, (tptr (Tstruct __IO_FILE noattr))) :: (_t'6, tint) ::
               (_t'5, tint) :: (_t'4, tuint) :: nil);
  fn_body :=
(Ssequence
  (Sset _eclass8 (Ecast (Etempvar _eclass (tptr tuint)) (tptr tuchar)))
  (Ssequence
    (Sifthenelse (Ebinop Oge (Etempvar _verb tint)
                   (Econst_int (Int.repr 4) tint) tint)
      (Ssequence
        (Sset _t'35 (Evar _stderr (tptr (Tstruct __IO_FILE noattr))))
        (Scall None
          (Evar _fprintf (Tfunction
                           ((tptr (Tstruct __IO_FILE noattr)) ::
                            (tptr tschar) :: nil) tint
                           {|cc_vararg:=(Some 2); cc_unproto:=false; cc_structret:=false|}))
          ((Etempvar _t'35 (tptr (Tstruct __IO_FILE noattr))) ::
           (Evar ___stringlit_1 (tarray tschar 28)) :: nil)))
      Sskip)
    (Ssequence
      (Ssequence
        (Sset _i (Econst_int (Int.repr 0) tint))
        (Sloop
          (Ssequence
            (Sifthenelse (Ebinop Olt (Etempvar _i tint)
                           (Econst_int (Int.repr 257) tint) tint)
              Sskip
              Sbreak)
            (Sassign
              (Ederef
                (Ebinop Oadd (Evar _ftab (tarray tint 257))
                  (Etempvar _i tint) (tptr tint)) tint)
              (Econst_int (Int.repr 0) tint)))
          (Sset _i
            (Ebinop Oadd (Etempvar _i tint) (Econst_int (Int.repr 1) tint)
              tint))))
      (Ssequence
        (Ssequence
          (Sset _i (Econst_int (Int.repr 0) tint))
          (Sloop
            (Ssequence
              (Sifthenelse (Ebinop Olt (Etempvar _i tint)
                             (Etempvar _nblock tint) tint)
                Sskip
                Sbreak)
              (Ssequence
                (Sset _t'32
                  (Ederef
                    (Ebinop Oadd (Etempvar _eclass8 (tptr tuchar))
                      (Etempvar _i tint) (tptr tuchar)) tuchar))
                (Ssequence
                  (Sset _t'33
                    (Ederef
                      (Ebinop Oadd (Etempvar _eclass8 (tptr tuchar))
                        (Etempvar _i tint) (tptr tuchar)) tuchar))
                  (Ssequence
                    (Sset _t'34
                      (Ederef
                        (Ebinop Oadd (Evar _ftab (tarray tint 257))
                          (Etempvar _t'33 tuchar) (tptr tint)) tint))
                    (Sassign
                      (Ederef
                        (Ebinop Oadd (Evar _ftab (tarray tint 257))
                          (Etempvar _t'32 tuchar) (tptr tint)) tint)
                      (Ebinop Oadd (Etempvar _t'34 tint)
                        (Econst_int (Int.repr 1) tint) tint))))))
            (Sset _i
              (Ebinop Oadd (Etempvar _i tint) (Econst_int (Int.repr 1) tint)
                tint))))
        (Ssequence
          (Ssequence
            (Sset _i (Econst_int (Int.repr 0) tint))
            (Sloop
              (Ssequence
                (Sifthenelse (Ebinop Olt (Etempvar _i tint)
                               (Econst_int (Int.repr 256) tint) tint)
                  Sskip
                  Sbreak)
                (Ssequence
                  (Sset _t'31
                    (Ederef
                      (Ebinop Oadd (Evar _ftab (tarray tint 257))
                        (Etempvar _i tint) (tptr tint)) tint))
                  (Sassign
                    (Ederef
                      (Ebinop Oadd (Evar _ftabCopy (tarray tint 256))
                        (Etempvar _i tint) (tptr tint)) tint)
                    (Etempvar _t'31 tint))))
              (Sset _i
                (Ebinop Oadd (Etempvar _i tint)
                  (Econst_int (Int.repr 1) tint) tint))))
          (Ssequence
            (Ssequence
              (Sset _i (Econst_int (Int.repr 1) tint))
              (Sloop
                (Ssequence
                  (Sifthenelse (Ebinop Olt (Etempvar _i tint)
                                 (Econst_int (Int.repr 257) tint) tint)
                    Sskip
                    Sbreak)
                  (Ssequence
                    (Sset _t'29
                      (Ederef
                        (Ebinop Oadd (Evar _ftab (tarray tint 257))
                          (Etempvar _i tint) (tptr tint)) tint))
                    (Ssequence
                      (Sset _t'30
                        (Ederef
                          (Ebinop Oadd (Evar _ftab (tarray tint 257))
                            (Ebinop Osub (Etempvar _i tint)
                              (Econst_int (Int.repr 1) tint) tint)
                            (tptr tint)) tint))
                      (Sassign
                        (Ederef
                          (Ebinop Oadd (Evar _ftab (tarray tint 257))
                            (Etempvar _i tint) (tptr tint)) tint)
                        (Ebinop Oadd (Etempvar _t'29 tint)
                          (Etempvar _t'30 tint) tint)))))
                (Sset _i
                  (Ebinop Oadd (Etempvar _i tint)
                    (Econst_int (Int.repr 1) tint) tint))))
            (Ssequence
              (Ssequence
                (Sset _i (Econst_int (Int.repr 0) tint))
                (Sloop
                  (Ssequence
                    (Sifthenelse (Ebinop Olt (Etempvar _i tint)
                                   (Etempvar _nblock tint) tint)
                      Sskip
                      Sbreak)
                    (Ssequence
                      (Sset _j
                        (Ederef
                          (Ebinop Oadd (Etempvar _eclass8 (tptr tuchar))
                            (Etempvar _i tint) (tptr tuchar)) tuchar))
                      (Ssequence
                        (Ssequence
                          (Sset _t'28
                            (Ederef
                              (Ebinop Oadd (Evar _ftab (tarray tint 257))
                                (Etempvar _j tint) (tptr tint)) tint))
                          (Sset _k
                            (Ebinop Osub (Etempvar _t'28 tint)
                              (Econst_int (Int.repr 1) tint) tint)))
                        (Ssequence
                          (Sassign
                            (Ederef
                              (Ebinop Oadd (Evar _ftab (tarray tint 257))
                                (Etempvar _j tint) (tptr tint)) tint)
                            (Etempvar _k tint))
                          (Sassign
                            (Ederef
                              (Ebinop Oadd (Etempvar _fmap (tptr tuint))
                                (Etempvar _k tint) (tptr tuint)) tuint)
                            (Etempvar _i tint))))))
                  (Sset _i
                    (Ebinop Oadd (Etempvar _i tint)
                      (Econst_int (Int.repr 1) tint) tint))))
              (Ssequence
                (Sset _nBhtab
                  (Ebinop Oadd (Econst_int (Int.repr 2) tint)
                    (Ebinop Odiv (Etempvar _nblock tint)
                      (Econst_int (Int.repr 32) tint) tint) tint))
                (Ssequence
                  (Ssequence
                    (Sset _i (Econst_int (Int.repr 0) tint))
                    (Sloop
                      (Ssequence
                        (Sifthenelse (Ebinop Olt (Etempvar _i tint)
                                       (Etempvar _nBhtab tint) tint)
                          Sskip
                          Sbreak)
                        (Sassign
                          (Ederef
                            (Ebinop Oadd (Etempvar _bhtab (tptr tuint))
                              (Etempvar _i tint) (tptr tuint)) tuint)
                          (Econst_int (Int.repr 0) tint)))
                      (Sset _i
                        (Ebinop Oadd (Etempvar _i tint)
                          (Econst_int (Int.repr 1) tint) tint))))
                  (Ssequence
                    (Ssequence
                      (Sset _i (Econst_int (Int.repr 0) tint))
                      (Sloop
                        (Ssequence
                          (Sifthenelse (Ebinop Olt (Etempvar _i tint)
                                         (Econst_int (Int.repr 256) tint)
                                         tint)
                            Sskip
                            Sbreak)
                          (Ssequence
                            (Sset _t'24
                              (Ederef
                                (Ebinop Oadd (Evar _ftab (tarray tint 257))
                                  (Etempvar _i tint) (tptr tint)) tint))
                            (Ssequence
                              (Sset _t'25
                                (Ederef
                                  (Ebinop Oadd (Evar _ftab (tarray tint 257))
                                    (Etempvar _i tint) (tptr tint)) tint))
                              (Ssequence
                                (Sset _t'26
                                  (Ederef
                                    (Ebinop Oadd
                                      (Etempvar _bhtab (tptr tuint))
                                      (Ebinop Oshr (Etempvar _t'25 tint)
                                        (Econst_int (Int.repr 5) tint) tint)
                                      (tptr tuint)) tuint))
                                (Ssequence
                                  (Sset _t'27
                                    (Ederef
                                      (Ebinop Oadd
                                        (Evar _ftab (tarray tint 257))
                                        (Etempvar _i tint) (tptr tint)) tint))
                                  (Sassign
                                    (Ederef
                                      (Ebinop Oadd
                                        (Etempvar _bhtab (tptr tuint))
                                        (Ebinop Oshr (Etempvar _t'24 tint)
                                          (Econst_int (Int.repr 5) tint)
                                          tint) (tptr tuint)) tuint)
                                    (Ebinop Oor (Etempvar _t'26 tuint)
                                      (Ebinop Oshl
                                        (Ecast (Econst_int (Int.repr 1) tint)
                                          tuint)
                                        (Ebinop Oand (Etempvar _t'27 tint)
                                          (Econst_int (Int.repr 31) tint)
                                          tint) tuint) tuint)))))))
                        (Sset _i
                          (Ebinop Oadd (Etempvar _i tint)
                            (Econst_int (Int.repr 1) tint) tint))))
                    (Ssequence
                      (Ssequence
                        (Sset _i (Econst_int (Int.repr 0) tint))
                        (Sloop
                          (Ssequence
                            (Sifthenelse (Ebinop Olt (Etempvar _i tint)
                                           (Econst_int (Int.repr 32) tint)
                                           tint)
                              Sskip
                              Sbreak)
                            (Ssequence
                              (Ssequence
                                (Sset _t'23
                                  (Ederef
                                    (Ebinop Oadd
                                      (Etempvar _bhtab (tptr tuint))
                                      (Ebinop Oshr
                                        (Ebinop Oadd (Etempvar _nblock tint)
                                          (Ebinop Omul
                                            (Econst_int (Int.repr 2) tint)
                                            (Etempvar _i tint) tint) tint)
                                        (Econst_int (Int.repr 5) tint) tint)
                                      (tptr tuint)) tuint))
                                (Sassign
                                  (Ederef
                                    (Ebinop Oadd
                                      (Etempvar _bhtab (tptr tuint))
                                      (Ebinop Oshr
                                        (Ebinop Oadd (Etempvar _nblock tint)
                                          (Ebinop Omul
                                            (Econst_int (Int.repr 2) tint)
                                            (Etempvar _i tint) tint) tint)
                                        (Econst_int (Int.repr 5) tint) tint)
                                      (tptr tuint)) tuint)
                                  (Ebinop Oor (Etempvar _t'23 tuint)
                                    (Ebinop Oshl
                                      (Ecast (Econst_int (Int.repr 1) tint)
                                        tuint)
                                      (Ebinop Oand
                                        (Ebinop Oadd (Etempvar _nblock tint)
                                          (Ebinop Omul
                                            (Econst_int (Int.repr 2) tint)
                                            (Etempvar _i tint) tint) tint)
                                        (Econst_int (Int.repr 31) tint) tint)
                                      tuint) tuint)))
                              (Ssequence
                                (Sset _t'22
                                  (Ederef
                                    (Ebinop Oadd
                                      (Etempvar _bhtab (tptr tuint))
                                      (Ebinop Oshr
                                        (Ebinop Oadd
                                          (Ebinop Oadd
                                            (Etempvar _nblock tint)
                                            (Ebinop Omul
                                              (Econst_int (Int.repr 2) tint)
                                              (Etempvar _i tint) tint) tint)
                                          (Econst_int (Int.repr 1) tint)
                                          tint)
                                        (Econst_int (Int.repr 5) tint) tint)
                                      (tptr tuint)) tuint))
                                (Sassign
                                  (Ederef
                                    (Ebinop Oadd
                                      (Etempvar _bhtab (tptr tuint))
                                      (Ebinop Oshr
                                        (Ebinop Oadd
                                          (Ebinop Oadd
                                            (Etempvar _nblock tint)
                                            (Ebinop Omul
                                              (Econst_int (Int.repr 2) tint)
                                              (Etempvar _i tint) tint) tint)
                                          (Econst_int (Int.repr 1) tint)
                                          tint)
                                        (Econst_int (Int.repr 5) tint) tint)
                                      (tptr tuint)) tuint)
                                  (Ebinop Oand (Etempvar _t'22 tuint)
                                    (Eunop Onotint
                                      (Ebinop Oshl
                                        (Ecast (Econst_int (Int.repr 1) tint)
                                          tuint)
                                        (Ebinop Oand
                                          (Ebinop Oadd
                                            (Ebinop Oadd
                                              (Etempvar _nblock tint)
                                              (Ebinop Omul
                                                (Econst_int (Int.repr 2) tint)
                                                (Etempvar _i tint) tint)
                                              tint)
                                            (Econst_int (Int.repr 1) tint)
                                            tint)
                                          (Econst_int (Int.repr 31) tint)
                                          tint) tuint) tuint) tuint)))))
                          (Sset _i
                            (Ebinop Oadd (Etempvar _i tint)
                              (Econst_int (Int.repr 1) tint) tint))))
                      (Ssequence
                        (Sset _H (Econst_int (Int.repr 1) tint))
                        (Ssequence
                          (Sloop
                            (Ssequence
                              Sskip
                              (Ssequence
                                (Sifthenelse (Ebinop Oge
                                               (Etempvar _verb tint)
                                               (Econst_int (Int.repr 4) tint)
                                               tint)
                                  (Ssequence
                                    (Sset _t'21
                                      (Evar _stderr (tptr (Tstruct __IO_FILE noattr))))
                                    (Scall None
                                      (Evar _fprintf (Tfunction
                                                       ((tptr (Tstruct __IO_FILE noattr)) ::
                                                        (tptr tschar) :: nil)
                                                       tint
                                                       {|cc_vararg:=(Some 2); cc_unproto:=false; cc_structret:=false|}))
                                      ((Etempvar _t'21 (tptr (Tstruct __IO_FILE noattr))) ::
                                       (Evar ___stringlit_2 (tarray tschar 23)) ::
                                       (Etempvar _H tint) :: nil)))
                                  Sskip)
                                (Ssequence
                                  (Sset _j (Econst_int (Int.repr 0) tint))
                                  (Ssequence
                                    (Ssequence
                                      (Sset _i
                                        (Econst_int (Int.repr 0) tint))
                                      (Sloop
                                        (Ssequence
                                          (Sifthenelse (Ebinop Olt
                                                         (Etempvar _i tint)
                                                         (Etempvar _nblock tint)
                                                         tint)
                                            Sskip
                                            Sbreak)
                                          (Ssequence
                                            (Ssequence
                                              (Sset _t'20
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Etempvar _bhtab (tptr tuint))
                                                    (Ebinop Oshr
                                                      (Etempvar _i tint)
                                                      (Econst_int (Int.repr 5) tint)
                                                      tint) (tptr tuint))
                                                  tuint))
                                              (Sifthenelse (Ebinop Oand
                                                             (Etempvar _t'20 tuint)
                                                             (Ebinop Oshl
                                                               (Ecast
                                                                 (Econst_int (Int.repr 1) tint)
                                                                 tuint)
                                                               (Ebinop Oand
                                                                 (Etempvar _i tint)
                                                                 (Econst_int (Int.repr 31) tint)
                                                                 tint) tuint)
                                                             tuint)
                                                (Sset _j (Etempvar _i tint))
                                                Sskip))
                                            (Ssequence
                                              (Ssequence
                                                (Sset _t'19
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Etempvar _fmap (tptr tuint))
                                                      (Etempvar _i tint)
                                                      (tptr tuint)) tuint))
                                                (Sset _k
                                                  (Ebinop Osub
                                                    (Etempvar _t'19 tuint)
                                                    (Etempvar _H tint) tuint)))
                                              (Ssequence
                                                (Sifthenelse (Ebinop Olt
                                                               (Etempvar _k tint)
                                                               (Econst_int (Int.repr 0) tint)
                                                               tint)
                                                  (Sset _k
                                                    (Ebinop Oadd
                                                      (Etempvar _k tint)
                                                      (Etempvar _nblock tint)
                                                      tint))
                                                  Sskip)
                                                (Sassign
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Etempvar _eclass (tptr tuint))
                                                      (Etempvar _k tint)
                                                      (tptr tuint)) tuint)
                                                  (Etempvar _j tint))))))
                                        (Sset _i
                                          (Ebinop Oadd (Etempvar _i tint)
                                            (Econst_int (Int.repr 1) tint)
                                            tint))))
                                    (Ssequence
                                      (Sset _nNotDone
                                        (Econst_int (Int.repr 0) tint))
                                      (Ssequence
                                        (Sset _r
                                          (Eunop Oneg
                                            (Econst_int (Int.repr 1) tint)
                                            tint))
                                        (Ssequence
                                          (Sloop
                                            (Ssequence
                                              Sskip
                                              (Ssequence
                                                (Sset _k
                                                  (Ebinop Oadd
                                                    (Etempvar _r tint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tint))
                                                (Ssequence
                                                  (Sloop
                                                    (Ssequence
                                                      (Ssequence
                                                        (Ssequence
                                                          (Sset _t'18
                                                            (Ederef
                                                              (Ebinop Oadd
                                                                (Etempvar _bhtab (tptr tuint))
                                                                (Ebinop Oshr
                                                                  (Etempvar _k tint)
                                                                  (Econst_int (Int.repr 5) tint)
                                                                  tint)
                                                                (tptr tuint))
                                                              tuint))
                                                          (Sifthenelse 
                                                            (Ebinop Oand
                                                              (Etempvar _t'18 tuint)
                                                              (Ebinop Oshl
                                                                (Ecast
                                                                  (Econst_int (Int.repr 1) tint)
                                                                  tuint)
                                                                (Ebinop Oand
                                                                  (Etempvar _k tint)
                                                                  (Econst_int (Int.repr 31) tint)
                                                                  tint)
                                                                tuint) tuint)
                                                            (Sset _t'1
                                                              (Ecast
                                                                (Ebinop Oand
                                                                  (Etempvar _k tint)
                                                                  (Econst_int (Int.repr 31) tint)
                                                                  tint)
                                                                tbool))
                                                            (Sset _t'1
                                                              (Econst_int (Int.repr 0) tint))))
                                                        (Sifthenelse (Etempvar _t'1 tint)
                                                          Sskip
                                                          Sbreak))
                                                      (Sset _k
                                                        (Ebinop Oadd
                                                          (Etempvar _k tint)
                                                          (Econst_int (Int.repr 1) tint)
                                                          tint)))
                                                    Sskip)
                                                  (Ssequence
                                                    (Ssequence
                                                      (Sset _t'15
                                                        (Ederef
                                                          (Ebinop Oadd
                                                            (Etempvar _bhtab (tptr tuint))
                                                            (Ebinop Oshr
                                                              (Etempvar _k tint)
                                                              (Econst_int (Int.repr 5) tint)
                                                              tint)
                                                            (tptr tuint))
                                                          tuint))
                                                      (Sifthenelse (Ebinop Oand
                                                                    (Etempvar _t'15 tuint)
                                                                    (Ebinop Oshl
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint)
                                                                    (Ebinop Oand
                                                                    (Etempvar _k tint)
                                                                    (Econst_int (Int.repr 31) tint)
                                                                    tint)
                                                                    tuint)
                                                                    tuint)
                                                        (Ssequence
                                                          (Sloop
                                                            (Ssequence
                                                              (Ssequence
                                                                (Sset _t'17
                                                                  (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _bhtab (tptr tuint))
                                                                    (Ebinop Oshr
                                                                    (Etempvar _k tint)
                                                                    (Econst_int (Int.repr 5) tint)
                                                                    tint)
                                                                    (tptr tuint))
                                                                    tuint))
                                                                (Sifthenelse 
                                                                  (Ebinop Oeq
                                                                    (Etempvar _t'17 tuint)
                                                                    (Econst_int (Int.repr (-1)) tuint)
                                                                    tint)
                                                                  Sskip
                                                                  Sbreak))
                                                              (Sset _k
                                                                (Ebinop Oadd
                                                                  (Etempvar _k tint)
                                                                  (Econst_int (Int.repr 32) tint)
                                                                  tint)))
                                                            Sskip)
                                                          (Sloop
                                                            (Ssequence
                                                              (Ssequence
                                                                (Sset _t'16
                                                                  (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _bhtab (tptr tuint))
                                                                    (Ebinop Oshr
                                                                    (Etempvar _k tint)
                                                                    (Econst_int (Int.repr 5) tint)
                                                                    tint)
                                                                    (tptr tuint))
                                                                    tuint))
                                                                (Sifthenelse 
                                                                  (Ebinop Oand
                                                                    (Etempvar _t'16 tuint)
                                                                    (Ebinop Oshl
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint)
                                                                    (Ebinop Oand
                                                                    (Etempvar _k tint)
                                                                    (Econst_int (Int.repr 31) tint)
                                                                    tint)
                                                                    tuint)
                                                                    tuint)
                                                                  Sskip
                                                                  Sbreak))
                                                              (Sset _k
                                                                (Ebinop Oadd
                                                                  (Etempvar _k tint)
                                                                  (Econst_int (Int.repr 1) tint)
                                                                  tint)))
                                                            Sskip))
                                                        Sskip))
                                                    (Ssequence
                                                      (Sset _l
                                                        (Ebinop Osub
                                                          (Etempvar _k tint)
                                                          (Econst_int (Int.repr 1) tint)
                                                          tint))
                                                      (Ssequence
                                                        (Sifthenelse 
                                                          (Ebinop Oge
                                                            (Etempvar _l tint)
                                                            (Etempvar _nblock tint)
                                                            tint)
                                                          Sbreak
                                                          Sskip)
                                                        (Ssequence
                                                          (Sloop
                                                            (Ssequence
                                                              (Ssequence
                                                                (Ssequence
                                                                  (Sset _t'14
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _bhtab (tptr tuint))
                                                                    (Ebinop Oshr
                                                                    (Etempvar _k tint)
                                                                    (Econst_int (Int.repr 5) tint)
                                                                    tint)
                                                                    (tptr tuint))
                                                                    tuint))
                                                                  (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'14 tuint)
                                                                    (Ebinop Oshl
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint)
                                                                    (Ebinop Oand
                                                                    (Etempvar _k tint)
                                                                    (Econst_int (Int.repr 31) tint)
                                                                    tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tint)
                                                                    (Sset _t'2
                                                                    (Ecast
                                                                    (Ebinop Oand
                                                                    (Etempvar _k tint)
                                                                    (Econst_int (Int.repr 31) tint)
                                                                    tint)
                                                                    tbool))
                                                                    (Sset _t'2
                                                                    (Econst_int (Int.repr 0) tint))))
                                                                (Sifthenelse (Etempvar _t'2 tint)
                                                                  Sskip
                                                                  Sbreak))
                                                              (Sset _k
                                                                (Ebinop Oadd
                                                                  (Etempvar _k tint)
                                                                  (Econst_int (Int.repr 1) tint)
                                                                  tint)))
                                                            Sskip)
                                                          (Ssequence
                                                            (Ssequence
                                                              (Sset _t'11
                                                                (Ederef
                                                                  (Ebinop Oadd
                                                                    (Etempvar _bhtab (tptr tuint))
                                                                    (Ebinop Oshr
                                                                    (Etempvar _k tint)
                                                                    (Econst_int (Int.repr 5) tint)
                                                                    tint)
                                                                    (tptr tuint))
                                                                  tuint))
                                                              (Sifthenelse 
                                                                (Eunop Onotbool
                                                                  (Ebinop Oand
                                                                    (Etempvar _t'11 tuint)
                                                                    (Ebinop Oshl
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint)
                                                                    (Ebinop Oand
                                                                    (Etempvar _k tint)
                                                                    (Econst_int (Int.repr 31) tint)
                                                                    tint)
                                                                    tuint)
                                                                    tuint)
                                                                  tint)
                                                                (Ssequence
                                                                  (Sloop
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'13
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _bhtab (tptr tuint))
                                                                    (Ebinop Oshr
                                                                    (Etempvar _k tint)
                                                                    (Econst_int (Int.repr 5) tint)
                                                                    tint)
                                                                    (tptr tuint))
                                                                    tuint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'13 tuint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tint)
                                                                    Sskip
                                                                    Sbreak))
                                                                    (Sset _k
                                                                    (Ebinop Oadd
                                                                    (Etempvar _k tint)
                                                                    (Econst_int (Int.repr 32) tint)
                                                                    tint)))
                                                                    Sskip)
                                                                  (Sloop
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'12
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _bhtab (tptr tuint))
                                                                    (Ebinop Oshr
                                                                    (Etempvar _k tint)
                                                                    (Econst_int (Int.repr 5) tint)
                                                                    tint)
                                                                    (tptr tuint))
                                                                    tuint))
                                                                    (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'12 tuint)
                                                                    (Ebinop Oshl
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint)
                                                                    (Ebinop Oand
                                                                    (Etempvar _k tint)
                                                                    (Econst_int (Int.repr 31) tint)
                                                                    tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tint)
                                                                    Sskip
                                                                    Sbreak))
                                                                    (Sset _k
                                                                    (Ebinop Oadd
                                                                    (Etempvar _k tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)))
                                                                    Sskip))
                                                                Sskip))
                                                            (Ssequence
                                                              (Sset _r
                                                                (Ebinop Osub
                                                                  (Etempvar _k tint)
                                                                  (Econst_int (Int.repr 1) tint)
                                                                  tint))
                                                              (Ssequence
                                                                (Sifthenelse 
                                                                  (Ebinop Oge
                                                                    (Etempvar _r tint)
                                                                    (Etempvar _nblock tint)
                                                                    tint)
                                                                  Sbreak
                                                                  Sskip)
                                                                (Sifthenelse 
                                                                  (Ebinop Ogt
                                                                    (Etempvar _r tint)
                                                                    (Etempvar _l tint)
                                                                    tint)
                                                                  (Ssequence
                                                                    (Sset _nNotDone
                                                                    (Ebinop Oadd
                                                                    (Etempvar _nNotDone tint)
                                                                    (Ebinop Oadd
                                                                    (Ebinop Osub
                                                                    (Etempvar _r tint)
                                                                    (Etempvar _l tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tint))
                                                                    (Ssequence
                                                                    (Scall None
                                                                    (Evar _fallbackQSort3 
                                                                    (Tfunction
                                                                    ((tptr tuint) ::
                                                                    (tptr tuint) ::
                                                                    tint ::
                                                                    tint ::
                                                                    nil)
                                                                    tvoid
                                                                    cc_default))
                                                                    ((Etempvar _fmap (tptr tuint)) ::
                                                                    (Etempvar _eclass (tptr tuint)) ::
                                                                    (Etempvar _l tint) ::
                                                                    (Etempvar _r tint) ::
                                                                    nil))
                                                                    (Ssequence
                                                                    (Sset _cc
                                                                    (Eunop Oneg
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint))
                                                                    (Ssequence
                                                                    (Sset _i
                                                                    (Etempvar _l tint))
                                                                    (Sloop
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop Ole
                                                                    (Etempvar _i tint)
                                                                    (Etempvar _r tint)
                                                                    tint)
                                                                    Sskip
                                                                    Sbreak)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'10
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _fmap (tptr tuint))
                                                                    (Etempvar _i tint)
                                                                    (tptr tuint))
                                                                    tuint))
                                                                    (Sset _cc1
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _eclass (tptr tuint))
                                                                    (Etempvar _t'10 tuint)
                                                                    (tptr tuint))
                                                                    tuint)))
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _cc tint)
                                                                    (Etempvar _cc1 tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'9
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _bhtab (tptr tuint))
                                                                    (Ebinop Oshr
                                                                    (Etempvar _i tint)
                                                                    (Econst_int (Int.repr 5) tint)
                                                                    tint)
                                                                    (tptr tuint))
                                                                    tuint))
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _bhtab (tptr tuint))
                                                                    (Ebinop Oshr
                                                                    (Etempvar _i tint)
                                                                    (Econst_int (Int.repr 5) tint)
                                                                    tint)
                                                                    (tptr tuint))
                                                                    tuint)
                                                                    (Ebinop Oor
                                                                    (Etempvar _t'9 tuint)
                                                                    (Ebinop Oshl
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint)
                                                                    (Ebinop Oand
                                                                    (Etempvar _i tint)
                                                                    (Econst_int (Int.repr 31) tint)
                                                                    tint)
                                                                    tuint)
                                                                    tuint)))
                                                                    (Sset _cc
                                                                    (Etempvar _cc1 tint)))
                                                                    Sskip)))
                                                                    (Sset _i
                                                                    (Ebinop Oadd
                                                                    (Etempvar _i tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)))))))
                                                                  Sskip)))))))))))
                                            Sskip)
                                          (Ssequence
                                            (Sifthenelse (Ebinop Oge
                                                           (Etempvar _verb tint)
                                                           (Econst_int (Int.repr 4) tint)
                                                           tint)
                                              (Ssequence
                                                (Sset _t'8
                                                  (Evar _stderr (tptr (Tstruct __IO_FILE noattr))))
                                                (Scall None
                                                  (Evar _fprintf (Tfunction
                                                                   ((tptr (Tstruct __IO_FILE noattr)) ::
                                                                    (tptr tschar) ::
                                                                    nil) tint
                                                                   {|cc_vararg:=(Some 2); cc_unproto:=false; cc_structret:=false|}))
                                                  ((Etempvar _t'8 (tptr (Tstruct __IO_FILE noattr))) ::
                                                   (Evar ___stringlit_3 (tarray tschar 24)) ::
                                                   (Etempvar _nNotDone tint) ::
                                                   nil)))
                                              Sskip)
                                            (Ssequence
                                              (Sset _H
                                                (Ebinop Omul
                                                  (Etempvar _H tint)
                                                  (Econst_int (Int.repr 2) tint)
                                                  tint))
                                              (Ssequence
                                                (Sifthenelse (Ebinop Ogt
                                                               (Etempvar _H tint)
                                                               (Etempvar _nblock tint)
                                                               tint)
                                                  (Sset _t'3
                                                    (Econst_int (Int.repr 1) tint))
                                                  (Sset _t'3
                                                    (Ecast
                                                      (Ebinop Oeq
                                                        (Etempvar _nNotDone tint)
                                                        (Econst_int (Int.repr 0) tint)
                                                        tint) tbool)))
                                                (Sifthenelse (Etempvar _t'3 tint)
                                                  Sbreak
                                                  Sskip)))))))))))
                            Sskip)
                          (Ssequence
                            (Sifthenelse (Ebinop Oge (Etempvar _verb tint)
                                           (Econst_int (Int.repr 4) tint)
                                           tint)
                              (Ssequence
                                (Sset _t'7
                                  (Evar _stderr (tptr (Tstruct __IO_FILE noattr))))
                                (Scall None
                                  (Evar _fprintf (Tfunction
                                                   ((tptr (Tstruct __IO_FILE noattr)) ::
                                                    (tptr tschar) :: nil)
                                                   tint
                                                   {|cc_vararg:=(Some 2); cc_unproto:=false; cc_structret:=false|}))
                                  ((Etempvar _t'7 (tptr (Tstruct __IO_FILE noattr))) ::
                                   (Evar ___stringlit_4 (tarray tschar 34)) ::
                                   nil)))
                              Sskip)
                            (Ssequence
                              (Sset _j (Econst_int (Int.repr 0) tint))
                              (Ssequence
                                (Ssequence
                                  (Sset _i (Econst_int (Int.repr 0) tint))
                                  (Sloop
                                    (Ssequence
                                      (Sifthenelse (Ebinop Olt
                                                     (Etempvar _i tint)
                                                     (Etempvar _nblock tint)
                                                     tint)
                                        Sskip
                                        Sbreak)
                                      (Ssequence
                                        (Sloop
                                          (Ssequence
                                            (Ssequence
                                              (Sset _t'6
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Evar _ftabCopy (tarray tint 256))
                                                    (Etempvar _j tint)
                                                    (tptr tint)) tint))
                                              (Sifthenelse (Ebinop Oeq
                                                             (Etempvar _t'6 tint)
                                                             (Econst_int (Int.repr 0) tint)
                                                             tint)
                                                Sskip
                                                Sbreak))
                                            (Sset _j
                                              (Ebinop Oadd (Etempvar _j tint)
                                                (Econst_int (Int.repr 1) tint)
                                                tint)))
                                          Sskip)
                                        (Ssequence
                                          (Ssequence
                                            (Sset _t'5
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Evar _ftabCopy (tarray tint 256))
                                                  (Etempvar _j tint)
                                                  (tptr tint)) tint))
                                            (Sassign
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Evar _ftabCopy (tarray tint 256))
                                                  (Etempvar _j tint)
                                                  (tptr tint)) tint)
                                              (Ebinop Osub
                                                (Etempvar _t'5 tint)
                                                (Econst_int (Int.repr 1) tint)
                                                tint)))
                                          (Ssequence
                                            (Sset _t'4
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Etempvar _fmap (tptr tuint))
                                                  (Etempvar _i tint)
                                                  (tptr tuint)) tuint))
                                            (Sassign
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Etempvar _eclass8 (tptr tuchar))
                                                  (Etempvar _t'4 tuint)
                                                  (tptr tuchar)) tuchar)
                                              (Ecast (Etempvar _j tint)
                                                tuchar))))))
                                    (Sset _i
                                      (Ebinop Oadd (Etempvar _i tint)
                                        (Econst_int (Int.repr 1) tint) tint))))
                                (Sifthenelse (Eunop Onotbool
                                               (Ebinop Olt (Etempvar _j tint)
                                                 (Econst_int (Int.repr 256) tint)
                                                 tint) tint)
                                  (Scall None
                                    (Evar _BZ2_bz__AssertH__fail (Tfunction
                                                                   (tint ::
                                                                    nil)
                                                                   tvoid
                                                                   cc_default))
                                    ((Econst_int (Int.repr 1005) tint) ::
                                     nil))
                                  Sskip)))))))))))))))))
|}.

Definition f_mainGtU := {|
  fn_return := tuchar;
  fn_callconv := cc_default;
  fn_params := ((_i1, tuint) :: (_i2, tuint) :: (_block, (tptr tuchar)) ::
                (_quadrant, (tptr tushort)) :: (_nblock, tuint) ::
                (_budget, (tptr tint)) :: nil);
  fn_vars := nil;
  fn_temps := ((_k, tint) :: (_c1, tuchar) :: (_c2, tuchar) ::
               (_s1, tushort) :: (_s2, tushort) :: (_t'57, tuchar) ::
               (_t'56, tuchar) :: (_t'55, tuchar) :: (_t'54, tuchar) ::
               (_t'53, tuchar) :: (_t'52, tuchar) :: (_t'51, tuchar) ::
               (_t'50, tuchar) :: (_t'49, tuchar) :: (_t'48, tuchar) ::
               (_t'47, tuchar) :: (_t'46, tuchar) :: (_t'45, tuchar) ::
               (_t'44, tuchar) :: (_t'43, tuchar) :: (_t'42, tuchar) ::
               (_t'41, tuchar) :: (_t'40, tuchar) :: (_t'39, tuchar) ::
               (_t'38, tuchar) :: (_t'37, tuchar) :: (_t'36, tuchar) ::
               (_t'35, tuchar) :: (_t'34, tuchar) :: (_t'33, tuchar) ::
               (_t'32, tuchar) :: (_t'31, tushort) :: (_t'30, tushort) ::
               (_t'29, tuchar) :: (_t'28, tuchar) :: (_t'27, tushort) ::
               (_t'26, tushort) :: (_t'25, tuchar) :: (_t'24, tuchar) ::
               (_t'23, tushort) :: (_t'22, tushort) :: (_t'21, tuchar) ::
               (_t'20, tuchar) :: (_t'19, tushort) :: (_t'18, tushort) ::
               (_t'17, tuchar) :: (_t'16, tuchar) :: (_t'15, tushort) ::
               (_t'14, tushort) :: (_t'13, tuchar) :: (_t'12, tuchar) ::
               (_t'11, tushort) :: (_t'10, tushort) :: (_t'9, tuchar) ::
               (_t'8, tuchar) :: (_t'7, tushort) :: (_t'6, tushort) ::
               (_t'5, tuchar) :: (_t'4, tuchar) :: (_t'3, tushort) ::
               (_t'2, tushort) :: (_t'1, tint) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'57
      (Ederef
        (Ebinop Oadd (Etempvar _block (tptr tuchar)) (Etempvar _i1 tuint)
          (tptr tuchar)) tuchar))
    (Sset _c1 (Ecast (Etempvar _t'57 tuchar) tuchar)))
  (Ssequence
    (Ssequence
      (Sset _t'56
        (Ederef
          (Ebinop Oadd (Etempvar _block (tptr tuchar)) (Etempvar _i2 tuint)
            (tptr tuchar)) tuchar))
      (Sset _c2 (Ecast (Etempvar _t'56 tuchar) tuchar)))
    (Ssequence
      (Sifthenelse (Ebinop One (Etempvar _c1 tuchar) (Etempvar _c2 tuchar)
                     tint)
        (Sreturn (Some (Ebinop Ogt (Etempvar _c1 tuchar)
                         (Etempvar _c2 tuchar) tint)))
        Sskip)
      (Ssequence
        (Sset _i1
          (Ebinop Oadd (Etempvar _i1 tuint) (Econst_int (Int.repr 1) tint)
            tuint))
        (Ssequence
          (Sset _i2
            (Ebinop Oadd (Etempvar _i2 tuint) (Econst_int (Int.repr 1) tint)
              tuint))
          (Ssequence
            (Ssequence
              (Sset _t'55
                (Ederef
                  (Ebinop Oadd (Etempvar _block (tptr tuchar))
                    (Etempvar _i1 tuint) (tptr tuchar)) tuchar))
              (Sset _c1 (Ecast (Etempvar _t'55 tuchar) tuchar)))
            (Ssequence
              (Ssequence
                (Sset _t'54
                  (Ederef
                    (Ebinop Oadd (Etempvar _block (tptr tuchar))
                      (Etempvar _i2 tuint) (tptr tuchar)) tuchar))
                (Sset _c2 (Ecast (Etempvar _t'54 tuchar) tuchar)))
              (Ssequence
                (Sifthenelse (Ebinop One (Etempvar _c1 tuchar)
                               (Etempvar _c2 tuchar) tint)
                  (Sreturn (Some (Ebinop Ogt (Etempvar _c1 tuchar)
                                   (Etempvar _c2 tuchar) tint)))
                  Sskip)
                (Ssequence
                  (Sset _i1
                    (Ebinop Oadd (Etempvar _i1 tuint)
                      (Econst_int (Int.repr 1) tint) tuint))
                  (Ssequence
                    (Sset _i2
                      (Ebinop Oadd (Etempvar _i2 tuint)
                        (Econst_int (Int.repr 1) tint) tuint))
                    (Ssequence
                      (Ssequence
                        (Sset _t'53
                          (Ederef
                            (Ebinop Oadd (Etempvar _block (tptr tuchar))
                              (Etempvar _i1 tuint) (tptr tuchar)) tuchar))
                        (Sset _c1 (Ecast (Etempvar _t'53 tuchar) tuchar)))
                      (Ssequence
                        (Ssequence
                          (Sset _t'52
                            (Ederef
                              (Ebinop Oadd (Etempvar _block (tptr tuchar))
                                (Etempvar _i2 tuint) (tptr tuchar)) tuchar))
                          (Sset _c2 (Ecast (Etempvar _t'52 tuchar) tuchar)))
                        (Ssequence
                          (Sifthenelse (Ebinop One (Etempvar _c1 tuchar)
                                         (Etempvar _c2 tuchar) tint)
                            (Sreturn (Some (Ebinop Ogt (Etempvar _c1 tuchar)
                                             (Etempvar _c2 tuchar) tint)))
                            Sskip)
                          (Ssequence
                            (Sset _i1
                              (Ebinop Oadd (Etempvar _i1 tuint)
                                (Econst_int (Int.repr 1) tint) tuint))
                            (Ssequence
                              (Sset _i2
                                (Ebinop Oadd (Etempvar _i2 tuint)
                                  (Econst_int (Int.repr 1) tint) tuint))
                              (Ssequence
                                (Ssequence
                                  (Sset _t'51
                                    (Ederef
                                      (Ebinop Oadd
                                        (Etempvar _block (tptr tuchar))
                                        (Etempvar _i1 tuint) (tptr tuchar))
                                      tuchar))
                                  (Sset _c1
                                    (Ecast (Etempvar _t'51 tuchar) tuchar)))
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'50
                                      (Ederef
                                        (Ebinop Oadd
                                          (Etempvar _block (tptr tuchar))
                                          (Etempvar _i2 tuint) (tptr tuchar))
                                        tuchar))
                                    (Sset _c2
                                      (Ecast (Etempvar _t'50 tuchar) tuchar)))
                                  (Ssequence
                                    (Sifthenelse (Ebinop One
                                                   (Etempvar _c1 tuchar)
                                                   (Etempvar _c2 tuchar)
                                                   tint)
                                      (Sreturn (Some (Ebinop Ogt
                                                       (Etempvar _c1 tuchar)
                                                       (Etempvar _c2 tuchar)
                                                       tint)))
                                      Sskip)
                                    (Ssequence
                                      (Sset _i1
                                        (Ebinop Oadd (Etempvar _i1 tuint)
                                          (Econst_int (Int.repr 1) tint)
                                          tuint))
                                      (Ssequence
                                        (Sset _i2
                                          (Ebinop Oadd (Etempvar _i2 tuint)
                                            (Econst_int (Int.repr 1) tint)
                                            tuint))
                                        (Ssequence
                                          (Ssequence
                                            (Sset _t'49
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Etempvar _block (tptr tuchar))
                                                  (Etempvar _i1 tuint)
                                                  (tptr tuchar)) tuchar))
                                            (Sset _c1
                                              (Ecast (Etempvar _t'49 tuchar)
                                                tuchar)))
                                          (Ssequence
                                            (Ssequence
                                              (Sset _t'48
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Etempvar _block (tptr tuchar))
                                                    (Etempvar _i2 tuint)
                                                    (tptr tuchar)) tuchar))
                                              (Sset _c2
                                                (Ecast
                                                  (Etempvar _t'48 tuchar)
                                                  tuchar)))
                                            (Ssequence
                                              (Sifthenelse (Ebinop One
                                                             (Etempvar _c1 tuchar)
                                                             (Etempvar _c2 tuchar)
                                                             tint)
                                                (Sreturn (Some (Ebinop Ogt
                                                                 (Etempvar _c1 tuchar)
                                                                 (Etempvar _c2 tuchar)
                                                                 tint)))
                                                Sskip)
                                              (Ssequence
                                                (Sset _i1
                                                  (Ebinop Oadd
                                                    (Etempvar _i1 tuint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tuint))
                                                (Ssequence
                                                  (Sset _i2
                                                    (Ebinop Oadd
                                                      (Etempvar _i2 tuint)
                                                      (Econst_int (Int.repr 1) tint)
                                                      tuint))
                                                  (Ssequence
                                                    (Ssequence
                                                      (Sset _t'47
                                                        (Ederef
                                                          (Ebinop Oadd
                                                            (Etempvar _block (tptr tuchar))
                                                            (Etempvar _i1 tuint)
                                                            (tptr tuchar))
                                                          tuchar))
                                                      (Sset _c1
                                                        (Ecast
                                                          (Etempvar _t'47 tuchar)
                                                          tuchar)))
                                                    (Ssequence
                                                      (Ssequence
                                                        (Sset _t'46
                                                          (Ederef
                                                            (Ebinop Oadd
                                                              (Etempvar _block (tptr tuchar))
                                                              (Etempvar _i2 tuint)
                                                              (tptr tuchar))
                                                            tuchar))
                                                        (Sset _c2
                                                          (Ecast
                                                            (Etempvar _t'46 tuchar)
                                                            tuchar)))
                                                      (Ssequence
                                                        (Sifthenelse 
                                                          (Ebinop One
                                                            (Etempvar _c1 tuchar)
                                                            (Etempvar _c2 tuchar)
                                                            tint)
                                                          (Sreturn (Some 
                                                            (Ebinop Ogt
                                                              (Etempvar _c1 tuchar)
                                                              (Etempvar _c2 tuchar)
                                                              tint)))
                                                          Sskip)
                                                        (Ssequence
                                                          (Sset _i1
                                                            (Ebinop Oadd
                                                              (Etempvar _i1 tuint)
                                                              (Econst_int (Int.repr 1) tint)
                                                              tuint))
                                                          (Ssequence
                                                            (Sset _i2
                                                              (Ebinop Oadd
                                                                (Etempvar _i2 tuint)
                                                                (Econst_int (Int.repr 1) tint)
                                                                tuint))
                                                            (Ssequence
                                                              (Ssequence
                                                                (Sset _t'45
                                                                  (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _block (tptr tuchar))
                                                                    (Etempvar _i1 tuint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                (Sset _c1
                                                                  (Ecast
                                                                    (Etempvar _t'45 tuchar)
                                                                    tuchar)))
                                                              (Ssequence
                                                                (Ssequence
                                                                  (Sset _t'44
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _block (tptr tuchar))
                                                                    (Etempvar _i2 tuint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                  (Sset _c2
                                                                    (Ecast
                                                                    (Etempvar _t'44 tuchar)
                                                                    tuchar)))
                                                                (Ssequence
                                                                  (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _c1 tuchar)
                                                                    (Etempvar _c2 tuchar)
                                                                    tint)
                                                                    (Sreturn (Some 
                                                                    (Ebinop Ogt
                                                                    (Etempvar _c1 tuchar)
                                                                    (Etempvar _c2 tuchar)
                                                                    tint)))
                                                                    Sskip)
                                                                  (Ssequence
                                                                    (Sset _i1
                                                                    (Ebinop Oadd
                                                                    (Etempvar _i1 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _i2
                                                                    (Ebinop Oadd
                                                                    (Etempvar _i2 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'43
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _block (tptr tuchar))
                                                                    (Etempvar _i1 tuint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sset _c1
                                                                    (Ecast
                                                                    (Etempvar _t'43 tuchar)
                                                                    tuchar)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'42
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _block (tptr tuchar))
                                                                    (Etempvar _i2 tuint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sset _c2
                                                                    (Ecast
                                                                    (Etempvar _t'42 tuchar)
                                                                    tuchar)))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _c1 tuchar)
                                                                    (Etempvar _c2 tuchar)
                                                                    tint)
                                                                    (Sreturn (Some 
                                                                    (Ebinop Ogt
                                                                    (Etempvar _c1 tuchar)
                                                                    (Etempvar _c2 tuchar)
                                                                    tint)))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Sset _i1
                                                                    (Ebinop Oadd
                                                                    (Etempvar _i1 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _i2
                                                                    (Ebinop Oadd
                                                                    (Etempvar _i2 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'41
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _block (tptr tuchar))
                                                                    (Etempvar _i1 tuint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sset _c1
                                                                    (Ecast
                                                                    (Etempvar _t'41 tuchar)
                                                                    tuchar)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'40
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _block (tptr tuchar))
                                                                    (Etempvar _i2 tuint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sset _c2
                                                                    (Ecast
                                                                    (Etempvar _t'40 tuchar)
                                                                    tuchar)))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _c1 tuchar)
                                                                    (Etempvar _c2 tuchar)
                                                                    tint)
                                                                    (Sreturn (Some 
                                                                    (Ebinop Ogt
                                                                    (Etempvar _c1 tuchar)
                                                                    (Etempvar _c2 tuchar)
                                                                    tint)))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Sset _i1
                                                                    (Ebinop Oadd
                                                                    (Etempvar _i1 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _i2
                                                                    (Ebinop Oadd
                                                                    (Etempvar _i2 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'39
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _block (tptr tuchar))
                                                                    (Etempvar _i1 tuint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sset _c1
                                                                    (Ecast
                                                                    (Etempvar _t'39 tuchar)
                                                                    tuchar)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'38
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _block (tptr tuchar))
                                                                    (Etempvar _i2 tuint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sset _c2
                                                                    (Ecast
                                                                    (Etempvar _t'38 tuchar)
                                                                    tuchar)))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _c1 tuchar)
                                                                    (Etempvar _c2 tuchar)
                                                                    tint)
                                                                    (Sreturn (Some 
                                                                    (Ebinop Ogt
                                                                    (Etempvar _c1 tuchar)
                                                                    (Etempvar _c2 tuchar)
                                                                    tint)))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Sset _i1
                                                                    (Ebinop Oadd
                                                                    (Etempvar _i1 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _i2
                                                                    (Ebinop Oadd
                                                                    (Etempvar _i2 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'37
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _block (tptr tuchar))
                                                                    (Etempvar _i1 tuint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sset _c1
                                                                    (Ecast
                                                                    (Etempvar _t'37 tuchar)
                                                                    tuchar)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'36
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _block (tptr tuchar))
                                                                    (Etempvar _i2 tuint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sset _c2
                                                                    (Ecast
                                                                    (Etempvar _t'36 tuchar)
                                                                    tuchar)))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _c1 tuchar)
                                                                    (Etempvar _c2 tuchar)
                                                                    tint)
                                                                    (Sreturn (Some 
                                                                    (Ebinop Ogt
                                                                    (Etempvar _c1 tuchar)
                                                                    (Etempvar _c2 tuchar)
                                                                    tint)))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Sset _i1
                                                                    (Ebinop Oadd
                                                                    (Etempvar _i1 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _i2
                                                                    (Ebinop Oadd
                                                                    (Etempvar _i2 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'35
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _block (tptr tuchar))
                                                                    (Etempvar _i1 tuint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sset _c1
                                                                    (Ecast
                                                                    (Etempvar _t'35 tuchar)
                                                                    tuchar)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'34
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _block (tptr tuchar))
                                                                    (Etempvar _i2 tuint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sset _c2
                                                                    (Ecast
                                                                    (Etempvar _t'34 tuchar)
                                                                    tuchar)))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _c1 tuchar)
                                                                    (Etempvar _c2 tuchar)
                                                                    tint)
                                                                    (Sreturn (Some 
                                                                    (Ebinop Ogt
                                                                    (Etempvar _c1 tuchar)
                                                                    (Etempvar _c2 tuchar)
                                                                    tint)))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Sset _i1
                                                                    (Ebinop Oadd
                                                                    (Etempvar _i1 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _i2
                                                                    (Ebinop Oadd
                                                                    (Etempvar _i2 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _k
                                                                    (Ebinop Oadd
                                                                    (Etempvar _nblock tuint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sloop
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'33
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _block (tptr tuchar))
                                                                    (Etempvar _i1 tuint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sset _c1
                                                                    (Ecast
                                                                    (Etempvar _t'33 tuchar)
                                                                    tuchar)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'32
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _block (tptr tuchar))
                                                                    (Etempvar _i2 tuint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sset _c2
                                                                    (Ecast
                                                                    (Etempvar _t'32 tuchar)
                                                                    tuchar)))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _c1 tuchar)
                                                                    (Etempvar _c2 tuchar)
                                                                    tint)
                                                                    (Sreturn (Some 
                                                                    (Ebinop Ogt
                                                                    (Etempvar _c1 tuchar)
                                                                    (Etempvar _c2 tuchar)
                                                                    tint)))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'31
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _quadrant (tptr tushort))
                                                                    (Etempvar _i1 tuint)
                                                                    (tptr tushort))
                                                                    tushort))
                                                                    (Sset _s1
                                                                    (Ecast
                                                                    (Etempvar _t'31 tushort)
                                                                    tushort)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'30
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _quadrant (tptr tushort))
                                                                    (Etempvar _i2 tuint)
                                                                    (tptr tushort))
                                                                    tushort))
                                                                    (Sset _s2
                                                                    (Ecast
                                                                    (Etempvar _t'30 tushort)
                                                                    tushort)))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _s1 tushort)
                                                                    (Etempvar _s2 tushort)
                                                                    tint)
                                                                    (Sreturn (Some 
                                                                    (Ebinop Ogt
                                                                    (Etempvar _s1 tushort)
                                                                    (Etempvar _s2 tushort)
                                                                    tint)))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Sset _i1
                                                                    (Ebinop Oadd
                                                                    (Etempvar _i1 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _i2
                                                                    (Ebinop Oadd
                                                                    (Etempvar _i2 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'29
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _block (tptr tuchar))
                                                                    (Etempvar _i1 tuint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sset _c1
                                                                    (Ecast
                                                                    (Etempvar _t'29 tuchar)
                                                                    tuchar)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'28
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _block (tptr tuchar))
                                                                    (Etempvar _i2 tuint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sset _c2
                                                                    (Ecast
                                                                    (Etempvar _t'28 tuchar)
                                                                    tuchar)))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _c1 tuchar)
                                                                    (Etempvar _c2 tuchar)
                                                                    tint)
                                                                    (Sreturn (Some 
                                                                    (Ebinop Ogt
                                                                    (Etempvar _c1 tuchar)
                                                                    (Etempvar _c2 tuchar)
                                                                    tint)))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'27
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _quadrant (tptr tushort))
                                                                    (Etempvar _i1 tuint)
                                                                    (tptr tushort))
                                                                    tushort))
                                                                    (Sset _s1
                                                                    (Ecast
                                                                    (Etempvar _t'27 tushort)
                                                                    tushort)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'26
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _quadrant (tptr tushort))
                                                                    (Etempvar _i2 tuint)
                                                                    (tptr tushort))
                                                                    tushort))
                                                                    (Sset _s2
                                                                    (Ecast
                                                                    (Etempvar _t'26 tushort)
                                                                    tushort)))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _s1 tushort)
                                                                    (Etempvar _s2 tushort)
                                                                    tint)
                                                                    (Sreturn (Some 
                                                                    (Ebinop Ogt
                                                                    (Etempvar _s1 tushort)
                                                                    (Etempvar _s2 tushort)
                                                                    tint)))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Sset _i1
                                                                    (Ebinop Oadd
                                                                    (Etempvar _i1 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _i2
                                                                    (Ebinop Oadd
                                                                    (Etempvar _i2 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'25
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _block (tptr tuchar))
                                                                    (Etempvar _i1 tuint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sset _c1
                                                                    (Ecast
                                                                    (Etempvar _t'25 tuchar)
                                                                    tuchar)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'24
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _block (tptr tuchar))
                                                                    (Etempvar _i2 tuint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sset _c2
                                                                    (Ecast
                                                                    (Etempvar _t'24 tuchar)
                                                                    tuchar)))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _c1 tuchar)
                                                                    (Etempvar _c2 tuchar)
                                                                    tint)
                                                                    (Sreturn (Some 
                                                                    (Ebinop Ogt
                                                                    (Etempvar _c1 tuchar)
                                                                    (Etempvar _c2 tuchar)
                                                                    tint)))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'23
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _quadrant (tptr tushort))
                                                                    (Etempvar _i1 tuint)
                                                                    (tptr tushort))
                                                                    tushort))
                                                                    (Sset _s1
                                                                    (Ecast
                                                                    (Etempvar _t'23 tushort)
                                                                    tushort)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'22
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _quadrant (tptr tushort))
                                                                    (Etempvar _i2 tuint)
                                                                    (tptr tushort))
                                                                    tushort))
                                                                    (Sset _s2
                                                                    (Ecast
                                                                    (Etempvar _t'22 tushort)
                                                                    tushort)))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _s1 tushort)
                                                                    (Etempvar _s2 tushort)
                                                                    tint)
                                                                    (Sreturn (Some 
                                                                    (Ebinop Ogt
                                                                    (Etempvar _s1 tushort)
                                                                    (Etempvar _s2 tushort)
                                                                    tint)))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Sset _i1
                                                                    (Ebinop Oadd
                                                                    (Etempvar _i1 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _i2
                                                                    (Ebinop Oadd
                                                                    (Etempvar _i2 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'21
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _block (tptr tuchar))
                                                                    (Etempvar _i1 tuint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sset _c1
                                                                    (Ecast
                                                                    (Etempvar _t'21 tuchar)
                                                                    tuchar)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'20
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _block (tptr tuchar))
                                                                    (Etempvar _i2 tuint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sset _c2
                                                                    (Ecast
                                                                    (Etempvar _t'20 tuchar)
                                                                    tuchar)))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _c1 tuchar)
                                                                    (Etempvar _c2 tuchar)
                                                                    tint)
                                                                    (Sreturn (Some 
                                                                    (Ebinop Ogt
                                                                    (Etempvar _c1 tuchar)
                                                                    (Etempvar _c2 tuchar)
                                                                    tint)))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'19
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _quadrant (tptr tushort))
                                                                    (Etempvar _i1 tuint)
                                                                    (tptr tushort))
                                                                    tushort))
                                                                    (Sset _s1
                                                                    (Ecast
                                                                    (Etempvar _t'19 tushort)
                                                                    tushort)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'18
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _quadrant (tptr tushort))
                                                                    (Etempvar _i2 tuint)
                                                                    (tptr tushort))
                                                                    tushort))
                                                                    (Sset _s2
                                                                    (Ecast
                                                                    (Etempvar _t'18 tushort)
                                                                    tushort)))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _s1 tushort)
                                                                    (Etempvar _s2 tushort)
                                                                    tint)
                                                                    (Sreturn (Some 
                                                                    (Ebinop Ogt
                                                                    (Etempvar _s1 tushort)
                                                                    (Etempvar _s2 tushort)
                                                                    tint)))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Sset _i1
                                                                    (Ebinop Oadd
                                                                    (Etempvar _i1 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _i2
                                                                    (Ebinop Oadd
                                                                    (Etempvar _i2 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'17
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _block (tptr tuchar))
                                                                    (Etempvar _i1 tuint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sset _c1
                                                                    (Ecast
                                                                    (Etempvar _t'17 tuchar)
                                                                    tuchar)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'16
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _block (tptr tuchar))
                                                                    (Etempvar _i2 tuint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sset _c2
                                                                    (Ecast
                                                                    (Etempvar _t'16 tuchar)
                                                                    tuchar)))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _c1 tuchar)
                                                                    (Etempvar _c2 tuchar)
                                                                    tint)
                                                                    (Sreturn (Some 
                                                                    (Ebinop Ogt
                                                                    (Etempvar _c1 tuchar)
                                                                    (Etempvar _c2 tuchar)
                                                                    tint)))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'15
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _quadrant (tptr tushort))
                                                                    (Etempvar _i1 tuint)
                                                                    (tptr tushort))
                                                                    tushort))
                                                                    (Sset _s1
                                                                    (Ecast
                                                                    (Etempvar _t'15 tushort)
                                                                    tushort)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'14
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _quadrant (tptr tushort))
                                                                    (Etempvar _i2 tuint)
                                                                    (tptr tushort))
                                                                    tushort))
                                                                    (Sset _s2
                                                                    (Ecast
                                                                    (Etempvar _t'14 tushort)
                                                                    tushort)))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _s1 tushort)
                                                                    (Etempvar _s2 tushort)
                                                                    tint)
                                                                    (Sreturn (Some 
                                                                    (Ebinop Ogt
                                                                    (Etempvar _s1 tushort)
                                                                    (Etempvar _s2 tushort)
                                                                    tint)))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Sset _i1
                                                                    (Ebinop Oadd
                                                                    (Etempvar _i1 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _i2
                                                                    (Ebinop Oadd
                                                                    (Etempvar _i2 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'13
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _block (tptr tuchar))
                                                                    (Etempvar _i1 tuint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sset _c1
                                                                    (Ecast
                                                                    (Etempvar _t'13 tuchar)
                                                                    tuchar)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'12
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _block (tptr tuchar))
                                                                    (Etempvar _i2 tuint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sset _c2
                                                                    (Ecast
                                                                    (Etempvar _t'12 tuchar)
                                                                    tuchar)))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _c1 tuchar)
                                                                    (Etempvar _c2 tuchar)
                                                                    tint)
                                                                    (Sreturn (Some 
                                                                    (Ebinop Ogt
                                                                    (Etempvar _c1 tuchar)
                                                                    (Etempvar _c2 tuchar)
                                                                    tint)))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'11
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _quadrant (tptr tushort))
                                                                    (Etempvar _i1 tuint)
                                                                    (tptr tushort))
                                                                    tushort))
                                                                    (Sset _s1
                                                                    (Ecast
                                                                    (Etempvar _t'11 tushort)
                                                                    tushort)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'10
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _quadrant (tptr tushort))
                                                                    (Etempvar _i2 tuint)
                                                                    (tptr tushort))
                                                                    tushort))
                                                                    (Sset _s2
                                                                    (Ecast
                                                                    (Etempvar _t'10 tushort)
                                                                    tushort)))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _s1 tushort)
                                                                    (Etempvar _s2 tushort)
                                                                    tint)
                                                                    (Sreturn (Some 
                                                                    (Ebinop Ogt
                                                                    (Etempvar _s1 tushort)
                                                                    (Etempvar _s2 tushort)
                                                                    tint)))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Sset _i1
                                                                    (Ebinop Oadd
                                                                    (Etempvar _i1 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _i2
                                                                    (Ebinop Oadd
                                                                    (Etempvar _i2 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'9
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _block (tptr tuchar))
                                                                    (Etempvar _i1 tuint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sset _c1
                                                                    (Ecast
                                                                    (Etempvar _t'9 tuchar)
                                                                    tuchar)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'8
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _block (tptr tuchar))
                                                                    (Etempvar _i2 tuint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sset _c2
                                                                    (Ecast
                                                                    (Etempvar _t'8 tuchar)
                                                                    tuchar)))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _c1 tuchar)
                                                                    (Etempvar _c2 tuchar)
                                                                    tint)
                                                                    (Sreturn (Some 
                                                                    (Ebinop Ogt
                                                                    (Etempvar _c1 tuchar)
                                                                    (Etempvar _c2 tuchar)
                                                                    tint)))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'7
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _quadrant (tptr tushort))
                                                                    (Etempvar _i1 tuint)
                                                                    (tptr tushort))
                                                                    tushort))
                                                                    (Sset _s1
                                                                    (Ecast
                                                                    (Etempvar _t'7 tushort)
                                                                    tushort)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'6
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _quadrant (tptr tushort))
                                                                    (Etempvar _i2 tuint)
                                                                    (tptr tushort))
                                                                    tushort))
                                                                    (Sset _s2
                                                                    (Ecast
                                                                    (Etempvar _t'6 tushort)
                                                                    tushort)))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _s1 tushort)
                                                                    (Etempvar _s2 tushort)
                                                                    tint)
                                                                    (Sreturn (Some 
                                                                    (Ebinop Ogt
                                                                    (Etempvar _s1 tushort)
                                                                    (Etempvar _s2 tushort)
                                                                    tint)))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Sset _i1
                                                                    (Ebinop Oadd
                                                                    (Etempvar _i1 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _i2
                                                                    (Ebinop Oadd
                                                                    (Etempvar _i2 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'5
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _block (tptr tuchar))
                                                                    (Etempvar _i1 tuint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sset _c1
                                                                    (Ecast
                                                                    (Etempvar _t'5 tuchar)
                                                                    tuchar)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'4
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _block (tptr tuchar))
                                                                    (Etempvar _i2 tuint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Sset _c2
                                                                    (Ecast
                                                                    (Etempvar _t'4 tuchar)
                                                                    tuchar)))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _c1 tuchar)
                                                                    (Etempvar _c2 tuchar)
                                                                    tint)
                                                                    (Sreturn (Some 
                                                                    (Ebinop Ogt
                                                                    (Etempvar _c1 tuchar)
                                                                    (Etempvar _c2 tuchar)
                                                                    tint)))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'3
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _quadrant (tptr tushort))
                                                                    (Etempvar _i1 tuint)
                                                                    (tptr tushort))
                                                                    tushort))
                                                                    (Sset _s1
                                                                    (Ecast
                                                                    (Etempvar _t'3 tushort)
                                                                    tushort)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'2
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _quadrant (tptr tushort))
                                                                    (Etempvar _i2 tuint)
                                                                    (tptr tushort))
                                                                    tushort))
                                                                    (Sset _s2
                                                                    (Ecast
                                                                    (Etempvar _t'2 tushort)
                                                                    tushort)))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _s1 tushort)
                                                                    (Etempvar _s2 tushort)
                                                                    tint)
                                                                    (Sreturn (Some 
                                                                    (Ebinop Ogt
                                                                    (Etempvar _s1 tushort)
                                                                    (Etempvar _s2 tushort)
                                                                    tint)))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Sset _i1
                                                                    (Ebinop Oadd
                                                                    (Etempvar _i1 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _i2
                                                                    (Ebinop Oadd
                                                                    (Etempvar _i2 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop Oge
                                                                    (Etempvar _i1 tuint)
                                                                    (Etempvar _nblock tuint)
                                                                    tint)
                                                                    (Sset _i1
                                                                    (Ebinop Osub
                                                                    (Etempvar _i1 tuint)
                                                                    (Etempvar _nblock tuint)
                                                                    tuint))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop Oge
                                                                    (Etempvar _i2 tuint)
                                                                    (Etempvar _nblock tuint)
                                                                    tint)
                                                                    (Sset _i2
                                                                    (Ebinop Osub
                                                                    (Etempvar _i2 tuint)
                                                                    (Etempvar _nblock tuint)
                                                                    tuint))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Sset _k
                                                                    (Ebinop Osub
                                                                    (Etempvar _k tint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint))
                                                                    (Ssequence
                                                                    (Sset _t'1
                                                                    (Ederef
                                                                    (Etempvar _budget (tptr tint))
                                                                    tint))
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Etempvar _budget (tptr tint))
                                                                    tint)
                                                                    (Ebinop Osub
                                                                    (Etempvar _t'1 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oge
                                                                    (Etempvar _k tint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tint)
                                                                    Sskip
                                                                    Sbreak))
                                                                    (Sreturn (Some 
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tuchar)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
|}.

Definition v_incs := {|
  gvar_info := (tarray tint 14);
  gvar_init := (Init_int32 (Int.repr 1) :: Init_int32 (Int.repr 4) ::
                Init_int32 (Int.repr 13) :: Init_int32 (Int.repr 40) ::
                Init_int32 (Int.repr 121) :: Init_int32 (Int.repr 364) ::
                Init_int32 (Int.repr 1093) :: Init_int32 (Int.repr 3280) ::
                Init_int32 (Int.repr 9841) :: Init_int32 (Int.repr 29524) ::
                Init_int32 (Int.repr 88573) ::
                Init_int32 (Int.repr 265720) ::
                Init_int32 (Int.repr 797161) ::
                Init_int32 (Int.repr 2391484) :: nil);
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition f_mainSimpleSort := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_ptr, (tptr tuint)) :: (_block, (tptr tuchar)) ::
                (_quadrant, (tptr tushort)) :: (_nblock, tint) ::
                (_lo, tint) :: (_hi, tint) :: (_d, tint) ::
                (_budget, (tptr tint)) :: nil);
  fn_vars := nil;
  fn_temps := ((_i, tint) :: (_j, tint) :: (_h, tint) :: (_bigN, tint) ::
               (_hp, tint) :: (_v, tuint) :: (_t'3, tuchar) ::
               (_t'2, tuchar) :: (_t'1, tuchar) :: (_t'11, tint) ::
               (_t'10, tuint) :: (_t'9, tuint) :: (_t'8, tuint) ::
               (_t'7, tuint) :: (_t'6, tuint) :: (_t'5, tuint) ::
               (_t'4, tint) :: nil);
  fn_body :=
(Ssequence
  (Sset _bigN
    (Ebinop Oadd (Ebinop Osub (Etempvar _hi tint) (Etempvar _lo tint) tint)
      (Econst_int (Int.repr 1) tint) tint))
  (Ssequence
    (Sifthenelse (Ebinop Olt (Etempvar _bigN tint)
                   (Econst_int (Int.repr 2) tint) tint)
      (Sreturn None)
      Sskip)
    (Ssequence
      (Sset _hp (Econst_int (Int.repr 0) tint))
      (Ssequence
        (Sloop
          (Ssequence
            (Ssequence
              (Sset _t'11
                (Ederef
                  (Ebinop Oadd (Evar _incs (tarray tint 14))
                    (Etempvar _hp tint) (tptr tint)) tint))
              (Sifthenelse (Ebinop Olt (Etempvar _t'11 tint)
                             (Etempvar _bigN tint) tint)
                Sskip
                Sbreak))
            (Sset _hp
              (Ebinop Oadd (Etempvar _hp tint) (Econst_int (Int.repr 1) tint)
                tint)))
          Sskip)
        (Ssequence
          (Sset _hp
            (Ebinop Osub (Etempvar _hp tint) (Econst_int (Int.repr 1) tint)
              tint))
          (Sloop
            (Ssequence
              (Sifthenelse (Ebinop Oge (Etempvar _hp tint)
                             (Econst_int (Int.repr 0) tint) tint)
                Sskip
                Sbreak)
              (Ssequence
                (Sset _h
                  (Ederef
                    (Ebinop Oadd (Evar _incs (tarray tint 14))
                      (Etempvar _hp tint) (tptr tint)) tint))
                (Ssequence
                  (Sset _i
                    (Ebinop Oadd (Etempvar _lo tint) (Etempvar _h tint) tint))
                  (Sloop
                    (Ssequence
                      Sskip
                      (Ssequence
                        (Sifthenelse (Ebinop Ogt (Etempvar _i tint)
                                       (Etempvar _hi tint) tint)
                          Sbreak
                          Sskip)
                        (Ssequence
                          (Sset _v
                            (Ederef
                              (Ebinop Oadd (Etempvar _ptr (tptr tuint))
                                (Etempvar _i tint) (tptr tuint)) tuint))
                          (Ssequence
                            (Sset _j (Etempvar _i tint))
                            (Ssequence
                              (Sloop
                                (Ssequence
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'10
                                        (Ederef
                                          (Ebinop Oadd
                                            (Etempvar _ptr (tptr tuint))
                                            (Ebinop Osub (Etempvar _j tint)
                                              (Etempvar _h tint) tint)
                                            (tptr tuint)) tuint))
                                      (Scall (Some _t'1)
                                        (Evar _mainGtU (Tfunction
                                                         (tuint :: tuint ::
                                                          (tptr tuchar) ::
                                                          (tptr tushort) ::
                                                          tuint ::
                                                          (tptr tint) :: nil)
                                                         tuchar cc_default))
                                        ((Ebinop Oadd (Etempvar _t'10 tuint)
                                           (Etempvar _d tint) tuint) ::
                                         (Ebinop Oadd (Etempvar _v tuint)
                                           (Etempvar _d tint) tuint) ::
                                         (Etempvar _block (tptr tuchar)) ::
                                         (Etempvar _quadrant (tptr tushort)) ::
                                         (Etempvar _nblock tint) ::
                                         (Etempvar _budget (tptr tint)) ::
                                         nil)))
                                    (Sifthenelse (Etempvar _t'1 tuchar)
                                      Sskip
                                      Sbreak))
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'9
                                        (Ederef
                                          (Ebinop Oadd
                                            (Etempvar _ptr (tptr tuint))
                                            (Ebinop Osub (Etempvar _j tint)
                                              (Etempvar _h tint) tint)
                                            (tptr tuint)) tuint))
                                      (Sassign
                                        (Ederef
                                          (Ebinop Oadd
                                            (Etempvar _ptr (tptr tuint))
                                            (Etempvar _j tint) (tptr tuint))
                                          tuint) (Etempvar _t'9 tuint)))
                                    (Ssequence
                                      (Sset _j
                                        (Ebinop Osub (Etempvar _j tint)
                                          (Etempvar _h tint) tint))
                                      (Sifthenelse (Ebinop Ole
                                                     (Etempvar _j tint)
                                                     (Ebinop Osub
                                                       (Ebinop Oadd
                                                         (Etempvar _lo tint)
                                                         (Etempvar _h tint)
                                                         tint)
                                                       (Econst_int (Int.repr 1) tint)
                                                       tint) tint)
                                        Sbreak
                                        Sskip))))
                                Sskip)
                              (Ssequence
                                (Sassign
                                  (Ederef
                                    (Ebinop Oadd (Etempvar _ptr (tptr tuint))
                                      (Etempvar _j tint) (tptr tuint)) tuint)
                                  (Etempvar _v tuint))
                                (Ssequence
                                  (Sset _i
                                    (Ebinop Oadd (Etempvar _i tint)
                                      (Econst_int (Int.repr 1) tint) tint))
                                  (Ssequence
                                    (Sifthenelse (Ebinop Ogt
                                                   (Etempvar _i tint)
                                                   (Etempvar _hi tint) tint)
                                      Sbreak
                                      Sskip)
                                    (Ssequence
                                      (Sset _v
                                        (Ederef
                                          (Ebinop Oadd
                                            (Etempvar _ptr (tptr tuint))
                                            (Etempvar _i tint) (tptr tuint))
                                          tuint))
                                      (Ssequence
                                        (Sset _j (Etempvar _i tint))
                                        (Ssequence
                                          (Sloop
                                            (Ssequence
                                              (Ssequence
                                                (Ssequence
                                                  (Sset _t'8
                                                    (Ederef
                                                      (Ebinop Oadd
                                                        (Etempvar _ptr (tptr tuint))
                                                        (Ebinop Osub
                                                          (Etempvar _j tint)
                                                          (Etempvar _h tint)
                                                          tint) (tptr tuint))
                                                      tuint))
                                                  (Scall (Some _t'2)
                                                    (Evar _mainGtU (Tfunction
                                                                    (tuint ::
                                                                    tuint ::
                                                                    (tptr tuchar) ::
                                                                    (tptr tushort) ::
                                                                    tuint ::
                                                                    (tptr tint) ::
                                                                    nil)
                                                                    tuchar
                                                                    cc_default))
                                                    ((Ebinop Oadd
                                                       (Etempvar _t'8 tuint)
                                                       (Etempvar _d tint)
                                                       tuint) ::
                                                     (Ebinop Oadd
                                                       (Etempvar _v tuint)
                                                       (Etempvar _d tint)
                                                       tuint) ::
                                                     (Etempvar _block (tptr tuchar)) ::
                                                     (Etempvar _quadrant (tptr tushort)) ::
                                                     (Etempvar _nblock tint) ::
                                                     (Etempvar _budget (tptr tint)) ::
                                                     nil)))
                                                (Sifthenelse (Etempvar _t'2 tuchar)
                                                  Sskip
                                                  Sbreak))
                                              (Ssequence
                                                (Ssequence
                                                  (Sset _t'7
                                                    (Ederef
                                                      (Ebinop Oadd
                                                        (Etempvar _ptr (tptr tuint))
                                                        (Ebinop Osub
                                                          (Etempvar _j tint)
                                                          (Etempvar _h tint)
                                                          tint) (tptr tuint))
                                                      tuint))
                                                  (Sassign
                                                    (Ederef
                                                      (Ebinop Oadd
                                                        (Etempvar _ptr (tptr tuint))
                                                        (Etempvar _j tint)
                                                        (tptr tuint)) tuint)
                                                    (Etempvar _t'7 tuint)))
                                                (Ssequence
                                                  (Sset _j
                                                    (Ebinop Osub
                                                      (Etempvar _j tint)
                                                      (Etempvar _h tint)
                                                      tint))
                                                  (Sifthenelse (Ebinop Ole
                                                                 (Etempvar _j tint)
                                                                 (Ebinop Osub
                                                                   (Ebinop Oadd
                                                                    (Etempvar _lo tint)
                                                                    (Etempvar _h tint)
                                                                    tint)
                                                                   (Econst_int (Int.repr 1) tint)
                                                                   tint)
                                                                 tint)
                                                    Sbreak
                                                    Sskip))))
                                            Sskip)
                                          (Ssequence
                                            (Sassign
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Etempvar _ptr (tptr tuint))
                                                  (Etempvar _j tint)
                                                  (tptr tuint)) tuint)
                                              (Etempvar _v tuint))
                                            (Ssequence
                                              (Sset _i
                                                (Ebinop Oadd
                                                  (Etempvar _i tint)
                                                  (Econst_int (Int.repr 1) tint)
                                                  tint))
                                              (Ssequence
                                                (Sifthenelse (Ebinop Ogt
                                                               (Etempvar _i tint)
                                                               (Etempvar _hi tint)
                                                               tint)
                                                  Sbreak
                                                  Sskip)
                                                (Ssequence
                                                  (Sset _v
                                                    (Ederef
                                                      (Ebinop Oadd
                                                        (Etempvar _ptr (tptr tuint))
                                                        (Etempvar _i tint)
                                                        (tptr tuint)) tuint))
                                                  (Ssequence
                                                    (Sset _j
                                                      (Etempvar _i tint))
                                                    (Ssequence
                                                      (Sloop
                                                        (Ssequence
                                                          (Ssequence
                                                            (Ssequence
                                                              (Sset _t'6
                                                                (Ederef
                                                                  (Ebinop Oadd
                                                                    (Etempvar _ptr (tptr tuint))
                                                                    (Ebinop Osub
                                                                    (Etempvar _j tint)
                                                                    (Etempvar _h tint)
                                                                    tint)
                                                                    (tptr tuint))
                                                                  tuint))
                                                              (Scall (Some _t'3)
                                                                (Evar _mainGtU 
                                                                (Tfunction
                                                                  (tuint ::
                                                                   tuint ::
                                                                   (tptr tuchar) ::
                                                                   (tptr tushort) ::
                                                                   tuint ::
                                                                   (tptr tint) ::
                                                                   nil)
                                                                  tuchar
                                                                  cc_default))
                                                                ((Ebinop Oadd
                                                                   (Etempvar _t'6 tuint)
                                                                   (Etempvar _d tint)
                                                                   tuint) ::
                                                                 (Ebinop Oadd
                                                                   (Etempvar _v tuint)
                                                                   (Etempvar _d tint)
                                                                   tuint) ::
                                                                 (Etempvar _block (tptr tuchar)) ::
                                                                 (Etempvar _quadrant (tptr tushort)) ::
                                                                 (Etempvar _nblock tint) ::
                                                                 (Etempvar _budget (tptr tint)) ::
                                                                 nil)))
                                                            (Sifthenelse (Etempvar _t'3 tuchar)
                                                              Sskip
                                                              Sbreak))
                                                          (Ssequence
                                                            (Ssequence
                                                              (Sset _t'5
                                                                (Ederef
                                                                  (Ebinop Oadd
                                                                    (Etempvar _ptr (tptr tuint))
                                                                    (Ebinop Osub
                                                                    (Etempvar _j tint)
                                                                    (Etempvar _h tint)
                                                                    tint)
                                                                    (tptr tuint))
                                                                  tuint))
                                                              (Sassign
                                                                (Ederef
                                                                  (Ebinop Oadd
                                                                    (Etempvar _ptr (tptr tuint))
                                                                    (Etempvar _j tint)
                                                                    (tptr tuint))
                                                                  tuint)
                                                                (Etempvar _t'5 tuint)))
                                                            (Ssequence
                                                              (Sset _j
                                                                (Ebinop Osub
                                                                  (Etempvar _j tint)
                                                                  (Etempvar _h tint)
                                                                  tint))
                                                              (Sifthenelse 
                                                                (Ebinop Ole
                                                                  (Etempvar _j tint)
                                                                  (Ebinop Osub
                                                                    (Ebinop Oadd
                                                                    (Etempvar _lo tint)
                                                                    (Etempvar _h tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                  tint)
                                                                Sbreak
                                                                Sskip))))
                                                        Sskip)
                                                      (Ssequence
                                                        (Sassign
                                                          (Ederef
                                                            (Ebinop Oadd
                                                              (Etempvar _ptr (tptr tuint))
                                                              (Etempvar _j tint)
                                                              (tptr tuint))
                                                            tuint)
                                                          (Etempvar _v tuint))
                                                        (Ssequence
                                                          (Sset _i
                                                            (Ebinop Oadd
                                                              (Etempvar _i tint)
                                                              (Econst_int (Int.repr 1) tint)
                                                              tint))
                                                          (Ssequence
                                                            (Sset _t'4
                                                              (Ederef
                                                                (Etempvar _budget (tptr tint))
                                                                tint))
                                                            (Sifthenelse 
                                                              (Ebinop Olt
                                                                (Etempvar _t'4 tint)
                                                                (Econst_int (Int.repr 0) tint)
                                                                tint)
                                                              (Sreturn None)
                                                              Sskip)))))))))))))))))))))
                    Sskip))))
            (Sset _hp
              (Ebinop Osub (Etempvar _hp tint) (Econst_int (Int.repr 1) tint)
                tint))))))))
|}.

Definition f_mmed3 := {|
  fn_return := tuchar;
  fn_callconv := cc_default;
  fn_params := ((_a, tuchar) :: (_b, tuchar) :: (_c, tuchar) :: nil);
  fn_vars := nil;
  fn_temps := ((_t, tuchar) :: nil);
  fn_body :=
(Ssequence
  (Sifthenelse (Ebinop Ogt (Etempvar _a tuchar) (Etempvar _b tuchar) tint)
    (Ssequence
      (Sset _t (Ecast (Etempvar _a tuchar) tuchar))
      (Ssequence
        (Sset _a (Ecast (Etempvar _b tuchar) tuchar))
        (Sset _b (Ecast (Etempvar _t tuchar) tuchar))))
    Sskip)
  (Ssequence
    (Sifthenelse (Ebinop Ogt (Etempvar _b tuchar) (Etempvar _c tuchar) tint)
      (Ssequence
        (Sset _b (Ecast (Etempvar _c tuchar) tuchar))
        (Sifthenelse (Ebinop Ogt (Etempvar _a tuchar) (Etempvar _b tuchar)
                       tint)
          (Sset _b (Ecast (Etempvar _a tuchar) tuchar))
          Sskip))
      Sskip)
    (Sreturn (Some (Etempvar _b tuchar)))))
|}.

Definition f_mainQSort3 := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_ptr, (tptr tuint)) :: (_block, (tptr tuchar)) ::
                (_quadrant, (tptr tushort)) :: (_nblock, tint) ::
                (_loSt, tint) :: (_hiSt, tint) :: (_dSt, tint) ::
                (_budget, (tptr tint)) :: nil);
  fn_vars := ((_stackLo, (tarray tint 100)) ::
              (_stackHi, (tarray tint 100)) ::
              (_stackD, (tarray tint 100)) :: (_nextLo, (tarray tint 3)) ::
              (_nextHi, (tarray tint 3)) :: (_nextD, (tarray tint 3)) :: nil);
  fn_temps := ((_unLo, tint) :: (_unHi, tint) :: (_ltLo, tint) ::
               (_gtHi, tint) :: (_n, tint) :: (_m, tint) :: (_med, tint) ::
               (_sp, tint) :: (_lo, tint) :: (_hi, tint) :: (_d, tint) ::
               (_zztmp, tint) :: (_zztmp__1, tint) :: (_zztmp__2, tint) ::
               (_yyp1, tint) :: (_yyp2, tint) :: (_yyn, tint) ::
               (_zztmp__3, tint) :: (_yyp1__1, tint) :: (_yyp2__1, tint) ::
               (_yyn__1, tint) :: (_zztmp__4, tint) :: (_tz, tint) ::
               (_tz__1, tint) :: (_tz__2, tint) :: (_t'6, tint) ::
               (_t'5, tint) :: (_t'4, tint) :: (_t'3, tint) ::
               (_t'2, tuchar) :: (_t'1, tint) :: (_t'52, tint) ::
               (_t'51, tuchar) :: (_t'50, tuint) :: (_t'49, tuchar) ::
               (_t'48, tuint) :: (_t'47, tuchar) :: (_t'46, tuint) ::
               (_t'45, tuchar) :: (_t'44, tuint) :: (_t'43, tuint) ::
               (_t'42, tuchar) :: (_t'41, tuint) :: (_t'40, tuint) ::
               (_t'39, tuint) :: (_t'38, tuint) :: (_t'37, tuint) ::
               (_t'36, tint) :: (_t'35, tint) :: (_t'34, tint) ::
               (_t'33, tint) :: (_t'32, tint) :: (_t'31, tint) ::
               (_t'30, tint) :: (_t'29, tint) :: (_t'28, tint) ::
               (_t'27, tint) :: (_t'26, tint) :: (_t'25, tint) ::
               (_t'24, tint) :: (_t'23, tint) :: (_t'22, tint) ::
               (_t'21, tint) :: (_t'20, tint) :: (_t'19, tint) ::
               (_t'18, tint) :: (_t'17, tint) :: (_t'16, tint) ::
               (_t'15, tint) :: (_t'14, tint) :: (_t'13, tint) ::
               (_t'12, tint) :: (_t'11, tint) :: (_t'10, tint) ::
               (_t'9, tint) :: (_t'8, tint) :: (_t'7, tint) :: nil);
  fn_body :=
(Ssequence
  (Sset _sp (Econst_int (Int.repr 0) tint))
  (Ssequence
    (Ssequence
      (Sassign
        (Ederef
          (Ebinop Oadd (Evar _stackLo (tarray tint 100)) (Etempvar _sp tint)
            (tptr tint)) tint) (Etempvar _loSt tint))
      (Ssequence
        (Sassign
          (Ederef
            (Ebinop Oadd (Evar _stackHi (tarray tint 100))
              (Etempvar _sp tint) (tptr tint)) tint) (Etempvar _hiSt tint))
        (Ssequence
          (Sassign
            (Ederef
              (Ebinop Oadd (Evar _stackD (tarray tint 100))
                (Etempvar _sp tint) (tptr tint)) tint) (Etempvar _dSt tint))
          (Sset _sp
            (Ebinop Oadd (Etempvar _sp tint) (Econst_int (Int.repr 1) tint)
              tint)))))
    (Swhile
      (Ebinop Ogt (Etempvar _sp tint) (Econst_int (Int.repr 0) tint) tint)
      (Ssequence
        (Sifthenelse (Eunop Onotbool
                       (Ebinop Olt (Etempvar _sp tint)
                         (Ebinop Osub (Econst_int (Int.repr 100) tint)
                           (Econst_int (Int.repr 2) tint) tint) tint) tint)
          (Scall None
            (Evar _BZ2_bz__AssertH__fail (Tfunction (tint :: nil) tvoid
                                           cc_default))
            ((Econst_int (Int.repr 1001) tint) :: nil))
          Sskip)
        (Ssequence
          (Ssequence
            (Sset _sp
              (Ebinop Osub (Etempvar _sp tint) (Econst_int (Int.repr 1) tint)
                tint))
            (Ssequence
              (Sset _lo
                (Ederef
                  (Ebinop Oadd (Evar _stackLo (tarray tint 100))
                    (Etempvar _sp tint) (tptr tint)) tint))
              (Ssequence
                (Sset _hi
                  (Ederef
                    (Ebinop Oadd (Evar _stackHi (tarray tint 100))
                      (Etempvar _sp tint) (tptr tint)) tint))
                (Sset _d
                  (Ederef
                    (Ebinop Oadd (Evar _stackD (tarray tint 100))
                      (Etempvar _sp tint) (tptr tint)) tint)))))
          (Ssequence
            (Ssequence
              (Sifthenelse (Ebinop Olt
                             (Ebinop Osub (Etempvar _hi tint)
                               (Etempvar _lo tint) tint)
                             (Econst_int (Int.repr 20) tint) tint)
                (Sset _t'1 (Econst_int (Int.repr 1) tint))
                (Sset _t'1
                  (Ecast
                    (Ebinop Ogt (Etempvar _d tint)
                      (Ebinop Oadd (Econst_int (Int.repr 2) tint)
                        (Econst_int (Int.repr 12) tint) tint) tint) tbool)))
              (Sifthenelse (Etempvar _t'1 tint)
                (Ssequence
                  (Scall None
                    (Evar _mainSimpleSort (Tfunction
                                            ((tptr tuint) :: (tptr tuchar) ::
                                             (tptr tushort) :: tint ::
                                             tint :: tint :: tint ::
                                             (tptr tint) :: nil) tvoid
                                            cc_default))
                    ((Etempvar _ptr (tptr tuint)) ::
                     (Etempvar _block (tptr tuchar)) ::
                     (Etempvar _quadrant (tptr tushort)) ::
                     (Etempvar _nblock tint) :: (Etempvar _lo tint) ::
                     (Etempvar _hi tint) :: (Etempvar _d tint) ::
                     (Etempvar _budget (tptr tint)) :: nil))
                  (Ssequence
                    (Ssequence
                      (Sset _t'52
                        (Ederef (Etempvar _budget (tptr tint)) tint))
                      (Sifthenelse (Ebinop Olt (Etempvar _t'52 tint)
                                     (Econst_int (Int.repr 0) tint) tint)
                        (Sreturn None)
                        Sskip))
                    Scontinue))
                Sskip))
            (Ssequence
              (Ssequence
                (Ssequence
                  (Sset _t'46
                    (Ederef
                      (Ebinop Oadd (Etempvar _ptr (tptr tuint))
                        (Etempvar _lo tint) (tptr tuint)) tuint))
                  (Ssequence
                    (Sset _t'47
                      (Ederef
                        (Ebinop Oadd (Etempvar _block (tptr tuchar))
                          (Ebinop Oadd (Etempvar _t'46 tuint)
                            (Etempvar _d tint) tuint) (tptr tuchar)) tuchar))
                    (Ssequence
                      (Sset _t'48
                        (Ederef
                          (Ebinop Oadd (Etempvar _ptr (tptr tuint))
                            (Etempvar _hi tint) (tptr tuint)) tuint))
                      (Ssequence
                        (Sset _t'49
                          (Ederef
                            (Ebinop Oadd (Etempvar _block (tptr tuchar))
                              (Ebinop Oadd (Etempvar _t'48 tuint)
                                (Etempvar _d tint) tuint) (tptr tuchar))
                            tuchar))
                        (Ssequence
                          (Sset _t'50
                            (Ederef
                              (Ebinop Oadd (Etempvar _ptr (tptr tuint))
                                (Ebinop Oshr
                                  (Ebinop Oadd (Etempvar _lo tint)
                                    (Etempvar _hi tint) tint)
                                  (Econst_int (Int.repr 1) tint) tint)
                                (tptr tuint)) tuint))
                          (Ssequence
                            (Sset _t'51
                              (Ederef
                                (Ebinop Oadd (Etempvar _block (tptr tuchar))
                                  (Ebinop Oadd (Etempvar _t'50 tuint)
                                    (Etempvar _d tint) tuint) (tptr tuchar))
                                tuchar))
                            (Scall (Some _t'2)
                              (Evar _mmed3 (Tfunction
                                             (tuchar :: tuchar :: tuchar ::
                                              nil) tuchar cc_default))
                              ((Etempvar _t'47 tuchar) ::
                               (Etempvar _t'49 tuchar) ::
                               (Etempvar _t'51 tuchar) :: nil))))))))
                (Sset _med (Ecast (Etempvar _t'2 tuchar) tint)))
              (Ssequence
                (Ssequence
                  (Ssequence
                    (Sset _t'3 (Ecast (Etempvar _lo tint) tint))
                    (Sset _ltLo (Etempvar _t'3 tint)))
                  (Sset _unLo (Etempvar _t'3 tint)))
                (Ssequence
                  (Ssequence
                    (Ssequence
                      (Sset _t'4 (Ecast (Etempvar _hi tint) tint))
                      (Sset _gtHi (Etempvar _t'4 tint)))
                    (Sset _unHi (Etempvar _t'4 tint)))
                  (Ssequence
                    (Sloop
                      (Ssequence
                        Sskip
                        (Ssequence
                          (Sloop
                            (Ssequence
                              Sskip
                              (Ssequence
                                (Sifthenelse (Ebinop Ogt
                                               (Etempvar _unLo tint)
                                               (Etempvar _unHi tint) tint)
                                  Sbreak
                                  Sskip)
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'44
                                      (Ederef
                                        (Ebinop Oadd
                                          (Etempvar _ptr (tptr tuint))
                                          (Etempvar _unLo tint) (tptr tuint))
                                        tuint))
                                    (Ssequence
                                      (Sset _t'45
                                        (Ederef
                                          (Ebinop Oadd
                                            (Etempvar _block (tptr tuchar))
                                            (Ebinop Oadd
                                              (Etempvar _t'44 tuint)
                                              (Etempvar _d tint) tuint)
                                            (tptr tuchar)) tuchar))
                                      (Sset _n
                                        (Ebinop Osub
                                          (Ecast (Etempvar _t'45 tuchar)
                                            tint) (Etempvar _med tint) tint))))
                                  (Ssequence
                                    (Sifthenelse (Ebinop Oeq
                                                   (Etempvar _n tint)
                                                   (Econst_int (Int.repr 0) tint)
                                                   tint)
                                      (Ssequence
                                        (Ssequence
                                          (Sset _zztmp
                                            (Ederef
                                              (Ebinop Oadd
                                                (Etempvar _ptr (tptr tuint))
                                                (Etempvar _unLo tint)
                                                (tptr tuint)) tuint))
                                          (Ssequence
                                            (Ssequence
                                              (Sset _t'43
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Etempvar _ptr (tptr tuint))
                                                    (Etempvar _ltLo tint)
                                                    (tptr tuint)) tuint))
                                              (Sassign
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Etempvar _ptr (tptr tuint))
                                                    (Etempvar _unLo tint)
                                                    (tptr tuint)) tuint)
                                                (Etempvar _t'43 tuint)))
                                            (Sassign
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Etempvar _ptr (tptr tuint))
                                                  (Etempvar _ltLo tint)
                                                  (tptr tuint)) tuint)
                                              (Etempvar _zztmp tint))))
                                        (Ssequence
                                          (Sset _ltLo
                                            (Ebinop Oadd
                                              (Etempvar _ltLo tint)
                                              (Econst_int (Int.repr 1) tint)
                                              tint))
                                          (Ssequence
                                            (Sset _unLo
                                              (Ebinop Oadd
                                                (Etempvar _unLo tint)
                                                (Econst_int (Int.repr 1) tint)
                                                tint))
                                            Scontinue)))
                                      Sskip)
                                    (Ssequence
                                      (Sifthenelse (Ebinop Ogt
                                                     (Etempvar _n tint)
                                                     (Econst_int (Int.repr 0) tint)
                                                     tint)
                                        Sbreak
                                        Sskip)
                                      (Sset _unLo
                                        (Ebinop Oadd (Etempvar _unLo tint)
                                          (Econst_int (Int.repr 1) tint)
                                          tint)))))))
                            Sskip)
                          (Ssequence
                            (Sloop
                              (Ssequence
                                Sskip
                                (Ssequence
                                  (Sifthenelse (Ebinop Ogt
                                                 (Etempvar _unLo tint)
                                                 (Etempvar _unHi tint) tint)
                                    Sbreak
                                    Sskip)
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'41
                                        (Ederef
                                          (Ebinop Oadd
                                            (Etempvar _ptr (tptr tuint))
                                            (Etempvar _unHi tint)
                                            (tptr tuint)) tuint))
                                      (Ssequence
                                        (Sset _t'42
                                          (Ederef
                                            (Ebinop Oadd
                                              (Etempvar _block (tptr tuchar))
                                              (Ebinop Oadd
                                                (Etempvar _t'41 tuint)
                                                (Etempvar _d tint) tuint)
                                              (tptr tuchar)) tuchar))
                                        (Sset _n
                                          (Ebinop Osub
                                            (Ecast (Etempvar _t'42 tuchar)
                                              tint) (Etempvar _med tint)
                                            tint))))
                                    (Ssequence
                                      (Sifthenelse (Ebinop Oeq
                                                     (Etempvar _n tint)
                                                     (Econst_int (Int.repr 0) tint)
                                                     tint)
                                        (Ssequence
                                          (Ssequence
                                            (Sset _zztmp__1
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Etempvar _ptr (tptr tuint))
                                                  (Etempvar _unHi tint)
                                                  (tptr tuint)) tuint))
                                            (Ssequence
                                              (Ssequence
                                                (Sset _t'40
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Etempvar _ptr (tptr tuint))
                                                      (Etempvar _gtHi tint)
                                                      (tptr tuint)) tuint))
                                                (Sassign
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Etempvar _ptr (tptr tuint))
                                                      (Etempvar _unHi tint)
                                                      (tptr tuint)) tuint)
                                                  (Etempvar _t'40 tuint)))
                                              (Sassign
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Etempvar _ptr (tptr tuint))
                                                    (Etempvar _gtHi tint)
                                                    (tptr tuint)) tuint)
                                                (Etempvar _zztmp__1 tint))))
                                          (Ssequence
                                            (Sset _gtHi
                                              (Ebinop Osub
                                                (Etempvar _gtHi tint)
                                                (Econst_int (Int.repr 1) tint)
                                                tint))
                                            (Ssequence
                                              (Sset _unHi
                                                (Ebinop Osub
                                                  (Etempvar _unHi tint)
                                                  (Econst_int (Int.repr 1) tint)
                                                  tint))
                                              Scontinue)))
                                        Sskip)
                                      (Ssequence
                                        (Sifthenelse (Ebinop Olt
                                                       (Etempvar _n tint)
                                                       (Econst_int (Int.repr 0) tint)
                                                       tint)
                                          Sbreak
                                          Sskip)
                                        (Sset _unHi
                                          (Ebinop Osub (Etempvar _unHi tint)
                                            (Econst_int (Int.repr 1) tint)
                                            tint)))))))
                              Sskip)
                            (Ssequence
                              (Sifthenelse (Ebinop Ogt (Etempvar _unLo tint)
                                             (Etempvar _unHi tint) tint)
                                Sbreak
                                Sskip)
                              (Ssequence
                                (Ssequence
                                  (Sset _zztmp__2
                                    (Ederef
                                      (Ebinop Oadd
                                        (Etempvar _ptr (tptr tuint))
                                        (Etempvar _unLo tint) (tptr tuint))
                                      tuint))
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'39
                                        (Ederef
                                          (Ebinop Oadd
                                            (Etempvar _ptr (tptr tuint))
                                            (Etempvar _unHi tint)
                                            (tptr tuint)) tuint))
                                      (Sassign
                                        (Ederef
                                          (Ebinop Oadd
                                            (Etempvar _ptr (tptr tuint))
                                            (Etempvar _unLo tint)
                                            (tptr tuint)) tuint)
                                        (Etempvar _t'39 tuint)))
                                    (Sassign
                                      (Ederef
                                        (Ebinop Oadd
                                          (Etempvar _ptr (tptr tuint))
                                          (Etempvar _unHi tint) (tptr tuint))
                                        tuint) (Etempvar _zztmp__2 tint))))
                                (Ssequence
                                  (Sset _unLo
                                    (Ebinop Oadd (Etempvar _unLo tint)
                                      (Econst_int (Int.repr 1) tint) tint))
                                  (Sset _unHi
                                    (Ebinop Osub (Etempvar _unHi tint)
                                      (Econst_int (Int.repr 1) tint) tint))))))))
                      Sskip)
                    (Ssequence
                      (Sifthenelse (Ebinop Olt (Etempvar _gtHi tint)
                                     (Etempvar _ltLo tint) tint)
                        (Ssequence
                          (Ssequence
                            (Sassign
                              (Ederef
                                (Ebinop Oadd
                                  (Evar _stackLo (tarray tint 100))
                                  (Etempvar _sp tint) (tptr tint)) tint)
                              (Etempvar _lo tint))
                            (Ssequence
                              (Sassign
                                (Ederef
                                  (Ebinop Oadd
                                    (Evar _stackHi (tarray tint 100))
                                    (Etempvar _sp tint) (tptr tint)) tint)
                                (Etempvar _hi tint))
                              (Ssequence
                                (Sassign
                                  (Ederef
                                    (Ebinop Oadd
                                      (Evar _stackD (tarray tint 100))
                                      (Etempvar _sp tint) (tptr tint)) tint)
                                  (Ebinop Oadd (Etempvar _d tint)
                                    (Econst_int (Int.repr 1) tint) tint))
                                (Sset _sp
                                  (Ebinop Oadd (Etempvar _sp tint)
                                    (Econst_int (Int.repr 1) tint) tint)))))
                          Scontinue)
                        Sskip)
                      (Ssequence
                        (Ssequence
                          (Sifthenelse (Ebinop Olt
                                         (Ebinop Osub (Etempvar _ltLo tint)
                                           (Etempvar _lo tint) tint)
                                         (Ebinop Osub (Etempvar _unLo tint)
                                           (Etempvar _ltLo tint) tint) tint)
                            (Sset _t'5
                              (Ecast
                                (Ebinop Osub (Etempvar _ltLo tint)
                                  (Etempvar _lo tint) tint) tint))
                            (Sset _t'5
                              (Ecast
                                (Ebinop Osub (Etempvar _unLo tint)
                                  (Etempvar _ltLo tint) tint) tint)))
                          (Sset _n (Etempvar _t'5 tint)))
                        (Ssequence
                          (Ssequence
                            (Sset _yyp1 (Etempvar _lo tint))
                            (Ssequence
                              (Sset _yyp2
                                (Ebinop Osub (Etempvar _unLo tint)
                                  (Etempvar _n tint) tint))
                              (Ssequence
                                (Sset _yyn (Etempvar _n tint))
                                (Swhile
                                  (Ebinop Ogt (Etempvar _yyn tint)
                                    (Econst_int (Int.repr 0) tint) tint)
                                  (Ssequence
                                    (Ssequence
                                      (Sset _zztmp__3
                                        (Ederef
                                          (Ebinop Oadd
                                            (Etempvar _ptr (tptr tuint))
                                            (Etempvar _yyp1 tint)
                                            (tptr tuint)) tuint))
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'38
                                            (Ederef
                                              (Ebinop Oadd
                                                (Etempvar _ptr (tptr tuint))
                                                (Etempvar _yyp2 tint)
                                                (tptr tuint)) tuint))
                                          (Sassign
                                            (Ederef
                                              (Ebinop Oadd
                                                (Etempvar _ptr (tptr tuint))
                                                (Etempvar _yyp1 tint)
                                                (tptr tuint)) tuint)
                                            (Etempvar _t'38 tuint)))
                                        (Sassign
                                          (Ederef
                                            (Ebinop Oadd
                                              (Etempvar _ptr (tptr tuint))
                                              (Etempvar _yyp2 tint)
                                              (tptr tuint)) tuint)
                                          (Etempvar _zztmp__3 tint))))
                                    (Ssequence
                                      (Sset _yyp1
                                        (Ebinop Oadd (Etempvar _yyp1 tint)
                                          (Econst_int (Int.repr 1) tint)
                                          tint))
                                      (Ssequence
                                        (Sset _yyp2
                                          (Ebinop Oadd (Etempvar _yyp2 tint)
                                            (Econst_int (Int.repr 1) tint)
                                            tint))
                                        (Sset _yyn
                                          (Ebinop Osub (Etempvar _yyn tint)
                                            (Econst_int (Int.repr 1) tint)
                                            tint)))))))))
                          (Ssequence
                            (Ssequence
                              (Sifthenelse (Ebinop Olt
                                             (Ebinop Osub (Etempvar _hi tint)
                                               (Etempvar _gtHi tint) tint)
                                             (Ebinop Osub
                                               (Etempvar _gtHi tint)
                                               (Etempvar _unHi tint) tint)
                                             tint)
                                (Sset _t'6
                                  (Ecast
                                    (Ebinop Osub (Etempvar _hi tint)
                                      (Etempvar _gtHi tint) tint) tint))
                                (Sset _t'6
                                  (Ecast
                                    (Ebinop Osub (Etempvar _gtHi tint)
                                      (Etempvar _unHi tint) tint) tint)))
                              (Sset _m (Etempvar _t'6 tint)))
                            (Ssequence
                              (Ssequence
                                (Sset _yyp1__1 (Etempvar _unLo tint))
                                (Ssequence
                                  (Sset _yyp2__1
                                    (Ebinop Oadd
                                      (Ebinop Osub (Etempvar _hi tint)
                                        (Etempvar _m tint) tint)
                                      (Econst_int (Int.repr 1) tint) tint))
                                  (Ssequence
                                    (Sset _yyn__1 (Etempvar _m tint))
                                    (Swhile
                                      (Ebinop Ogt (Etempvar _yyn__1 tint)
                                        (Econst_int (Int.repr 0) tint) tint)
                                      (Ssequence
                                        (Ssequence
                                          (Sset _zztmp__4
                                            (Ederef
                                              (Ebinop Oadd
                                                (Etempvar _ptr (tptr tuint))
                                                (Etempvar _yyp1__1 tint)
                                                (tptr tuint)) tuint))
                                          (Ssequence
                                            (Ssequence
                                              (Sset _t'37
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Etempvar _ptr (tptr tuint))
                                                    (Etempvar _yyp2__1 tint)
                                                    (tptr tuint)) tuint))
                                              (Sassign
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Etempvar _ptr (tptr tuint))
                                                    (Etempvar _yyp1__1 tint)
                                                    (tptr tuint)) tuint)
                                                (Etempvar _t'37 tuint)))
                                            (Sassign
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Etempvar _ptr (tptr tuint))
                                                  (Etempvar _yyp2__1 tint)
                                                  (tptr tuint)) tuint)
                                              (Etempvar _zztmp__4 tint))))
                                        (Ssequence
                                          (Sset _yyp1__1
                                            (Ebinop Oadd
                                              (Etempvar _yyp1__1 tint)
                                              (Econst_int (Int.repr 1) tint)
                                              tint))
                                          (Ssequence
                                            (Sset _yyp2__1
                                              (Ebinop Oadd
                                                (Etempvar _yyp2__1 tint)
                                                (Econst_int (Int.repr 1) tint)
                                                tint))
                                            (Sset _yyn__1
                                              (Ebinop Osub
                                                (Etempvar _yyn__1 tint)
                                                (Econst_int (Int.repr 1) tint)
                                                tint)))))))))
                              (Ssequence
                                (Sset _n
                                  (Ebinop Osub
                                    (Ebinop Osub
                                      (Ebinop Oadd (Etempvar _lo tint)
                                        (Etempvar _unLo tint) tint)
                                      (Etempvar _ltLo tint) tint)
                                    (Econst_int (Int.repr 1) tint) tint))
                                (Ssequence
                                  (Sset _m
                                    (Ebinop Oadd
                                      (Ebinop Osub (Etempvar _hi tint)
                                        (Ebinop Osub (Etempvar _gtHi tint)
                                          (Etempvar _unHi tint) tint) tint)
                                      (Econst_int (Int.repr 1) tint) tint))
                                  (Ssequence
                                    (Sassign
                                      (Ederef
                                        (Ebinop Oadd
                                          (Evar _nextLo (tarray tint 3))
                                          (Econst_int (Int.repr 0) tint)
                                          (tptr tint)) tint)
                                      (Etempvar _lo tint))
                                    (Ssequence
                                      (Sassign
                                        (Ederef
                                          (Ebinop Oadd
                                            (Evar _nextHi (tarray tint 3))
                                            (Econst_int (Int.repr 0) tint)
                                            (tptr tint)) tint)
                                        (Etempvar _n tint))
                                      (Ssequence
                                        (Sassign
                                          (Ederef
                                            (Ebinop Oadd
                                              (Evar _nextD (tarray tint 3))
                                              (Econst_int (Int.repr 0) tint)
                                              (tptr tint)) tint)
                                          (Etempvar _d tint))
                                        (Ssequence
                                          (Sassign
                                            (Ederef
                                              (Ebinop Oadd
                                                (Evar _nextLo (tarray tint 3))
                                                (Econst_int (Int.repr 1) tint)
                                                (tptr tint)) tint)
                                            (Etempvar _m tint))
                                          (Ssequence
                                            (Sassign
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Evar _nextHi (tarray tint 3))
                                                  (Econst_int (Int.repr 1) tint)
                                                  (tptr tint)) tint)
                                              (Etempvar _hi tint))
                                            (Ssequence
                                              (Sassign
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Evar _nextD (tarray tint 3))
                                                    (Econst_int (Int.repr 1) tint)
                                                    (tptr tint)) tint)
                                                (Etempvar _d tint))
                                              (Ssequence
                                                (Sassign
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Evar _nextLo (tarray tint 3))
                                                      (Econst_int (Int.repr 2) tint)
                                                      (tptr tint)) tint)
                                                  (Ebinop Oadd
                                                    (Etempvar _n tint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tint))
                                                (Ssequence
                                                  (Sassign
                                                    (Ederef
                                                      (Ebinop Oadd
                                                        (Evar _nextHi (tarray tint 3))
                                                        (Econst_int (Int.repr 2) tint)
                                                        (tptr tint)) tint)
                                                    (Ebinop Osub
                                                      (Etempvar _m tint)
                                                      (Econst_int (Int.repr 1) tint)
                                                      tint))
                                                  (Ssequence
                                                    (Sassign
                                                      (Ederef
                                                        (Ebinop Oadd
                                                          (Evar _nextD (tarray tint 3))
                                                          (Econst_int (Int.repr 2) tint)
                                                          (tptr tint)) tint)
                                                      (Ebinop Oadd
                                                        (Etempvar _d tint)
                                                        (Econst_int (Int.repr 1) tint)
                                                        tint))
                                                    (Ssequence
                                                      (Ssequence
                                                        (Sset _t'30
                                                          (Ederef
                                                            (Ebinop Oadd
                                                              (Evar _nextHi (tarray tint 3))
                                                              (Econst_int (Int.repr 0) tint)
                                                              (tptr tint))
                                                            tint))
                                                        (Ssequence
                                                          (Sset _t'31
                                                            (Ederef
                                                              (Ebinop Oadd
                                                                (Evar _nextLo (tarray tint 3))
                                                                (Econst_int (Int.repr 0) tint)
                                                                (tptr tint))
                                                              tint))
                                                          (Ssequence
                                                            (Sset _t'32
                                                              (Ederef
                                                                (Ebinop Oadd
                                                                  (Evar _nextHi (tarray tint 3))
                                                                  (Econst_int (Int.repr 1) tint)
                                                                  (tptr tint))
                                                                tint))
                                                            (Ssequence
                                                              (Sset _t'33
                                                                (Ederef
                                                                  (Ebinop Oadd
                                                                    (Evar _nextLo (tarray tint 3))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tint))
                                                                  tint))
                                                              (Sifthenelse 
                                                                (Ebinop Olt
                                                                  (Ebinop Osub
                                                                    (Etempvar _t'30 tint)
                                                                    (Etempvar _t'31 tint)
                                                                    tint)
                                                                  (Ebinop Osub
                                                                    (Etempvar _t'32 tint)
                                                                    (Etempvar _t'33 tint)
                                                                    tint)
                                                                  tint)
                                                                (Ssequence
                                                                  (Sset _tz
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextLo (tarray tint 3))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                  (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'36
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextLo (tarray tint 3))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextLo (tarray tint 3))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr tint))
                                                                    tint)
                                                                    (Etempvar _t'36 tint)))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextLo (tarray tint 3))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tint))
                                                                    tint)
                                                                    (Etempvar _tz tint))
                                                                    (Ssequence
                                                                    (Sset _tz
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextHi (tarray tint 3))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'35
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextHi (tarray tint 3))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextHi (tarray tint 3))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr tint))
                                                                    tint)
                                                                    (Etempvar _t'35 tint)))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextHi (tarray tint 3))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tint))
                                                                    tint)
                                                                    (Etempvar _tz tint))
                                                                    (Ssequence
                                                                    (Sset _tz
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextD (tarray tint 3))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'34
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextD (tarray tint 3))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextD (tarray tint 3))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr tint))
                                                                    tint)
                                                                    (Etempvar _t'34 tint)))
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextD (tarray tint 3))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tint))
                                                                    tint)
                                                                    (Etempvar _tz tint))))))))))
                                                                Sskip)))))
                                                      (Ssequence
                                                        (Ssequence
                                                          (Sset _t'23
                                                            (Ederef
                                                              (Ebinop Oadd
                                                                (Evar _nextHi (tarray tint 3))
                                                                (Econst_int (Int.repr 1) tint)
                                                                (tptr tint))
                                                              tint))
                                                          (Ssequence
                                                            (Sset _t'24
                                                              (Ederef
                                                                (Ebinop Oadd
                                                                  (Evar _nextLo (tarray tint 3))
                                                                  (Econst_int (Int.repr 1) tint)
                                                                  (tptr tint))
                                                                tint))
                                                            (Ssequence
                                                              (Sset _t'25
                                                                (Ederef
                                                                  (Ebinop Oadd
                                                                    (Evar _nextHi (tarray tint 3))
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    (tptr tint))
                                                                  tint))
                                                              (Ssequence
                                                                (Sset _t'26
                                                                  (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextLo (tarray tint 3))
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                (Sifthenelse 
                                                                  (Ebinop Olt
                                                                    (Ebinop Osub
                                                                    (Etempvar _t'23 tint)
                                                                    (Etempvar _t'24 tint)
                                                                    tint)
                                                                    (Ebinop Osub
                                                                    (Etempvar _t'25 tint)
                                                                    (Etempvar _t'26 tint)
                                                                    tint)
                                                                    tint)
                                                                  (Ssequence
                                                                    (Sset _tz__1
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextLo (tarray tint 3))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'29
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextLo (tarray tint 3))
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextLo (tarray tint 3))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tint))
                                                                    tint)
                                                                    (Etempvar _t'29 tint)))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextLo (tarray tint 3))
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    (tptr tint))
                                                                    tint)
                                                                    (Etempvar _tz__1 tint))
                                                                    (Ssequence
                                                                    (Sset _tz__1
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextHi (tarray tint 3))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'28
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextHi (tarray tint 3))
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextHi (tarray tint 3))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tint))
                                                                    tint)
                                                                    (Etempvar _t'28 tint)))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextHi (tarray tint 3))
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    (tptr tint))
                                                                    tint)
                                                                    (Etempvar _tz__1 tint))
                                                                    (Ssequence
                                                                    (Sset _tz__1
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextD (tarray tint 3))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'27
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextD (tarray tint 3))
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextD (tarray tint 3))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tint))
                                                                    tint)
                                                                    (Etempvar _t'27 tint)))
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextD (tarray tint 3))
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    (tptr tint))
                                                                    tint)
                                                                    (Etempvar _tz__1 tint))))))))))
                                                                  Sskip)))))
                                                        (Ssequence
                                                          (Ssequence
                                                            (Sset _t'16
                                                              (Ederef
                                                                (Ebinop Oadd
                                                                  (Evar _nextHi (tarray tint 3))
                                                                  (Econst_int (Int.repr 0) tint)
                                                                  (tptr tint))
                                                                tint))
                                                            (Ssequence
                                                              (Sset _t'17
                                                                (Ederef
                                                                  (Ebinop Oadd
                                                                    (Evar _nextLo (tarray tint 3))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr tint))
                                                                  tint))
                                                              (Ssequence
                                                                (Sset _t'18
                                                                  (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextHi (tarray tint 3))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                (Ssequence
                                                                  (Sset _t'19
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextLo (tarray tint 3))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                  (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Ebinop Osub
                                                                    (Etempvar _t'16 tint)
                                                                    (Etempvar _t'17 tint)
                                                                    tint)
                                                                    (Ebinop Osub
                                                                    (Etempvar _t'18 tint)
                                                                    (Etempvar _t'19 tint)
                                                                    tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _tz__2
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextLo (tarray tint 3))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'22
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextLo (tarray tint 3))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextLo (tarray tint 3))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr tint))
                                                                    tint)
                                                                    (Etempvar _t'22 tint)))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextLo (tarray tint 3))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tint))
                                                                    tint)
                                                                    (Etempvar _tz__2 tint))
                                                                    (Ssequence
                                                                    (Sset _tz__2
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextHi (tarray tint 3))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'21
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextHi (tarray tint 3))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextHi (tarray tint 3))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr tint))
                                                                    tint)
                                                                    (Etempvar _t'21 tint)))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextHi (tarray tint 3))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tint))
                                                                    tint)
                                                                    (Etempvar _tz__2 tint))
                                                                    (Ssequence
                                                                    (Sset _tz__2
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextD (tarray tint 3))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'20
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextD (tarray tint 3))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextD (tarray tint 3))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr tint))
                                                                    tint)
                                                                    (Etempvar _t'20 tint)))
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextD (tarray tint 3))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tint))
                                                                    tint)
                                                                    (Etempvar _tz__2 tint))))))))))
                                                                    Sskip)))))
                                                          (Ssequence
                                                            (Ssequence
                                                              (Ssequence
                                                                (Sset _t'15
                                                                  (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextLo (tarray tint 3))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                (Sassign
                                                                  (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _stackLo (tarray tint 100))
                                                                    (Etempvar _sp tint)
                                                                    (tptr tint))
                                                                    tint)
                                                                  (Etempvar _t'15 tint)))
                                                              (Ssequence
                                                                (Ssequence
                                                                  (Sset _t'14
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextHi (tarray tint 3))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                  (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _stackHi (tarray tint 100))
                                                                    (Etempvar _sp tint)
                                                                    (tptr tint))
                                                                    tint)
                                                                    (Etempvar _t'14 tint)))
                                                                (Ssequence
                                                                  (Ssequence
                                                                    (Sset _t'13
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextD (tarray tint 3))
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _stackD (tarray tint 100))
                                                                    (Etempvar _sp tint)
                                                                    (tptr tint))
                                                                    tint)
                                                                    (Etempvar _t'13 tint)))
                                                                  (Sset _sp
                                                                    (Ebinop Oadd
                                                                    (Etempvar _sp tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)))))
                                                            (Ssequence
                                                              (Ssequence
                                                                (Ssequence
                                                                  (Sset _t'12
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextLo (tarray tint 3))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                  (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _stackLo (tarray tint 100))
                                                                    (Etempvar _sp tint)
                                                                    (tptr tint))
                                                                    tint)
                                                                    (Etempvar _t'12 tint)))
                                                                (Ssequence
                                                                  (Ssequence
                                                                    (Sset _t'11
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextHi (tarray tint 3))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _stackHi (tarray tint 100))
                                                                    (Etempvar _sp tint)
                                                                    (tptr tint))
                                                                    tint)
                                                                    (Etempvar _t'11 tint)))
                                                                  (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'10
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextD (tarray tint 3))
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _stackD (tarray tint 100))
                                                                    (Etempvar _sp tint)
                                                                    (tptr tint))
                                                                    tint)
                                                                    (Etempvar _t'10 tint)))
                                                                    (Sset _sp
                                                                    (Ebinop Oadd
                                                                    (Etempvar _sp tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)))))
                                                              (Ssequence
                                                                (Ssequence
                                                                  (Sset _t'9
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextLo (tarray tint 3))
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                  (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _stackLo (tarray tint 100))
                                                                    (Etempvar _sp tint)
                                                                    (tptr tint))
                                                                    tint)
                                                                    (Etempvar _t'9 tint)))
                                                                (Ssequence
                                                                  (Ssequence
                                                                    (Sset _t'8
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextHi (tarray tint 3))
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _stackHi (tarray tint 100))
                                                                    (Etempvar _sp tint)
                                                                    (tptr tint))
                                                                    tint)
                                                                    (Etempvar _t'8 tint)))
                                                                  (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'7
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _nextD (tarray tint 3))
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _stackD (tarray tint 100))
                                                                    (Etempvar _sp tint)
                                                                    (tptr tint))
                                                                    tint)
                                                                    (Etempvar _t'7 tint)))
                                                                    (Sset _sp
                                                                    (Ebinop Oadd
                                                                    (Etempvar _sp tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint))))))))))))))))))))))))))))))))))))
|}.

Definition f_mainSort := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_ptr, (tptr tuint)) :: (_block, (tptr tuchar)) ::
                (_quadrant, (tptr tushort)) :: (_ftab, (tptr tuint)) ::
                (_nblock, tint) :: (_verb, tint) :: (_budget, (tptr tint)) ::
                nil);
  fn_vars := ((_runningOrder, (tarray tint 256)) ::
              (_bigDone, (tarray tuchar 256)) ::
              (_copyStart, (tarray tint 256)) ::
              (_copyEnd, (tarray tint 256)) :: nil);
  fn_temps := ((_i, tint) :: (_j, tint) :: (_k, tint) :: (_ss, tint) ::
               (_sb, tint) :: (_c1, tuchar) :: (_numQSorted, tint) ::
               (_s, tushort) :: (_vv, tint) :: (_h, tint) :: (_lo, tint) ::
               (_hi, tint) :: (_bbStart, tint) :: (_bbSize, tint) ::
               (_shifts, tint) :: (_a2update, tint) :: (_qVal, tushort) ::
               (_t'3, tint) :: (_t'2, tint) :: (_t'1, tint) ::
               (_t'64, (tptr (Tstruct __IO_FILE noattr))) ::
               (_t'63, tuchar) :: (_t'62, tuchar) :: (_t'61, tuint) ::
               (_t'60, tuchar) :: (_t'59, tuint) :: (_t'58, tuchar) ::
               (_t'57, tuint) :: (_t'56, tuchar) :: (_t'55, tuint) ::
               (_t'54, tuchar) :: (_t'53, tuint) :: (_t'52, tuchar) ::
               (_t'51, (tptr (Tstruct __IO_FILE noattr))) ::
               (_t'50, tuint) :: (_t'49, tuint) :: (_t'48, tuchar) ::
               (_t'47, tuchar) :: (_t'46, tuint) :: (_t'45, tuchar) ::
               (_t'44, tuint) :: (_t'43, tuchar) :: (_t'42, tuint) ::
               (_t'41, tuchar) :: (_t'40, tuint) :: (_t'39, tuchar) ::
               (_t'38, tuint) :: (_t'37, tuint) :: (_t'36, tuint) ::
               (_t'35, tuint) :: (_t'34, tint) :: (_t'33, tuint) ::
               (_t'32, tint) :: (_t'31, tint) :: (_t'30, tuint) ::
               (_t'29, tuint) ::
               (_t'28, (tptr (Tstruct __IO_FILE noattr))) :: (_t'27, tint) ::
               (_t'26, tuint) :: (_t'25, tuint) :: (_t'24, tuchar) ::
               (_t'23, tuint) :: (_t'22, tuint) :: (_t'21, tuint) ::
               (_t'20, tint) :: (_t'19, tuint) :: (_t'18, tuchar) ::
               (_t'17, tuchar) :: (_t'16, tuint) :: (_t'15, tint) ::
               (_t'14, tuint) :: (_t'13, tuchar) :: (_t'12, tuchar) ::
               (_t'11, tint) :: (_t'10, tint) :: (_t'9, tint) ::
               (_t'8, tint) :: (_t'7, tuint) :: (_t'6, tuint) ::
               (_t'5, tuint) :: (_t'4, (tptr (Tstruct __IO_FILE noattr))) ::
               nil);
  fn_body :=
(Ssequence
  (Sifthenelse (Ebinop Oge (Etempvar _verb tint)
                 (Econst_int (Int.repr 4) tint) tint)
    (Ssequence
      (Sset _t'64 (Evar _stderr (tptr (Tstruct __IO_FILE noattr))))
      (Scall None
        (Evar _fprintf (Tfunction
                         ((tptr (Tstruct __IO_FILE noattr)) ::
                          (tptr tschar) :: nil) tint
                         {|cc_vararg:=(Some 2); cc_unproto:=false; cc_structret:=false|}))
        ((Etempvar _t'64 (tptr (Tstruct __IO_FILE noattr))) ::
         (Evar ___stringlit_5 (tarray tschar 34)) :: nil)))
    Sskip)
  (Ssequence
    (Ssequence
      (Sset _i (Econst_int (Int.repr 65536) tint))
      (Sloop
        (Ssequence
          (Sifthenelse (Ebinop Oge (Etempvar _i tint)
                         (Econst_int (Int.repr 0) tint) tint)
            Sskip
            Sbreak)
          (Sassign
            (Ederef
              (Ebinop Oadd (Etempvar _ftab (tptr tuint)) (Etempvar _i tint)
                (tptr tuint)) tuint) (Econst_int (Int.repr 0) tint)))
        (Sset _i
          (Ebinop Osub (Etempvar _i tint) (Econst_int (Int.repr 1) tint)
            tint))))
    (Ssequence
      (Ssequence
        (Sset _t'63
          (Ederef
            (Ebinop Oadd (Etempvar _block (tptr tuchar))
              (Econst_int (Int.repr 0) tint) (tptr tuchar)) tuchar))
        (Sset _j
          (Ebinop Oshl (Etempvar _t'63 tuchar) (Econst_int (Int.repr 8) tint)
            tint)))
      (Ssequence
        (Sset _i
          (Ebinop Osub (Etempvar _nblock tint) (Econst_int (Int.repr 1) tint)
            tint))
        (Ssequence
          (Sloop
            (Ssequence
              (Sifthenelse (Ebinop Oge (Etempvar _i tint)
                             (Econst_int (Int.repr 3) tint) tint)
                Sskip
                Sbreak)
              (Ssequence
                (Sassign
                  (Ederef
                    (Ebinop Oadd (Etempvar _quadrant (tptr tushort))
                      (Etempvar _i tint) (tptr tushort)) tushort)
                  (Econst_int (Int.repr 0) tint))
                (Ssequence
                  (Ssequence
                    (Sset _t'62
                      (Ederef
                        (Ebinop Oadd (Etempvar _block (tptr tuchar))
                          (Etempvar _i tint) (tptr tuchar)) tuchar))
                    (Sset _j
                      (Ebinop Oor
                        (Ebinop Oshr (Etempvar _j tint)
                          (Econst_int (Int.repr 8) tint) tint)
                        (Ebinop Oshl (Ecast (Etempvar _t'62 tuchar) tushort)
                          (Econst_int (Int.repr 8) tint) tint) tint)))
                  (Ssequence
                    (Ssequence
                      (Sset _t'61
                        (Ederef
                          (Ebinop Oadd (Etempvar _ftab (tptr tuint))
                            (Etempvar _j tint) (tptr tuint)) tuint))
                      (Sassign
                        (Ederef
                          (Ebinop Oadd (Etempvar _ftab (tptr tuint))
                            (Etempvar _j tint) (tptr tuint)) tuint)
                        (Ebinop Oadd (Etempvar _t'61 tuint)
                          (Econst_int (Int.repr 1) tint) tuint)))
                    (Ssequence
                      (Sassign
                        (Ederef
                          (Ebinop Oadd (Etempvar _quadrant (tptr tushort))
                            (Ebinop Osub (Etempvar _i tint)
                              (Econst_int (Int.repr 1) tint) tint)
                            (tptr tushort)) tushort)
                        (Econst_int (Int.repr 0) tint))
                      (Ssequence
                        (Ssequence
                          (Sset _t'60
                            (Ederef
                              (Ebinop Oadd (Etempvar _block (tptr tuchar))
                                (Ebinop Osub (Etempvar _i tint)
                                  (Econst_int (Int.repr 1) tint) tint)
                                (tptr tuchar)) tuchar))
                          (Sset _j
                            (Ebinop Oor
                              (Ebinop Oshr (Etempvar _j tint)
                                (Econst_int (Int.repr 8) tint) tint)
                              (Ebinop Oshl
                                (Ecast (Etempvar _t'60 tuchar) tushort)
                                (Econst_int (Int.repr 8) tint) tint) tint)))
                        (Ssequence
                          (Ssequence
                            (Sset _t'59
                              (Ederef
                                (Ebinop Oadd (Etempvar _ftab (tptr tuint))
                                  (Etempvar _j tint) (tptr tuint)) tuint))
                            (Sassign
                              (Ederef
                                (Ebinop Oadd (Etempvar _ftab (tptr tuint))
                                  (Etempvar _j tint) (tptr tuint)) tuint)
                              (Ebinop Oadd (Etempvar _t'59 tuint)
                                (Econst_int (Int.repr 1) tint) tuint)))
                          (Ssequence
                            (Sassign
                              (Ederef
                                (Ebinop Oadd
                                  (Etempvar _quadrant (tptr tushort))
                                  (Ebinop Osub (Etempvar _i tint)
                                    (Econst_int (Int.repr 2) tint) tint)
                                  (tptr tushort)) tushort)
                              (Econst_int (Int.repr 0) tint))
                            (Ssequence
                              (Ssequence
                                (Sset _t'58
                                  (Ederef
                                    (Ebinop Oadd
                                      (Etempvar _block (tptr tuchar))
                                      (Ebinop Osub (Etempvar _i tint)
                                        (Econst_int (Int.repr 2) tint) tint)
                                      (tptr tuchar)) tuchar))
                                (Sset _j
                                  (Ebinop Oor
                                    (Ebinop Oshr (Etempvar _j tint)
                                      (Econst_int (Int.repr 8) tint) tint)
                                    (Ebinop Oshl
                                      (Ecast (Etempvar _t'58 tuchar) tushort)
                                      (Econst_int (Int.repr 8) tint) tint)
                                    tint)))
                              (Ssequence
                                (Ssequence
                                  (Sset _t'57
                                    (Ederef
                                      (Ebinop Oadd
                                        (Etempvar _ftab (tptr tuint))
                                        (Etempvar _j tint) (tptr tuint))
                                      tuint))
                                  (Sassign
                                    (Ederef
                                      (Ebinop Oadd
                                        (Etempvar _ftab (tptr tuint))
                                        (Etempvar _j tint) (tptr tuint))
                                      tuint)
                                    (Ebinop Oadd (Etempvar _t'57 tuint)
                                      (Econst_int (Int.repr 1) tint) tuint)))
                                (Ssequence
                                  (Sassign
                                    (Ederef
                                      (Ebinop Oadd
                                        (Etempvar _quadrant (tptr tushort))
                                        (Ebinop Osub (Etempvar _i tint)
                                          (Econst_int (Int.repr 3) tint)
                                          tint) (tptr tushort)) tushort)
                                    (Econst_int (Int.repr 0) tint))
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'56
                                        (Ederef
                                          (Ebinop Oadd
                                            (Etempvar _block (tptr tuchar))
                                            (Ebinop Osub (Etempvar _i tint)
                                              (Econst_int (Int.repr 3) tint)
                                              tint) (tptr tuchar)) tuchar))
                                      (Sset _j
                                        (Ebinop Oor
                                          (Ebinop Oshr (Etempvar _j tint)
                                            (Econst_int (Int.repr 8) tint)
                                            tint)
                                          (Ebinop Oshl
                                            (Ecast (Etempvar _t'56 tuchar)
                                              tushort)
                                            (Econst_int (Int.repr 8) tint)
                                            tint) tint)))
                                    (Ssequence
                                      (Sset _t'55
                                        (Ederef
                                          (Ebinop Oadd
                                            (Etempvar _ftab (tptr tuint))
                                            (Etempvar _j tint) (tptr tuint))
                                          tuint))
                                      (Sassign
                                        (Ederef
                                          (Ebinop Oadd
                                            (Etempvar _ftab (tptr tuint))
                                            (Etempvar _j tint) (tptr tuint))
                                          tuint)
                                        (Ebinop Oadd (Etempvar _t'55 tuint)
                                          (Econst_int (Int.repr 1) tint)
                                          tuint)))))))))))))))
            (Sset _i
              (Ebinop Osub (Etempvar _i tint) (Econst_int (Int.repr 4) tint)
                tint)))
          (Ssequence
            (Sloop
              (Ssequence
                (Sifthenelse (Ebinop Oge (Etempvar _i tint)
                               (Econst_int (Int.repr 0) tint) tint)
                  Sskip
                  Sbreak)
                (Ssequence
                  (Sassign
                    (Ederef
                      (Ebinop Oadd (Etempvar _quadrant (tptr tushort))
                        (Etempvar _i tint) (tptr tushort)) tushort)
                    (Econst_int (Int.repr 0) tint))
                  (Ssequence
                    (Ssequence
                      (Sset _t'54
                        (Ederef
                          (Ebinop Oadd (Etempvar _block (tptr tuchar))
                            (Etempvar _i tint) (tptr tuchar)) tuchar))
                      (Sset _j
                        (Ebinop Oor
                          (Ebinop Oshr (Etempvar _j tint)
                            (Econst_int (Int.repr 8) tint) tint)
                          (Ebinop Oshl
                            (Ecast (Etempvar _t'54 tuchar) tushort)
                            (Econst_int (Int.repr 8) tint) tint) tint)))
                    (Ssequence
                      (Sset _t'53
                        (Ederef
                          (Ebinop Oadd (Etempvar _ftab (tptr tuint))
                            (Etempvar _j tint) (tptr tuint)) tuint))
                      (Sassign
                        (Ederef
                          (Ebinop Oadd (Etempvar _ftab (tptr tuint))
                            (Etempvar _j tint) (tptr tuint)) tuint)
                        (Ebinop Oadd (Etempvar _t'53 tuint)
                          (Econst_int (Int.repr 1) tint) tuint))))))
              (Sset _i
                (Ebinop Osub (Etempvar _i tint)
                  (Econst_int (Int.repr 1) tint) tint)))
            (Ssequence
              (Ssequence
                (Sset _i (Econst_int (Int.repr 0) tint))
                (Sloop
                  (Ssequence
                    (Sifthenelse (Ebinop Olt (Etempvar _i tint)
                                   (Ebinop Oadd
                                     (Ebinop Oadd
                                       (Ebinop Oadd
                                         (Econst_int (Int.repr 2) tint)
                                         (Econst_int (Int.repr 12) tint)
                                         tint)
                                       (Econst_int (Int.repr 18) tint) tint)
                                     (Econst_int (Int.repr 2) tint) tint)
                                   tint)
                      Sskip
                      Sbreak)
                    (Ssequence
                      (Ssequence
                        (Sset _t'52
                          (Ederef
                            (Ebinop Oadd (Etempvar _block (tptr tuchar))
                              (Etempvar _i tint) (tptr tuchar)) tuchar))
                        (Sassign
                          (Ederef
                            (Ebinop Oadd (Etempvar _block (tptr tuchar))
                              (Ebinop Oadd (Etempvar _nblock tint)
                                (Etempvar _i tint) tint) (tptr tuchar))
                            tuchar) (Etempvar _t'52 tuchar)))
                      (Sassign
                        (Ederef
                          (Ebinop Oadd (Etempvar _quadrant (tptr tushort))
                            (Ebinop Oadd (Etempvar _nblock tint)
                              (Etempvar _i tint) tint) (tptr tushort))
                          tushort) (Econst_int (Int.repr 0) tint))))
                  (Sset _i
                    (Ebinop Oadd (Etempvar _i tint)
                      (Econst_int (Int.repr 1) tint) tint))))
              (Ssequence
                (Sifthenelse (Ebinop Oge (Etempvar _verb tint)
                               (Econst_int (Int.repr 4) tint) tint)
                  (Ssequence
                    (Sset _t'51
                      (Evar _stderr (tptr (Tstruct __IO_FILE noattr))))
                    (Scall None
                      (Evar _fprintf (Tfunction
                                       ((tptr (Tstruct __IO_FILE noattr)) ::
                                        (tptr tschar) :: nil) tint
                                       {|cc_vararg:=(Some 2); cc_unproto:=false; cc_structret:=false|}))
                      ((Etempvar _t'51 (tptr (Tstruct __IO_FILE noattr))) ::
                       (Evar ___stringlit_1 (tarray tschar 28)) :: nil)))
                  Sskip)
                (Ssequence
                  (Ssequence
                    (Sset _i (Econst_int (Int.repr 1) tint))
                    (Sloop
                      (Ssequence
                        (Sifthenelse (Ebinop Ole (Etempvar _i tint)
                                       (Econst_int (Int.repr 65536) tint)
                                       tint)
                          Sskip
                          Sbreak)
                        (Ssequence
                          (Sset _t'49
                            (Ederef
                              (Ebinop Oadd (Etempvar _ftab (tptr tuint))
                                (Etempvar _i tint) (tptr tuint)) tuint))
                          (Ssequence
                            (Sset _t'50
                              (Ederef
                                (Ebinop Oadd (Etempvar _ftab (tptr tuint))
                                  (Ebinop Osub (Etempvar _i tint)
                                    (Econst_int (Int.repr 1) tint) tint)
                                  (tptr tuint)) tuint))
                            (Sassign
                              (Ederef
                                (Ebinop Oadd (Etempvar _ftab (tptr tuint))
                                  (Etempvar _i tint) (tptr tuint)) tuint)
                              (Ebinop Oadd (Etempvar _t'49 tuint)
                                (Etempvar _t'50 tuint) tuint)))))
                      (Sset _i
                        (Ebinop Oadd (Etempvar _i tint)
                          (Econst_int (Int.repr 1) tint) tint))))
                  (Ssequence
                    (Ssequence
                      (Sset _t'48
                        (Ederef
                          (Ebinop Oadd (Etempvar _block (tptr tuchar))
                            (Econst_int (Int.repr 0) tint) (tptr tuchar))
                          tuchar))
                      (Sset _s
                        (Ecast
                          (Ebinop Oshl (Etempvar _t'48 tuchar)
                            (Econst_int (Int.repr 8) tint) tint) tushort)))
                    (Ssequence
                      (Sset _i
                        (Ebinop Osub (Etempvar _nblock tint)
                          (Econst_int (Int.repr 1) tint) tint))
                      (Ssequence
                        (Sloop
                          (Ssequence
                            (Sifthenelse (Ebinop Oge (Etempvar _i tint)
                                           (Econst_int (Int.repr 3) tint)
                                           tint)
                              Sskip
                              Sbreak)
                            (Ssequence
                              (Ssequence
                                (Sset _t'47
                                  (Ederef
                                    (Ebinop Oadd
                                      (Etempvar _block (tptr tuchar))
                                      (Etempvar _i tint) (tptr tuchar))
                                    tuchar))
                                (Sset _s
                                  (Ecast
                                    (Ebinop Oor
                                      (Ebinop Oshr (Etempvar _s tushort)
                                        (Econst_int (Int.repr 8) tint) tint)
                                      (Ebinop Oshl (Etempvar _t'47 tuchar)
                                        (Econst_int (Int.repr 8) tint) tint)
                                      tint) tushort)))
                              (Ssequence
                                (Ssequence
                                  (Sset _t'46
                                    (Ederef
                                      (Ebinop Oadd
                                        (Etempvar _ftab (tptr tuint))
                                        (Etempvar _s tushort) (tptr tuint))
                                      tuint))
                                  (Sset _j
                                    (Ebinop Osub (Etempvar _t'46 tuint)
                                      (Econst_int (Int.repr 1) tint) tuint)))
                                (Ssequence
                                  (Sassign
                                    (Ederef
                                      (Ebinop Oadd
                                        (Etempvar _ftab (tptr tuint))
                                        (Etempvar _s tushort) (tptr tuint))
                                      tuint) (Etempvar _j tint))
                                  (Ssequence
                                    (Sassign
                                      (Ederef
                                        (Ebinop Oadd
                                          (Etempvar _ptr (tptr tuint))
                                          (Etempvar _j tint) (tptr tuint))
                                        tuint) (Etempvar _i tint))
                                    (Ssequence
                                      (Ssequence
                                        (Sset _t'45
                                          (Ederef
                                            (Ebinop Oadd
                                              (Etempvar _block (tptr tuchar))
                                              (Ebinop Osub (Etempvar _i tint)
                                                (Econst_int (Int.repr 1) tint)
                                                tint) (tptr tuchar)) tuchar))
                                        (Sset _s
                                          (Ecast
                                            (Ebinop Oor
                                              (Ebinop Oshr
                                                (Etempvar _s tushort)
                                                (Econst_int (Int.repr 8) tint)
                                                tint)
                                              (Ebinop Oshl
                                                (Etempvar _t'45 tuchar)
                                                (Econst_int (Int.repr 8) tint)
                                                tint) tint) tushort)))
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'44
                                            (Ederef
                                              (Ebinop Oadd
                                                (Etempvar _ftab (tptr tuint))
                                                (Etempvar _s tushort)
                                                (tptr tuint)) tuint))
                                          (Sset _j
                                            (Ebinop Osub
                                              (Etempvar _t'44 tuint)
                                              (Econst_int (Int.repr 1) tint)
                                              tuint)))
                                        (Ssequence
                                          (Sassign
                                            (Ederef
                                              (Ebinop Oadd
                                                (Etempvar _ftab (tptr tuint))
                                                (Etempvar _s tushort)
                                                (tptr tuint)) tuint)
                                            (Etempvar _j tint))
                                          (Ssequence
                                            (Sassign
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Etempvar _ptr (tptr tuint))
                                                  (Etempvar _j tint)
                                                  (tptr tuint)) tuint)
                                              (Ebinop Osub (Etempvar _i tint)
                                                (Econst_int (Int.repr 1) tint)
                                                tint))
                                            (Ssequence
                                              (Ssequence
                                                (Sset _t'43
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Etempvar _block (tptr tuchar))
                                                      (Ebinop Osub
                                                        (Etempvar _i tint)
                                                        (Econst_int (Int.repr 2) tint)
                                                        tint) (tptr tuchar))
                                                    tuchar))
                                                (Sset _s
                                                  (Ecast
                                                    (Ebinop Oor
                                                      (Ebinop Oshr
                                                        (Etempvar _s tushort)
                                                        (Econst_int (Int.repr 8) tint)
                                                        tint)
                                                      (Ebinop Oshl
                                                        (Etempvar _t'43 tuchar)
                                                        (Econst_int (Int.repr 8) tint)
                                                        tint) tint) tushort)))
                                              (Ssequence
                                                (Ssequence
                                                  (Sset _t'42
                                                    (Ederef
                                                      (Ebinop Oadd
                                                        (Etempvar _ftab (tptr tuint))
                                                        (Etempvar _s tushort)
                                                        (tptr tuint)) tuint))
                                                  (Sset _j
                                                    (Ebinop Osub
                                                      (Etempvar _t'42 tuint)
                                                      (Econst_int (Int.repr 1) tint)
                                                      tuint)))
                                                (Ssequence
                                                  (Sassign
                                                    (Ederef
                                                      (Ebinop Oadd
                                                        (Etempvar _ftab (tptr tuint))
                                                        (Etempvar _s tushort)
                                                        (tptr tuint)) tuint)
                                                    (Etempvar _j tint))
                                                  (Ssequence
                                                    (Sassign
                                                      (Ederef
                                                        (Ebinop Oadd
                                                          (Etempvar _ptr (tptr tuint))
                                                          (Etempvar _j tint)
                                                          (tptr tuint))
                                                        tuint)
                                                      (Ebinop Osub
                                                        (Etempvar _i tint)
                                                        (Econst_int (Int.repr 2) tint)
                                                        tint))
                                                    (Ssequence
                                                      (Ssequence
                                                        (Sset _t'41
                                                          (Ederef
                                                            (Ebinop Oadd
                                                              (Etempvar _block (tptr tuchar))
                                                              (Ebinop Osub
                                                                (Etempvar _i tint)
                                                                (Econst_int (Int.repr 3) tint)
                                                                tint)
                                                              (tptr tuchar))
                                                            tuchar))
                                                        (Sset _s
                                                          (Ecast
                                                            (Ebinop Oor
                                                              (Ebinop Oshr
                                                                (Etempvar _s tushort)
                                                                (Econst_int (Int.repr 8) tint)
                                                                tint)
                                                              (Ebinop Oshl
                                                                (Etempvar _t'41 tuchar)
                                                                (Econst_int (Int.repr 8) tint)
                                                                tint) tint)
                                                            tushort)))
                                                      (Ssequence
                                                        (Ssequence
                                                          (Sset _t'40
                                                            (Ederef
                                                              (Ebinop Oadd
                                                                (Etempvar _ftab (tptr tuint))
                                                                (Etempvar _s tushort)
                                                                (tptr tuint))
                                                              tuint))
                                                          (Sset _j
                                                            (Ebinop Osub
                                                              (Etempvar _t'40 tuint)
                                                              (Econst_int (Int.repr 1) tint)
                                                              tuint)))
                                                        (Ssequence
                                                          (Sassign
                                                            (Ederef
                                                              (Ebinop Oadd
                                                                (Etempvar _ftab (tptr tuint))
                                                                (Etempvar _s tushort)
                                                                (tptr tuint))
                                                              tuint)
                                                            (Etempvar _j tint))
                                                          (Sassign
                                                            (Ederef
                                                              (Ebinop Oadd
                                                                (Etempvar _ptr (tptr tuint))
                                                                (Etempvar _j tint)
                                                                (tptr tuint))
                                                              tuint)
                                                            (Ebinop Osub
                                                              (Etempvar _i tint)
                                                              (Econst_int (Int.repr 3) tint)
                                                              tint))))))))))))))))))
                          (Sset _i
                            (Ebinop Osub (Etempvar _i tint)
                              (Econst_int (Int.repr 4) tint) tint)))
                        (Ssequence
                          (Sloop
                            (Ssequence
                              (Sifthenelse (Ebinop Oge (Etempvar _i tint)
                                             (Econst_int (Int.repr 0) tint)
                                             tint)
                                Sskip
                                Sbreak)
                              (Ssequence
                                (Ssequence
                                  (Sset _t'39
                                    (Ederef
                                      (Ebinop Oadd
                                        (Etempvar _block (tptr tuchar))
                                        (Etempvar _i tint) (tptr tuchar))
                                      tuchar))
                                  (Sset _s
                                    (Ecast
                                      (Ebinop Oor
                                        (Ebinop Oshr (Etempvar _s tushort)
                                          (Econst_int (Int.repr 8) tint)
                                          tint)
                                        (Ebinop Oshl (Etempvar _t'39 tuchar)
                                          (Econst_int (Int.repr 8) tint)
                                          tint) tint) tushort)))
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'38
                                      (Ederef
                                        (Ebinop Oadd
                                          (Etempvar _ftab (tptr tuint))
                                          (Etempvar _s tushort) (tptr tuint))
                                        tuint))
                                    (Sset _j
                                      (Ebinop Osub (Etempvar _t'38 tuint)
                                        (Econst_int (Int.repr 1) tint) tuint)))
                                  (Ssequence
                                    (Sassign
                                      (Ederef
                                        (Ebinop Oadd
                                          (Etempvar _ftab (tptr tuint))
                                          (Etempvar _s tushort) (tptr tuint))
                                        tuint) (Etempvar _j tint))
                                    (Sassign
                                      (Ederef
                                        (Ebinop Oadd
                                          (Etempvar _ptr (tptr tuint))
                                          (Etempvar _j tint) (tptr tuint))
                                        tuint) (Etempvar _i tint))))))
                            (Sset _i
                              (Ebinop Osub (Etempvar _i tint)
                                (Econst_int (Int.repr 1) tint) tint)))
                          (Ssequence
                            (Ssequence
                              (Sset _i (Econst_int (Int.repr 0) tint))
                              (Sloop
                                (Ssequence
                                  (Sifthenelse (Ebinop Ole (Etempvar _i tint)
                                                 (Econst_int (Int.repr 255) tint)
                                                 tint)
                                    Sskip
                                    Sbreak)
                                  (Ssequence
                                    (Sassign
                                      (Ederef
                                        (Ebinop Oadd
                                          (Evar _bigDone (tarray tuchar 256))
                                          (Etempvar _i tint) (tptr tuchar))
                                        tuchar)
                                      (Ecast (Econst_int (Int.repr 0) tint)
                                        tuchar))
                                    (Sassign
                                      (Ederef
                                        (Ebinop Oadd
                                          (Evar _runningOrder (tarray tint 256))
                                          (Etempvar _i tint) (tptr tint))
                                        tint) (Etempvar _i tint))))
                                (Sset _i
                                  (Ebinop Oadd (Etempvar _i tint)
                                    (Econst_int (Int.repr 1) tint) tint))))
                            (Ssequence
                              (Ssequence
                                (Sset _h (Econst_int (Int.repr 1) tint))
                                (Ssequence
                                  (Sloop
                                    (Sset _h
                                      (Ebinop Oadd
                                        (Ebinop Omul
                                          (Econst_int (Int.repr 3) tint)
                                          (Etempvar _h tint) tint)
                                        (Econst_int (Int.repr 1) tint) tint))
                                    (Sifthenelse (Ebinop Ole
                                                   (Etempvar _h tint)
                                                   (Econst_int (Int.repr 256) tint)
                                                   tint)
                                      Sskip
                                      Sbreak))
                                  (Sloop
                                    (Ssequence
                                      (Sset _h
                                        (Ebinop Odiv (Etempvar _h tint)
                                          (Econst_int (Int.repr 3) tint)
                                          tint))
                                      (Ssequence
                                        (Sset _i (Etempvar _h tint))
                                        (Sloop
                                          (Ssequence
                                            (Sifthenelse (Ebinop Ole
                                                           (Etempvar _i tint)
                                                           (Econst_int (Int.repr 255) tint)
                                                           tint)
                                              Sskip
                                              Sbreak)
                                            (Ssequence
                                              (Sset _vv
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Evar _runningOrder (tarray tint 256))
                                                    (Etempvar _i tint)
                                                    (tptr tint)) tint))
                                              (Ssequence
                                                (Sset _j (Etempvar _i tint))
                                                (Ssequence
                                                  (Sloop
                                                    (Ssequence
                                                      (Ssequence
                                                        (Sset _t'32
                                                          (Ederef
                                                            (Ebinop Oadd
                                                              (Evar _runningOrder (tarray tint 256))
                                                              (Ebinop Osub
                                                                (Etempvar _j tint)
                                                                (Etempvar _h tint)
                                                                tint)
                                                              (tptr tint))
                                                            tint))
                                                        (Ssequence
                                                          (Sset _t'33
                                                            (Ederef
                                                              (Ebinop Oadd
                                                                (Etempvar _ftab (tptr tuint))
                                                                (Ebinop Oshl
                                                                  (Ebinop Oadd
                                                                    (Etempvar _t'32 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                  (Econst_int (Int.repr 8) tint)
                                                                  tint)
                                                                (tptr tuint))
                                                              tuint))
                                                          (Ssequence
                                                            (Sset _t'34
                                                              (Ederef
                                                                (Ebinop Oadd
                                                                  (Evar _runningOrder (tarray tint 256))
                                                                  (Ebinop Osub
                                                                    (Etempvar _j tint)
                                                                    (Etempvar _h tint)
                                                                    tint)
                                                                  (tptr tint))
                                                                tint))
                                                            (Ssequence
                                                              (Sset _t'35
                                                                (Ederef
                                                                  (Ebinop Oadd
                                                                    (Etempvar _ftab (tptr tuint))
                                                                    (Ebinop Oshl
                                                                    (Etempvar _t'34 tint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    (tptr tuint))
                                                                  tuint))
                                                              (Ssequence
                                                                (Sset _t'36
                                                                  (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ftab (tptr tuint))
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oadd
                                                                    (Etempvar _vv tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    (tptr tuint))
                                                                    tuint))
                                                                (Ssequence
                                                                  (Sset _t'37
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ftab (tptr tuint))
                                                                    (Ebinop Oshl
                                                                    (Etempvar _vv tint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    (tptr tuint))
                                                                    tuint))
                                                                  (Sifthenelse 
                                                                    (Ebinop Ogt
                                                                    (Ebinop Osub
                                                                    (Etempvar _t'33 tuint)
                                                                    (Etempvar _t'35 tuint)
                                                                    tuint)
                                                                    (Ebinop Osub
                                                                    (Etempvar _t'36 tuint)
                                                                    (Etempvar _t'37 tuint)
                                                                    tuint)
                                                                    tint)
                                                                    Sskip
                                                                    Sbreak)))))))
                                                      (Ssequence
                                                        (Ssequence
                                                          (Sset _t'31
                                                            (Ederef
                                                              (Ebinop Oadd
                                                                (Evar _runningOrder (tarray tint 256))
                                                                (Ebinop Osub
                                                                  (Etempvar _j tint)
                                                                  (Etempvar _h tint)
                                                                  tint)
                                                                (tptr tint))
                                                              tint))
                                                          (Sassign
                                                            (Ederef
                                                              (Ebinop Oadd
                                                                (Evar _runningOrder (tarray tint 256))
                                                                (Etempvar _j tint)
                                                                (tptr tint))
                                                              tint)
                                                            (Etempvar _t'31 tint)))
                                                        (Ssequence
                                                          (Sset _j
                                                            (Ebinop Osub
                                                              (Etempvar _j tint)
                                                              (Etempvar _h tint)
                                                              tint))
                                                          (Sifthenelse 
                                                            (Ebinop Ole
                                                              (Etempvar _j tint)
                                                              (Ebinop Osub
                                                                (Etempvar _h tint)
                                                                (Econst_int (Int.repr 1) tint)
                                                                tint) tint)
                                                            (Sgoto _zero)
                                                            Sskip))))
                                                    Sskip)
                                                  (Slabel _zero
                                                    (Sassign
                                                      (Ederef
                                                        (Ebinop Oadd
                                                          (Evar _runningOrder (tarray tint 256))
                                                          (Etempvar _j tint)
                                                          (tptr tint)) tint)
                                                      (Etempvar _vv tint)))))))
                                          (Sset _i
                                            (Ebinop Oadd (Etempvar _i tint)
                                              (Econst_int (Int.repr 1) tint)
                                              tint)))))
                                    (Sifthenelse (Ebinop One
                                                   (Etempvar _h tint)
                                                   (Econst_int (Int.repr 1) tint)
                                                   tint)
                                      Sskip
                                      Sbreak))))
                              (Ssequence
                                (Sset _numQSorted
                                  (Econst_int (Int.repr 0) tint))
                                (Ssequence
                                  (Ssequence
                                    (Sset _i (Econst_int (Int.repr 0) tint))
                                    (Sloop
                                      (Ssequence
                                        (Sifthenelse (Ebinop Ole
                                                       (Etempvar _i tint)
                                                       (Econst_int (Int.repr 255) tint)
                                                       tint)
                                          Sskip
                                          Sbreak)
                                        (Ssequence
                                          (Sset _ss
                                            (Ederef
                                              (Ebinop Oadd
                                                (Evar _runningOrder (tarray tint 256))
                                                (Etempvar _i tint)
                                                (tptr tint)) tint))
                                          (Ssequence
                                            (Ssequence
                                              (Sset _j
                                                (Econst_int (Int.repr 0) tint))
                                              (Sloop
                                                (Ssequence
                                                  (Sifthenelse (Ebinop Ole
                                                                 (Etempvar _j tint)
                                                                 (Econst_int (Int.repr 255) tint)
                                                                 tint)
                                                    Sskip
                                                    Sbreak)
                                                  (Sifthenelse (Ebinop One
                                                                 (Etempvar _j tint)
                                                                 (Etempvar _ss tint)
                                                                 tint)
                                                    (Ssequence
                                                      (Sset _sb
                                                        (Ebinop Oadd
                                                          (Ebinop Oshl
                                                            (Etempvar _ss tint)
                                                            (Econst_int (Int.repr 8) tint)
                                                            tint)
                                                          (Etempvar _j tint)
                                                          tint))
                                                      (Ssequence
                                                        (Ssequence
                                                          (Sset _t'26
                                                            (Ederef
                                                              (Ebinop Oadd
                                                                (Etempvar _ftab (tptr tuint))
                                                                (Etempvar _sb tint)
                                                                (tptr tuint))
                                                              tuint))
                                                          (Sifthenelse 
                                                            (Eunop Onotbool
                                                              (Ebinop Oand
                                                                (Etempvar _t'26 tuint)
                                                                (Ebinop Oshl
                                                                  (Econst_int (Int.repr 1) tint)
                                                                  (Econst_int (Int.repr 21) tint)
                                                                  tint)
                                                                tuint) tint)
                                                            (Ssequence
                                                              (Ssequence
                                                                (Sset _t'30
                                                                  (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ftab (tptr tuint))
                                                                    (Etempvar _sb tint)
                                                                    (tptr tuint))
                                                                    tuint))
                                                                (Sset _lo
                                                                  (Ebinop Oand
                                                                    (Etempvar _t'30 tuint)
                                                                    (Eunop Onotint
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 21) tint)
                                                                    tint)
                                                                    tint)
                                                                    tuint)))
                                                              (Ssequence
                                                                (Ssequence
                                                                  (Sset _t'29
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ftab (tptr tuint))
                                                                    (Ebinop Oadd
                                                                    (Etempvar _sb tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (tptr tuint))
                                                                    tuint))
                                                                  (Sset _hi
                                                                    (Ebinop Osub
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'29 tuint)
                                                                    (Eunop Onotint
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 21) tint)
                                                                    tint)
                                                                    tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint)))
                                                                (Sifthenelse 
                                                                  (Ebinop Ogt
                                                                    (Etempvar _hi tint)
                                                                    (Etempvar _lo tint)
                                                                    tint)
                                                                  (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop Oge
                                                                    (Etempvar _verb tint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _t'28
                                                                    (Evar _stderr (tptr (Tstruct __IO_FILE noattr))))
                                                                    (Scall None
                                                                    (Evar _fprintf 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct __IO_FILE noattr)) ::
                                                                    (tptr tschar) ::
                                                                    nil) tint
                                                                    {|cc_vararg:=(Some 2); cc_unproto:=false; cc_structret:=false|}))
                                                                    ((Etempvar _t'28 (tptr (Tstruct __IO_FILE noattr))) ::
                                                                    (Evar ___stringlit_6 (tarray tschar 48)) ::
                                                                    (Etempvar _ss tint) ::
                                                                    (Etempvar _j tint) ::
                                                                    (Etempvar _numQSorted tint) ::
                                                                    (Ebinop Oadd
                                                                    (Ebinop Osub
                                                                    (Etempvar _hi tint)
                                                                    (Etempvar _lo tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint) ::
                                                                    nil)))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Scall None
                                                                    (Evar _mainQSort3 
                                                                    (Tfunction
                                                                    ((tptr tuint) ::
                                                                    (tptr tuchar) ::
                                                                    (tptr tushort) ::
                                                                    tint ::
                                                                    tint ::
                                                                    tint ::
                                                                    tint ::
                                                                    (tptr tint) ::
                                                                    nil)
                                                                    tvoid
                                                                    cc_default))
                                                                    ((Etempvar _ptr (tptr tuint)) ::
                                                                    (Etempvar _block (tptr tuchar)) ::
                                                                    (Etempvar _quadrant (tptr tushort)) ::
                                                                    (Etempvar _nblock tint) ::
                                                                    (Etempvar _lo tint) ::
                                                                    (Etempvar _hi tint) ::
                                                                    (Econst_int (Int.repr 2) tint) ::
                                                                    (Etempvar _budget (tptr tint)) ::
                                                                    nil))
                                                                    (Ssequence
                                                                    (Sset _numQSorted
                                                                    (Ebinop Oadd
                                                                    (Etempvar _numQSorted tint)
                                                                    (Ebinop Oadd
                                                                    (Ebinop Osub
                                                                    (Etempvar _hi tint)
                                                                    (Etempvar _lo tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tint))
                                                                    (Ssequence
                                                                    (Sset _t'27
                                                                    (Ederef
                                                                    (Etempvar _budget (tptr tint))
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _t'27 tint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tint)
                                                                    (Sreturn None)
                                                                    Sskip)))))
                                                                  Sskip)))
                                                            Sskip))
                                                        (Ssequence
                                                          (Sset _t'25
                                                            (Ederef
                                                              (Ebinop Oadd
                                                                (Etempvar _ftab (tptr tuint))
                                                                (Etempvar _sb tint)
                                                                (tptr tuint))
                                                              tuint))
                                                          (Sassign
                                                            (Ederef
                                                              (Ebinop Oadd
                                                                (Etempvar _ftab (tptr tuint))
                                                                (Etempvar _sb tint)
                                                                (tptr tuint))
                                                              tuint)
                                                            (Ebinop Oor
                                                              (Etempvar _t'25 tuint)
                                                              (Ebinop Oshl
                                                                (Econst_int (Int.repr 1) tint)
                                                                (Econst_int (Int.repr 21) tint)
                                                                tint) tuint)))))
                                                    Sskip))
                                                (Sset _j
                                                  (Ebinop Oadd
                                                    (Etempvar _j tint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tint))))
                                            (Ssequence
                                              (Ssequence
                                                (Sset _t'24
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Evar _bigDone (tarray tuchar 256))
                                                      (Etempvar _ss tint)
                                                      (tptr tuchar)) tuchar))
                                                (Sifthenelse (Eunop Onotbool
                                                               (Eunop Onotbool
                                                                 (Etempvar _t'24 tuchar)
                                                                 tint) tint)
                                                  (Scall None
                                                    (Evar _BZ2_bz__AssertH__fail 
                                                    (Tfunction (tint :: nil)
                                                      tvoid cc_default))
                                                    ((Econst_int (Int.repr 1006) tint) ::
                                                     nil))
                                                  Sskip))
                                              (Ssequence
                                                (Ssequence
                                                  (Ssequence
                                                    (Sset _j
                                                      (Econst_int (Int.repr 0) tint))
                                                    (Sloop
                                                      (Ssequence
                                                        (Sifthenelse 
                                                          (Ebinop Ole
                                                            (Etempvar _j tint)
                                                            (Econst_int (Int.repr 255) tint)
                                                            tint)
                                                          Sskip
                                                          Sbreak)
                                                        (Ssequence
                                                          (Ssequence
                                                            (Sset _t'23
                                                              (Ederef
                                                                (Ebinop Oadd
                                                                  (Etempvar _ftab (tptr tuint))
                                                                  (Ebinop Oadd
                                                                    (Ebinop Oshl
                                                                    (Etempvar _j tint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    (Etempvar _ss tint)
                                                                    tint)
                                                                  (tptr tuint))
                                                                tuint))
                                                            (Sassign
                                                              (Ederef
                                                                (Ebinop Oadd
                                                                  (Evar _copyStart (tarray tint 256))
                                                                  (Etempvar _j tint)
                                                                  (tptr tint))
                                                                tint)
                                                              (Ebinop Oand
                                                                (Etempvar _t'23 tuint)
                                                                (Eunop Onotint
                                                                  (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 21) tint)
                                                                    tint)
                                                                  tint)
                                                                tuint)))
                                                          (Ssequence
                                                            (Sset _t'22
                                                              (Ederef
                                                                (Ebinop Oadd
                                                                  (Etempvar _ftab (tptr tuint))
                                                                  (Ebinop Oadd
                                                                    (Ebinop Oadd
                                                                    (Ebinop Oshl
                                                                    (Etempvar _j tint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    (Etempvar _ss tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                  (tptr tuint))
                                                                tuint))
                                                            (Sassign
                                                              (Ederef
                                                                (Ebinop Oadd
                                                                  (Evar _copyEnd (tarray tint 256))
                                                                  (Etempvar _j tint)
                                                                  (tptr tint))
                                                                tint)
                                                              (Ebinop Osub
                                                                (Ebinop Oand
                                                                  (Etempvar _t'22 tuint)
                                                                  (Eunop Onotint
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 21) tint)
                                                                    tint)
                                                                    tint)
                                                                  tuint)
                                                                (Econst_int (Int.repr 1) tint)
                                                                tuint)))))
                                                      (Sset _j
                                                        (Ebinop Oadd
                                                          (Etempvar _j tint)
                                                          (Econst_int (Int.repr 1) tint)
                                                          tint))))
                                                  (Ssequence
                                                    (Ssequence
                                                      (Ssequence
                                                        (Sset _t'21
                                                          (Ederef
                                                            (Ebinop Oadd
                                                              (Etempvar _ftab (tptr tuint))
                                                              (Ebinop Oshl
                                                                (Etempvar _ss tint)
                                                                (Econst_int (Int.repr 8) tint)
                                                                tint)
                                                              (tptr tuint))
                                                            tuint))
                                                        (Sset _j
                                                          (Ebinop Oand
                                                            (Etempvar _t'21 tuint)
                                                            (Eunop Onotint
                                                              (Ebinop Oshl
                                                                (Econst_int (Int.repr 1) tint)
                                                                (Econst_int (Int.repr 21) tint)
                                                                tint) tint)
                                                            tuint)))
                                                      (Sloop
                                                        (Ssequence
                                                          (Ssequence
                                                            (Sset _t'20
                                                              (Ederef
                                                                (Ebinop Oadd
                                                                  (Evar _copyStart (tarray tint 256))
                                                                  (Etempvar _ss tint)
                                                                  (tptr tint))
                                                                tint))
                                                            (Sifthenelse 
                                                              (Ebinop Olt
                                                                (Etempvar _j tint)
                                                                (Etempvar _t'20 tint)
                                                                tint)
                                                              Sskip
                                                              Sbreak))
                                                          (Ssequence
                                                            (Ssequence
                                                              (Sset _t'19
                                                                (Ederef
                                                                  (Ebinop Oadd
                                                                    (Etempvar _ptr (tptr tuint))
                                                                    (Etempvar _j tint)
                                                                    (tptr tuint))
                                                                  tuint))
                                                              (Sset _k
                                                                (Ebinop Osub
                                                                  (Etempvar _t'19 tuint)
                                                                  (Econst_int (Int.repr 1) tint)
                                                                  tuint)))
                                                            (Ssequence
                                                              (Sifthenelse 
                                                                (Ebinop Olt
                                                                  (Etempvar _k tint)
                                                                  (Econst_int (Int.repr 0) tint)
                                                                  tint)
                                                                (Sset _k
                                                                  (Ebinop Oadd
                                                                    (Etempvar _k tint)
                                                                    (Etempvar _nblock tint)
                                                                    tint))
                                                                Sskip)
                                                              (Ssequence
                                                                (Ssequence
                                                                  (Sset _t'18
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _block (tptr tuchar))
                                                                    (Etempvar _k tint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                  (Sset _c1
                                                                    (Ecast
                                                                    (Etempvar _t'18 tuchar)
                                                                    tuchar)))
                                                                (Ssequence
                                                                  (Sset _t'17
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _bigDone (tarray tuchar 256))
                                                                    (Etempvar _c1 tuchar)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                  (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Etempvar _t'17 tuchar)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'1
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _copyStart (tarray tint 256))
                                                                    (Etempvar _c1 tuchar)
                                                                    (tptr tint))
                                                                    tint))
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _copyStart (tarray tint 256))
                                                                    (Etempvar _c1 tuchar)
                                                                    (tptr tint))
                                                                    tint)
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'1 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)))
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ptr (tptr tuint))
                                                                    (Etempvar _t'1 tint)
                                                                    (tptr tuint))
                                                                    tuint)
                                                                    (Etempvar _k tint)))
                                                                    Sskip))))))
                                                        (Sset _j
                                                          (Ebinop Oadd
                                                            (Etempvar _j tint)
                                                            (Econst_int (Int.repr 1) tint)
                                                            tint))))
                                                    (Ssequence
                                                      (Ssequence
                                                        (Sset _t'16
                                                          (Ederef
                                                            (Ebinop Oadd
                                                              (Etempvar _ftab (tptr tuint))
                                                              (Ebinop Oshl
                                                                (Ebinop Oadd
                                                                  (Etempvar _ss tint)
                                                                  (Econst_int (Int.repr 1) tint)
                                                                  tint)
                                                                (Econst_int (Int.repr 8) tint)
                                                                tint)
                                                              (tptr tuint))
                                                            tuint))
                                                        (Sset _j
                                                          (Ebinop Osub
                                                            (Ebinop Oand
                                                              (Etempvar _t'16 tuint)
                                                              (Eunop Onotint
                                                                (Ebinop Oshl
                                                                  (Econst_int (Int.repr 1) tint)
                                                                  (Econst_int (Int.repr 21) tint)
                                                                  tint) tint)
                                                              tuint)
                                                            (Econst_int (Int.repr 1) tint)
                                                            tuint)))
                                                      (Sloop
                                                        (Ssequence
                                                          (Ssequence
                                                            (Sset _t'15
                                                              (Ederef
                                                                (Ebinop Oadd
                                                                  (Evar _copyEnd (tarray tint 256))
                                                                  (Etempvar _ss tint)
                                                                  (tptr tint))
                                                                tint))
                                                            (Sifthenelse 
                                                              (Ebinop Ogt
                                                                (Etempvar _j tint)
                                                                (Etempvar _t'15 tint)
                                                                tint)
                                                              Sskip
                                                              Sbreak))
                                                          (Ssequence
                                                            (Ssequence
                                                              (Sset _t'14
                                                                (Ederef
                                                                  (Ebinop Oadd
                                                                    (Etempvar _ptr (tptr tuint))
                                                                    (Etempvar _j tint)
                                                                    (tptr tuint))
                                                                  tuint))
                                                              (Sset _k
                                                                (Ebinop Osub
                                                                  (Etempvar _t'14 tuint)
                                                                  (Econst_int (Int.repr 1) tint)
                                                                  tuint)))
                                                            (Ssequence
                                                              (Sifthenelse 
                                                                (Ebinop Olt
                                                                  (Etempvar _k tint)
                                                                  (Econst_int (Int.repr 0) tint)
                                                                  tint)
                                                                (Sset _k
                                                                  (Ebinop Oadd
                                                                    (Etempvar _k tint)
                                                                    (Etempvar _nblock tint)
                                                                    tint))
                                                                Sskip)
                                                              (Ssequence
                                                                (Ssequence
                                                                  (Sset _t'13
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _block (tptr tuchar))
                                                                    (Etempvar _k tint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                  (Sset _c1
                                                                    (Ecast
                                                                    (Etempvar _t'13 tuchar)
                                                                    tuchar)))
                                                                (Ssequence
                                                                  (Sset _t'12
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _bigDone (tarray tuchar 256))
                                                                    (Etempvar _c1 tuchar)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                  (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Etempvar _t'12 tuchar)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'2
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _copyEnd (tarray tint 256))
                                                                    (Etempvar _c1 tuchar)
                                                                    (tptr tint))
                                                                    tint))
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _copyEnd (tarray tint 256))
                                                                    (Etempvar _c1 tuchar)
                                                                    (tptr tint))
                                                                    tint)
                                                                    (Ebinop Osub
                                                                    (Etempvar _t'2 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)))
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ptr (tptr tuint))
                                                                    (Etempvar _t'2 tint)
                                                                    (tptr tuint))
                                                                    tuint)
                                                                    (Etempvar _k tint)))
                                                                    Sskip))))))
                                                        (Sset _j
                                                          (Ebinop Osub
                                                            (Etempvar _j tint)
                                                            (Econst_int (Int.repr 1) tint)
                                                            tint))))))
                                                (Ssequence
                                                  (Ssequence
                                                    (Ssequence
                                                      (Sset _t'8
                                                        (Ederef
                                                          (Ebinop Oadd
                                                            (Evar _copyStart (tarray tint 256))
                                                            (Etempvar _ss tint)
                                                            (tptr tint))
                                                          tint))
                                                      (Ssequence
                                                        (Sset _t'9
                                                          (Ederef
                                                            (Ebinop Oadd
                                                              (Evar _copyEnd (tarray tint 256))
                                                              (Etempvar _ss tint)
                                                              (tptr tint))
                                                            tint))
                                                        (Sifthenelse 
                                                          (Ebinop Oeq
                                                            (Ebinop Osub
                                                              (Etempvar _t'8 tint)
                                                              (Econst_int (Int.repr 1) tint)
                                                              tint)
                                                            (Etempvar _t'9 tint)
                                                            tint)
                                                          (Sset _t'3
                                                            (Econst_int (Int.repr 1) tint))
                                                          (Ssequence
                                                            (Sset _t'10
                                                              (Ederef
                                                                (Ebinop Oadd
                                                                  (Evar _copyStart (tarray tint 256))
                                                                  (Etempvar _ss tint)
                                                                  (tptr tint))
                                                                tint))
                                                            (Sifthenelse 
                                                              (Ebinop Oeq
                                                                (Etempvar _t'10 tint)
                                                                (Econst_int (Int.repr 0) tint)
                                                                tint)
                                                              (Ssequence
                                                                (Ssequence
                                                                  (Sset _t'11
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _copyEnd (tarray tint 256))
                                                                    (Etempvar _ss tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                  (Sset _t'3
                                                                    (Ecast
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'11 tint)
                                                                    (Ebinop Osub
                                                                    (Etempvar _nblock tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tint)
                                                                    tbool)))
                                                                (Sset _t'3
                                                                  (Ecast
                                                                    (Etempvar _t'3 tint)
                                                                    tbool)))
                                                              (Sset _t'3
                                                                (Ecast
                                                                  (Econst_int (Int.repr 0) tint)
                                                                  tbool)))))))
                                                    (Sifthenelse (Eunop Onotbool
                                                                   (Etempvar _t'3 tint)
                                                                   tint)
                                                      (Scall None
                                                        (Evar _BZ2_bz__AssertH__fail 
                                                        (Tfunction
                                                          (tint :: nil) tvoid
                                                          cc_default))
                                                        ((Econst_int (Int.repr 1007) tint) ::
                                                         nil))
                                                      Sskip))
                                                  (Ssequence
                                                    (Ssequence
                                                      (Sset _j
                                                        (Econst_int (Int.repr 0) tint))
                                                      (Sloop
                                                        (Ssequence
                                                          (Sifthenelse 
                                                            (Ebinop Ole
                                                              (Etempvar _j tint)
                                                              (Econst_int (Int.repr 255) tint)
                                                              tint)
                                                            Sskip
                                                            Sbreak)
                                                          (Ssequence
                                                            (Sset _t'7
                                                              (Ederef
                                                                (Ebinop Oadd
                                                                  (Etempvar _ftab (tptr tuint))
                                                                  (Ebinop Oadd
                                                                    (Ebinop Oshl
                                                                    (Etempvar _j tint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    (Etempvar _ss tint)
                                                                    tint)
                                                                  (tptr tuint))
                                                                tuint))
                                                            (Sassign
                                                              (Ederef
                                                                (Ebinop Oadd
                                                                  (Etempvar _ftab (tptr tuint))
                                                                  (Ebinop Oadd
                                                                    (Ebinop Oshl
                                                                    (Etempvar _j tint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    (Etempvar _ss tint)
                                                                    tint)
                                                                  (tptr tuint))
                                                                tuint)
                                                              (Ebinop Oor
                                                                (Etempvar _t'7 tuint)
                                                                (Ebinop Oshl
                                                                  (Econst_int (Int.repr 1) tint)
                                                                  (Econst_int (Int.repr 21) tint)
                                                                  tint)
                                                                tuint))))
                                                        (Sset _j
                                                          (Ebinop Oadd
                                                            (Etempvar _j tint)
                                                            (Econst_int (Int.repr 1) tint)
                                                            tint))))
                                                    (Ssequence
                                                      (Sassign
                                                        (Ederef
                                                          (Ebinop Oadd
                                                            (Evar _bigDone (tarray tuchar 256))
                                                            (Etempvar _ss tint)
                                                            (tptr tuchar))
                                                          tuchar)
                                                        (Ecast
                                                          (Econst_int (Int.repr 1) tint)
                                                          tuchar))
                                                      (Sifthenelse (Ebinop Olt
                                                                    (Etempvar _i tint)
                                                                    (Econst_int (Int.repr 255) tint)
                                                                    tint)
                                                        (Ssequence
                                                          (Ssequence
                                                            (Sset _t'6
                                                              (Ederef
                                                                (Ebinop Oadd
                                                                  (Etempvar _ftab (tptr tuint))
                                                                  (Ebinop Oshl
                                                                    (Etempvar _ss tint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                  (tptr tuint))
                                                                tuint))
                                                            (Sset _bbStart
                                                              (Ebinop Oand
                                                                (Etempvar _t'6 tuint)
                                                                (Eunop Onotint
                                                                  (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 21) tint)
                                                                    tint)
                                                                  tint)
                                                                tuint)))
                                                          (Ssequence
                                                            (Ssequence
                                                              (Sset _t'5
                                                                (Ederef
                                                                  (Ebinop Oadd
                                                                    (Etempvar _ftab (tptr tuint))
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ss tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tint)
                                                                    (tptr tuint))
                                                                  tuint))
                                                              (Sset _bbSize
                                                                (Ebinop Osub
                                                                  (Ebinop Oand
                                                                    (Etempvar _t'5 tuint)
                                                                    (Eunop Onotint
                                                                    (Ebinop Oshl
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    (Econst_int (Int.repr 21) tint)
                                                                    tint)
                                                                    tint)
                                                                    tuint)
                                                                  (Etempvar _bbStart tint)
                                                                  tuint)))
                                                            (Ssequence
                                                              (Sset _shifts
                                                                (Econst_int (Int.repr 0) tint))
                                                              (Ssequence
                                                                (Swhile
                                                                  (Ebinop Ogt
                                                                    (Ebinop Oshr
                                                                    (Etempvar _bbSize tint)
                                                                    (Etempvar _shifts tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 65534) tint)
                                                                    tint)
                                                                  (Sset _shifts
                                                                    (Ebinop Oadd
                                                                    (Etempvar _shifts tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)))
                                                                (Ssequence
                                                                  (Ssequence
                                                                    (Sset _j
                                                                    (Ebinop Osub
                                                                    (Etempvar _bbSize tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint))
                                                                    (Sloop
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop Oge
                                                                    (Etempvar _j tint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tint)
                                                                    Sskip
                                                                    Sbreak)
                                                                    (Ssequence
                                                                    (Sset _a2update
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ptr (tptr tuint))
                                                                    (Ebinop Oadd
                                                                    (Etempvar _bbStart tint)
                                                                    (Etempvar _j tint)
                                                                    tint)
                                                                    (tptr tuint))
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _qVal
                                                                    (Ecast
                                                                    (Ecast
                                                                    (Ebinop Oshr
                                                                    (Etempvar _j tint)
                                                                    (Etempvar _shifts tint)
                                                                    tint)
                                                                    tushort)
                                                                    tushort))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _quadrant (tptr tushort))
                                                                    (Etempvar _a2update tint)
                                                                    (tptr tushort))
                                                                    tushort)
                                                                    (Etempvar _qVal tushort))
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _a2update tint)
                                                                    (Ebinop Oadd
                                                                    (Ebinop Oadd
                                                                    (Ebinop Oadd
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    (Econst_int (Int.repr 12) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 18) tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    tint)
                                                                    tint)
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _quadrant (tptr tushort))
                                                                    (Ebinop Oadd
                                                                    (Etempvar _a2update tint)
                                                                    (Etempvar _nblock tint)
                                                                    tint)
                                                                    (tptr tushort))
                                                                    tushort)
                                                                    (Etempvar _qVal tushort))
                                                                    Sskip)))))
                                                                    (Sset _j
                                                                    (Ebinop Osub
                                                                    (Etempvar _j tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint))))
                                                                  (Sifthenelse 
                                                                    (Eunop Onotbool
                                                                    (Ebinop Ole
                                                                    (Ebinop Oshr
                                                                    (Ebinop Osub
                                                                    (Etempvar _bbSize tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Etempvar _shifts tint)
                                                                    tint)
                                                                    (Econst_int (Int.repr 65535) tint)
                                                                    tint)
                                                                    tint)
                                                                    (Scall None
                                                                    (Evar _BZ2_bz__AssertH__fail 
                                                                    (Tfunction
                                                                    (tint ::
                                                                    nil)
                                                                    tvoid
                                                                    cc_default))
                                                                    ((Econst_int (Int.repr 1002) tint) ::
                                                                    nil))
                                                                    Sskip))))))
                                                        Sskip)))))))))
                                      (Sset _i
                                        (Ebinop Oadd (Etempvar _i tint)
                                          (Econst_int (Int.repr 1) tint)
                                          tint))))
                                  (Sifthenelse (Ebinop Oge
                                                 (Etempvar _verb tint)
                                                 (Econst_int (Int.repr 4) tint)
                                                 tint)
                                    (Ssequence
                                      (Sset _t'4
                                        (Evar _stderr (tptr (Tstruct __IO_FILE noattr))))
                                      (Scall None
                                        (Evar _fprintf (Tfunction
                                                         ((tptr (Tstruct __IO_FILE noattr)) ::
                                                          (tptr tschar) ::
                                                          nil) tint
                                                         {|cc_vararg:=(Some 2); cc_unproto:=false; cc_structret:=false|}))
                                        ((Etempvar _t'4 (tptr (Tstruct __IO_FILE noattr))) ::
                                         (Evar ___stringlit_7 (tarray tschar 44)) ::
                                         (Etempvar _nblock tint) ::
                                         (Etempvar _numQSorted tint) ::
                                         (Ebinop Osub (Etempvar _nblock tint)
                                           (Etempvar _numQSorted tint) tint) ::
                                         nil)))
                                    Sskip))))))))))))))))))
|}.

Definition f_BZ2_blockSort := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_s, (tptr (Tstruct __1293 noattr))) :: nil);
  fn_vars := ((_budget, tint) :: nil);
  fn_temps := ((_ptr, (tptr tuint)) :: (_block, (tptr tuchar)) ::
               (_ftab, (tptr tuint)) :: (_nblock, tint) :: (_verb, tint) ::
               (_wfact, tint) :: (_quadrant, (tptr tushort)) ::
               (_budgetInit, tint) :: (_i, tint) :: (_t'1, tint) ::
               (_t'13, (tptr tuint)) :: (_t'12, (tptr tuint)) ::
               (_t'11, tint) :: (_t'10, tint) ::
               (_t'9, (tptr (Tstruct __IO_FILE noattr))) ::
               (_t'8, (tptr (Tstruct __IO_FILE noattr))) ::
               (_t'7, (tptr tuint)) :: (_t'6, (tptr tuint)) ::
               (_t'5, tint) :: (_t'4, tint) :: (_t'3, tuint) ::
               (_t'2, tint) :: nil);
  fn_body :=
(Ssequence
  (Sset _ptr
    (Efield
      (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
        (Tstruct __1293 noattr)) _ptr (tptr tuint)))
  (Ssequence
    (Sset _block
      (Efield
        (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
          (Tstruct __1293 noattr)) _block (tptr tuchar)))
    (Ssequence
      (Sset _ftab
        (Efield
          (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
            (Tstruct __1293 noattr)) _ftab (tptr tuint)))
      (Ssequence
        (Sset _nblock
          (Efield
            (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
              (Tstruct __1293 noattr)) _nblock tint))
        (Ssequence
          (Sset _verb
            (Efield
              (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                (Tstruct __1293 noattr)) _verbosity tint))
          (Ssequence
            (Sset _wfact
              (Efield
                (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                  (Tstruct __1293 noattr)) _workFactor tint))
            (Ssequence
              (Sifthenelse (Ebinop Olt (Etempvar _nblock tint)
                             (Econst_int (Int.repr 10000) tint) tint)
                (Ssequence
                  (Sset _t'12
                    (Efield
                      (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                        (Tstruct __1293 noattr)) _arr1 (tptr tuint)))
                  (Ssequence
                    (Sset _t'13
                      (Efield
                        (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                          (Tstruct __1293 noattr)) _arr2 (tptr tuint)))
                    (Scall None
                      (Evar _fallbackSort (Tfunction
                                            ((tptr tuint) :: (tptr tuint) ::
                                             (tptr tuint) :: tint :: tint ::
                                             nil) tvoid cc_default))
                      ((Etempvar _t'12 (tptr tuint)) ::
                       (Etempvar _t'13 (tptr tuint)) ::
                       (Etempvar _ftab (tptr tuint)) ::
                       (Etempvar _nblock tint) :: (Etempvar _verb tint) ::
                       nil))))
                (Ssequence
                  (Sset _i
                    (Ebinop Oadd (Etempvar _nblock tint)
                      (Ebinop Oadd
                        (Ebinop Oadd
                          (Ebinop Oadd (Econst_int (Int.repr 2) tint)
                            (Econst_int (Int.repr 12) tint) tint)
                          (Econst_int (Int.repr 18) tint) tint)
                        (Econst_int (Int.repr 2) tint) tint) tint))
                  (Ssequence
                    (Sifthenelse (Ebinop Oand (Etempvar _i tint)
                                   (Econst_int (Int.repr 1) tint) tint)
                      (Sset _i
                        (Ebinop Oadd (Etempvar _i tint)
                          (Econst_int (Int.repr 1) tint) tint))
                      Sskip)
                    (Ssequence
                      (Sset _quadrant
                        (Ecast
                          (Ebinop Oadd (Etempvar _block (tptr tuchar))
                            (Etempvar _i tint) (tptr tuchar)) (tptr tushort)))
                      (Ssequence
                        (Sifthenelse (Ebinop Olt (Etempvar _wfact tint)
                                       (Econst_int (Int.repr 1) tint) tint)
                          (Sset _wfact (Econst_int (Int.repr 1) tint))
                          Sskip)
                        (Ssequence
                          (Sifthenelse (Ebinop Ogt (Etempvar _wfact tint)
                                         (Econst_int (Int.repr 100) tint)
                                         tint)
                            (Sset _wfact (Econst_int (Int.repr 100) tint))
                            Sskip)
                          (Ssequence
                            (Sset _budgetInit
                              (Ebinop Omul (Etempvar _nblock tint)
                                (Ebinop Odiv
                                  (Ebinop Osub (Etempvar _wfact tint)
                                    (Econst_int (Int.repr 1) tint) tint)
                                  (Econst_int (Int.repr 3) tint) tint) tint))
                            (Ssequence
                              (Sassign (Evar _budget tint)
                                (Etempvar _budgetInit tint))
                              (Ssequence
                                (Scall None
                                  (Evar _mainSort (Tfunction
                                                    ((tptr tuint) ::
                                                     (tptr tuchar) ::
                                                     (tptr tushort) ::
                                                     (tptr tuint) :: tint ::
                                                     tint :: (tptr tint) ::
                                                     nil) tvoid cc_default))
                                  ((Etempvar _ptr (tptr tuint)) ::
                                   (Etempvar _block (tptr tuchar)) ::
                                   (Etempvar _quadrant (tptr tushort)) ::
                                   (Etempvar _ftab (tptr tuint)) ::
                                   (Etempvar _nblock tint) ::
                                   (Etempvar _verb tint) ::
                                   (Eaddrof (Evar _budget tint) (tptr tint)) ::
                                   nil))
                                (Ssequence
                                  (Sifthenelse (Ebinop Oge
                                                 (Etempvar _verb tint)
                                                 (Econst_int (Int.repr 3) tint)
                                                 tint)
                                    (Ssequence
                                      (Sifthenelse (Ebinop Oeq
                                                     (Etempvar _nblock tint)
                                                     (Econst_int (Int.repr 0) tint)
                                                     tint)
                                        (Sset _t'1
                                          (Ecast
                                            (Econst_int (Int.repr 1) tint)
                                            tint))
                                        (Sset _t'1
                                          (Ecast (Etempvar _nblock tint)
                                            tint)))
                                      (Ssequence
                                        (Sset _t'9
                                          (Evar _stderr (tptr (Tstruct __IO_FILE noattr))))
                                        (Ssequence
                                          (Sset _t'10 (Evar _budget tint))
                                          (Ssequence
                                            (Sset _t'11 (Evar _budget tint))
                                            (Scall None
                                              (Evar _fprintf (Tfunction
                                                               ((tptr (Tstruct __IO_FILE noattr)) ::
                                                                (tptr tschar) ::
                                                                nil) tint
                                                               {|cc_vararg:=(Some 2); cc_unproto:=false; cc_structret:=false|}))
                                              ((Etempvar _t'9 (tptr (Tstruct __IO_FILE noattr))) ::
                                               (Evar ___stringlit_8 (tarray tschar 38)) ::
                                               (Ebinop Osub
                                                 (Etempvar _budgetInit tint)
                                                 (Etempvar _t'10 tint) tint) ::
                                               (Etempvar _nblock tint) ::
                                               (Ebinop Odiv
                                                 (Ecast
                                                   (Ebinop Osub
                                                     (Etempvar _budgetInit tint)
                                                     (Etempvar _t'11 tint)
                                                     tint) tfloat)
                                                 (Ecast (Etempvar _t'1 tint)
                                                   tfloat) tfloat) :: nil))))))
                                    Sskip)
                                  (Ssequence
                                    (Sset _t'5 (Evar _budget tint))
                                    (Sifthenelse (Ebinop Olt
                                                   (Etempvar _t'5 tint)
                                                   (Econst_int (Int.repr 0) tint)
                                                   tint)
                                      (Ssequence
                                        (Sifthenelse (Ebinop Oge
                                                       (Etempvar _verb tint)
                                                       (Econst_int (Int.repr 2) tint)
                                                       tint)
                                          (Ssequence
                                            (Sset _t'8
                                              (Evar _stderr (tptr (Tstruct __IO_FILE noattr))))
                                            (Scall None
                                              (Evar _fprintf (Tfunction
                                                               ((tptr (Tstruct __IO_FILE noattr)) ::
                                                                (tptr tschar) ::
                                                                nil) tint
                                                               {|cc_vararg:=(Some 2); cc_unproto:=false; cc_structret:=false|}))
                                              ((Etempvar _t'8 (tptr (Tstruct __IO_FILE noattr))) ::
                                               (Evar ___stringlit_9 (tarray tschar 54)) ::
                                               nil)))
                                          Sskip)
                                        (Ssequence
                                          (Sset _t'6
                                            (Efield
                                              (Ederef
                                                (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                                (Tstruct __1293 noattr))
                                              _arr1 (tptr tuint)))
                                          (Ssequence
                                            (Sset _t'7
                                              (Efield
                                                (Ederef
                                                  (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                                  (Tstruct __1293 noattr))
                                                _arr2 (tptr tuint)))
                                            (Scall None
                                              (Evar _fallbackSort (Tfunction
                                                                    ((tptr tuint) ::
                                                                    (tptr tuint) ::
                                                                    (tptr tuint) ::
                                                                    tint ::
                                                                    tint ::
                                                                    nil)
                                                                    tvoid
                                                                    cc_default))
                                              ((Etempvar _t'6 (tptr tuint)) ::
                                               (Etempvar _t'7 (tptr tuint)) ::
                                               (Etempvar _ftab (tptr tuint)) ::
                                               (Etempvar _nblock tint) ::
                                               (Etempvar _verb tint) :: nil)))))
                                      Sskip))))))))))))
              (Ssequence
                (Sassign
                  (Efield
                    (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                      (Tstruct __1293 noattr)) _origPtr tint)
                  (Eunop Oneg (Econst_int (Int.repr 1) tint) tint))
                (Ssequence
                  (Ssequence
                    (Sset _i (Econst_int (Int.repr 0) tint))
                    (Sloop
                      (Ssequence
                        (Ssequence
                          (Sset _t'4
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                (Tstruct __1293 noattr)) _nblock tint))
                          (Sifthenelse (Ebinop Olt (Etempvar _i tint)
                                         (Etempvar _t'4 tint) tint)
                            Sskip
                            Sbreak))
                        (Ssequence
                          (Sset _t'3
                            (Ederef
                              (Ebinop Oadd (Etempvar _ptr (tptr tuint))
                                (Etempvar _i tint) (tptr tuint)) tuint))
                          (Sifthenelse (Ebinop Oeq (Etempvar _t'3 tuint)
                                         (Econst_int (Int.repr 0) tint) tint)
                            (Ssequence
                              (Sassign
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                    (Tstruct __1293 noattr)) _origPtr tint)
                                (Etempvar _i tint))
                              Sbreak)
                            Sskip)))
                      (Sset _i
                        (Ebinop Oadd (Etempvar _i tint)
                          (Econst_int (Int.repr 1) tint) tint))))
                  (Ssequence
                    (Sset _t'2
                      (Efield
                        (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                          (Tstruct __1293 noattr)) _origPtr tint))
                    (Sifthenelse (Eunop Onotbool
                                   (Ebinop One (Etempvar _t'2 tint)
                                     (Eunop Oneg
                                       (Econst_int (Int.repr 1) tint) tint)
                                     tint) tint)
                      (Scall None
                        (Evar _BZ2_bz__AssertH__fail (Tfunction (tint :: nil)
                                                       tvoid cc_default))
                        ((Econst_int (Int.repr 1003) tint) :: nil))
                      Sskip)))))))))))
|}.

Definition composites : list composite_definition :=
(Composite __IO_FILE Struct
   (Member_plain __flags tint :: Member_plain __IO_read_ptr (tptr tschar) ::
    Member_plain __IO_read_end (tptr tschar) ::
    Member_plain __IO_read_base (tptr tschar) ::
    Member_plain __IO_write_base (tptr tschar) ::
    Member_plain __IO_write_ptr (tptr tschar) ::
    Member_plain __IO_write_end (tptr tschar) ::
    Member_plain __IO_buf_base (tptr tschar) ::
    Member_plain __IO_buf_end (tptr tschar) ::
    Member_plain __IO_save_base (tptr tschar) ::
    Member_plain __IO_backup_base (tptr tschar) ::
    Member_plain __IO_save_end (tptr tschar) ::
    Member_plain __markers (tptr (Tstruct __IO_marker noattr)) ::
    Member_plain __chain (tptr (Tstruct __IO_FILE noattr)) ::
    Member_plain __fileno tint :: Member_plain __flags2 tint ::
    Member_plain __old_offset tlong :: Member_plain __cur_column tushort ::
    Member_plain __vtable_offset tschar ::
    Member_plain __shortbuf (tarray tschar 1) ::
    Member_plain __lock (tptr tvoid) :: Member_plain __offset tlong ::
    Member_plain __codecvt (tptr (Tstruct __IO_codecvt noattr)) ::
    Member_plain __wide_data (tptr (Tstruct __IO_wide_data noattr)) ::
    Member_plain __freeres_list (tptr (Tstruct __IO_FILE noattr)) ::
    Member_plain __freeres_buf (tptr tvoid) :: Member_plain ___pad5 tulong ::
    Member_plain __mode tint :: Member_plain __unused2 (tarray tschar 20) ::
    nil)
   noattr ::
 Composite __1173 Struct
   (Member_plain _next_in (tptr tschar) :: Member_plain _avail_in tuint ::
    Member_plain _total_in_lo32 tuint :: Member_plain _total_in_hi32 tuint ::
    Member_plain _next_out (tptr tschar) :: Member_plain _avail_out tuint ::
    Member_plain _total_out_lo32 tuint ::
    Member_plain _total_out_hi32 tuint :: Member_plain _state (tptr tvoid) ::
    Member_plain _bzalloc
      (tptr (Tfunction ((tptr tvoid) :: tint :: tint :: nil) (tptr tvoid)
              cc_default)) ::
    Member_plain _bzfree
      (tptr (Tfunction ((tptr tvoid) :: (tptr tvoid) :: nil) tvoid
              cc_default)) :: Member_plain _opaque (tptr tvoid) :: nil)
   noattr ::
 Composite __1293 Struct
   (Member_plain _strm (tptr (Tstruct __1173 noattr)) ::
    Member_plain _mode tint :: Member_plain _state tint ::
    Member_plain _avail_in_expect tuint :: Member_plain _arr1 (tptr tuint) ::
    Member_plain _arr2 (tptr tuint) :: Member_plain _ftab (tptr tuint) ::
    Member_plain _origPtr tint :: Member_plain _ptr (tptr tuint) ::
    Member_plain _block (tptr tuchar) :: Member_plain _mtfv (tptr tushort) ::
    Member_plain _zbits (tptr tuchar) :: Member_plain _workFactor tint ::
    Member_plain _state_in_ch tuint :: Member_plain _state_in_len tint ::
    Member_plain _rNToGo tint :: Member_plain _rTPos tint ::
    Member_plain _nblock tint :: Member_plain _nblockMAX tint ::
    Member_plain _numZ tint :: Member_plain _state_out_pos tint ::
    Member_plain _nInUse tint :: Member_plain _inUse (tarray tuchar 256) ::
    Member_plain _unseqToSeq (tarray tuchar 256) ::
    Member_plain _bsBuff tuint :: Member_plain _bsLive tint ::
    Member_plain _blockCRC tuint :: Member_plain _combinedCRC tuint ::
    Member_plain _verbosity tint :: Member_plain _blockNo tint ::
    Member_plain _blockSize100k tint :: Member_plain _nMTF tint ::
    Member_plain _mtfFreq (tarray tint 258) ::
    Member_plain _selector (tarray tuchar 18002) ::
    Member_plain _selectorMtf (tarray tuchar 18002) ::
    Member_plain _len (tarray (tarray tuchar 258) 6) ::
    Member_plain _code (tarray (tarray tint 258) 6) ::
    Member_plain _rfreq (tarray (tarray tint 258) 6) ::
    Member_plain _len_pack (tarray (tarray tuint 4) 258) :: nil)
   noattr :: nil).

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
     cc_default)) :: (___stringlit_1, Gvar v___stringlit_1) ::
 (___stringlit_8, Gvar v___stringlit_8) ::
 (___stringlit_7, Gvar v___stringlit_7) ::
 (___stringlit_3, Gvar v___stringlit_3) ::
 (___stringlit_4, Gvar v___stringlit_4) ::
 (___stringlit_2, Gvar v___stringlit_2) ::
 (___stringlit_6, Gvar v___stringlit_6) ::
 (___stringlit_5, Gvar v___stringlit_5) ::
 (___stringlit_9, Gvar v___stringlit_9) ::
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
 (_stderr, Gvar v_stderr) ::
 (_fprintf,
   Gfun(External (EF_external "fprintf"
                   (mksignature (AST.Xptr :: AST.Xptr :: nil) AST.Xint
                     {|cc_vararg:=(Some 2); cc_unproto:=false; cc_structret:=false|}))
     ((tptr (Tstruct __IO_FILE noattr)) :: (tptr tschar) :: nil) tint
     {|cc_vararg:=(Some 2); cc_unproto:=false; cc_structret:=false|})) ::
 (_BZ2_bz__AssertH__fail,
   Gfun(External (EF_external "BZ2_bz__AssertH__fail"
                   (mksignature (AST.Xint :: nil) AST.Xvoid cc_default))
     (tint :: nil) tvoid cc_default)) ::
 (_fallbackSimpleSort, Gfun(Internal f_fallbackSimpleSort)) ::
 (_fallbackQSort3, Gfun(Internal f_fallbackQSort3)) ::
 (_fallbackSort, Gfun(Internal f_fallbackSort)) ::
 (_mainGtU, Gfun(Internal f_mainGtU)) :: (_incs, Gvar v_incs) ::
 (_mainSimpleSort, Gfun(Internal f_mainSimpleSort)) ::
 (_mmed3, Gfun(Internal f_mmed3)) ::
 (_mainQSort3, Gfun(Internal f_mainQSort3)) ::
 (_mainSort, Gfun(Internal f_mainSort)) ::
 (_BZ2_blockSort, Gfun(Internal f_BZ2_blockSort)) :: nil).

Definition public_idents : list ident :=
(_BZ2_blockSort :: _BZ2_bz__AssertH__fail :: _fprintf :: _stderr ::
 ___builtin_debug :: ___builtin_write32_reversed ::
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


