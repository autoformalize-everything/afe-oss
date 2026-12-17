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
  Definition source_file := "bzlib.c".
  Definition normalized := true.
End Info.

Definition _BZ2_bzBuffToBuffCompress : ident := $"BZ2_bzBuffToBuffCompress".
Definition _BZ2_bzBuffToBuffDecompress : ident := $"BZ2_bzBuffToBuffDecompress".
Definition _BZ2_bzCompress : ident := $"BZ2_bzCompress".
Definition _BZ2_bzCompressEnd : ident := $"BZ2_bzCompressEnd".
Definition _BZ2_bzCompressInit : ident := $"BZ2_bzCompressInit".
Definition _BZ2_bzDecompress : ident := $"BZ2_bzDecompress".
Definition _BZ2_bzDecompressEnd : ident := $"BZ2_bzDecompressEnd".
Definition _BZ2_bzDecompressInit : ident := $"BZ2_bzDecompressInit".
Definition _BZ2_bzRead : ident := $"BZ2_bzRead".
Definition _BZ2_bzReadClose : ident := $"BZ2_bzReadClose".
Definition _BZ2_bzReadGetUnused : ident := $"BZ2_bzReadGetUnused".
Definition _BZ2_bzReadOpen : ident := $"BZ2_bzReadOpen".
Definition _BZ2_bzWrite : ident := $"BZ2_bzWrite".
Definition _BZ2_bzWriteClose : ident := $"BZ2_bzWriteClose".
Definition _BZ2_bzWriteClose64 : ident := $"BZ2_bzWriteClose64".
Definition _BZ2_bzWriteOpen : ident := $"BZ2_bzWriteOpen".
Definition _BZ2_bz__AssertH__fail : ident := $"BZ2_bz__AssertH__fail".
Definition _BZ2_bzclose : ident := $"BZ2_bzclose".
Definition _BZ2_bzdopen : ident := $"BZ2_bzdopen".
Definition _BZ2_bzerror : ident := $"BZ2_bzerror".
Definition _BZ2_bzflush : ident := $"BZ2_bzflush".
Definition _BZ2_bzlibVersion : ident := $"BZ2_bzlibVersion".
Definition _BZ2_bzopen : ident := $"BZ2_bzopen".
Definition _BZ2_bzread : ident := $"BZ2_bzread".
Definition _BZ2_bzwrite : ident := $"BZ2_bzwrite".
Definition _BZ2_compressBlock : ident := $"BZ2_compressBlock".
Definition _BZ2_crc32Table : ident := $"BZ2_crc32Table".
Definition _BZ2_decompress : ident := $"BZ2_decompress".
Definition _BZ2_indexIntoF : ident := $"BZ2_indexIntoF".
Definition _BZ2_rNums : ident := $"BZ2_rNums".
Definition __1173 : ident := $"_1173".
Definition __1293 : ident := $"_1293".
Definition __1313 : ident := $"_1313".
Definition __1442 : ident := $"_1442".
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
Definition ___ctype_b_loc : ident := $"__ctype_b_loc".
Definition ___pad5 : ident := $"__pad5".
Definition ___stringlit_1 : ident := $"__stringlit_1".
Definition ___stringlit_10 : ident := $"__stringlit_10".
Definition ___stringlit_11 : ident := $"__stringlit_11".
Definition ___stringlit_12 : ident := $"__stringlit_12".
Definition ___stringlit_13 : ident := $"__stringlit_13".
Definition ___stringlit_14 : ident := $"__stringlit_14".
Definition ___stringlit_15 : ident := $"__stringlit_15".
Definition ___stringlit_16 : ident := $"__stringlit_16".
Definition ___stringlit_17 : ident := $"__stringlit_17".
Definition ___stringlit_18 : ident := $"__stringlit_18".
Definition ___stringlit_19 : ident := $"__stringlit_19".
Definition ___stringlit_2 : ident := $"__stringlit_2".
Definition ___stringlit_20 : ident := $"__stringlit_20".
Definition ___stringlit_21 : ident := $"__stringlit_21".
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
Definition _abandon : ident := $"abandon".
Definition _action : ident := $"action".
Definition _add_pair_to_block : ident := $"add_pair_to_block".
Definition _addr : ident := $"addr".
Definition _arr1 : ident := $"arr1".
Definition _arr2 : ident := $"arr2".
Definition _avail_in : ident := $"avail_in".
Definition _avail_in_expect : ident := $"avail_in_expect".
Definition _avail_out : ident := $"avail_out".
Definition _avail_out_INIT : ident := $"avail_out_INIT".
Definition _b : ident := $"b".
Definition _base : ident := $"base".
Definition _block : ident := $"block".
Definition _blockCRC : ident := $"blockCRC".
Definition _blockNo : ident := $"blockNo".
Definition _blockRandomised : ident := $"blockRandomised".
Definition _blockSize100k : ident := $"blockSize100k".
Definition _bsBuff : ident := $"bsBuff".
Definition _bsLive : ident := $"bsLive".
Definition _buf : ident := $"buf".
Definition _bufN : ident := $"bufN".
Definition _bz_config_ok : ident := $"bz_config_ok".
Definition _bzalloc : ident := $"bzalloc".
Definition _bzerr : ident := $"bzerr".
Definition _bzerror : ident := $"bzerror".
Definition _bzerrorstrings : ident := $"bzerrorstrings".
Definition _bzf : ident := $"bzf".
Definition _bzfp : ident := $"bzfp".
Definition _bzfree : ident := $"bzfree".
Definition _bzopen_or_bzdopen : ident := $"bzopen_or_bzdopen".
Definition _c : ident := $"c".
Definition _c_calculatedBlockCRC : ident := $"c_calculatedBlockCRC".
Definition _c_k0 : ident := $"c_k0".
Definition _c_nblock_used : ident := $"c_nblock_used".
Definition _c_state_out_ch : ident := $"c_state_out_ch".
Definition _c_state_out_len : ident := $"c_state_out_len".
Definition _c_tPos : ident := $"c_tPos".
Definition _c_tt : ident := $"c_tt".
Definition _calculatedBlockCRC : ident := $"calculatedBlockCRC".
Definition _calculatedCombinedCRC : ident := $"calculatedCombinedCRC".
Definition _cftab : ident := $"cftab".
Definition _cftabCopy : ident := $"cftabCopy".
Definition _ch : ident := $"ch".
Definition _ch__1 : ident := $"ch__1".
Definition _code : ident := $"code".
Definition _combinedCRC : ident := $"combinedCRC".
Definition _copy_input_until_stop : ident := $"copy_input_until_stop".
Definition _copy_output_until_stop : ident := $"copy_output_until_stop".
Definition _corrupt : ident := $"corrupt".
Definition _cs_avail_out : ident := $"cs_avail_out".
Definition _cs_next_out : ident := $"cs_next_out".
Definition _currBlockNo : ident := $"currBlockNo".
Definition _default_bzalloc : ident := $"default_bzalloc".
Definition _default_bzfree : ident := $"default_bzfree".
Definition _dest : ident := $"dest".
Definition _destLen : ident := $"destLen".
Definition _err : ident := $"err".
Definition _errcode : ident := $"errcode".
Definition _errhandler : ident := $"errhandler".
Definition _errnum : ident := $"errnum".
Definition _exit : ident := $"exit".
Definition _f : ident := $"f".
Definition _fclose : ident := $"fclose".
Definition _fd : ident := $"fd".
Definition _fdopen : ident := $"fdopen".
Definition _ferror : ident := $"ferror".
Definition _fflush : ident := $"fflush".
Definition _fgetc : ident := $"fgetc".
Definition _flush_RL : ident := $"flush_RL".
Definition _fopen64 : ident := $"fopen64".
Definition _fp : ident := $"fp".
Definition _fprintf : ident := $"fprintf".
Definition _fread : ident := $"fread".
Definition _free : ident := $"free".
Definition _ftab : ident := $"ftab".
Definition _fwrite : ident := $"fwrite".
Definition _handle : ident := $"handle".
Definition _handle_compress : ident := $"handle_compress".
Definition _i : ident := $"i".
Definition _inUse : ident := $"inUse".
Definition _inUse16 : ident := $"inUse16".
Definition _indx : ident := $"indx".
Definition _init_RL : ident := $"init_RL".
Definition _initialisedOk : ident := $"initialisedOk".
Definition _isempty_RL : ident := $"isempty_RL".
Definition _items : ident := $"items".
Definition _k0 : ident := $"k0".
Definition _k1 : ident := $"k1".
Definition _lastErr : ident := $"lastErr".
Definition _len : ident := $"len".
Definition _len_pack : ident := $"len_pack".
Definition _limit : ident := $"limit".
Definition _ll16 : ident := $"ll16".
Definition _ll4 : ident := $"ll4".
Definition _main : ident := $"main".
Definition _malloc : ident := $"malloc".
Definition _mid : ident := $"mid".
Definition _minLens : ident := $"minLens".
Definition _mode : ident := $"mode".
Definition _mode2 : ident := $"mode2".
Definition _mtfFreq : ident := $"mtfFreq".
Definition _mtfa : ident := $"mtfa".
Definition _mtfbase : ident := $"mtfbase".
Definition _mtfv : ident := $"mtfv".
Definition _myfeof : ident := $"myfeof".
Definition _n : ident := $"n".
Definition _n2 : ident := $"n2".
Definition _nInUse : ident := $"nInUse".
Definition _nMTF : ident := $"nMTF".
Definition _nUnused : ident := $"nUnused".
Definition _na : ident := $"na".
Definition _nb : ident := $"nb".
Definition _nblock : ident := $"nblock".
Definition _nblockMAX : ident := $"nblockMAX".
Definition _nblock_used : ident := $"nblock_used".
Definition _nbytes_in : ident := $"nbytes_in".
Definition _nbytes_in_hi32 : ident := $"nbytes_in_hi32".
Definition _nbytes_in_lo32 : ident := $"nbytes_in_lo32".
Definition _nbytes_out : ident := $"nbytes_out".
Definition _nbytes_out_hi32 : ident := $"nbytes_out_hi32".
Definition _nbytes_out_lo32 : ident := $"nbytes_out_lo32".
Definition _next_in : ident := $"next_in".
Definition _next_out : ident := $"next_out".
Definition _nread : ident := $"nread".
Definition _numZ : ident := $"numZ".
Definition _opaque : ident := $"opaque".
Definition _open_mode : ident := $"open_mode".
Definition _origPtr : ident := $"origPtr".
Definition _output_overflow : ident := $"output_overflow".
Definition _output_overflow_or_eof : ident := $"output_overflow_or_eof".
Definition _path : ident := $"path".
Definition _perm : ident := $"perm".
Definition _prepare_new_block : ident := $"prepare_new_block".
Definition _preswitch : ident := $"preswitch".
Definition _progress : ident := $"progress".
Definition _progress_in : ident := $"progress_in".
Definition _progress_out : ident := $"progress_out".
Definition _ptr : ident := $"ptr".
Definition _r : ident := $"r".
Definition _rNToGo : ident := $"rNToGo".
Definition _rTPos : ident := $"rTPos".
Definition _ret : ident := $"ret".
Definition _return_notr : ident := $"return_notr".
Definition _rfreq : ident := $"rfreq".
Definition _ro_blockSize100k : ident := $"ro_blockSize100k".
Definition _s : ident := $"s".
Definition _s_save_nblockPP : ident := $"s_save_nblockPP".
Definition _s_state_out_len_eq_one : ident := $"s_state_out_len_eq_one".
Definition _save_EOB : ident := $"save_EOB".
Definition _save_N : ident := $"save_N".
Definition _save_alphaSize : ident := $"save_alphaSize".
Definition _save_curr : ident := $"save_curr".
Definition _save_es : ident := $"save_es".
Definition _save_gBase : ident := $"save_gBase".
Definition _save_gLimit : ident := $"save_gLimit".
Definition _save_gMinlen : ident := $"save_gMinlen".
Definition _save_gPerm : ident := $"save_gPerm".
Definition _save_gSel : ident := $"save_gSel".
Definition _save_groupNo : ident := $"save_groupNo".
Definition _save_groupPos : ident := $"save_groupPos".
Definition _save_i : ident := $"save_i".
Definition _save_j : ident := $"save_j".
Definition _save_nGroups : ident := $"save_nGroups".
Definition _save_nSelectors : ident := $"save_nSelectors".
Definition _save_nblock : ident := $"save_nblock".
Definition _save_nblockMAX : ident := $"save_nblockMAX".
Definition _save_nextSym : ident := $"save_nextSym".
Definition _save_t : ident := $"save_t".
Definition _save_zj : ident := $"save_zj".
Definition _save_zn : ident := $"save_zn".
Definition _save_zt : ident := $"save_zt".
Definition _save_zvec : ident := $"save_zvec".
Definition _selector : ident := $"selector".
Definition _selectorMtf : ident := $"selectorMtf".
Definition _seqToUnseq : ident := $"seqToUnseq".
Definition _size : ident := $"size".
Definition _small : ident := $"small".
Definition _smallDecompress : ident := $"smallDecompress".
Definition _smallMode : ident := $"smallMode".
Definition _source : ident := $"source".
Definition _sourceLen : ident := $"sourceLen".
Definition _state : ident := $"state".
Definition _state_in_ch : ident := $"state_in_ch".
Definition _state_in_len : ident := $"state_in_len".
Definition _state_out_ch : ident := $"state_out_ch".
Definition _state_out_len : ident := $"state_out_len".
Definition _state_out_pos : ident := $"state_out_pos".
Definition _stderr : ident := $"stderr".
Definition _stdin : ident := $"stdin".
Definition _stdout : ident := $"stdout".
Definition _storedBlockCRC : ident := $"storedBlockCRC".
Definition _storedCombinedCRC : ident := $"storedCombinedCRC".
Definition _strcat : ident := $"strcat".
Definition _strcmp : ident := $"strcmp".
Definition _strm : ident := $"strm".
Definition _tPos : ident := $"tPos".
Definition _total_in_hi32 : ident := $"total_in_hi32".
Definition _total_in_lo32 : ident := $"total_in_lo32".
Definition _total_out_hi32 : ident := $"total_out_hi32".
Definition _total_out_lo32 : ident := $"total_out_lo32".
Definition _total_out_lo32_old : ident := $"total_out_lo32_old".
Definition _tt : ident := $"tt".
Definition _unRLE_obuf_to_output_FAST : ident := $"unRLE_obuf_to_output_FAST".
Definition _unRLE_obuf_to_output_SMALL : ident := $"unRLE_obuf_to_output_SMALL".
Definition _ungetc : ident := $"ungetc".
Definition _unseqToSeq : ident := $"unseqToSeq".
Definition _unused : ident := $"unused".
Definition _unzftab : ident := $"unzftab".
Definition _v : ident := $"v".
Definition _verbosity : ident := $"verbosity".
Definition _workFactor : ident := $"workFactor".
Definition _writing : ident := $"writing".
Definition _zbits : ident := $"zbits".
Definition _zchh : ident := $"zchh".
Definition _zchh__1 : ident := $"zchh__1".
Definition _t'1 : ident := 128%positive.
Definition _t'10 : ident := 137%positive.
Definition _t'100 : ident := 227%positive.
Definition _t'101 : ident := 228%positive.
Definition _t'102 : ident := 229%positive.
Definition _t'103 : ident := 230%positive.
Definition _t'104 : ident := 231%positive.
Definition _t'105 : ident := 232%positive.
Definition _t'106 : ident := 233%positive.
Definition _t'107 : ident := 234%positive.
Definition _t'108 : ident := 235%positive.
Definition _t'109 : ident := 236%positive.
Definition _t'11 : ident := 138%positive.
Definition _t'110 : ident := 237%positive.
Definition _t'111 : ident := 238%positive.
Definition _t'112 : ident := 239%positive.
Definition _t'113 : ident := 240%positive.
Definition _t'114 : ident := 241%positive.
Definition _t'115 : ident := 242%positive.
Definition _t'116 : ident := 243%positive.
Definition _t'117 : ident := 244%positive.
Definition _t'118 : ident := 245%positive.
Definition _t'119 : ident := 246%positive.
Definition _t'12 : ident := 139%positive.
Definition _t'120 : ident := 247%positive.
Definition _t'121 : ident := 248%positive.
Definition _t'122 : ident := 249%positive.
Definition _t'123 : ident := 250%positive.
Definition _t'124 : ident := 251%positive.
Definition _t'125 : ident := 252%positive.
Definition _t'126 : ident := 253%positive.
Definition _t'127 : ident := 254%positive.
Definition _t'128 : ident := 255%positive.
Definition _t'129 : ident := 256%positive.
Definition _t'13 : ident := 140%positive.
Definition _t'130 : ident := 257%positive.
Definition _t'131 : ident := 258%positive.
Definition _t'132 : ident := 259%positive.
Definition _t'133 : ident := 260%positive.
Definition _t'134 : ident := 261%positive.
Definition _t'135 : ident := 262%positive.
Definition _t'136 : ident := 263%positive.
Definition _t'137 : ident := 264%positive.
Definition _t'138 : ident := 265%positive.
Definition _t'139 : ident := 266%positive.
Definition _t'14 : ident := 141%positive.
Definition _t'140 : ident := 267%positive.
Definition _t'141 : ident := 268%positive.
Definition _t'142 : ident := 269%positive.
Definition _t'143 : ident := 270%positive.
Definition _t'144 : ident := 271%positive.
Definition _t'145 : ident := 272%positive.
Definition _t'146 : ident := 273%positive.
Definition _t'147 : ident := 274%positive.
Definition _t'148 : ident := 275%positive.
Definition _t'149 : ident := 276%positive.
Definition _t'15 : ident := 142%positive.
Definition _t'150 : ident := 277%positive.
Definition _t'151 : ident := 278%positive.
Definition _t'152 : ident := 279%positive.
Definition _t'153 : ident := 280%positive.
Definition _t'154 : ident := 281%positive.
Definition _t'155 : ident := 282%positive.
Definition _t'156 : ident := 283%positive.
Definition _t'157 : ident := 284%positive.
Definition _t'158 : ident := 285%positive.
Definition _t'159 : ident := 286%positive.
Definition _t'16 : ident := 143%positive.
Definition _t'160 : ident := 287%positive.
Definition _t'161 : ident := 288%positive.
Definition _t'162 : ident := 289%positive.
Definition _t'163 : ident := 290%positive.
Definition _t'164 : ident := 291%positive.
Definition _t'165 : ident := 292%positive.
Definition _t'166 : ident := 293%positive.
Definition _t'167 : ident := 294%positive.
Definition _t'168 : ident := 295%positive.
Definition _t'169 : ident := 296%positive.
Definition _t'17 : ident := 144%positive.
Definition _t'170 : ident := 297%positive.
Definition _t'171 : ident := 298%positive.
Definition _t'172 : ident := 299%positive.
Definition _t'173 : ident := 300%positive.
Definition _t'174 : ident := 301%positive.
Definition _t'175 : ident := 302%positive.
Definition _t'176 : ident := 303%positive.
Definition _t'177 : ident := 304%positive.
Definition _t'178 : ident := 305%positive.
Definition _t'179 : ident := 306%positive.
Definition _t'18 : ident := 145%positive.
Definition _t'180 : ident := 307%positive.
Definition _t'181 : ident := 308%positive.
Definition _t'182 : ident := 309%positive.
Definition _t'183 : ident := 310%positive.
Definition _t'184 : ident := 311%positive.
Definition _t'185 : ident := 312%positive.
Definition _t'186 : ident := 313%positive.
Definition _t'187 : ident := 314%positive.
Definition _t'188 : ident := 315%positive.
Definition _t'189 : ident := 316%positive.
Definition _t'19 : ident := 146%positive.
Definition _t'190 : ident := 317%positive.
Definition _t'191 : ident := 318%positive.
Definition _t'192 : ident := 319%positive.
Definition _t'193 : ident := 320%positive.
Definition _t'194 : ident := 321%positive.
Definition _t'195 : ident := 322%positive.
Definition _t'196 : ident := 323%positive.
Definition _t'197 : ident := 324%positive.
Definition _t'198 : ident := 325%positive.
Definition _t'199 : ident := 326%positive.
Definition _t'2 : ident := 129%positive.
Definition _t'20 : ident := 147%positive.
Definition _t'200 : ident := 327%positive.
Definition _t'201 : ident := 328%positive.
Definition _t'202 : ident := 329%positive.
Definition _t'203 : ident := 330%positive.
Definition _t'204 : ident := 331%positive.
Definition _t'205 : ident := 332%positive.
Definition _t'206 : ident := 333%positive.
Definition _t'207 : ident := 334%positive.
Definition _t'208 : ident := 335%positive.
Definition _t'209 : ident := 336%positive.
Definition _t'21 : ident := 148%positive.
Definition _t'210 : ident := 337%positive.
Definition _t'211 : ident := 338%positive.
Definition _t'212 : ident := 339%positive.
Definition _t'213 : ident := 340%positive.
Definition _t'214 : ident := 341%positive.
Definition _t'215 : ident := 342%positive.
Definition _t'216 : ident := 343%positive.
Definition _t'217 : ident := 344%positive.
Definition _t'218 : ident := 345%positive.
Definition _t'219 : ident := 346%positive.
Definition _t'22 : ident := 149%positive.
Definition _t'220 : ident := 347%positive.
Definition _t'221 : ident := 348%positive.
Definition _t'222 : ident := 349%positive.
Definition _t'223 : ident := 350%positive.
Definition _t'224 : ident := 351%positive.
Definition _t'225 : ident := 352%positive.
Definition _t'226 : ident := 353%positive.
Definition _t'227 : ident := 354%positive.
Definition _t'228 : ident := 355%positive.
Definition _t'229 : ident := 356%positive.
Definition _t'23 : ident := 150%positive.
Definition _t'230 : ident := 357%positive.
Definition _t'231 : ident := 358%positive.
Definition _t'232 : ident := 359%positive.
Definition _t'233 : ident := 360%positive.
Definition _t'234 : ident := 361%positive.
Definition _t'235 : ident := 362%positive.
Definition _t'236 : ident := 363%positive.
Definition _t'237 : ident := 364%positive.
Definition _t'238 : ident := 365%positive.
Definition _t'239 : ident := 366%positive.
Definition _t'24 : ident := 151%positive.
Definition _t'240 : ident := 367%positive.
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
Definition _t'65 : ident := 192%positive.
Definition _t'66 : ident := 193%positive.
Definition _t'67 : ident := 194%positive.
Definition _t'68 : ident := 195%positive.
Definition _t'69 : ident := 196%positive.
Definition _t'7 : ident := 134%positive.
Definition _t'70 : ident := 197%positive.
Definition _t'71 : ident := 198%positive.
Definition _t'72 : ident := 199%positive.
Definition _t'73 : ident := 200%positive.
Definition _t'74 : ident := 201%positive.
Definition _t'75 : ident := 202%positive.
Definition _t'76 : ident := 203%positive.
Definition _t'77 : ident := 204%positive.
Definition _t'78 : ident := 205%positive.
Definition _t'79 : ident := 206%positive.
Definition _t'8 : ident := 135%positive.
Definition _t'80 : ident := 207%positive.
Definition _t'81 : ident := 208%positive.
Definition _t'82 : ident := 209%positive.
Definition _t'83 : ident := 210%positive.
Definition _t'84 : ident := 211%positive.
Definition _t'85 : ident := 212%positive.
Definition _t'86 : ident := 213%positive.
Definition _t'87 : ident := 214%positive.
Definition _t'88 : ident := 215%positive.
Definition _t'89 : ident := 216%positive.
Definition _t'9 : ident := 136%positive.
Definition _t'90 : ident := 217%positive.
Definition _t'91 : ident := 218%positive.
Definition _t'92 : ident := 219%positive.
Definition _t'93 : ident := 220%positive.
Definition _t'94 : ident := 221%positive.
Definition _t'95 : ident := 222%positive.
Definition _t'96 : ident := 223%positive.
Definition _t'97 : ident := 224%positive.
Definition _t'98 : ident := 225%positive.
Definition _t'99 : ident := 226%positive.

Definition v___stringlit_7 := {|
  gvar_info := (tarray tschar 2);
  gvar_init := (Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_17 := {|
  gvar_info := (tarray tschar 11);
  gvar_init := (Init_int8 (Int.repr 68) :: Init_int8 (Int.repr 65) ::
                Init_int8 (Int.repr 84) :: Init_int8 (Int.repr 65) ::
                Init_int8 (Int.repr 95) :: Init_int8 (Int.repr 69) ::
                Init_int8 (Int.repr 82) :: Init_int8 (Int.repr 82) ::
                Init_int8 (Int.repr 79) :: Init_int8 (Int.repr 82) ::
                Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_6 := {|
  gvar_info := (tarray tschar 19);
  gvar_init := (Init_int8 (Int.repr 49) :: Init_int8 (Int.repr 46) ::
                Init_int8 (Int.repr 48) :: Init_int8 (Int.repr 46) ::
                Init_int8 (Int.repr 56) :: Init_int8 (Int.repr 44) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 49) ::
                Init_int8 (Int.repr 51) :: Init_int8 (Int.repr 45) ::
                Init_int8 (Int.repr 74) :: Init_int8 (Int.repr 117) ::
                Init_int8 (Int.repr 108) :: Init_int8 (Int.repr 45) ::
                Init_int8 (Int.repr 50) :: Init_int8 (Int.repr 48) ::
                Init_int8 (Int.repr 49) :: Init_int8 (Int.repr 57) ::
                Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_4 := {|
  gvar_info := (tarray tschar 2);
  gvar_init := (Init_int8 (Int.repr 93) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_5 := {|
  gvar_info := (tarray tschar 55);
  gvar_init := (Init_int8 (Int.repr 10) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 99) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 109) ::
                Init_int8 (Int.repr 98) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 110) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 100) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 67) :: Init_int8 (Int.repr 82) ::
                Init_int8 (Int.repr 67) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 58) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 100) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 61) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 48) ::
                Init_int8 (Int.repr 120) :: Init_int8 (Int.repr 37) ::
                Init_int8 (Int.repr 48) :: Init_int8 (Int.repr 56) ::
                Init_int8 (Int.repr 120) :: Init_int8 (Int.repr 44) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 99) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 109) ::
                Init_int8 (Int.repr 112) :: Init_int8 (Int.repr 117) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 100) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 61) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 48) :: Init_int8 (Int.repr 120) ::
                Init_int8 (Int.repr 37) :: Init_int8 (Int.repr 48) ::
                Init_int8 (Int.repr 56) :: Init_int8 (Int.repr 120) ::
                Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_3 := {|
  gvar_info := (tarray tschar 18);
  gvar_init := (Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 123) ::
                Init_int8 (Int.repr 48) :: Init_int8 (Int.repr 120) ::
                Init_int8 (Int.repr 37) :: Init_int8 (Int.repr 48) ::
                Init_int8 (Int.repr 56) :: Init_int8 (Int.repr 120) ::
                Init_int8 (Int.repr 44) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 48) :: Init_int8 (Int.repr 120) ::
                Init_int8 (Int.repr 37) :: Init_int8 (Int.repr 48) ::
                Init_int8 (Int.repr 56) :: Init_int8 (Int.repr 120) ::
                Init_int8 (Int.repr 125) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_9 := {|
  gvar_info := (tarray tschar 2);
  gvar_init := (Init_int8 (Int.repr 98) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_20 := {|
  gvar_info := (tarray tschar 15);
  gvar_init := (Init_int8 (Int.repr 83) :: Init_int8 (Int.repr 69) ::
                Init_int8 (Int.repr 81) :: Init_int8 (Int.repr 85) ::
                Init_int8 (Int.repr 69) :: Init_int8 (Int.repr 78) ::
                Init_int8 (Int.repr 67) :: Init_int8 (Int.repr 69) ::
                Init_int8 (Int.repr 95) :: Init_int8 (Int.repr 69) ::
                Init_int8 (Int.repr 82) :: Init_int8 (Int.repr 82) ::
                Init_int8 (Int.repr 79) :: Init_int8 (Int.repr 82) ::
                Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_18 := {|
  gvar_info := (tarray tschar 10);
  gvar_init := (Init_int8 (Int.repr 77) :: Init_int8 (Int.repr 69) ::
                Init_int8 (Int.repr 77) :: Init_int8 (Int.repr 95) ::
                Init_int8 (Int.repr 69) :: Init_int8 (Int.repr 82) ::
                Init_int8 (Int.repr 82) :: Init_int8 (Int.repr 79) ::
                Init_int8 (Int.repr 82) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_21 := {|
  gvar_info := (tarray tschar 3);
  gvar_init := (Init_int8 (Int.repr 79) :: Init_int8 (Int.repr 75) ::
                Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_11 := {|
  gvar_info := (tarray tschar 4);
  gvar_init := (Init_int8 (Int.repr 63) :: Init_int8 (Int.repr 63) ::
                Init_int8 (Int.repr 63) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_15 := {|
  gvar_info := (tarray tschar 9);
  gvar_init := (Init_int8 (Int.repr 73) :: Init_int8 (Int.repr 79) ::
                Init_int8 (Int.repr 95) :: Init_int8 (Int.repr 69) ::
                Init_int8 (Int.repr 82) :: Init_int8 (Int.repr 82) ::
                Init_int8 (Int.repr 79) :: Init_int8 (Int.repr 82) ::
                Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_1 := {|
  gvar_info := (tarray tschar 413);
  gvar_init := (Init_int8 (Int.repr 10) :: Init_int8 (Int.repr 10) ::
                Init_int8 (Int.repr 98) :: Init_int8 (Int.repr 122) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 112) ::
                Init_int8 (Int.repr 50) :: Init_int8 (Int.repr 47) ::
                Init_int8 (Int.repr 108) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 98) :: Init_int8 (Int.repr 98) ::
                Init_int8 (Int.repr 122) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 112) :: Init_int8 (Int.repr 50) ::
                Init_int8 (Int.repr 58) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 108) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 117) :: Init_int8 (Int.repr 109) ::
                Init_int8 (Int.repr 98) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 37) :: Init_int8 (Int.repr 100) ::
                Init_int8 (Int.repr 46) :: Init_int8 (Int.repr 10) ::
                Init_int8 (Int.repr 84) :: Init_int8 (Int.repr 104) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 98) :: Init_int8 (Int.repr 117) ::
                Init_int8 (Int.repr 103) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 98) ::
                Init_int8 (Int.repr 122) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 112) :: Init_int8 (Int.repr 50) ::
                Init_int8 (Int.repr 47) :: Init_int8 (Int.repr 108) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 98) ::
                Init_int8 (Int.repr 98) :: Init_int8 (Int.repr 122) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 112) ::
                Init_int8 (Int.repr 50) :: Init_int8 (Int.repr 44) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 37) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 46) ::
                Init_int8 (Int.repr 10) :: Init_int8 (Int.repr 80) ::
                Init_int8 (Int.repr 108) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 112) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 58) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 98) :: Init_int8 (Int.repr 122) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 112) ::
                Init_int8 (Int.repr 50) :: Init_int8 (Int.repr 45) ::
                Init_int8 (Int.repr 100) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 118) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 108) :: Init_int8 (Int.repr 64) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 117) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 99) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 119) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 46) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 103) ::
                Init_int8 (Int.repr 46) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 73) ::
                Init_int8 (Int.repr 102) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 104) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 104) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 112) ::
                Init_int8 (Int.repr 112) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 110) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 100) :: Init_int8 (Int.repr 10) ::
                Init_int8 (Int.repr 119) :: Init_int8 (Int.repr 104) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 121) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 117) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 119) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 117) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 103) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 109) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 112) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 103) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 109) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 119) ::
                Init_int8 (Int.repr 104) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 99) :: Init_int8 (Int.repr 104) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 117) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 108) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 98) :: Init_int8 (Int.repr 98) ::
                Init_int8 (Int.repr 122) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 112) :: Init_int8 (Int.repr 50) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 10) ::
                Init_int8 (Int.repr 99) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 109) :: Init_int8 (Int.repr 112) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 44) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 121) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 117) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 104) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 117) :: Init_int8 (Int.repr 108) ::
                Init_int8 (Int.repr 100) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 108) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 112) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 104) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 98) ::
                Init_int8 (Int.repr 117) :: Init_int8 (Int.repr 103) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 104) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 117) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 104) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 40) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 41) :: Init_int8 (Int.repr 10) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 102) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 104) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 112) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 103) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 109) :: Init_int8 (Int.repr 46) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 80) :: Init_int8 (Int.repr 108) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 109) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 107) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 102) :: Init_int8 (Int.repr 102) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 112) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 104) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 98) ::
                Init_int8 (Int.repr 117) :: Init_int8 (Int.repr 103) ::
                Init_int8 (Int.repr 59) :: Init_int8 (Int.repr 10) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 109) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 108) :: Init_int8 (Int.repr 121) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 110) :: Init_int8 (Int.repr 100) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 99) :: Init_int8 (Int.repr 99) ::
                Init_int8 (Int.repr 117) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 98) :: Init_int8 (Int.repr 117) ::
                Init_int8 (Int.repr 103) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 112) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 118) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 117) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 108) ::
                Init_int8 (Int.repr 108) :: Init_int8 (Int.repr 121) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 108) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 100) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 104) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 103) ::
                Init_int8 (Int.repr 104) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 10) ::
                Init_int8 (Int.repr 113) :: Init_int8 (Int.repr 117) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 108) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 121) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 102) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 119) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 46) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 84) ::
                Init_int8 (Int.repr 104) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 110) :: Init_int8 (Int.repr 107) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 46) ::
                Init_int8 (Int.repr 10) :: Init_int8 (Int.repr 10) ::
                Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_2 := {|
  gvar_info := (tarray tschar 1057);
  gvar_init := (Init_int8 (Int.repr 10) :: Init_int8 (Int.repr 42) ::
                Init_int8 (Int.repr 42) :: Init_int8 (Int.repr 42) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 65) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 112) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 99) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 108) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 98) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 117) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 108) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 117) :: Init_int8 (Int.repr 109) ::
                Init_int8 (Int.repr 98) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 49) :: Init_int8 (Int.repr 48) ::
                Init_int8 (Int.repr 48) :: Init_int8 (Int.repr 55) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 42) ::
                Init_int8 (Int.repr 42) :: Init_int8 (Int.repr 42) ::
                Init_int8 (Int.repr 10) :: Init_int8 (Int.repr 10) ::
                Init_int8 (Int.repr 69) :: Init_int8 (Int.repr 120) ::
                Init_int8 (Int.repr 112) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 99) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 117) :: Init_int8 (Int.repr 103) ::
                Init_int8 (Int.repr 103) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 104) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 99) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 109) ::
                Init_int8 (Int.repr 109) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 110) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 99) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 117) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 102) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 46) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 46) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 49) :: Init_int8 (Int.repr 48) ::
                Init_int8 (Int.repr 48) :: Init_int8 (Int.repr 55) ::
                Init_int8 (Int.repr 10) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 117) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 108) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 98) ::
                Init_int8 (Int.repr 108) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 109) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 109) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 121) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 104) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 104) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 100) :: Init_int8 (Int.repr 119) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 46) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 84) :: Init_int8 (Int.repr 104) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 49) :: Init_int8 (Int.repr 48) ::
                Init_int8 (Int.repr 48) :: Init_int8 (Int.repr 55) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 10) :: Init_int8 (Int.repr 106) ::
                Init_int8 (Int.repr 117) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 104) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 112) :: Init_int8 (Int.repr 112) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 99) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 45) :: Init_int8 (Int.repr 99) ::
                Init_int8 (Int.repr 104) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 99) :: Init_int8 (Int.repr 107) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 104) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 117) :: Init_int8 (Int.repr 108) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 102) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 104) :: Init_int8 (Int.repr 117) ::
                Init_int8 (Int.repr 103) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 117) :: Init_int8 (Int.repr 109) ::
                Init_int8 (Int.repr 98) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 102) :: Init_int8 (Int.repr 10) ::
                Init_int8 (Int.repr 109) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 109) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 121) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 100) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 47) :: Init_int8 (Int.repr 119) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 44) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 110) :: Init_int8 (Int.repr 100) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 99) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 40) ::
                Init_int8 (Int.repr 117) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 110) :: Init_int8 (Int.repr 100) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 100) ::
                Init_int8 (Int.repr 108) :: Init_int8 (Int.repr 121) ::
                Init_int8 (Int.repr 41) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 10) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 102) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 121) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 117) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 109) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 109) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 121) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 121) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 109) ::
                Init_int8 (Int.repr 46) :: Init_int8 (Int.repr 10) ::
                Init_int8 (Int.repr 10) :: Init_int8 (Int.repr 73) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 117) :: Init_int8 (Int.repr 103) ::
                Init_int8 (Int.repr 103) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 104) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 102) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 108) ::
                Init_int8 (Int.repr 108) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 119) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 110) :: Init_int8 (Int.repr 103) ::
                Init_int8 (Int.repr 58) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 121) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 99) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 109) :: Init_int8 (Int.repr 112) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 103) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 104) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 102) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 108) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 103) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 44) :: Init_int8 (Int.repr 10) ::
                Init_int8 (Int.repr 112) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 98) ::
                Init_int8 (Int.repr 108) :: Init_int8 (Int.repr 121) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 109) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 103) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 112) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 103) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 110) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 100) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 108) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 119) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 104) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 104) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 45) :: Init_int8 (Int.repr 118) ::
                Init_int8 (Int.repr 118) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 102) :: Init_int8 (Int.repr 108) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 103) ::
                Init_int8 (Int.repr 46) :: Init_int8 (Int.repr 10) ::
                Init_int8 (Int.repr 10) :: Init_int8 (Int.repr 42) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 73) ::
                Init_int8 (Int.repr 102) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 104) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 99) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 110) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 98) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 112) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 100) ::
                Init_int8 (Int.repr 117) :: Init_int8 (Int.repr 99) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 100) ::
                Init_int8 (Int.repr 44) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 100) :: Init_int8 (Int.repr 47) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 104) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 112) ::
                Init_int8 (Int.repr 112) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 110) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 100) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 102) :: Init_int8 (Int.repr 102) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 10) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 112) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 110) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 99) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 109) :: Init_int8 (Int.repr 112) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 110) :: Init_int8 (Int.repr 44) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 121) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 117) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 109) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 121) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 104) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 118) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 102) :: Init_int8 (Int.repr 108) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 107) ::
                Init_int8 (Int.repr 121) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 109) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 109) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 121) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 121) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 109) :: Init_int8 (Int.repr 46) ::
                Init_int8 (Int.repr 10) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 84) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 121) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 109) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 109) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 121) :: Init_int8 (Int.repr 45) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 112) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 103) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 109) ::
                Init_int8 (Int.repr 46) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 73) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 104) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 118) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 117) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 100) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 77) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 109) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 56) :: Init_int8 (Int.repr 54) ::
                Init_int8 (Int.repr 10) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 40) ::
                Init_int8 (Int.repr 119) :: Init_int8 (Int.repr 119) ::
                Init_int8 (Int.repr 119) :: Init_int8 (Int.repr 46) ::
                Init_int8 (Int.repr 109) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 109) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 56) ::
                Init_int8 (Int.repr 54) :: Init_int8 (Int.repr 46) ::
                Init_int8 (Int.repr 99) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 109) :: Init_int8 (Int.repr 41) ::
                Init_int8 (Int.repr 46) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 65) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 104) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 109) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 102) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 119) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 103) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 102) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 40) ::
                Init_int8 (Int.repr 71) :: Init_int8 (Int.repr 80) ::
                Init_int8 (Int.repr 76) :: Init_int8 (Int.repr 100) ::
                Init_int8 (Int.repr 41) :: Init_int8 (Int.repr 46) ::
                Init_int8 (Int.repr 10) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 77) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 109) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 56) :: Init_int8 (Int.repr 54) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 109) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 109) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 121) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 109) :: Init_int8 (Int.repr 117) ::
                Init_int8 (Int.repr 99) :: Init_int8 (Int.repr 104) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 109) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 104) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 117) ::
                Init_int8 (Int.repr 103) :: Init_int8 (Int.repr 108) ::
                Init_int8 (Int.repr 121) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 104) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 121) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 117) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 66) :: Init_int8 (Int.repr 73) ::
                Init_int8 (Int.repr 79) :: Init_int8 (Int.repr 83) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 10) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 112) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 119) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 45) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 44) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 110) :: Init_int8 (Int.repr 100) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 109) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 121) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 102) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 100) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 102) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 108) ::
                Init_int8 (Int.repr 117) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 104) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 104) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 66) :: Init_int8 (Int.repr 73) ::
                Init_int8 (Int.repr 79) :: Init_int8 (Int.repr 83) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 100) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 39) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 46) :: Init_int8 (Int.repr 10) ::
                Init_int8 (Int.repr 10) :: Init_int8 (Int.repr 42) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 73) ::
                Init_int8 (Int.repr 102) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 104) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 99) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 110) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 98) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 112) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 98) :: Init_int8 (Int.repr 108) ::
                Init_int8 (Int.repr 121) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 112) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 100) ::
                Init_int8 (Int.repr 117) :: Init_int8 (Int.repr 99) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 100) ::
                Init_int8 (Int.repr 44) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 104) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 98) :: Init_int8 (Int.repr 117) ::
                Init_int8 (Int.repr 103) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 10) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 98) ::
                Init_int8 (Int.repr 122) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 112) :: Init_int8 (Int.repr 50) ::
                Init_int8 (Int.repr 44) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 100) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 73) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 119) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 117) :: Init_int8 (Int.repr 108) ::
                Init_int8 (Int.repr 100) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 118) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 114) :: Init_int8 (Int.repr 121) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 109) ::
                Init_int8 (Int.repr 117) :: Init_int8 (Int.repr 99) ::
                Init_int8 (Int.repr 104) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 108) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 107) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 104) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 98) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 117) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 46) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 80) :: Init_int8 (Int.repr 108) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 10) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 108) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 109) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 107) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 119) ::
                Init_int8 (Int.repr 44) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 100) :: Init_int8 (Int.repr 44) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 100) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 97) :: Init_int8 (Int.repr 108) ::
                Init_int8 (Int.repr 108) :: Init_int8 (Int.repr 121) ::
                Init_int8 (Int.repr 44) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 115) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 118) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 99) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 112) ::
                Init_int8 (Int.repr 121) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 102) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 104) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 102) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 108) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 99) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 117) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 110) ::
                Init_int8 (Int.repr 103) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 104) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 10) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 112) :: Init_int8 (Int.repr 114) ::
                Init_int8 (Int.repr 111) :: Init_int8 (Int.repr 98) ::
                Init_int8 (Int.repr 108) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 109) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 45) :: Init_int8 (Int.repr 45) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 119) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 104) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 117) :: Init_int8 (Int.repr 116) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 119) ::
                Init_int8 (Int.repr 104) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 99) :: Init_int8 (Int.repr 104) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 73) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 119) ::
                Init_int8 (Int.repr 105) :: Init_int8 (Int.repr 108) ::
                Init_int8 (Int.repr 108) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 98) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 117) ::
                Init_int8 (Int.repr 110) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 98) :: Init_int8 (Int.repr 108) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 32) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 111) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 110) :: Init_int8 (Int.repr 118) ::
                Init_int8 (Int.repr 101) :: Init_int8 (Int.repr 115) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 103) :: Init_int8 (Int.repr 97) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 101) ::
                Init_int8 (Int.repr 32) :: Init_int8 (Int.repr 105) ::
                Init_int8 (Int.repr 116) :: Init_int8 (Int.repr 46) ::
                Init_int8 (Int.repr 10) :: Init_int8 (Int.repr 10) ::
                Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_12 := {|
  gvar_info := (tarray tschar 13);
  gvar_init := (Init_int8 (Int.repr 67) :: Init_int8 (Int.repr 79) ::
                Init_int8 (Int.repr 78) :: Init_int8 (Int.repr 70) ::
                Init_int8 (Int.repr 73) :: Init_int8 (Int.repr 71) ::
                Init_int8 (Int.repr 95) :: Init_int8 (Int.repr 69) ::
                Init_int8 (Int.repr 82) :: Init_int8 (Int.repr 82) ::
                Init_int8 (Int.repr 79) :: Init_int8 (Int.repr 82) ::
                Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_19 := {|
  gvar_info := (tarray tschar 12);
  gvar_init := (Init_int8 (Int.repr 80) :: Init_int8 (Int.repr 65) ::
                Init_int8 (Int.repr 82) :: Init_int8 (Int.repr 65) ::
                Init_int8 (Int.repr 77) :: Init_int8 (Int.repr 95) ::
                Init_int8 (Int.repr 69) :: Init_int8 (Int.repr 82) ::
                Init_int8 (Int.repr 82) :: Init_int8 (Int.repr 79) ::
                Init_int8 (Int.repr 82) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_13 := {|
  gvar_info := (tarray tschar 13);
  gvar_init := (Init_int8 (Int.repr 79) :: Init_int8 (Int.repr 85) ::
                Init_int8 (Int.repr 84) :: Init_int8 (Int.repr 66) ::
                Init_int8 (Int.repr 85) :: Init_int8 (Int.repr 70) ::
                Init_int8 (Int.repr 70) :: Init_int8 (Int.repr 95) ::
                Init_int8 (Int.repr 70) :: Init_int8 (Int.repr 85) ::
                Init_int8 (Int.repr 76) :: Init_int8 (Int.repr 76) ::
                Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_14 := {|
  gvar_info := (tarray tschar 15);
  gvar_init := (Init_int8 (Int.repr 85) :: Init_int8 (Int.repr 78) ::
                Init_int8 (Int.repr 69) :: Init_int8 (Int.repr 88) ::
                Init_int8 (Int.repr 80) :: Init_int8 (Int.repr 69) ::
                Init_int8 (Int.repr 67) :: Init_int8 (Int.repr 84) ::
                Init_int8 (Int.repr 69) :: Init_int8 (Int.repr 68) ::
                Init_int8 (Int.repr 95) :: Init_int8 (Int.repr 69) ::
                Init_int8 (Int.repr 79) :: Init_int8 (Int.repr 70) ::
                Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_8 := {|
  gvar_info := (tarray tschar 2);
  gvar_init := (Init_int8 (Int.repr 119) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_10 := {|
  gvar_info := (tarray tschar 1);
  gvar_init := (Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_16 := {|
  gvar_info := (tarray tschar 17);
  gvar_init := (Init_int8 (Int.repr 68) :: Init_int8 (Int.repr 65) ::
                Init_int8 (Int.repr 84) :: Init_int8 (Int.repr 65) ::
                Init_int8 (Int.repr 95) :: Init_int8 (Int.repr 69) ::
                Init_int8 (Int.repr 82) :: Init_int8 (Int.repr 82) ::
                Init_int8 (Int.repr 79) :: Init_int8 (Int.repr 82) ::
                Init_int8 (Int.repr 95) :: Init_int8 (Int.repr 77) ::
                Init_int8 (Int.repr 65) :: Init_int8 (Int.repr 71) ::
                Init_int8 (Int.repr 73) :: Init_int8 (Int.repr 67) ::
                Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v_stdin := {|
  gvar_info := (tptr (Tstruct __IO_FILE noattr));
  gvar_init := nil;
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_stdout := {|
  gvar_info := (tptr (Tstruct __IO_FILE noattr));
  gvar_init := nil;
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_stderr := {|
  gvar_info := (tptr (Tstruct __IO_FILE noattr));
  gvar_init := nil;
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_BZ2_rNums := {|
  gvar_info := (tarray tint 512);
  gvar_init := nil;
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition v_BZ2_crc32Table := {|
  gvar_info := (tarray tuint 256);
  gvar_init := nil;
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition f_BZ2_bz__AssertH__fail := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_errcode, tint) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, (tptr tschar)) ::
               (_t'3, (tptr (Tstruct __IO_FILE noattr))) ::
               (_t'2, (tptr (Tstruct __IO_FILE noattr))) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Scall (Some _t'1)
      (Evar _BZ2_bzlibVersion (Tfunction nil (tptr tschar) cc_default)) nil)
    (Ssequence
      (Sset _t'3 (Evar _stderr (tptr (Tstruct __IO_FILE noattr))))
      (Scall None
        (Evar _fprintf (Tfunction
                         ((tptr (Tstruct __IO_FILE noattr)) ::
                          (tptr tschar) :: nil) tint
                         {|cc_vararg:=(Some 2); cc_unproto:=false; cc_structret:=false|}))
        ((Etempvar _t'3 (tptr (Tstruct __IO_FILE noattr))) ::
         (Evar ___stringlit_1 (tarray tschar 413)) ::
         (Etempvar _errcode tint) :: (Etempvar _t'1 (tptr tschar)) :: nil))))
  (Ssequence
    (Sifthenelse (Ebinop Oeq (Etempvar _errcode tint)
                   (Econst_int (Int.repr 1007) tint) tint)
      (Ssequence
        (Sset _t'2 (Evar _stderr (tptr (Tstruct __IO_FILE noattr))))
        (Scall None
          (Evar _fprintf (Tfunction
                           ((tptr (Tstruct __IO_FILE noattr)) ::
                            (tptr tschar) :: nil) tint
                           {|cc_vararg:=(Some 2); cc_unproto:=false; cc_structret:=false|}))
          ((Etempvar _t'2 (tptr (Tstruct __IO_FILE noattr))) ::
           (Evar ___stringlit_2 (tarray tschar 1057)) :: nil)))
      Sskip)
    (Scall None (Evar _exit (Tfunction (tint :: nil) tvoid cc_default))
      ((Econst_int (Int.repr 3) tint) :: nil))))
|}.

Definition f_bz_config_ok := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := nil;
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Ssequence
  (Sifthenelse (Ebinop One (Esizeof tint tulong)
                 (Econst_int (Int.repr 4) tint) tint)
    (Sreturn (Some (Econst_int (Int.repr 0) tint)))
    Sskip)
  (Ssequence
    (Sifthenelse (Ebinop One (Esizeof tshort tulong)
                   (Econst_int (Int.repr 2) tint) tint)
      (Sreturn (Some (Econst_int (Int.repr 0) tint)))
      Sskip)
    (Ssequence
      (Sifthenelse (Ebinop One (Esizeof tschar tulong)
                     (Econst_int (Int.repr 1) tint) tint)
        (Sreturn (Some (Econst_int (Int.repr 0) tint)))
        Sskip)
      (Sreturn (Some (Econst_int (Int.repr 1) tint))))))
|}.

Definition f_default_bzalloc := {|
  fn_return := (tptr tvoid);
  fn_callconv := cc_default;
  fn_params := ((_opaque, (tptr tvoid)) :: (_items, tint) :: (_size, tint) ::
                nil);
  fn_vars := nil;
  fn_temps := ((_v, (tptr tvoid)) :: (_t'1, (tptr tvoid)) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Scall (Some _t'1)
      (Evar _malloc (Tfunction (tulong :: nil) (tptr tvoid) cc_default))
      ((Ebinop Omul (Etempvar _items tint) (Etempvar _size tint) tint) ::
       nil))
    (Sset _v (Etempvar _t'1 (tptr tvoid))))
  (Sreturn (Some (Etempvar _v (tptr tvoid)))))
|}.

Definition f_default_bzfree := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_opaque, (tptr tvoid)) :: (_addr, (tptr tvoid)) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sifthenelse (Ebinop One (Etempvar _addr (tptr tvoid))
               (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
  (Scall None (Evar _free (Tfunction ((tptr tvoid) :: nil) tvoid cc_default))
    ((Etempvar _addr (tptr tvoid)) :: nil))
  Sskip)
|}.

Definition f_prepare_new_block := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_s, (tptr (Tstruct __1293 noattr))) :: nil);
  fn_vars := nil;
  fn_temps := ((_i, tint) :: (_t'1, tint) :: nil);
  fn_body :=
(Ssequence
  (Sassign
    (Efield
      (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
        (Tstruct __1293 noattr)) _nblock tint)
    (Econst_int (Int.repr 0) tint))
  (Ssequence
    (Sassign
      (Efield
        (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
          (Tstruct __1293 noattr)) _numZ tint)
      (Econst_int (Int.repr 0) tint))
    (Ssequence
      (Sassign
        (Efield
          (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
            (Tstruct __1293 noattr)) _state_out_pos tint)
        (Econst_int (Int.repr 0) tint))
      (Ssequence
        (Sassign
          (Efield
            (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
              (Tstruct __1293 noattr)) _blockCRC tuint)
          (Econst_long (Int64.repr 4294967295) tlong))
        (Ssequence
          (Ssequence
            (Sset _i (Econst_int (Int.repr 0) tint))
            (Sloop
              (Ssequence
                (Sifthenelse (Ebinop Olt (Etempvar _i tint)
                               (Econst_int (Int.repr 256) tint) tint)
                  Sskip
                  Sbreak)
                (Sassign
                  (Ederef
                    (Ebinop Oadd
                      (Efield
                        (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                          (Tstruct __1293 noattr)) _inUse
                        (tarray tuchar 256)) (Etempvar _i tint)
                      (tptr tuchar)) tuchar)
                  (Ecast (Econst_int (Int.repr 0) tint) tuchar)))
              (Sset _i
                (Ebinop Oadd (Etempvar _i tint)
                  (Econst_int (Int.repr 1) tint) tint))))
          (Ssequence
            (Sset _t'1
              (Efield
                (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                  (Tstruct __1293 noattr)) _blockNo tint))
            (Sassign
              (Efield
                (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                  (Tstruct __1293 noattr)) _blockNo tint)
              (Ebinop Oadd (Etempvar _t'1 tint)
                (Econst_int (Int.repr 1) tint) tint))))))))
|}.

Definition f_init_RL := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_s, (tptr (Tstruct __1293 noattr))) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Ssequence
  (Sassign
    (Efield
      (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
        (Tstruct __1293 noattr)) _state_in_ch tuint)
    (Econst_int (Int.repr 256) tint))
  (Sassign
    (Efield
      (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
        (Tstruct __1293 noattr)) _state_in_len tint)
    (Econst_int (Int.repr 0) tint)))
|}.

Definition f_isempty_RL := {|
  fn_return := tuchar;
  fn_callconv := cc_default;
  fn_params := ((_s, (tptr (Tstruct __1293 noattr))) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, tint) :: (_t'3, tint) :: (_t'2, tuint) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'2
      (Efield
        (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
          (Tstruct __1293 noattr)) _state_in_ch tuint))
    (Sifthenelse (Ebinop Olt (Etempvar _t'2 tuint)
                   (Econst_int (Int.repr 256) tint) tint)
      (Ssequence
        (Sset _t'3
          (Efield
            (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
              (Tstruct __1293 noattr)) _state_in_len tint))
        (Sset _t'1
          (Ecast
            (Ebinop Ogt (Etempvar _t'3 tint) (Econst_int (Int.repr 0) tint)
              tint) tbool)))
      (Sset _t'1 (Econst_int (Int.repr 0) tint))))
  (Sifthenelse (Etempvar _t'1 tint)
    (Sreturn (Some (Ecast (Econst_int (Int.repr 0) tint) tuchar)))
    (Sreturn (Some (Ecast (Econst_int (Int.repr 1) tint) tuchar)))))
|}.

Definition f_BZ2_bzCompressInit := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_strm, (tptr (Tstruct __1173 noattr))) ::
                (_blockSize100k, tint) :: (_verbosity, tint) ::
                (_workFactor, tint) :: nil);
  fn_vars := nil;
  fn_temps := ((_n, tint) :: (_s, (tptr (Tstruct __1293 noattr))) ::
               (_t'11, tint) :: (_t'10, tint) :: (_t'9, (tptr tvoid)) ::
               (_t'8, (tptr tvoid)) :: (_t'7, (tptr tvoid)) ::
               (_t'6, (tptr tvoid)) :: (_t'5, tint) :: (_t'4, tint) ::
               (_t'3, tint) :: (_t'2, tint) :: (_t'1, tint) ::
               (_t'41,
                (tptr (Tfunction ((tptr tvoid) :: tint :: tint :: nil)
                        (tptr tvoid) cc_default))) ::
               (_t'40,
                (tptr (Tfunction ((tptr tvoid) :: (tptr tvoid) :: nil) tvoid
                        cc_default))) :: (_t'39, (tptr tvoid)) ::
               (_t'38,
                (tptr (Tfunction ((tptr tvoid) :: tint :: tint :: nil)
                        (tptr tvoid) cc_default))) ::
               (_t'37, (tptr tvoid)) ::
               (_t'36,
                (tptr (Tfunction ((tptr tvoid) :: tint :: tint :: nil)
                        (tptr tvoid) cc_default))) ::
               (_t'35, (tptr tvoid)) ::
               (_t'34,
                (tptr (Tfunction ((tptr tvoid) :: tint :: tint :: nil)
                        (tptr tvoid) cc_default))) ::
               (_t'33, (tptr tvoid)) ::
               (_t'32,
                (tptr (Tfunction ((tptr tvoid) :: tint :: tint :: nil)
                        (tptr tvoid) cc_default))) ::
               (_t'31, (tptr tuint)) :: (_t'30, (tptr tuint)) ::
               (_t'29, (tptr tuint)) :: (_t'28, (tptr tuint)) ::
               (_t'27, (tptr tvoid)) ::
               (_t'26,
                (tptr (Tfunction ((tptr tvoid) :: (tptr tvoid) :: nil) tvoid
                        cc_default))) :: (_t'25, (tptr tuint)) ::
               (_t'24, (tptr tuint)) :: (_t'23, (tptr tvoid)) ::
               (_t'22,
                (tptr (Tfunction ((tptr tvoid) :: (tptr tvoid) :: nil) tvoid
                        cc_default))) :: (_t'21, (tptr tuint)) ::
               (_t'20, (tptr tuint)) :: (_t'19, (tptr tvoid)) ::
               (_t'18,
                (tptr (Tfunction ((tptr tvoid) :: (tptr tvoid) :: nil) tvoid
                        cc_default))) :: (_t'17, (tptr tuint)) ::
               (_t'16, (tptr tvoid)) ::
               (_t'15,
                (tptr (Tfunction ((tptr tvoid) :: (tptr tvoid) :: nil) tvoid
                        cc_default))) :: (_t'14, (tptr tuint)) ::
               (_t'13, (tptr tuint)) :: (_t'12, (tptr tuint)) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Scall (Some _t'1) (Evar _bz_config_ok (Tfunction nil tint cc_default))
      nil)
    (Sifthenelse (Eunop Onotbool (Etempvar _t'1 tint) tint)
      (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 9) tint) tint)))
      Sskip))
  (Ssequence
    (Ssequence
      (Ssequence
        (Ssequence
          (Ssequence
            (Sifthenelse (Ebinop Oeq
                           (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                           (Ecast (Econst_int (Int.repr 0) tint)
                             (tptr tvoid)) tint)
              (Sset _t'2 (Econst_int (Int.repr 1) tint))
              (Sset _t'2
                (Ecast
                  (Ebinop Olt (Etempvar _blockSize100k tint)
                    (Econst_int (Int.repr 1) tint) tint) tbool)))
            (Sifthenelse (Etempvar _t'2 tint)
              (Sset _t'3 (Econst_int (Int.repr 1) tint))
              (Sset _t'3
                (Ecast
                  (Ebinop Ogt (Etempvar _blockSize100k tint)
                    (Econst_int (Int.repr 9) tint) tint) tbool))))
          (Sifthenelse (Etempvar _t'3 tint)
            (Sset _t'4 (Econst_int (Int.repr 1) tint))
            (Sset _t'4
              (Ecast
                (Ebinop Olt (Etempvar _workFactor tint)
                  (Econst_int (Int.repr 0) tint) tint) tbool))))
        (Sifthenelse (Etempvar _t'4 tint)
          (Sset _t'5 (Econst_int (Int.repr 1) tint))
          (Sset _t'5
            (Ecast
              (Ebinop Ogt (Etempvar _workFactor tint)
                (Econst_int (Int.repr 250) tint) tint) tbool))))
      (Sifthenelse (Etempvar _t'5 tint)
        (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 2) tint) tint)))
        Sskip))
    (Ssequence
      (Sifthenelse (Ebinop Oeq (Etempvar _workFactor tint)
                     (Econst_int (Int.repr 0) tint) tint)
        (Sset _workFactor (Econst_int (Int.repr 30) tint))
        Sskip)
      (Ssequence
        (Ssequence
          (Sset _t'41
            (Efield
              (Ederef (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                (Tstruct __1173 noattr)) _bzalloc
              (tptr (Tfunction ((tptr tvoid) :: tint :: tint :: nil)
                      (tptr tvoid) cc_default))))
          (Sifthenelse (Ebinop Oeq
                         (Etempvar _t'41 (tptr (Tfunction
                                                 ((tptr tvoid) :: tint ::
                                                  tint :: nil) (tptr tvoid)
                                                 cc_default)))
                         (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                         tint)
            (Sassign
              (Efield
                (Ederef (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                  (Tstruct __1173 noattr)) _bzalloc
                (tptr (Tfunction ((tptr tvoid) :: tint :: tint :: nil)
                        (tptr tvoid) cc_default)))
              (Evar _default_bzalloc (Tfunction
                                       ((tptr tvoid) :: tint :: tint :: nil)
                                       (tptr tvoid) cc_default)))
            Sskip))
        (Ssequence
          (Ssequence
            (Sset _t'40
              (Efield
                (Ederef (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                  (Tstruct __1173 noattr)) _bzfree
                (tptr (Tfunction ((tptr tvoid) :: (tptr tvoid) :: nil) tvoid
                        cc_default))))
            (Sifthenelse (Ebinop Oeq
                           (Etempvar _t'40 (tptr (Tfunction
                                                   ((tptr tvoid) ::
                                                    (tptr tvoid) :: nil)
                                                   tvoid cc_default)))
                           (Ecast (Econst_int (Int.repr 0) tint)
                             (tptr tvoid)) tint)
              (Sassign
                (Efield
                  (Ederef (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                    (Tstruct __1173 noattr)) _bzfree
                  (tptr (Tfunction ((tptr tvoid) :: (tptr tvoid) :: nil)
                          tvoid cc_default)))
                (Evar _default_bzfree (Tfunction
                                        ((tptr tvoid) :: (tptr tvoid) :: nil)
                                        tvoid cc_default)))
              Sskip))
          (Ssequence
            (Ssequence
              (Ssequence
                (Sset _t'38
                  (Efield
                    (Ederef (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                      (Tstruct __1173 noattr)) _bzalloc
                    (tptr (Tfunction ((tptr tvoid) :: tint :: tint :: nil)
                            (tptr tvoid) cc_default))))
                (Ssequence
                  (Sset _t'39
                    (Efield
                      (Ederef (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                        (Tstruct __1173 noattr)) _opaque (tptr tvoid)))
                  (Scall (Some _t'6)
                    (Etempvar _t'38 (tptr (Tfunction
                                            ((tptr tvoid) :: tint :: tint ::
                                             nil) (tptr tvoid) cc_default)))
                    ((Etempvar _t'39 (tptr tvoid)) ::
                     (Esizeof (Tstruct __1293 noattr) tulong) ::
                     (Econst_int (Int.repr 1) tint) :: nil))))
              (Sset _s (Etempvar _t'6 (tptr tvoid))))
            (Ssequence
              (Sifthenelse (Ebinop Oeq
                             (Etempvar _s (tptr (Tstruct __1293 noattr)))
                             (Ecast (Econst_int (Int.repr 0) tint)
                               (tptr tvoid)) tint)
                (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 3) tint)
                                 tint)))
                Sskip)
              (Ssequence
                (Sassign
                  (Efield
                    (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                      (Tstruct __1293 noattr)) _strm
                    (tptr (Tstruct __1173 noattr)))
                  (Etempvar _strm (tptr (Tstruct __1173 noattr))))
                (Ssequence
                  (Sassign
                    (Efield
                      (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                        (Tstruct __1293 noattr)) _arr1 (tptr tuint))
                    (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
                  (Ssequence
                    (Sassign
                      (Efield
                        (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                          (Tstruct __1293 noattr)) _arr2 (tptr tuint))
                      (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
                    (Ssequence
                      (Sassign
                        (Efield
                          (Ederef
                            (Etempvar _s (tptr (Tstruct __1293 noattr)))
                            (Tstruct __1293 noattr)) _ftab (tptr tuint))
                        (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
                      (Ssequence
                        (Sset _n
                          (Ebinop Omul (Econst_int (Int.repr 100000) tint)
                            (Etempvar _blockSize100k tint) tint))
                        (Ssequence
                          (Ssequence
                            (Ssequence
                              (Sset _t'36
                                (Efield
                                  (Ederef
                                    (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                                    (Tstruct __1173 noattr)) _bzalloc
                                  (tptr (Tfunction
                                          ((tptr tvoid) :: tint :: tint ::
                                           nil) (tptr tvoid) cc_default))))
                              (Ssequence
                                (Sset _t'37
                                  (Efield
                                    (Ederef
                                      (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                                      (Tstruct __1173 noattr)) _opaque
                                    (tptr tvoid)))
                                (Scall (Some _t'7)
                                  (Etempvar _t'36 (tptr (Tfunction
                                                          ((tptr tvoid) ::
                                                           tint :: tint ::
                                                           nil) (tptr tvoid)
                                                          cc_default)))
                                  ((Etempvar _t'37 (tptr tvoid)) ::
                                   (Ebinop Omul (Etempvar _n tint)
                                     (Esizeof tuint tulong) tulong) ::
                                   (Econst_int (Int.repr 1) tint) :: nil))))
                            (Sassign
                              (Efield
                                (Ederef
                                  (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                  (Tstruct __1293 noattr)) _arr1
                                (tptr tuint)) (Etempvar _t'7 (tptr tvoid))))
                          (Ssequence
                            (Ssequence
                              (Ssequence
                                (Sset _t'34
                                  (Efield
                                    (Ederef
                                      (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                                      (Tstruct __1173 noattr)) _bzalloc
                                    (tptr (Tfunction
                                            ((tptr tvoid) :: tint :: tint ::
                                             nil) (tptr tvoid) cc_default))))
                                (Ssequence
                                  (Sset _t'35
                                    (Efield
                                      (Ederef
                                        (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                                        (Tstruct __1173 noattr)) _opaque
                                      (tptr tvoid)))
                                  (Scall (Some _t'8)
                                    (Etempvar _t'34 (tptr (Tfunction
                                                            ((tptr tvoid) ::
                                                             tint :: tint ::
                                                             nil)
                                                            (tptr tvoid)
                                                            cc_default)))
                                    ((Etempvar _t'35 (tptr tvoid)) ::
                                     (Ebinop Omul
                                       (Ebinop Oadd (Etempvar _n tint)
                                         (Ebinop Oadd
                                           (Ebinop Oadd
                                             (Ebinop Oadd
                                               (Econst_int (Int.repr 2) tint)
                                               (Econst_int (Int.repr 12) tint)
                                               tint)
                                             (Econst_int (Int.repr 18) tint)
                                             tint)
                                           (Econst_int (Int.repr 2) tint)
                                           tint) tint) (Esizeof tuint tulong)
                                       tulong) ::
                                     (Econst_int (Int.repr 1) tint) :: nil))))
                              (Sassign
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                    (Tstruct __1293 noattr)) _arr2
                                  (tptr tuint)) (Etempvar _t'8 (tptr tvoid))))
                            (Ssequence
                              (Ssequence
                                (Ssequence
                                  (Sset _t'32
                                    (Efield
                                      (Ederef
                                        (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                                        (Tstruct __1173 noattr)) _bzalloc
                                      (tptr (Tfunction
                                              ((tptr tvoid) :: tint ::
                                               tint :: nil) (tptr tvoid)
                                              cc_default))))
                                  (Ssequence
                                    (Sset _t'33
                                      (Efield
                                        (Ederef
                                          (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                                          (Tstruct __1173 noattr)) _opaque
                                        (tptr tvoid)))
                                    (Scall (Some _t'9)
                                      (Etempvar _t'32 (tptr (Tfunction
                                                              ((tptr tvoid) ::
                                                               tint ::
                                                               tint :: nil)
                                                              (tptr tvoid)
                                                              cc_default)))
                                      ((Etempvar _t'33 (tptr tvoid)) ::
                                       (Ebinop Omul
                                         (Econst_int (Int.repr 65537) tint)
                                         (Esizeof tuint tulong) tulong) ::
                                       (Econst_int (Int.repr 1) tint) :: nil))))
                                (Sassign
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                      (Tstruct __1293 noattr)) _ftab
                                    (tptr tuint))
                                  (Etempvar _t'9 (tptr tvoid))))
                              (Ssequence
                                (Ssequence
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'30
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                            (Tstruct __1293 noattr)) _arr1
                                          (tptr tuint)))
                                      (Sifthenelse (Ebinop Oeq
                                                     (Etempvar _t'30 (tptr tuint))
                                                     (Ecast
                                                       (Econst_int (Int.repr 0) tint)
                                                       (tptr tvoid)) tint)
                                        (Sset _t'10
                                          (Econst_int (Int.repr 1) tint))
                                        (Ssequence
                                          (Sset _t'31
                                            (Efield
                                              (Ederef
                                                (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                                (Tstruct __1293 noattr))
                                              _arr2 (tptr tuint)))
                                          (Sset _t'10
                                            (Ecast
                                              (Ebinop Oeq
                                                (Etempvar _t'31 (tptr tuint))
                                                (Ecast
                                                  (Econst_int (Int.repr 0) tint)
                                                  (tptr tvoid)) tint) tbool)))))
                                    (Sifthenelse (Etempvar _t'10 tint)
                                      (Sset _t'11
                                        (Econst_int (Int.repr 1) tint))
                                      (Ssequence
                                        (Sset _t'29
                                          (Efield
                                            (Ederef
                                              (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                              (Tstruct __1293 noattr)) _ftab
                                            (tptr tuint)))
                                        (Sset _t'11
                                          (Ecast
                                            (Ebinop Oeq
                                              (Etempvar _t'29 (tptr tuint))
                                              (Ecast
                                                (Econst_int (Int.repr 0) tint)
                                                (tptr tvoid)) tint) tbool)))))
                                  (Sifthenelse (Etempvar _t'11 tint)
                                    (Ssequence
                                      (Ssequence
                                        (Sset _t'25
                                          (Efield
                                            (Ederef
                                              (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                              (Tstruct __1293 noattr)) _arr1
                                            (tptr tuint)))
                                        (Sifthenelse (Ebinop One
                                                       (Etempvar _t'25 (tptr tuint))
                                                       (Ecast
                                                         (Econst_int (Int.repr 0) tint)
                                                         (tptr tvoid)) tint)
                                          (Ssequence
                                            (Sset _t'26
                                              (Efield
                                                (Ederef
                                                  (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                                                  (Tstruct __1173 noattr))
                                                _bzfree
                                                (tptr (Tfunction
                                                        ((tptr tvoid) ::
                                                         (tptr tvoid) :: nil)
                                                        tvoid cc_default))))
                                            (Ssequence
                                              (Sset _t'27
                                                (Efield
                                                  (Ederef
                                                    (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                                                    (Tstruct __1173 noattr))
                                                  _opaque (tptr tvoid)))
                                              (Ssequence
                                                (Sset _t'28
                                                  (Efield
                                                    (Ederef
                                                      (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                                      (Tstruct __1293 noattr))
                                                    _arr1 (tptr tuint)))
                                                (Scall None
                                                  (Etempvar _t'26 (tptr 
                                                  (Tfunction
                                                    ((tptr tvoid) ::
                                                     (tptr tvoid) :: nil)
                                                    tvoid cc_default)))
                                                  ((Etempvar _t'27 (tptr tvoid)) ::
                                                   (Etempvar _t'28 (tptr tuint)) ::
                                                   nil)))))
                                          Sskip))
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'21
                                            (Efield
                                              (Ederef
                                                (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                                (Tstruct __1293 noattr))
                                              _arr2 (tptr tuint)))
                                          (Sifthenelse (Ebinop One
                                                         (Etempvar _t'21 (tptr tuint))
                                                         (Ecast
                                                           (Econst_int (Int.repr 0) tint)
                                                           (tptr tvoid))
                                                         tint)
                                            (Ssequence
                                              (Sset _t'22
                                                (Efield
                                                  (Ederef
                                                    (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                                                    (Tstruct __1173 noattr))
                                                  _bzfree
                                                  (tptr (Tfunction
                                                          ((tptr tvoid) ::
                                                           (tptr tvoid) ::
                                                           nil) tvoid
                                                          cc_default))))
                                              (Ssequence
                                                (Sset _t'23
                                                  (Efield
                                                    (Ederef
                                                      (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                                                      (Tstruct __1173 noattr))
                                                    _opaque (tptr tvoid)))
                                                (Ssequence
                                                  (Sset _t'24
                                                    (Efield
                                                      (Ederef
                                                        (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                                        (Tstruct __1293 noattr))
                                                      _arr2 (tptr tuint)))
                                                  (Scall None
                                                    (Etempvar _t'22 (tptr 
                                                    (Tfunction
                                                      ((tptr tvoid) ::
                                                       (tptr tvoid) :: nil)
                                                      tvoid cc_default)))
                                                    ((Etempvar _t'23 (tptr tvoid)) ::
                                                     (Etempvar _t'24 (tptr tuint)) ::
                                                     nil)))))
                                            Sskip))
                                        (Ssequence
                                          (Ssequence
                                            (Sset _t'17
                                              (Efield
                                                (Ederef
                                                  (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                                  (Tstruct __1293 noattr))
                                                _ftab (tptr tuint)))
                                            (Sifthenelse (Ebinop One
                                                           (Etempvar _t'17 (tptr tuint))
                                                           (Ecast
                                                             (Econst_int (Int.repr 0) tint)
                                                             (tptr tvoid))
                                                           tint)
                                              (Ssequence
                                                (Sset _t'18
                                                  (Efield
                                                    (Ederef
                                                      (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                                                      (Tstruct __1173 noattr))
                                                    _bzfree
                                                    (tptr (Tfunction
                                                            ((tptr tvoid) ::
                                                             (tptr tvoid) ::
                                                             nil) tvoid
                                                            cc_default))))
                                                (Ssequence
                                                  (Sset _t'19
                                                    (Efield
                                                      (Ederef
                                                        (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                                                        (Tstruct __1173 noattr))
                                                      _opaque (tptr tvoid)))
                                                  (Ssequence
                                                    (Sset _t'20
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                                          (Tstruct __1293 noattr))
                                                        _ftab (tptr tuint)))
                                                    (Scall None
                                                      (Etempvar _t'18 (tptr 
                                                      (Tfunction
                                                        ((tptr tvoid) ::
                                                         (tptr tvoid) :: nil)
                                                        tvoid cc_default)))
                                                      ((Etempvar _t'19 (tptr tvoid)) ::
                                                       (Etempvar _t'20 (tptr tuint)) ::
                                                       nil)))))
                                              Sskip))
                                          (Ssequence
                                            (Sifthenelse (Ebinop One
                                                           (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                                           (Ecast
                                                             (Econst_int (Int.repr 0) tint)
                                                             (tptr tvoid))
                                                           tint)
                                              (Ssequence
                                                (Sset _t'15
                                                  (Efield
                                                    (Ederef
                                                      (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                                                      (Tstruct __1173 noattr))
                                                    _bzfree
                                                    (tptr (Tfunction
                                                            ((tptr tvoid) ::
                                                             (tptr tvoid) ::
                                                             nil) tvoid
                                                            cc_default))))
                                                (Ssequence
                                                  (Sset _t'16
                                                    (Efield
                                                      (Ederef
                                                        (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                                                        (Tstruct __1173 noattr))
                                                      _opaque (tptr tvoid)))
                                                  (Scall None
                                                    (Etempvar _t'15 (tptr 
                                                    (Tfunction
                                                      ((tptr tvoid) ::
                                                       (tptr tvoid) :: nil)
                                                      tvoid cc_default)))
                                                    ((Etempvar _t'16 (tptr tvoid)) ::
                                                     (Etempvar _s (tptr (Tstruct __1293 noattr))) ::
                                                     nil))))
                                              Sskip)
                                            (Sreturn (Some (Eunop Oneg
                                                             (Econst_int (Int.repr 3) tint)
                                                             tint)))))))
                                    Sskip))
                                (Ssequence
                                  (Sassign
                                    (Efield
                                      (Ederef
                                        (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                        (Tstruct __1293 noattr)) _blockNo
                                      tint) (Econst_int (Int.repr 0) tint))
                                  (Ssequence
                                    (Sassign
                                      (Efield
                                        (Ederef
                                          (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                          (Tstruct __1293 noattr)) _state
                                        tint) (Econst_int (Int.repr 2) tint))
                                    (Ssequence
                                      (Sassign
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                            (Tstruct __1293 noattr)) _mode
                                          tint)
                                        (Econst_int (Int.repr 2) tint))
                                      (Ssequence
                                        (Sassign
                                          (Efield
                                            (Ederef
                                              (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                              (Tstruct __1293 noattr))
                                            _combinedCRC tuint)
                                          (Econst_int (Int.repr 0) tint))
                                        (Ssequence
                                          (Sassign
                                            (Efield
                                              (Ederef
                                                (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                                (Tstruct __1293 noattr))
                                              _blockSize100k tint)
                                            (Etempvar _blockSize100k tint))
                                          (Ssequence
                                            (Sassign
                                              (Efield
                                                (Ederef
                                                  (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                                  (Tstruct __1293 noattr))
                                                _nblockMAX tint)
                                              (Ebinop Osub
                                                (Ebinop Omul
                                                  (Econst_int (Int.repr 100000) tint)
                                                  (Etempvar _blockSize100k tint)
                                                  tint)
                                                (Econst_int (Int.repr 19) tint)
                                                tint))
                                            (Ssequence
                                              (Sassign
                                                (Efield
                                                  (Ederef
                                                    (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                                    (Tstruct __1293 noattr))
                                                  _verbosity tint)
                                                (Etempvar _verbosity tint))
                                              (Ssequence
                                                (Sassign
                                                  (Efield
                                                    (Ederef
                                                      (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                                      (Tstruct __1293 noattr))
                                                    _workFactor tint)
                                                  (Etempvar _workFactor tint))
                                                (Ssequence
                                                  (Ssequence
                                                    (Sset _t'14
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                                          (Tstruct __1293 noattr))
                                                        _arr2 (tptr tuint)))
                                                    (Sassign
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                                          (Tstruct __1293 noattr))
                                                        _block (tptr tuchar))
                                                      (Ecast
                                                        (Etempvar _t'14 (tptr tuint))
                                                        (tptr tuchar))))
                                                  (Ssequence
                                                    (Ssequence
                                                      (Sset _t'13
                                                        (Efield
                                                          (Ederef
                                                            (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                                            (Tstruct __1293 noattr))
                                                          _arr1 (tptr tuint)))
                                                      (Sassign
                                                        (Efield
                                                          (Ederef
                                                            (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                                            (Tstruct __1293 noattr))
                                                          _mtfv
                                                          (tptr tushort))
                                                        (Ecast
                                                          (Etempvar _t'13 (tptr tuint))
                                                          (tptr tushort))))
                                                    (Ssequence
                                                      (Sassign
                                                        (Efield
                                                          (Ederef
                                                            (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                                            (Tstruct __1293 noattr))
                                                          _zbits
                                                          (tptr tuchar))
                                                        (Ecast
                                                          (Econst_int (Int.repr 0) tint)
                                                          (tptr tvoid)))
                                                      (Ssequence
                                                        (Ssequence
                                                          (Sset _t'12
                                                            (Efield
                                                              (Ederef
                                                                (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                                                (Tstruct __1293 noattr))
                                                              _arr1
                                                              (tptr tuint)))
                                                          (Sassign
                                                            (Efield
                                                              (Ederef
                                                                (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                                                (Tstruct __1293 noattr))
                                                              _ptr
                                                              (tptr tuint))
                                                            (Ecast
                                                              (Etempvar _t'12 (tptr tuint))
                                                              (tptr tuint))))
                                                        (Ssequence
                                                          (Sassign
                                                            (Efield
                                                              (Ederef
                                                                (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                                                                (Tstruct __1173 noattr))
                                                              _state
                                                              (tptr tvoid))
                                                            (Etempvar _s (tptr (Tstruct __1293 noattr))))
                                                          (Ssequence
                                                            (Sassign
                                                              (Efield
                                                                (Ederef
                                                                  (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                                                                  (Tstruct __1173 noattr))
                                                                _total_in_lo32
                                                                tuint)
                                                              (Econst_int (Int.repr 0) tint))
                                                            (Ssequence
                                                              (Sassign
                                                                (Efield
                                                                  (Ederef
                                                                    (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                                                                    (Tstruct __1173 noattr))
                                                                  _total_in_hi32
                                                                  tuint)
                                                                (Econst_int (Int.repr 0) tint))
                                                              (Ssequence
                                                                (Sassign
                                                                  (Efield
                                                                    (Ederef
                                                                    (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                                                                    (Tstruct __1173 noattr))
                                                                    _total_out_lo32
                                                                    tuint)
                                                                  (Econst_int (Int.repr 0) tint))
                                                                (Ssequence
                                                                  (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                                                                    (Tstruct __1173 noattr))
                                                                    _total_out_hi32
                                                                    tuint)
                                                                    (Econst_int (Int.repr 0) tint))
                                                                  (Ssequence
                                                                    (Scall None
                                                                    (Evar _init_RL 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct __1293 noattr)) ::
                                                                    nil)
                                                                    tvoid
                                                                    cc_default))
                                                                    ((Etempvar _s (tptr (Tstruct __1293 noattr))) ::
                                                                    nil))
                                                                    (Ssequence
                                                                    (Scall None
                                                                    (Evar _prepare_new_block 
                                                                    (Tfunction
                                                                    ((tptr (Tstruct __1293 noattr)) ::
                                                                    nil)
                                                                    tvoid
                                                                    cc_default))
                                                                    ((Etempvar _s (tptr (Tstruct __1293 noattr))) ::
                                                                    nil))
                                                                    (Sreturn (Some (Econst_int (Int.repr 0) tint))))))))))))))))))))))))))))))))))))))
|}.

Definition f_add_pair_to_block := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_s, (tptr (Tstruct __1293 noattr))) :: nil);
  fn_vars := nil;
  fn_temps := ((_i, tint) :: (_ch, tuchar) :: (_t'42, tuint) ::
               (_t'41, tint) :: (_t'40, tuint) :: (_t'39, tuint) ::
               (_t'38, tuint) :: (_t'37, tuint) :: (_t'36, tint) ::
               (_t'35, (tptr tuchar)) :: (_t'34, tint) :: (_t'33, tint) ::
               (_t'32, (tptr tuchar)) :: (_t'31, tint) :: (_t'30, tint) ::
               (_t'29, (tptr tuchar)) :: (_t'28, tint) :: (_t'27, tint) ::
               (_t'26, (tptr tuchar)) :: (_t'25, tint) :: (_t'24, tint) ::
               (_t'23, (tptr tuchar)) :: (_t'22, tint) :: (_t'21, tint) ::
               (_t'20, (tptr tuchar)) :: (_t'19, tint) :: (_t'18, tint) ::
               (_t'17, tint) :: (_t'16, (tptr tuchar)) :: (_t'15, tint) ::
               (_t'14, tint) :: (_t'13, (tptr tuchar)) :: (_t'12, tint) ::
               (_t'11, tint) :: (_t'10, (tptr tuchar)) :: (_t'9, tint) ::
               (_t'8, tint) :: (_t'7, (tptr tuchar)) :: (_t'6, tint) ::
               (_t'5, tint) :: (_t'4, tint) :: (_t'3, (tptr tuchar)) ::
               (_t'2, tint) :: (_t'1, tint) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'42
      (Efield
        (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
          (Tstruct __1293 noattr)) _state_in_ch tuint))
    (Sset _ch (Ecast (Ecast (Etempvar _t'42 tuint) tuchar) tuchar)))
  (Ssequence
    (Ssequence
      (Sset _i (Econst_int (Int.repr 0) tint))
      (Sloop
        (Ssequence
          (Ssequence
            (Sset _t'41
              (Efield
                (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                  (Tstruct __1293 noattr)) _state_in_len tint))
            (Sifthenelse (Ebinop Olt (Etempvar _i tint) (Etempvar _t'41 tint)
                           tint)
              Sskip
              Sbreak))
          (Ssequence
            (Sset _t'38
              (Efield
                (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                  (Tstruct __1293 noattr)) _blockCRC tuint))
            (Ssequence
              (Sset _t'39
                (Efield
                  (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                    (Tstruct __1293 noattr)) _blockCRC tuint))
              (Ssequence
                (Sset _t'40
                  (Ederef
                    (Ebinop Oadd (Evar _BZ2_crc32Table (tarray tuint 256))
                      (Ebinop Oxor
                        (Ebinop Oshr (Etempvar _t'39 tuint)
                          (Econst_int (Int.repr 24) tint) tuint)
                        (Ecast (Etempvar _ch tuchar) tuchar) tuint)
                      (tptr tuint)) tuint))
                (Sassign
                  (Efield
                    (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                      (Tstruct __1293 noattr)) _blockCRC tuint)
                  (Ebinop Oxor
                    (Ebinop Oshl (Etempvar _t'38 tuint)
                      (Econst_int (Int.repr 8) tint) tuint)
                    (Etempvar _t'40 tuint) tuint))))))
        (Sset _i
          (Ebinop Oadd (Etempvar _i tint) (Econst_int (Int.repr 1) tint)
            tint))))
    (Ssequence
      (Ssequence
        (Sset _t'37
          (Efield
            (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
              (Tstruct __1293 noattr)) _state_in_ch tuint))
        (Sassign
          (Ederef
            (Ebinop Oadd
              (Efield
                (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                  (Tstruct __1293 noattr)) _inUse (tarray tuchar 256))
              (Etempvar _t'37 tuint) (tptr tuchar)) tuchar)
          (Ecast (Econst_int (Int.repr 1) tint) tuchar)))
      (Ssequence
        (Sset _t'1
          (Efield
            (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
              (Tstruct __1293 noattr)) _state_in_len tint))
        (Sswitch (Etempvar _t'1 tint)
          (LScons (Some 1)
            (Ssequence
              (Ssequence
                (Sset _t'35
                  (Efield
                    (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                      (Tstruct __1293 noattr)) _block (tptr tuchar)))
                (Ssequence
                  (Sset _t'36
                    (Efield
                      (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                        (Tstruct __1293 noattr)) _nblock tint))
                  (Sassign
                    (Ederef
                      (Ebinop Oadd (Etempvar _t'35 (tptr tuchar))
                        (Etempvar _t'36 tint) (tptr tuchar)) tuchar)
                    (Ecast (Etempvar _ch tuchar) tuchar))))
              (Ssequence
                (Ssequence
                  (Sset _t'34
                    (Efield
                      (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                        (Tstruct __1293 noattr)) _nblock tint))
                  (Sassign
                    (Efield
                      (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                        (Tstruct __1293 noattr)) _nblock tint)
                    (Ebinop Oadd (Etempvar _t'34 tint)
                      (Econst_int (Int.repr 1) tint) tint)))
                Sbreak))
            (LScons (Some 2)
              (Ssequence
                (Ssequence
                  (Sset _t'32
                    (Efield
                      (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                        (Tstruct __1293 noattr)) _block (tptr tuchar)))
                  (Ssequence
                    (Sset _t'33
                      (Efield
                        (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                          (Tstruct __1293 noattr)) _nblock tint))
                    (Sassign
                      (Ederef
                        (Ebinop Oadd (Etempvar _t'32 (tptr tuchar))
                          (Etempvar _t'33 tint) (tptr tuchar)) tuchar)
                      (Ecast (Etempvar _ch tuchar) tuchar))))
                (Ssequence
                  (Ssequence
                    (Sset _t'31
                      (Efield
                        (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                          (Tstruct __1293 noattr)) _nblock tint))
                    (Sassign
                      (Efield
                        (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                          (Tstruct __1293 noattr)) _nblock tint)
                      (Ebinop Oadd (Etempvar _t'31 tint)
                        (Econst_int (Int.repr 1) tint) tint)))
                  (Ssequence
                    (Ssequence
                      (Sset _t'29
                        (Efield
                          (Ederef
                            (Etempvar _s (tptr (Tstruct __1293 noattr)))
                            (Tstruct __1293 noattr)) _block (tptr tuchar)))
                      (Ssequence
                        (Sset _t'30
                          (Efield
                            (Ederef
                              (Etempvar _s (tptr (Tstruct __1293 noattr)))
                              (Tstruct __1293 noattr)) _nblock tint))
                        (Sassign
                          (Ederef
                            (Ebinop Oadd (Etempvar _t'29 (tptr tuchar))
                              (Etempvar _t'30 tint) (tptr tuchar)) tuchar)
                          (Ecast (Etempvar _ch tuchar) tuchar))))
                    (Ssequence
                      (Ssequence
                        (Sset _t'28
                          (Efield
                            (Ederef
                              (Etempvar _s (tptr (Tstruct __1293 noattr)))
                              (Tstruct __1293 noattr)) _nblock tint))
                        (Sassign
                          (Efield
                            (Ederef
                              (Etempvar _s (tptr (Tstruct __1293 noattr)))
                              (Tstruct __1293 noattr)) _nblock tint)
                          (Ebinop Oadd (Etempvar _t'28 tint)
                            (Econst_int (Int.repr 1) tint) tint)))
                      Sbreak))))
              (LScons (Some 3)
                (Ssequence
                  (Ssequence
                    (Sset _t'26
                      (Efield
                        (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                          (Tstruct __1293 noattr)) _block (tptr tuchar)))
                    (Ssequence
                      (Sset _t'27
                        (Efield
                          (Ederef
                            (Etempvar _s (tptr (Tstruct __1293 noattr)))
                            (Tstruct __1293 noattr)) _nblock tint))
                      (Sassign
                        (Ederef
                          (Ebinop Oadd (Etempvar _t'26 (tptr tuchar))
                            (Etempvar _t'27 tint) (tptr tuchar)) tuchar)
                        (Ecast (Etempvar _ch tuchar) tuchar))))
                  (Ssequence
                    (Ssequence
                      (Sset _t'25
                        (Efield
                          (Ederef
                            (Etempvar _s (tptr (Tstruct __1293 noattr)))
                            (Tstruct __1293 noattr)) _nblock tint))
                      (Sassign
                        (Efield
                          (Ederef
                            (Etempvar _s (tptr (Tstruct __1293 noattr)))
                            (Tstruct __1293 noattr)) _nblock tint)
                        (Ebinop Oadd (Etempvar _t'25 tint)
                          (Econst_int (Int.repr 1) tint) tint)))
                    (Ssequence
                      (Ssequence
                        (Sset _t'23
                          (Efield
                            (Ederef
                              (Etempvar _s (tptr (Tstruct __1293 noattr)))
                              (Tstruct __1293 noattr)) _block (tptr tuchar)))
                        (Ssequence
                          (Sset _t'24
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                (Tstruct __1293 noattr)) _nblock tint))
                          (Sassign
                            (Ederef
                              (Ebinop Oadd (Etempvar _t'23 (tptr tuchar))
                                (Etempvar _t'24 tint) (tptr tuchar)) tuchar)
                            (Ecast (Etempvar _ch tuchar) tuchar))))
                      (Ssequence
                        (Ssequence
                          (Sset _t'22
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                (Tstruct __1293 noattr)) _nblock tint))
                          (Sassign
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                (Tstruct __1293 noattr)) _nblock tint)
                            (Ebinop Oadd (Etempvar _t'22 tint)
                              (Econst_int (Int.repr 1) tint) tint)))
                        (Ssequence
                          (Ssequence
                            (Sset _t'20
                              (Efield
                                (Ederef
                                  (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                  (Tstruct __1293 noattr)) _block
                                (tptr tuchar)))
                            (Ssequence
                              (Sset _t'21
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                    (Tstruct __1293 noattr)) _nblock tint))
                              (Sassign
                                (Ederef
                                  (Ebinop Oadd (Etempvar _t'20 (tptr tuchar))
                                    (Etempvar _t'21 tint) (tptr tuchar))
                                  tuchar)
                                (Ecast (Etempvar _ch tuchar) tuchar))))
                          (Ssequence
                            (Ssequence
                              (Sset _t'19
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                    (Tstruct __1293 noattr)) _nblock tint))
                              (Sassign
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                    (Tstruct __1293 noattr)) _nblock tint)
                                (Ebinop Oadd (Etempvar _t'19 tint)
                                  (Econst_int (Int.repr 1) tint) tint)))
                            Sbreak))))))
                (LScons None
                  (Ssequence
                    (Ssequence
                      (Sset _t'18
                        (Efield
                          (Ederef
                            (Etempvar _s (tptr (Tstruct __1293 noattr)))
                            (Tstruct __1293 noattr)) _state_in_len tint))
                      (Sassign
                        (Ederef
                          (Ebinop Oadd
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                (Tstruct __1293 noattr)) _inUse
                              (tarray tuchar 256))
                            (Ebinop Osub (Etempvar _t'18 tint)
                              (Econst_int (Int.repr 4) tint) tint)
                            (tptr tuchar)) tuchar)
                        (Ecast (Econst_int (Int.repr 1) tint) tuchar)))
                    (Ssequence
                      (Ssequence
                        (Sset _t'16
                          (Efield
                            (Ederef
                              (Etempvar _s (tptr (Tstruct __1293 noattr)))
                              (Tstruct __1293 noattr)) _block (tptr tuchar)))
                        (Ssequence
                          (Sset _t'17
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                (Tstruct __1293 noattr)) _nblock tint))
                          (Sassign
                            (Ederef
                              (Ebinop Oadd (Etempvar _t'16 (tptr tuchar))
                                (Etempvar _t'17 tint) (tptr tuchar)) tuchar)
                            (Ecast (Etempvar _ch tuchar) tuchar))))
                      (Ssequence
                        (Ssequence
                          (Sset _t'15
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                (Tstruct __1293 noattr)) _nblock tint))
                          (Sassign
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                (Tstruct __1293 noattr)) _nblock tint)
                            (Ebinop Oadd (Etempvar _t'15 tint)
                              (Econst_int (Int.repr 1) tint) tint)))
                        (Ssequence
                          (Ssequence
                            (Sset _t'13
                              (Efield
                                (Ederef
                                  (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                  (Tstruct __1293 noattr)) _block
                                (tptr tuchar)))
                            (Ssequence
                              (Sset _t'14
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                    (Tstruct __1293 noattr)) _nblock tint))
                              (Sassign
                                (Ederef
                                  (Ebinop Oadd (Etempvar _t'13 (tptr tuchar))
                                    (Etempvar _t'14 tint) (tptr tuchar))
                                  tuchar)
                                (Ecast (Etempvar _ch tuchar) tuchar))))
                          (Ssequence
                            (Ssequence
                              (Sset _t'12
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                    (Tstruct __1293 noattr)) _nblock tint))
                              (Sassign
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                    (Tstruct __1293 noattr)) _nblock tint)
                                (Ebinop Oadd (Etempvar _t'12 tint)
                                  (Econst_int (Int.repr 1) tint) tint)))
                            (Ssequence
                              (Ssequence
                                (Sset _t'10
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                      (Tstruct __1293 noattr)) _block
                                    (tptr tuchar)))
                                (Ssequence
                                  (Sset _t'11
                                    (Efield
                                      (Ederef
                                        (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                        (Tstruct __1293 noattr)) _nblock
                                      tint))
                                  (Sassign
                                    (Ederef
                                      (Ebinop Oadd
                                        (Etempvar _t'10 (tptr tuchar))
                                        (Etempvar _t'11 tint) (tptr tuchar))
                                      tuchar)
                                    (Ecast (Etempvar _ch tuchar) tuchar))))
                              (Ssequence
                                (Ssequence
                                  (Sset _t'9
                                    (Efield
                                      (Ederef
                                        (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                        (Tstruct __1293 noattr)) _nblock
                                      tint))
                                  (Sassign
                                    (Efield
                                      (Ederef
                                        (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                        (Tstruct __1293 noattr)) _nblock
                                      tint)
                                    (Ebinop Oadd (Etempvar _t'9 tint)
                                      (Econst_int (Int.repr 1) tint) tint)))
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'7
                                      (Efield
                                        (Ederef
                                          (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                          (Tstruct __1293 noattr)) _block
                                        (tptr tuchar)))
                                    (Ssequence
                                      (Sset _t'8
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                            (Tstruct __1293 noattr)) _nblock
                                          tint))
                                      (Sassign
                                        (Ederef
                                          (Ebinop Oadd
                                            (Etempvar _t'7 (tptr tuchar))
                                            (Etempvar _t'8 tint)
                                            (tptr tuchar)) tuchar)
                                        (Ecast (Etempvar _ch tuchar) tuchar))))
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'6
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                            (Tstruct __1293 noattr)) _nblock
                                          tint))
                                      (Sassign
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                            (Tstruct __1293 noattr)) _nblock
                                          tint)
                                        (Ebinop Oadd (Etempvar _t'6 tint)
                                          (Econst_int (Int.repr 1) tint)
                                          tint)))
                                    (Ssequence
                                      (Ssequence
                                        (Sset _t'3
                                          (Efield
                                            (Ederef
                                              (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                              (Tstruct __1293 noattr)) _block
                                            (tptr tuchar)))
                                        (Ssequence
                                          (Sset _t'4
                                            (Efield
                                              (Ederef
                                                (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                                (Tstruct __1293 noattr))
                                              _nblock tint))
                                          (Ssequence
                                            (Sset _t'5
                                              (Efield
                                                (Ederef
                                                  (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                                  (Tstruct __1293 noattr))
                                                _state_in_len tint))
                                            (Sassign
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Etempvar _t'3 (tptr tuchar))
                                                  (Etempvar _t'4 tint)
                                                  (tptr tuchar)) tuchar)
                                              (Ecast
                                                (Ebinop Osub
                                                  (Etempvar _t'5 tint)
                                                  (Econst_int (Int.repr 4) tint)
                                                  tint) tuchar)))))
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'2
                                            (Efield
                                              (Ederef
                                                (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                                (Tstruct __1293 noattr))
                                              _nblock tint))
                                          (Sassign
                                            (Efield
                                              (Ederef
                                                (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                                (Tstruct __1293 noattr))
                                              _nblock tint)
                                            (Ebinop Oadd (Etempvar _t'2 tint)
                                              (Econst_int (Int.repr 1) tint)
                                              tint)))
                                        Sbreak)))))))))))
                  LSnil)))))))))
|}.

Definition f_flush_RL := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_s, (tptr (Tstruct __1293 noattr))) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, tuint) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'1
      (Efield
        (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
          (Tstruct __1293 noattr)) _state_in_ch tuint))
    (Sifthenelse (Ebinop Olt (Etempvar _t'1 tuint)
                   (Econst_int (Int.repr 256) tint) tint)
      (Scall None
        (Evar _add_pair_to_block (Tfunction
                                   ((tptr (Tstruct __1293 noattr)) :: nil)
                                   tvoid cc_default))
        ((Etempvar _s (tptr (Tstruct __1293 noattr))) :: nil))
      Sskip))
  (Scall None
    (Evar _init_RL (Tfunction ((tptr (Tstruct __1293 noattr)) :: nil) tvoid
                     cc_default))
    ((Etempvar _s (tptr (Tstruct __1293 noattr))) :: nil)))
|}.

Definition f_copy_input_until_stop := {|
  fn_return := tuchar;
  fn_callconv := cc_default;
  fn_params := ((_s, (tptr (Tstruct __1293 noattr))) :: nil);
  fn_vars := nil;
  fn_temps := ((_progress_in, tuchar) :: (_zchh, tuint) :: (_ch, tuchar) ::
               (_zchh__1, tuint) :: (_ch__1, tuchar) :: (_t'4, tint) ::
               (_t'3, tint) :: (_t'2, tint) :: (_t'1, tint) ::
               (_t'77, tint) :: (_t'76, tint) :: (_t'75, tuint) ::
               (_t'74, (tptr (Tstruct __1173 noattr))) :: (_t'73, tuchar) ::
               (_t'72, (tptr tschar)) ::
               (_t'71, (tptr (Tstruct __1173 noattr))) :: (_t'70, tint) ::
               (_t'69, tuint) :: (_t'68, tuint) :: (_t'67, tuint) ::
               (_t'66, tuint) :: (_t'65, tuint) :: (_t'64, tuint) ::
               (_t'63, tint) :: (_t'62, (tptr tuchar)) :: (_t'61, tint) ::
               (_t'60, tint) :: (_t'59, tuint) :: (_t'58, tuint) ::
               (_t'57, tint) :: (_t'56, (tptr tschar)) ::
               (_t'55, (tptr (Tstruct __1173 noattr))) ::
               (_t'54, (tptr (Tstruct __1173 noattr))) :: (_t'53, tuint) ::
               (_t'52, (tptr (Tstruct __1173 noattr))) ::
               (_t'51, (tptr (Tstruct __1173 noattr))) :: (_t'50, tuint) ::
               (_t'49, (tptr (Tstruct __1173 noattr))) ::
               (_t'48, (tptr (Tstruct __1173 noattr))) :: (_t'47, tuint) ::
               (_t'46, (tptr (Tstruct __1173 noattr))) ::
               (_t'45, (tptr (Tstruct __1173 noattr))) :: (_t'44, tuint) ::
               (_t'43, (tptr (Tstruct __1173 noattr))) :: (_t'42, tint) ::
               (_t'41, tint) :: (_t'40, tuint) ::
               (_t'39, (tptr (Tstruct __1173 noattr))) :: (_t'38, tuint) ::
               (_t'37, tuchar) :: (_t'36, (tptr tschar)) ::
               (_t'35, (tptr (Tstruct __1173 noattr))) :: (_t'34, tint) ::
               (_t'33, tuint) :: (_t'32, tuint) :: (_t'31, tuint) ::
               (_t'30, tuint) :: (_t'29, tuint) :: (_t'28, tuint) ::
               (_t'27, tint) :: (_t'26, (tptr tuchar)) :: (_t'25, tint) ::
               (_t'24, tint) :: (_t'23, tuint) :: (_t'22, tuint) ::
               (_t'21, tint) :: (_t'20, (tptr tschar)) ::
               (_t'19, (tptr (Tstruct __1173 noattr))) ::
               (_t'18, (tptr (Tstruct __1173 noattr))) :: (_t'17, tuint) ::
               (_t'16, (tptr (Tstruct __1173 noattr))) ::
               (_t'15, (tptr (Tstruct __1173 noattr))) :: (_t'14, tuint) ::
               (_t'13, (tptr (Tstruct __1173 noattr))) ::
               (_t'12, (tptr (Tstruct __1173 noattr))) :: (_t'11, tuint) ::
               (_t'10, (tptr (Tstruct __1173 noattr))) ::
               (_t'9, (tptr (Tstruct __1173 noattr))) :: (_t'8, tuint) ::
               (_t'7, (tptr (Tstruct __1173 noattr))) :: (_t'6, tuint) ::
               (_t'5, tint) :: nil);
  fn_body :=
(Ssequence
  (Sset _progress_in
    (Ecast (Ecast (Econst_int (Int.repr 0) tint) tuchar) tuchar))
  (Ssequence
    (Ssequence
      (Sset _t'5
        (Efield
          (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
            (Tstruct __1293 noattr)) _mode tint))
      (Sifthenelse (Ebinop Oeq (Etempvar _t'5 tint)
                     (Econst_int (Int.repr 2) tint) tint)
        (Sloop
          (Ssequence
            Sskip
            (Ssequence
              (Ssequence
                (Sset _t'76
                  (Efield
                    (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                      (Tstruct __1293 noattr)) _nblock tint))
                (Ssequence
                  (Sset _t'77
                    (Efield
                      (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                        (Tstruct __1293 noattr)) _nblockMAX tint))
                  (Sifthenelse (Ebinop Oge (Etempvar _t'76 tint)
                                 (Etempvar _t'77 tint) tint)
                    Sbreak
                    Sskip)))
              (Ssequence
                (Ssequence
                  (Sset _t'74
                    (Efield
                      (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                        (Tstruct __1293 noattr)) _strm
                      (tptr (Tstruct __1173 noattr))))
                  (Ssequence
                    (Sset _t'75
                      (Efield
                        (Ederef
                          (Etempvar _t'74 (tptr (Tstruct __1173 noattr)))
                          (Tstruct __1173 noattr)) _avail_in tuint))
                    (Sifthenelse (Ebinop Oeq (Etempvar _t'75 tuint)
                                   (Econst_int (Int.repr 0) tint) tint)
                      Sbreak
                      Sskip)))
                (Ssequence
                  (Sset _progress_in
                    (Ecast (Ecast (Econst_int (Int.repr 1) tint) tuchar)
                      tuchar))
                  (Ssequence
                    (Ssequence
                      (Ssequence
                        (Sset _t'71
                          (Efield
                            (Ederef
                              (Etempvar _s (tptr (Tstruct __1293 noattr)))
                              (Tstruct __1293 noattr)) _strm
                            (tptr (Tstruct __1173 noattr))))
                        (Ssequence
                          (Sset _t'72
                            (Efield
                              (Ederef
                                (Etempvar _t'71 (tptr (Tstruct __1173 noattr)))
                                (Tstruct __1173 noattr)) _next_in
                              (tptr tschar)))
                          (Ssequence
                            (Sset _t'73
                              (Ederef
                                (Ecast (Etempvar _t'72 (tptr tschar))
                                  (tptr tuchar)) tuchar))
                            (Sset _zchh
                              (Ecast (Ecast (Etempvar _t'73 tuchar) tuint)
                                tuint)))))
                      (Ssequence
                        (Ssequence
                          (Sset _t'69
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                (Tstruct __1293 noattr)) _state_in_ch tuint))
                          (Sifthenelse (Ebinop One (Etempvar _zchh tuint)
                                         (Etempvar _t'69 tuint) tint)
                            (Ssequence
                              (Sset _t'70
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                    (Tstruct __1293 noattr)) _state_in_len
                                  tint))
                              (Sset _t'2
                                (Ecast
                                  (Ebinop Oeq (Etempvar _t'70 tint)
                                    (Econst_int (Int.repr 1) tint) tint)
                                  tbool)))
                            (Sset _t'2 (Econst_int (Int.repr 0) tint))))
                        (Sifthenelse (Etempvar _t'2 tint)
                          (Ssequence
                            (Ssequence
                              (Sset _t'68
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                    (Tstruct __1293 noattr)) _state_in_ch
                                  tuint))
                              (Sset _ch
                                (Ecast (Ecast (Etempvar _t'68 tuint) tuchar)
                                  tuchar)))
                            (Ssequence
                              (Ssequence
                                (Sset _t'65
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                      (Tstruct __1293 noattr)) _blockCRC
                                    tuint))
                                (Ssequence
                                  (Sset _t'66
                                    (Efield
                                      (Ederef
                                        (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                        (Tstruct __1293 noattr)) _blockCRC
                                      tuint))
                                  (Ssequence
                                    (Sset _t'67
                                      (Ederef
                                        (Ebinop Oadd
                                          (Evar _BZ2_crc32Table (tarray tuint 256))
                                          (Ebinop Oxor
                                            (Ebinop Oshr
                                              (Etempvar _t'66 tuint)
                                              (Econst_int (Int.repr 24) tint)
                                              tuint)
                                            (Ecast (Etempvar _ch tuchar)
                                              tuchar) tuint) (tptr tuint))
                                        tuint))
                                    (Sassign
                                      (Efield
                                        (Ederef
                                          (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                          (Tstruct __1293 noattr)) _blockCRC
                                        tuint)
                                      (Ebinop Oxor
                                        (Ebinop Oshl (Etempvar _t'65 tuint)
                                          (Econst_int (Int.repr 8) tint)
                                          tuint) (Etempvar _t'67 tuint)
                                        tuint)))))
                              (Ssequence
                                (Ssequence
                                  (Sset _t'64
                                    (Efield
                                      (Ederef
                                        (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                        (Tstruct __1293 noattr)) _state_in_ch
                                      tuint))
                                  (Sassign
                                    (Ederef
                                      (Ebinop Oadd
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                            (Tstruct __1293 noattr)) _inUse
                                          (tarray tuchar 256))
                                        (Etempvar _t'64 tuint) (tptr tuchar))
                                      tuchar)
                                    (Ecast (Econst_int (Int.repr 1) tint)
                                      tuchar)))
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'62
                                      (Efield
                                        (Ederef
                                          (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                          (Tstruct __1293 noattr)) _block
                                        (tptr tuchar)))
                                    (Ssequence
                                      (Sset _t'63
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                            (Tstruct __1293 noattr)) _nblock
                                          tint))
                                      (Sassign
                                        (Ederef
                                          (Ebinop Oadd
                                            (Etempvar _t'62 (tptr tuchar))
                                            (Etempvar _t'63 tint)
                                            (tptr tuchar)) tuchar)
                                        (Ecast (Etempvar _ch tuchar) tuchar))))
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'61
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                            (Tstruct __1293 noattr)) _nblock
                                          tint))
                                      (Sassign
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                            (Tstruct __1293 noattr)) _nblock
                                          tint)
                                        (Ebinop Oadd (Etempvar _t'61 tint)
                                          (Econst_int (Int.repr 1) tint)
                                          tint)))
                                    (Sassign
                                      (Efield
                                        (Ederef
                                          (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                          (Tstruct __1293 noattr))
                                        _state_in_ch tuint)
                                      (Etempvar _zchh tuint)))))))
                          (Ssequence
                            (Ssequence
                              (Sset _t'59
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                    (Tstruct __1293 noattr)) _state_in_ch
                                  tuint))
                              (Sifthenelse (Ebinop One (Etempvar _zchh tuint)
                                             (Etempvar _t'59 tuint) tint)
                                (Sset _t'1 (Econst_int (Int.repr 1) tint))
                                (Ssequence
                                  (Sset _t'60
                                    (Efield
                                      (Ederef
                                        (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                        (Tstruct __1293 noattr))
                                      _state_in_len tint))
                                  (Sset _t'1
                                    (Ecast
                                      (Ebinop Oeq (Etempvar _t'60 tint)
                                        (Econst_int (Int.repr 255) tint)
                                        tint) tbool)))))
                            (Sifthenelse (Etempvar _t'1 tint)
                              (Ssequence
                                (Ssequence
                                  (Sset _t'58
                                    (Efield
                                      (Ederef
                                        (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                        (Tstruct __1293 noattr)) _state_in_ch
                                      tuint))
                                  (Sifthenelse (Ebinop Olt
                                                 (Etempvar _t'58 tuint)
                                                 (Econst_int (Int.repr 256) tint)
                                                 tint)
                                    (Scall None
                                      (Evar _add_pair_to_block (Tfunction
                                                                 ((tptr (Tstruct __1293 noattr)) ::
                                                                  nil) tvoid
                                                                 cc_default))
                                      ((Etempvar _s (tptr (Tstruct __1293 noattr))) ::
                                       nil))
                                    Sskip))
                                (Ssequence
                                  (Sassign
                                    (Efield
                                      (Ederef
                                        (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                        (Tstruct __1293 noattr)) _state_in_ch
                                      tuint) (Etempvar _zchh tuint))
                                  (Sassign
                                    (Efield
                                      (Ederef
                                        (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                        (Tstruct __1293 noattr))
                                      _state_in_len tint)
                                    (Econst_int (Int.repr 1) tint))))
                              (Ssequence
                                (Sset _t'57
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                      (Tstruct __1293 noattr)) _state_in_len
                                    tint))
                                (Sassign
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                      (Tstruct __1293 noattr)) _state_in_len
                                    tint)
                                  (Ebinop Oadd (Etempvar _t'57 tint)
                                    (Econst_int (Int.repr 1) tint) tint))))))))
                    (Ssequence
                      (Ssequence
                        (Sset _t'54
                          (Efield
                            (Ederef
                              (Etempvar _s (tptr (Tstruct __1293 noattr)))
                              (Tstruct __1293 noattr)) _strm
                            (tptr (Tstruct __1173 noattr))))
                        (Ssequence
                          (Sset _t'55
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                (Tstruct __1293 noattr)) _strm
                              (tptr (Tstruct __1173 noattr))))
                          (Ssequence
                            (Sset _t'56
                              (Efield
                                (Ederef
                                  (Etempvar _t'55 (tptr (Tstruct __1173 noattr)))
                                  (Tstruct __1173 noattr)) _next_in
                                (tptr tschar)))
                            (Sassign
                              (Efield
                                (Ederef
                                  (Etempvar _t'54 (tptr (Tstruct __1173 noattr)))
                                  (Tstruct __1173 noattr)) _next_in
                                (tptr tschar))
                              (Ebinop Oadd (Etempvar _t'56 (tptr tschar))
                                (Econst_int (Int.repr 1) tint) (tptr tschar))))))
                      (Ssequence
                        (Ssequence
                          (Sset _t'51
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                (Tstruct __1293 noattr)) _strm
                              (tptr (Tstruct __1173 noattr))))
                          (Ssequence
                            (Sset _t'52
                              (Efield
                                (Ederef
                                  (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                  (Tstruct __1293 noattr)) _strm
                                (tptr (Tstruct __1173 noattr))))
                            (Ssequence
                              (Sset _t'53
                                (Efield
                                  (Ederef
                                    (Etempvar _t'52 (tptr (Tstruct __1173 noattr)))
                                    (Tstruct __1173 noattr)) _avail_in tuint))
                              (Sassign
                                (Efield
                                  (Ederef
                                    (Etempvar _t'51 (tptr (Tstruct __1173 noattr)))
                                    (Tstruct __1173 noattr)) _avail_in tuint)
                                (Ebinop Osub (Etempvar _t'53 tuint)
                                  (Econst_int (Int.repr 1) tint) tuint)))))
                        (Ssequence
                          (Ssequence
                            (Sset _t'48
                              (Efield
                                (Ederef
                                  (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                  (Tstruct __1293 noattr)) _strm
                                (tptr (Tstruct __1173 noattr))))
                            (Ssequence
                              (Sset _t'49
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                    (Tstruct __1293 noattr)) _strm
                                  (tptr (Tstruct __1173 noattr))))
                              (Ssequence
                                (Sset _t'50
                                  (Efield
                                    (Ederef
                                      (Etempvar _t'49 (tptr (Tstruct __1173 noattr)))
                                      (Tstruct __1173 noattr)) _total_in_lo32
                                    tuint))
                                (Sassign
                                  (Efield
                                    (Ederef
                                      (Etempvar _t'48 (tptr (Tstruct __1173 noattr)))
                                      (Tstruct __1173 noattr)) _total_in_lo32
                                    tuint)
                                  (Ebinop Oadd (Etempvar _t'50 tuint)
                                    (Econst_int (Int.repr 1) tint) tuint)))))
                          (Ssequence
                            (Sset _t'43
                              (Efield
                                (Ederef
                                  (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                  (Tstruct __1293 noattr)) _strm
                                (tptr (Tstruct __1173 noattr))))
                            (Ssequence
                              (Sset _t'44
                                (Efield
                                  (Ederef
                                    (Etempvar _t'43 (tptr (Tstruct __1173 noattr)))
                                    (Tstruct __1173 noattr)) _total_in_lo32
                                  tuint))
                              (Sifthenelse (Ebinop Oeq (Etempvar _t'44 tuint)
                                             (Econst_int (Int.repr 0) tint)
                                             tint)
                                (Ssequence
                                  (Sset _t'45
                                    (Efield
                                      (Ederef
                                        (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                        (Tstruct __1293 noattr)) _strm
                                      (tptr (Tstruct __1173 noattr))))
                                  (Ssequence
                                    (Sset _t'46
                                      (Efield
                                        (Ederef
                                          (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                          (Tstruct __1293 noattr)) _strm
                                        (tptr (Tstruct __1173 noattr))))
                                    (Ssequence
                                      (Sset _t'47
                                        (Efield
                                          (Ederef
                                            (Etempvar _t'46 (tptr (Tstruct __1173 noattr)))
                                            (Tstruct __1173 noattr))
                                          _total_in_hi32 tuint))
                                      (Sassign
                                        (Efield
                                          (Ederef
                                            (Etempvar _t'45 (tptr (Tstruct __1173 noattr)))
                                            (Tstruct __1173 noattr))
                                          _total_in_hi32 tuint)
                                        (Ebinop Oadd (Etempvar _t'47 tuint)
                                          (Econst_int (Int.repr 1) tint)
                                          tuint)))))
                                Sskip)))))))))))
          Sskip)
        (Sloop
          (Ssequence
            Sskip
            (Ssequence
              (Ssequence
                (Sset _t'41
                  (Efield
                    (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                      (Tstruct __1293 noattr)) _nblock tint))
                (Ssequence
                  (Sset _t'42
                    (Efield
                      (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                        (Tstruct __1293 noattr)) _nblockMAX tint))
                  (Sifthenelse (Ebinop Oge (Etempvar _t'41 tint)
                                 (Etempvar _t'42 tint) tint)
                    Sbreak
                    Sskip)))
              (Ssequence
                (Ssequence
                  (Sset _t'39
                    (Efield
                      (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                        (Tstruct __1293 noattr)) _strm
                      (tptr (Tstruct __1173 noattr))))
                  (Ssequence
                    (Sset _t'40
                      (Efield
                        (Ederef
                          (Etempvar _t'39 (tptr (Tstruct __1173 noattr)))
                          (Tstruct __1173 noattr)) _avail_in tuint))
                    (Sifthenelse (Ebinop Oeq (Etempvar _t'40 tuint)
                                   (Econst_int (Int.repr 0) tint) tint)
                      Sbreak
                      Sskip)))
                (Ssequence
                  (Ssequence
                    (Sset _t'38
                      (Efield
                        (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                          (Tstruct __1293 noattr)) _avail_in_expect tuint))
                    (Sifthenelse (Ebinop Oeq (Etempvar _t'38 tuint)
                                   (Econst_int (Int.repr 0) tint) tint)
                      Sbreak
                      Sskip))
                  (Ssequence
                    (Sset _progress_in
                      (Ecast (Ecast (Econst_int (Int.repr 1) tint) tuchar)
                        tuchar))
                    (Ssequence
                      (Ssequence
                        (Ssequence
                          (Sset _t'35
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                (Tstruct __1293 noattr)) _strm
                              (tptr (Tstruct __1173 noattr))))
                          (Ssequence
                            (Sset _t'36
                              (Efield
                                (Ederef
                                  (Etempvar _t'35 (tptr (Tstruct __1173 noattr)))
                                  (Tstruct __1173 noattr)) _next_in
                                (tptr tschar)))
                            (Ssequence
                              (Sset _t'37
                                (Ederef
                                  (Ecast (Etempvar _t'36 (tptr tschar))
                                    (tptr tuchar)) tuchar))
                              (Sset _zchh__1
                                (Ecast (Ecast (Etempvar _t'37 tuchar) tuint)
                                  tuint)))))
                        (Ssequence
                          (Ssequence
                            (Sset _t'33
                              (Efield
                                (Ederef
                                  (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                  (Tstruct __1293 noattr)) _state_in_ch
                                tuint))
                            (Sifthenelse (Ebinop One
                                           (Etempvar _zchh__1 tuint)
                                           (Etempvar _t'33 tuint) tint)
                              (Ssequence
                                (Sset _t'34
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                      (Tstruct __1293 noattr)) _state_in_len
                                    tint))
                                (Sset _t'4
                                  (Ecast
                                    (Ebinop Oeq (Etempvar _t'34 tint)
                                      (Econst_int (Int.repr 1) tint) tint)
                                    tbool)))
                              (Sset _t'4 (Econst_int (Int.repr 0) tint))))
                          (Sifthenelse (Etempvar _t'4 tint)
                            (Ssequence
                              (Ssequence
                                (Sset _t'32
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                      (Tstruct __1293 noattr)) _state_in_ch
                                    tuint))
                                (Sset _ch__1
                                  (Ecast
                                    (Ecast (Etempvar _t'32 tuint) tuchar)
                                    tuchar)))
                              (Ssequence
                                (Ssequence
                                  (Sset _t'29
                                    (Efield
                                      (Ederef
                                        (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                        (Tstruct __1293 noattr)) _blockCRC
                                      tuint))
                                  (Ssequence
                                    (Sset _t'30
                                      (Efield
                                        (Ederef
                                          (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                          (Tstruct __1293 noattr)) _blockCRC
                                        tuint))
                                    (Ssequence
                                      (Sset _t'31
                                        (Ederef
                                          (Ebinop Oadd
                                            (Evar _BZ2_crc32Table (tarray tuint 256))
                                            (Ebinop Oxor
                                              (Ebinop Oshr
                                                (Etempvar _t'30 tuint)
                                                (Econst_int (Int.repr 24) tint)
                                                tuint)
                                              (Ecast (Etempvar _ch__1 tuchar)
                                                tuchar) tuint) (tptr tuint))
                                          tuint))
                                      (Sassign
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                            (Tstruct __1293 noattr))
                                          _blockCRC tuint)
                                        (Ebinop Oxor
                                          (Ebinop Oshl (Etempvar _t'29 tuint)
                                            (Econst_int (Int.repr 8) tint)
                                            tuint) (Etempvar _t'31 tuint)
                                          tuint)))))
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'28
                                      (Efield
                                        (Ederef
                                          (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                          (Tstruct __1293 noattr))
                                        _state_in_ch tuint))
                                    (Sassign
                                      (Ederef
                                        (Ebinop Oadd
                                          (Efield
                                            (Ederef
                                              (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                              (Tstruct __1293 noattr)) _inUse
                                            (tarray tuchar 256))
                                          (Etempvar _t'28 tuint)
                                          (tptr tuchar)) tuchar)
                                      (Ecast (Econst_int (Int.repr 1) tint)
                                        tuchar)))
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'26
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                            (Tstruct __1293 noattr)) _block
                                          (tptr tuchar)))
                                      (Ssequence
                                        (Sset _t'27
                                          (Efield
                                            (Ederef
                                              (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                              (Tstruct __1293 noattr))
                                            _nblock tint))
                                        (Sassign
                                          (Ederef
                                            (Ebinop Oadd
                                              (Etempvar _t'26 (tptr tuchar))
                                              (Etempvar _t'27 tint)
                                              (tptr tuchar)) tuchar)
                                          (Ecast (Etempvar _ch__1 tuchar)
                                            tuchar))))
                                    (Ssequence
                                      (Ssequence
                                        (Sset _t'25
                                          (Efield
                                            (Ederef
                                              (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                              (Tstruct __1293 noattr))
                                            _nblock tint))
                                        (Sassign
                                          (Efield
                                            (Ederef
                                              (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                              (Tstruct __1293 noattr))
                                            _nblock tint)
                                          (Ebinop Oadd (Etempvar _t'25 tint)
                                            (Econst_int (Int.repr 1) tint)
                                            tint)))
                                      (Sassign
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                            (Tstruct __1293 noattr))
                                          _state_in_ch tuint)
                                        (Etempvar _zchh__1 tuint)))))))
                            (Ssequence
                              (Ssequence
                                (Sset _t'23
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                      (Tstruct __1293 noattr)) _state_in_ch
                                    tuint))
                                (Sifthenelse (Ebinop One
                                               (Etempvar _zchh__1 tuint)
                                               (Etempvar _t'23 tuint) tint)
                                  (Sset _t'3 (Econst_int (Int.repr 1) tint))
                                  (Ssequence
                                    (Sset _t'24
                                      (Efield
                                        (Ederef
                                          (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                          (Tstruct __1293 noattr))
                                        _state_in_len tint))
                                    (Sset _t'3
                                      (Ecast
                                        (Ebinop Oeq (Etempvar _t'24 tint)
                                          (Econst_int (Int.repr 255) tint)
                                          tint) tbool)))))
                              (Sifthenelse (Etempvar _t'3 tint)
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'22
                                      (Efield
                                        (Ederef
                                          (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                          (Tstruct __1293 noattr))
                                        _state_in_ch tuint))
                                    (Sifthenelse (Ebinop Olt
                                                   (Etempvar _t'22 tuint)
                                                   (Econst_int (Int.repr 256) tint)
                                                   tint)
                                      (Scall None
                                        (Evar _add_pair_to_block (Tfunction
                                                                   ((tptr (Tstruct __1293 noattr)) ::
                                                                    nil)
                                                                   tvoid
                                                                   cc_default))
                                        ((Etempvar _s (tptr (Tstruct __1293 noattr))) ::
                                         nil))
                                      Sskip))
                                  (Ssequence
                                    (Sassign
                                      (Efield
                                        (Ederef
                                          (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                          (Tstruct __1293 noattr))
                                        _state_in_ch tuint)
                                      (Etempvar _zchh__1 tuint))
                                    (Sassign
                                      (Efield
                                        (Ederef
                                          (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                          (Tstruct __1293 noattr))
                                        _state_in_len tint)
                                      (Econst_int (Int.repr 1) tint))))
                                (Ssequence
                                  (Sset _t'21
                                    (Efield
                                      (Ederef
                                        (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                        (Tstruct __1293 noattr))
                                      _state_in_len tint))
                                  (Sassign
                                    (Efield
                                      (Ederef
                                        (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                        (Tstruct __1293 noattr))
                                      _state_in_len tint)
                                    (Ebinop Oadd (Etempvar _t'21 tint)
                                      (Econst_int (Int.repr 1) tint) tint))))))))
                      (Ssequence
                        (Ssequence
                          (Sset _t'18
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                (Tstruct __1293 noattr)) _strm
                              (tptr (Tstruct __1173 noattr))))
                          (Ssequence
                            (Sset _t'19
                              (Efield
                                (Ederef
                                  (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                  (Tstruct __1293 noattr)) _strm
                                (tptr (Tstruct __1173 noattr))))
                            (Ssequence
                              (Sset _t'20
                                (Efield
                                  (Ederef
                                    (Etempvar _t'19 (tptr (Tstruct __1173 noattr)))
                                    (Tstruct __1173 noattr)) _next_in
                                  (tptr tschar)))
                              (Sassign
                                (Efield
                                  (Ederef
                                    (Etempvar _t'18 (tptr (Tstruct __1173 noattr)))
                                    (Tstruct __1173 noattr)) _next_in
                                  (tptr tschar))
                                (Ebinop Oadd (Etempvar _t'20 (tptr tschar))
                                  (Econst_int (Int.repr 1) tint)
                                  (tptr tschar))))))
                        (Ssequence
                          (Ssequence
                            (Sset _t'15
                              (Efield
                                (Ederef
                                  (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                  (Tstruct __1293 noattr)) _strm
                                (tptr (Tstruct __1173 noattr))))
                            (Ssequence
                              (Sset _t'16
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                    (Tstruct __1293 noattr)) _strm
                                  (tptr (Tstruct __1173 noattr))))
                              (Ssequence
                                (Sset _t'17
                                  (Efield
                                    (Ederef
                                      (Etempvar _t'16 (tptr (Tstruct __1173 noattr)))
                                      (Tstruct __1173 noattr)) _avail_in
                                    tuint))
                                (Sassign
                                  (Efield
                                    (Ederef
                                      (Etempvar _t'15 (tptr (Tstruct __1173 noattr)))
                                      (Tstruct __1173 noattr)) _avail_in
                                    tuint)
                                  (Ebinop Osub (Etempvar _t'17 tuint)
                                    (Econst_int (Int.repr 1) tint) tuint)))))
                          (Ssequence
                            (Ssequence
                              (Sset _t'12
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                    (Tstruct __1293 noattr)) _strm
                                  (tptr (Tstruct __1173 noattr))))
                              (Ssequence
                                (Sset _t'13
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                      (Tstruct __1293 noattr)) _strm
                                    (tptr (Tstruct __1173 noattr))))
                                (Ssequence
                                  (Sset _t'14
                                    (Efield
                                      (Ederef
                                        (Etempvar _t'13 (tptr (Tstruct __1173 noattr)))
                                        (Tstruct __1173 noattr))
                                      _total_in_lo32 tuint))
                                  (Sassign
                                    (Efield
                                      (Ederef
                                        (Etempvar _t'12 (tptr (Tstruct __1173 noattr)))
                                        (Tstruct __1173 noattr))
                                      _total_in_lo32 tuint)
                                    (Ebinop Oadd (Etempvar _t'14 tuint)
                                      (Econst_int (Int.repr 1) tint) tuint)))))
                            (Ssequence
                              (Ssequence
                                (Sset _t'7
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                      (Tstruct __1293 noattr)) _strm
                                    (tptr (Tstruct __1173 noattr))))
                                (Ssequence
                                  (Sset _t'8
                                    (Efield
                                      (Ederef
                                        (Etempvar _t'7 (tptr (Tstruct __1173 noattr)))
                                        (Tstruct __1173 noattr))
                                      _total_in_lo32 tuint))
                                  (Sifthenelse (Ebinop Oeq
                                                 (Etempvar _t'8 tuint)
                                                 (Econst_int (Int.repr 0) tint)
                                                 tint)
                                    (Ssequence
                                      (Sset _t'9
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                            (Tstruct __1293 noattr)) _strm
                                          (tptr (Tstruct __1173 noattr))))
                                      (Ssequence
                                        (Sset _t'10
                                          (Efield
                                            (Ederef
                                              (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                              (Tstruct __1293 noattr)) _strm
                                            (tptr (Tstruct __1173 noattr))))
                                        (Ssequence
                                          (Sset _t'11
                                            (Efield
                                              (Ederef
                                                (Etempvar _t'10 (tptr (Tstruct __1173 noattr)))
                                                (Tstruct __1173 noattr))
                                              _total_in_hi32 tuint))
                                          (Sassign
                                            (Efield
                                              (Ederef
                                                (Etempvar _t'9 (tptr (Tstruct __1173 noattr)))
                                                (Tstruct __1173 noattr))
                                              _total_in_hi32 tuint)
                                            (Ebinop Oadd
                                              (Etempvar _t'11 tuint)
                                              (Econst_int (Int.repr 1) tint)
                                              tuint)))))
                                    Sskip)))
                              (Ssequence
                                (Sset _t'6
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                      (Tstruct __1293 noattr))
                                    _avail_in_expect tuint))
                                (Sassign
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                      (Tstruct __1293 noattr))
                                    _avail_in_expect tuint)
                                  (Ebinop Osub (Etempvar _t'6 tuint)
                                    (Econst_int (Int.repr 1) tint) tuint)))))))))))))
          Sskip)))
    (Sreturn (Some (Etempvar _progress_in tuchar)))))
|}.

Definition f_copy_output_until_stop := {|
  fn_return := tuchar;
  fn_callconv := cc_default;
  fn_params := ((_s, (tptr (Tstruct __1293 noattr))) :: nil);
  fn_vars := nil;
  fn_temps := ((_progress_out, tuchar) :: (_t'24, tuint) ::
               (_t'23, (tptr (Tstruct __1173 noattr))) :: (_t'22, tint) ::
               (_t'21, tint) :: (_t'20, tuchar) :: (_t'19, tint) ::
               (_t'18, (tptr tuchar)) :: (_t'17, (tptr tschar)) ::
               (_t'16, (tptr (Tstruct __1173 noattr))) :: (_t'15, tint) ::
               (_t'14, tuint) :: (_t'13, (tptr (Tstruct __1173 noattr))) ::
               (_t'12, (tptr (Tstruct __1173 noattr))) ::
               (_t'11, (tptr tschar)) ::
               (_t'10, (tptr (Tstruct __1173 noattr))) ::
               (_t'9, (tptr (Tstruct __1173 noattr))) :: (_t'8, tuint) ::
               (_t'7, (tptr (Tstruct __1173 noattr))) ::
               (_t'6, (tptr (Tstruct __1173 noattr))) :: (_t'5, tuint) ::
               (_t'4, (tptr (Tstruct __1173 noattr))) ::
               (_t'3, (tptr (Tstruct __1173 noattr))) :: (_t'2, tuint) ::
               (_t'1, (tptr (Tstruct __1173 noattr))) :: nil);
  fn_body :=
(Ssequence
  (Sset _progress_out
    (Ecast (Ecast (Econst_int (Int.repr 0) tint) tuchar) tuchar))
  (Ssequence
    (Sloop
      (Ssequence
        Sskip
        (Ssequence
          (Ssequence
            (Sset _t'23
              (Efield
                (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                  (Tstruct __1293 noattr)) _strm
                (tptr (Tstruct __1173 noattr))))
            (Ssequence
              (Sset _t'24
                (Efield
                  (Ederef (Etempvar _t'23 (tptr (Tstruct __1173 noattr)))
                    (Tstruct __1173 noattr)) _avail_out tuint))
              (Sifthenelse (Ebinop Oeq (Etempvar _t'24 tuint)
                             (Econst_int (Int.repr 0) tint) tint)
                Sbreak
                Sskip)))
          (Ssequence
            (Ssequence
              (Sset _t'21
                (Efield
                  (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                    (Tstruct __1293 noattr)) _state_out_pos tint))
              (Ssequence
                (Sset _t'22
                  (Efield
                    (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                      (Tstruct __1293 noattr)) _numZ tint))
                (Sifthenelse (Ebinop Oge (Etempvar _t'21 tint)
                               (Etempvar _t'22 tint) tint)
                  Sbreak
                  Sskip)))
            (Ssequence
              (Sset _progress_out
                (Ecast (Ecast (Econst_int (Int.repr 1) tint) tuchar) tuchar))
              (Ssequence
                (Ssequence
                  (Sset _t'16
                    (Efield
                      (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                        (Tstruct __1293 noattr)) _strm
                      (tptr (Tstruct __1173 noattr))))
                  (Ssequence
                    (Sset _t'17
                      (Efield
                        (Ederef
                          (Etempvar _t'16 (tptr (Tstruct __1173 noattr)))
                          (Tstruct __1173 noattr)) _next_out (tptr tschar)))
                    (Ssequence
                      (Sset _t'18
                        (Efield
                          (Ederef
                            (Etempvar _s (tptr (Tstruct __1293 noattr)))
                            (Tstruct __1293 noattr)) _zbits (tptr tuchar)))
                      (Ssequence
                        (Sset _t'19
                          (Efield
                            (Ederef
                              (Etempvar _s (tptr (Tstruct __1293 noattr)))
                              (Tstruct __1293 noattr)) _state_out_pos tint))
                        (Ssequence
                          (Sset _t'20
                            (Ederef
                              (Ebinop Oadd (Etempvar _t'18 (tptr tuchar))
                                (Etempvar _t'19 tint) (tptr tuchar)) tuchar))
                          (Sassign
                            (Ederef (Etempvar _t'17 (tptr tschar)) tschar)
                            (Etempvar _t'20 tuchar)))))))
                (Ssequence
                  (Ssequence
                    (Sset _t'15
                      (Efield
                        (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                          (Tstruct __1293 noattr)) _state_out_pos tint))
                    (Sassign
                      (Efield
                        (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                          (Tstruct __1293 noattr)) _state_out_pos tint)
                      (Ebinop Oadd (Etempvar _t'15 tint)
                        (Econst_int (Int.repr 1) tint) tint)))
                  (Ssequence
                    (Ssequence
                      (Sset _t'12
                        (Efield
                          (Ederef
                            (Etempvar _s (tptr (Tstruct __1293 noattr)))
                            (Tstruct __1293 noattr)) _strm
                          (tptr (Tstruct __1173 noattr))))
                      (Ssequence
                        (Sset _t'13
                          (Efield
                            (Ederef
                              (Etempvar _s (tptr (Tstruct __1293 noattr)))
                              (Tstruct __1293 noattr)) _strm
                            (tptr (Tstruct __1173 noattr))))
                        (Ssequence
                          (Sset _t'14
                            (Efield
                              (Ederef
                                (Etempvar _t'13 (tptr (Tstruct __1173 noattr)))
                                (Tstruct __1173 noattr)) _avail_out tuint))
                          (Sassign
                            (Efield
                              (Ederef
                                (Etempvar _t'12 (tptr (Tstruct __1173 noattr)))
                                (Tstruct __1173 noattr)) _avail_out tuint)
                            (Ebinop Osub (Etempvar _t'14 tuint)
                              (Econst_int (Int.repr 1) tint) tuint)))))
                    (Ssequence
                      (Ssequence
                        (Sset _t'9
                          (Efield
                            (Ederef
                              (Etempvar _s (tptr (Tstruct __1293 noattr)))
                              (Tstruct __1293 noattr)) _strm
                            (tptr (Tstruct __1173 noattr))))
                        (Ssequence
                          (Sset _t'10
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                (Tstruct __1293 noattr)) _strm
                              (tptr (Tstruct __1173 noattr))))
                          (Ssequence
                            (Sset _t'11
                              (Efield
                                (Ederef
                                  (Etempvar _t'10 (tptr (Tstruct __1173 noattr)))
                                  (Tstruct __1173 noattr)) _next_out
                                (tptr tschar)))
                            (Sassign
                              (Efield
                                (Ederef
                                  (Etempvar _t'9 (tptr (Tstruct __1173 noattr)))
                                  (Tstruct __1173 noattr)) _next_out
                                (tptr tschar))
                              (Ebinop Oadd (Etempvar _t'11 (tptr tschar))
                                (Econst_int (Int.repr 1) tint) (tptr tschar))))))
                      (Ssequence
                        (Ssequence
                          (Sset _t'6
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                (Tstruct __1293 noattr)) _strm
                              (tptr (Tstruct __1173 noattr))))
                          (Ssequence
                            (Sset _t'7
                              (Efield
                                (Ederef
                                  (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                  (Tstruct __1293 noattr)) _strm
                                (tptr (Tstruct __1173 noattr))))
                            (Ssequence
                              (Sset _t'8
                                (Efield
                                  (Ederef
                                    (Etempvar _t'7 (tptr (Tstruct __1173 noattr)))
                                    (Tstruct __1173 noattr)) _total_out_lo32
                                  tuint))
                              (Sassign
                                (Efield
                                  (Ederef
                                    (Etempvar _t'6 (tptr (Tstruct __1173 noattr)))
                                    (Tstruct __1173 noattr)) _total_out_lo32
                                  tuint)
                                (Ebinop Oadd (Etempvar _t'8 tuint)
                                  (Econst_int (Int.repr 1) tint) tuint)))))
                        (Ssequence
                          (Sset _t'1
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                (Tstruct __1293 noattr)) _strm
                              (tptr (Tstruct __1173 noattr))))
                          (Ssequence
                            (Sset _t'2
                              (Efield
                                (Ederef
                                  (Etempvar _t'1 (tptr (Tstruct __1173 noattr)))
                                  (Tstruct __1173 noattr)) _total_out_lo32
                                tuint))
                            (Sifthenelse (Ebinop Oeq (Etempvar _t'2 tuint)
                                           (Econst_int (Int.repr 0) tint)
                                           tint)
                              (Ssequence
                                (Sset _t'3
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                      (Tstruct __1293 noattr)) _strm
                                    (tptr (Tstruct __1173 noattr))))
                                (Ssequence
                                  (Sset _t'4
                                    (Efield
                                      (Ederef
                                        (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                        (Tstruct __1293 noattr)) _strm
                                      (tptr (Tstruct __1173 noattr))))
                                  (Ssequence
                                    (Sset _t'5
                                      (Efield
                                        (Ederef
                                          (Etempvar _t'4 (tptr (Tstruct __1173 noattr)))
                                          (Tstruct __1173 noattr))
                                        _total_out_hi32 tuint))
                                    (Sassign
                                      (Efield
                                        (Ederef
                                          (Etempvar _t'3 (tptr (Tstruct __1173 noattr)))
                                          (Tstruct __1173 noattr))
                                        _total_out_hi32 tuint)
                                      (Ebinop Oadd (Etempvar _t'5 tuint)
                                        (Econst_int (Int.repr 1) tint) tuint)))))
                              Sskip))))))))))))
      Sskip)
    (Sreturn (Some (Etempvar _progress_out tuchar)))))
|}.

Definition f_handle_compress := {|
  fn_return := tuchar;
  fn_callconv := cc_default;
  fn_params := ((_strm, (tptr (Tstruct __1173 noattr))) :: nil);
  fn_vars := nil;
  fn_temps := ((_progress_in, tuchar) :: (_progress_out, tuchar) ::
               (_s, (tptr (Tstruct __1293 noattr))) :: (_t'10, tint) ::
               (_t'9, tint) :: (_t'8, tuchar) :: (_t'7, tuchar) ::
               (_t'6, tint) :: (_t'5, tint) :: (_t'4, tuchar) ::
               (_t'3, tint) :: (_t'2, tint) :: (_t'1, tuchar) ::
               (_t'25, tint) :: (_t'24, tint) :: (_t'23, tuint) ::
               (_t'22, tint) :: (_t'21, tuint) :: (_t'20, tint) ::
               (_t'19, tint) :: (_t'18, tuint) :: (_t'17, tint) ::
               (_t'16, tint) :: (_t'15, tuint) ::
               (_t'14, (tptr (Tstruct __1173 noattr))) :: (_t'13, tint) ::
               (_t'12, tint) :: (_t'11, tint) :: nil);
  fn_body :=
(Ssequence
  (Sset _progress_in
    (Ecast (Ecast (Econst_int (Int.repr 0) tint) tuchar) tuchar))
  (Ssequence
    (Sset _progress_out
      (Ecast (Ecast (Econst_int (Int.repr 0) tint) tuchar) tuchar))
    (Ssequence
      (Sset _s
        (Efield
          (Ederef (Etempvar _strm (tptr (Tstruct __1173 noattr)))
            (Tstruct __1173 noattr)) _state (tptr tvoid)))
      (Ssequence
        (Sloop
          (Ssequence
            Sskip
            (Ssequence
              (Ssequence
                (Sset _t'19
                  (Efield
                    (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                      (Tstruct __1293 noattr)) _state tint))
                (Sifthenelse (Ebinop Oeq (Etempvar _t'19 tint)
                               (Econst_int (Int.repr 1) tint) tint)
                  (Ssequence
                    (Ssequence
                      (Scall (Some _t'1)
                        (Evar _copy_output_until_stop (Tfunction
                                                        ((tptr (Tstruct __1293 noattr)) ::
                                                         nil) tuchar
                                                        cc_default))
                        ((Etempvar _s (tptr (Tstruct __1293 noattr))) :: nil))
                      (Sset _progress_out
                        (Ecast
                          (Ebinop Oor (Etempvar _progress_out tuchar)
                            (Etempvar _t'1 tuchar) tint) tuchar)))
                    (Ssequence
                      (Ssequence
                        (Sset _t'24
                          (Efield
                            (Ederef
                              (Etempvar _s (tptr (Tstruct __1293 noattr)))
                              (Tstruct __1293 noattr)) _state_out_pos tint))
                        (Ssequence
                          (Sset _t'25
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                (Tstruct __1293 noattr)) _numZ tint))
                          (Sifthenelse (Ebinop Olt (Etempvar _t'24 tint)
                                         (Etempvar _t'25 tint) tint)
                            Sbreak
                            Sskip)))
                      (Ssequence
                        (Ssequence
                          (Ssequence
                            (Ssequence
                              (Sset _t'22
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                    (Tstruct __1293 noattr)) _mode tint))
                              (Sifthenelse (Ebinop Oeq (Etempvar _t'22 tint)
                                             (Econst_int (Int.repr 4) tint)
                                             tint)
                                (Ssequence
                                  (Sset _t'23
                                    (Efield
                                      (Ederef
                                        (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                        (Tstruct __1293 noattr))
                                      _avail_in_expect tuint))
                                  (Sset _t'2
                                    (Ecast
                                      (Ebinop Oeq (Etempvar _t'23 tuint)
                                        (Econst_int (Int.repr 0) tint) tint)
                                      tbool)))
                                (Sset _t'2 (Econst_int (Int.repr 0) tint))))
                            (Sifthenelse (Etempvar _t'2 tint)
                              (Ssequence
                                (Scall (Some _t'4)
                                  (Evar _isempty_RL (Tfunction
                                                      ((tptr (Tstruct __1293 noattr)) ::
                                                       nil) tuchar
                                                      cc_default))
                                  ((Etempvar _s (tptr (Tstruct __1293 noattr))) ::
                                   nil))
                                (Sset _t'3
                                  (Ecast (Etempvar _t'4 tuchar) tbool)))
                              (Sset _t'3 (Econst_int (Int.repr 0) tint))))
                          (Sifthenelse (Etempvar _t'3 tint) Sbreak Sskip))
                        (Ssequence
                          (Scall None
                            (Evar _prepare_new_block (Tfunction
                                                       ((tptr (Tstruct __1293 noattr)) ::
                                                        nil) tvoid
                                                       cc_default))
                            ((Etempvar _s (tptr (Tstruct __1293 noattr))) ::
                             nil))
                          (Ssequence
                            (Sassign
                              (Efield
                                (Ederef
                                  (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                  (Tstruct __1293 noattr)) _state tint)
                              (Econst_int (Int.repr 2) tint))
                            (Ssequence
                              (Ssequence
                                (Ssequence
                                  (Sset _t'20
                                    (Efield
                                      (Ederef
                                        (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                        (Tstruct __1293 noattr)) _mode tint))
                                  (Sifthenelse (Ebinop Oeq
                                                 (Etempvar _t'20 tint)
                                                 (Econst_int (Int.repr 3) tint)
                                                 tint)
                                    (Ssequence
                                      (Sset _t'21
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                            (Tstruct __1293 noattr))
                                          _avail_in_expect tuint))
                                      (Sset _t'5
                                        (Ecast
                                          (Ebinop Oeq (Etempvar _t'21 tuint)
                                            (Econst_int (Int.repr 0) tint)
                                            tint) tbool)))
                                    (Sset _t'5
                                      (Econst_int (Int.repr 0) tint))))
                                (Sifthenelse (Etempvar _t'5 tint)
                                  (Ssequence
                                    (Scall (Some _t'7)
                                      (Evar _isempty_RL (Tfunction
                                                          ((tptr (Tstruct __1293 noattr)) ::
                                                           nil) tuchar
                                                          cc_default))
                                      ((Etempvar _s (tptr (Tstruct __1293 noattr))) ::
                                       nil))
                                    (Sset _t'6
                                      (Ecast (Etempvar _t'7 tuchar) tbool)))
                                  (Sset _t'6 (Econst_int (Int.repr 0) tint))))
                              (Sifthenelse (Etempvar _t'6 tint) Sbreak Sskip)))))))
                  Sskip))
              (Ssequence
                (Sset _t'11
                  (Efield
                    (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                      (Tstruct __1293 noattr)) _state tint))
                (Sifthenelse (Ebinop Oeq (Etempvar _t'11 tint)
                               (Econst_int (Int.repr 2) tint) tint)
                  (Ssequence
                    (Ssequence
                      (Scall (Some _t'8)
                        (Evar _copy_input_until_stop (Tfunction
                                                       ((tptr (Tstruct __1293 noattr)) ::
                                                        nil) tuchar
                                                       cc_default))
                        ((Etempvar _s (tptr (Tstruct __1293 noattr))) :: nil))
                      (Sset _progress_in
                        (Ecast
                          (Ebinop Oor (Etempvar _progress_in tuchar)
                            (Etempvar _t'8 tuchar) tint) tuchar)))
                    (Ssequence
                      (Ssequence
                        (Sset _t'17
                          (Efield
                            (Ederef
                              (Etempvar _s (tptr (Tstruct __1293 noattr)))
                              (Tstruct __1293 noattr)) _mode tint))
                        (Sifthenelse (Ebinop One (Etempvar _t'17 tint)
                                       (Econst_int (Int.repr 2) tint) tint)
                          (Ssequence
                            (Sset _t'18
                              (Efield
                                (Ederef
                                  (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                  (Tstruct __1293 noattr)) _avail_in_expect
                                tuint))
                            (Sset _t'9
                              (Ecast
                                (Ebinop Oeq (Etempvar _t'18 tuint)
                                  (Econst_int (Int.repr 0) tint) tint) tbool)))
                          (Sset _t'9 (Econst_int (Int.repr 0) tint))))
                      (Sifthenelse (Etempvar _t'9 tint)
                        (Ssequence
                          (Scall None
                            (Evar _flush_RL (Tfunction
                                              ((tptr (Tstruct __1293 noattr)) ::
                                               nil) tvoid cc_default))
                            ((Etempvar _s (tptr (Tstruct __1293 noattr))) ::
                             nil))
                          (Ssequence
                            (Ssequence
                              (Sset _t'16
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                    (Tstruct __1293 noattr)) _mode tint))
                              (Scall None
                                (Evar _BZ2_compressBlock (Tfunction
                                                           ((tptr (Tstruct __1293 noattr)) ::
                                                            tuchar :: nil)
                                                           tvoid cc_default))
                                ((Etempvar _s (tptr (Tstruct __1293 noattr))) ::
                                 (Ecast
                                   (Ebinop Oeq (Etempvar _t'16 tint)
                                     (Econst_int (Int.repr 4) tint) tint)
                                   tuchar) :: nil)))
                            (Sassign
                              (Efield
                                (Ederef
                                  (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                  (Tstruct __1293 noattr)) _state tint)
                              (Econst_int (Int.repr 1) tint))))
                        (Ssequence
                          (Sset _t'12
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                (Tstruct __1293 noattr)) _nblock tint))
                          (Ssequence
                            (Sset _t'13
                              (Efield
                                (Ederef
                                  (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                  (Tstruct __1293 noattr)) _nblockMAX tint))
                            (Sifthenelse (Ebinop Oge (Etempvar _t'12 tint)
                                           (Etempvar _t'13 tint) tint)
                              (Ssequence
                                (Scall None
                                  (Evar _BZ2_compressBlock (Tfunction
                                                             ((tptr (Tstruct __1293 noattr)) ::
                                                              tuchar :: nil)
                                                             tvoid
                                                             cc_default))
                                  ((Etempvar _s (tptr (Tstruct __1293 noattr))) ::
                                   (Ecast (Econst_int (Int.repr 0) tint)
                                     tuchar) :: nil))
                                (Sassign
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                      (Tstruct __1293 noattr)) _state tint)
                                  (Econst_int (Int.repr 1) tint)))
                              (Ssequence
                                (Sset _t'14
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                      (Tstruct __1293 noattr)) _strm
                                    (tptr (Tstruct __1173 noattr))))
                                (Ssequence
                                  (Sset _t'15
                                    (Efield
                                      (Ederef
                                        (Etempvar _t'14 (tptr (Tstruct __1173 noattr)))
                                        (Tstruct __1173 noattr)) _avail_in
                                      tuint))
                                  (Sifthenelse (Ebinop Oeq
                                                 (Etempvar _t'15 tuint)
                                                 (Econst_int (Int.repr 0) tint)
                                                 tint)
                                    Sbreak
                                    Sskip)))))))))
                  Sskip))))
          Sskip)
        (Ssequence
          (Sifthenelse (Etempvar _progress_in tuchar)
            (Sset _t'10 (Econst_int (Int.repr 1) tint))
            (Sset _t'10 (Ecast (Etempvar _progress_out tuchar) tbool)))
          (Sreturn (Some (Etempvar _t'10 tint))))))))
|}.

Definition f_BZ2_bzCompress := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_strm, (tptr (Tstruct __1173 noattr))) :: (_action, tint) ::
                nil);
  fn_vars := nil;
  fn_temps := ((_progress, tuchar) :: (_s, (tptr (Tstruct __1293 noattr))) ::
               (_t'10, tint) :: (_t'9, tuchar) :: (_t'8, tint) ::
               (_t'7, tuchar) :: (_t'6, tint) :: (_t'5, tuchar) ::
               (_t'4, tint) :: (_t'3, tuchar) :: (_t'2, tint) ::
               (_t'1, tuchar) :: (_t'26, (tptr (Tstruct __1173 noattr))) ::
               (_t'25, tuint) :: (_t'24, tuint) :: (_t'23, tuint) ::
               (_t'22, (tptr (Tstruct __1173 noattr))) :: (_t'21, tuint) ::
               (_t'20, tuint) :: (_t'19, tint) :: (_t'18, tint) ::
               (_t'17, tuint) :: (_t'16, (tptr (Tstruct __1173 noattr))) ::
               (_t'15, tuint) :: (_t'14, tuint) :: (_t'13, tint) ::
               (_t'12, tint) :: (_t'11, tint) :: nil);
  fn_body :=
(Ssequence
  (Sifthenelse (Ebinop Oeq (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                 (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
    (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 2) tint) tint)))
    Sskip)
  (Ssequence
    (Sset _s
      (Efield
        (Ederef (Etempvar _strm (tptr (Tstruct __1173 noattr)))
          (Tstruct __1173 noattr)) _state (tptr tvoid)))
    (Ssequence
      (Sifthenelse (Ebinop Oeq (Etempvar _s (tptr (Tstruct __1293 noattr)))
                     (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                     tint)
        (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 2) tint) tint)))
        Sskip)
      (Ssequence
        (Ssequence
          (Sset _t'26
            (Efield
              (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                (Tstruct __1293 noattr)) _strm
              (tptr (Tstruct __1173 noattr))))
          (Sifthenelse (Ebinop One
                         (Etempvar _t'26 (tptr (Tstruct __1173 noattr)))
                         (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                         tint)
            (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 2) tint) tint)))
            Sskip))
        (Ssequence
          (Slabel _preswitch
            (Ssequence
              (Sset _t'11
                (Efield
                  (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                    (Tstruct __1293 noattr)) _mode tint))
              (Sswitch (Etempvar _t'11 tint)
                (LScons (Some 1)
                  (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 1) tint)
                                   tint)))
                  (LScons (Some 2)
                    (Sifthenelse (Ebinop Oeq (Etempvar _action tint)
                                   (Econst_int (Int.repr 0) tint) tint)
                      (Ssequence
                        (Ssequence
                          (Scall (Some _t'1)
                            (Evar _handle_compress (Tfunction
                                                     ((tptr (Tstruct __1173 noattr)) ::
                                                      nil) tuchar cc_default))
                            ((Etempvar _strm (tptr (Tstruct __1173 noattr))) ::
                             nil))
                          (Sset _progress
                            (Ecast (Etempvar _t'1 tuchar) tuchar)))
                        (Ssequence
                          (Sifthenelse (Etempvar _progress tuchar)
                            (Sset _t'2
                              (Ecast (Econst_int (Int.repr 1) tint) tint))
                            (Sset _t'2
                              (Ecast
                                (Eunop Oneg (Econst_int (Int.repr 2) tint)
                                  tint) tint)))
                          (Sreturn (Some (Etempvar _t'2 tint)))))
                      (Sifthenelse (Ebinop Oeq (Etempvar _action tint)
                                     (Econst_int (Int.repr 1) tint) tint)
                        (Ssequence
                          (Ssequence
                            (Sset _t'25
                              (Efield
                                (Ederef
                                  (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                                  (Tstruct __1173 noattr)) _avail_in tuint))
                            (Sassign
                              (Efield
                                (Ederef
                                  (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                  (Tstruct __1293 noattr)) _avail_in_expect
                                tuint) (Etempvar _t'25 tuint)))
                          (Ssequence
                            (Sassign
                              (Efield
                                (Ederef
                                  (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                  (Tstruct __1293 noattr)) _mode tint)
                              (Econst_int (Int.repr 3) tint))
                            (Sgoto _preswitch)))
                        (Sifthenelse (Ebinop Oeq (Etempvar _action tint)
                                       (Econst_int (Int.repr 2) tint) tint)
                          (Ssequence
                            (Ssequence
                              (Sset _t'24
                                (Efield
                                  (Ederef
                                    (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                                    (Tstruct __1173 noattr)) _avail_in tuint))
                              (Sassign
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                    (Tstruct __1293 noattr)) _avail_in_expect
                                  tuint) (Etempvar _t'24 tuint)))
                            (Ssequence
                              (Sassign
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                    (Tstruct __1293 noattr)) _mode tint)
                                (Econst_int (Int.repr 4) tint))
                              (Sgoto _preswitch)))
                          (Sreturn (Some (Eunop Oneg
                                           (Econst_int (Int.repr 2) tint)
                                           tint))))))
                    (LScons (Some 3)
                      (Ssequence
                        (Sifthenelse (Ebinop One (Etempvar _action tint)
                                       (Econst_int (Int.repr 1) tint) tint)
                          (Sreturn (Some (Eunop Oneg
                                           (Econst_int (Int.repr 1) tint)
                                           tint)))
                          Sskip)
                        (Ssequence
                          (Ssequence
                            (Sset _t'21
                              (Efield
                                (Ederef
                                  (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                  (Tstruct __1293 noattr)) _avail_in_expect
                                tuint))
                            (Ssequence
                              (Sset _t'22
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                    (Tstruct __1293 noattr)) _strm
                                  (tptr (Tstruct __1173 noattr))))
                              (Ssequence
                                (Sset _t'23
                                  (Efield
                                    (Ederef
                                      (Etempvar _t'22 (tptr (Tstruct __1173 noattr)))
                                      (Tstruct __1173 noattr)) _avail_in
                                    tuint))
                                (Sifthenelse (Ebinop One
                                               (Etempvar _t'21 tuint)
                                               (Etempvar _t'23 tuint) tint)
                                  (Sreturn (Some (Eunop Oneg
                                                   (Econst_int (Int.repr 1) tint)
                                                   tint)))
                                  Sskip))))
                          (Ssequence
                            (Ssequence
                              (Scall (Some _t'3)
                                (Evar _handle_compress (Tfunction
                                                         ((tptr (Tstruct __1173 noattr)) ::
                                                          nil) tuchar
                                                         cc_default))
                                ((Etempvar _strm (tptr (Tstruct __1173 noattr))) ::
                                 nil))
                              (Sset _progress
                                (Ecast (Etempvar _t'3 tuchar) tuchar)))
                            (Ssequence
                              (Ssequence
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'20
                                      (Efield
                                        (Ederef
                                          (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                          (Tstruct __1293 noattr))
                                        _avail_in_expect tuint))
                                    (Sifthenelse (Ebinop Ogt
                                                   (Etempvar _t'20 tuint)
                                                   (Econst_int (Int.repr 0) tint)
                                                   tint)
                                      (Sset _t'4
                                        (Econst_int (Int.repr 1) tint))
                                      (Ssequence
                                        (Scall (Some _t'5)
                                          (Evar _isempty_RL (Tfunction
                                                              ((tptr (Tstruct __1293 noattr)) ::
                                                               nil) tuchar
                                                              cc_default))
                                          ((Etempvar _s (tptr (Tstruct __1293 noattr))) ::
                                           nil))
                                        (Sset _t'4
                                          (Ecast
                                            (Eunop Onotbool
                                              (Etempvar _t'5 tuchar) tint)
                                            tbool)))))
                                  (Sifthenelse (Etempvar _t'4 tint)
                                    (Sset _t'6
                                      (Econst_int (Int.repr 1) tint))
                                    (Ssequence
                                      (Sset _t'18
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                            (Tstruct __1293 noattr))
                                          _state_out_pos tint))
                                      (Ssequence
                                        (Sset _t'19
                                          (Efield
                                            (Ederef
                                              (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                              (Tstruct __1293 noattr)) _numZ
                                            tint))
                                        (Sset _t'6
                                          (Ecast
                                            (Ebinop Olt (Etempvar _t'18 tint)
                                              (Etempvar _t'19 tint) tint)
                                            tbool))))))
                                (Sifthenelse (Etempvar _t'6 tint)
                                  (Sreturn (Some (Econst_int (Int.repr 2) tint)))
                                  Sskip))
                              (Ssequence
                                (Sassign
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                      (Tstruct __1293 noattr)) _mode tint)
                                  (Econst_int (Int.repr 2) tint))
                                (Sreturn (Some (Econst_int (Int.repr 1) tint))))))))
                      (LScons (Some 4)
                        (Ssequence
                          (Sifthenelse (Ebinop One (Etempvar _action tint)
                                         (Econst_int (Int.repr 2) tint) tint)
                            (Sreturn (Some (Eunop Oneg
                                             (Econst_int (Int.repr 1) tint)
                                             tint)))
                            Sskip)
                          (Ssequence
                            (Ssequence
                              (Sset _t'15
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                    (Tstruct __1293 noattr)) _avail_in_expect
                                  tuint))
                              (Ssequence
                                (Sset _t'16
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                      (Tstruct __1293 noattr)) _strm
                                    (tptr (Tstruct __1173 noattr))))
                                (Ssequence
                                  (Sset _t'17
                                    (Efield
                                      (Ederef
                                        (Etempvar _t'16 (tptr (Tstruct __1173 noattr)))
                                        (Tstruct __1173 noattr)) _avail_in
                                      tuint))
                                  (Sifthenelse (Ebinop One
                                                 (Etempvar _t'15 tuint)
                                                 (Etempvar _t'17 tuint) tint)
                                    (Sreturn (Some (Eunop Oneg
                                                     (Econst_int (Int.repr 1) tint)
                                                     tint)))
                                    Sskip))))
                            (Ssequence
                              (Ssequence
                                (Scall (Some _t'7)
                                  (Evar _handle_compress (Tfunction
                                                           ((tptr (Tstruct __1173 noattr)) ::
                                                            nil) tuchar
                                                           cc_default))
                                  ((Etempvar _strm (tptr (Tstruct __1173 noattr))) ::
                                   nil))
                                (Sset _progress
                                  (Ecast (Etempvar _t'7 tuchar) tuchar)))
                              (Ssequence
                                (Sifthenelse (Eunop Onotbool
                                               (Etempvar _progress tuchar)
                                               tint)
                                  (Sreturn (Some (Eunop Oneg
                                                   (Econst_int (Int.repr 1) tint)
                                                   tint)))
                                  Sskip)
                                (Ssequence
                                  (Ssequence
                                    (Ssequence
                                      (Ssequence
                                        (Sset _t'14
                                          (Efield
                                            (Ederef
                                              (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                              (Tstruct __1293 noattr))
                                            _avail_in_expect tuint))
                                        (Sifthenelse (Ebinop Ogt
                                                       (Etempvar _t'14 tuint)
                                                       (Econst_int (Int.repr 0) tint)
                                                       tint)
                                          (Sset _t'8
                                            (Econst_int (Int.repr 1) tint))
                                          (Ssequence
                                            (Scall (Some _t'9)
                                              (Evar _isempty_RL (Tfunction
                                                                  ((tptr (Tstruct __1293 noattr)) ::
                                                                   nil)
                                                                  tuchar
                                                                  cc_default))
                                              ((Etempvar _s (tptr (Tstruct __1293 noattr))) ::
                                               nil))
                                            (Sset _t'8
                                              (Ecast
                                                (Eunop Onotbool
                                                  (Etempvar _t'9 tuchar)
                                                  tint) tbool)))))
                                      (Sifthenelse (Etempvar _t'8 tint)
                                        (Sset _t'10
                                          (Econst_int (Int.repr 1) tint))
                                        (Ssequence
                                          (Sset _t'12
                                            (Efield
                                              (Ederef
                                                (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                                (Tstruct __1293 noattr))
                                              _state_out_pos tint))
                                          (Ssequence
                                            (Sset _t'13
                                              (Efield
                                                (Ederef
                                                  (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                                  (Tstruct __1293 noattr))
                                                _numZ tint))
                                            (Sset _t'10
                                              (Ecast
                                                (Ebinop Olt
                                                  (Etempvar _t'12 tint)
                                                  (Etempvar _t'13 tint) tint)
                                                tbool))))))
                                    (Sifthenelse (Etempvar _t'10 tint)
                                      (Sreturn (Some (Econst_int (Int.repr 3) tint)))
                                      Sskip))
                                  (Ssequence
                                    (Sassign
                                      (Efield
                                        (Ederef
                                          (Etempvar _s (tptr (Tstruct __1293 noattr)))
                                          (Tstruct __1293 noattr)) _mode
                                        tint) (Econst_int (Int.repr 1) tint))
                                    (Sreturn (Some (Econst_int (Int.repr 4) tint)))))))))
                        LSnil)))))))
          (Sreturn (Some (Econst_int (Int.repr 0) tint))))))))
|}.

Definition f_BZ2_bzCompressEnd := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_strm, (tptr (Tstruct __1173 noattr))) :: nil);
  fn_vars := nil;
  fn_temps := ((_s, (tptr (Tstruct __1293 noattr))) ::
               (_t'16, (tptr (Tstruct __1173 noattr))) ::
               (_t'15, (tptr tuint)) :: (_t'14, (tptr tvoid)) ::
               (_t'13,
                (tptr (Tfunction ((tptr tvoid) :: (tptr tvoid) :: nil) tvoid
                        cc_default))) :: (_t'12, (tptr tuint)) ::
               (_t'11, (tptr tuint)) :: (_t'10, (tptr tvoid)) ::
               (_t'9,
                (tptr (Tfunction ((tptr tvoid) :: (tptr tvoid) :: nil) tvoid
                        cc_default))) :: (_t'8, (tptr tuint)) ::
               (_t'7, (tptr tuint)) :: (_t'6, (tptr tvoid)) ::
               (_t'5,
                (tptr (Tfunction ((tptr tvoid) :: (tptr tvoid) :: nil) tvoid
                        cc_default))) :: (_t'4, (tptr tuint)) ::
               (_t'3, (tptr tvoid)) :: (_t'2, (tptr tvoid)) ::
               (_t'1,
                (tptr (Tfunction ((tptr tvoid) :: (tptr tvoid) :: nil) tvoid
                        cc_default))) :: nil);
  fn_body :=
(Ssequence
  (Sifthenelse (Ebinop Oeq (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                 (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
    (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 2) tint) tint)))
    Sskip)
  (Ssequence
    (Sset _s
      (Efield
        (Ederef (Etempvar _strm (tptr (Tstruct __1173 noattr)))
          (Tstruct __1173 noattr)) _state (tptr tvoid)))
    (Ssequence
      (Sifthenelse (Ebinop Oeq (Etempvar _s (tptr (Tstruct __1293 noattr)))
                     (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                     tint)
        (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 2) tint) tint)))
        Sskip)
      (Ssequence
        (Ssequence
          (Sset _t'16
            (Efield
              (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                (Tstruct __1293 noattr)) _strm
              (tptr (Tstruct __1173 noattr))))
          (Sifthenelse (Ebinop One
                         (Etempvar _t'16 (tptr (Tstruct __1173 noattr)))
                         (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                         tint)
            (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 2) tint) tint)))
            Sskip))
        (Ssequence
          (Ssequence
            (Sset _t'12
              (Efield
                (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                  (Tstruct __1293 noattr)) _arr1 (tptr tuint)))
            (Sifthenelse (Ebinop One (Etempvar _t'12 (tptr tuint))
                           (Ecast (Econst_int (Int.repr 0) tint)
                             (tptr tvoid)) tint)
              (Ssequence
                (Sset _t'13
                  (Efield
                    (Ederef (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                      (Tstruct __1173 noattr)) _bzfree
                    (tptr (Tfunction ((tptr tvoid) :: (tptr tvoid) :: nil)
                            tvoid cc_default))))
                (Ssequence
                  (Sset _t'14
                    (Efield
                      (Ederef (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                        (Tstruct __1173 noattr)) _opaque (tptr tvoid)))
                  (Ssequence
                    (Sset _t'15
                      (Efield
                        (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                          (Tstruct __1293 noattr)) _arr1 (tptr tuint)))
                    (Scall None
                      (Etempvar _t'13 (tptr (Tfunction
                                              ((tptr tvoid) ::
                                               (tptr tvoid) :: nil) tvoid
                                              cc_default)))
                      ((Etempvar _t'14 (tptr tvoid)) ::
                       (Etempvar _t'15 (tptr tuint)) :: nil)))))
              Sskip))
          (Ssequence
            (Ssequence
              (Sset _t'8
                (Efield
                  (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                    (Tstruct __1293 noattr)) _arr2 (tptr tuint)))
              (Sifthenelse (Ebinop One (Etempvar _t'8 (tptr tuint))
                             (Ecast (Econst_int (Int.repr 0) tint)
                               (tptr tvoid)) tint)
                (Ssequence
                  (Sset _t'9
                    (Efield
                      (Ederef (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                        (Tstruct __1173 noattr)) _bzfree
                      (tptr (Tfunction ((tptr tvoid) :: (tptr tvoid) :: nil)
                              tvoid cc_default))))
                  (Ssequence
                    (Sset _t'10
                      (Efield
                        (Ederef
                          (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                          (Tstruct __1173 noattr)) _opaque (tptr tvoid)))
                    (Ssequence
                      (Sset _t'11
                        (Efield
                          (Ederef
                            (Etempvar _s (tptr (Tstruct __1293 noattr)))
                            (Tstruct __1293 noattr)) _arr2 (tptr tuint)))
                      (Scall None
                        (Etempvar _t'9 (tptr (Tfunction
                                               ((tptr tvoid) ::
                                                (tptr tvoid) :: nil) tvoid
                                               cc_default)))
                        ((Etempvar _t'10 (tptr tvoid)) ::
                         (Etempvar _t'11 (tptr tuint)) :: nil)))))
                Sskip))
            (Ssequence
              (Ssequence
                (Sset _t'4
                  (Efield
                    (Ederef (Etempvar _s (tptr (Tstruct __1293 noattr)))
                      (Tstruct __1293 noattr)) _ftab (tptr tuint)))
                (Sifthenelse (Ebinop One (Etempvar _t'4 (tptr tuint))
                               (Ecast (Econst_int (Int.repr 0) tint)
                                 (tptr tvoid)) tint)
                  (Ssequence
                    (Sset _t'5
                      (Efield
                        (Ederef
                          (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                          (Tstruct __1173 noattr)) _bzfree
                        (tptr (Tfunction
                                ((tptr tvoid) :: (tptr tvoid) :: nil) tvoid
                                cc_default))))
                    (Ssequence
                      (Sset _t'6
                        (Efield
                          (Ederef
                            (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                            (Tstruct __1173 noattr)) _opaque (tptr tvoid)))
                      (Ssequence
                        (Sset _t'7
                          (Efield
                            (Ederef
                              (Etempvar _s (tptr (Tstruct __1293 noattr)))
                              (Tstruct __1293 noattr)) _ftab (tptr tuint)))
                        (Scall None
                          (Etempvar _t'5 (tptr (Tfunction
                                                 ((tptr tvoid) ::
                                                  (tptr tvoid) :: nil) tvoid
                                                 cc_default)))
                          ((Etempvar _t'6 (tptr tvoid)) ::
                           (Etempvar _t'7 (tptr tuint)) :: nil)))))
                  Sskip))
              (Ssequence
                (Ssequence
                  (Sset _t'1
                    (Efield
                      (Ederef (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                        (Tstruct __1173 noattr)) _bzfree
                      (tptr (Tfunction ((tptr tvoid) :: (tptr tvoid) :: nil)
                              tvoid cc_default))))
                  (Ssequence
                    (Sset _t'2
                      (Efield
                        (Ederef
                          (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                          (Tstruct __1173 noattr)) _opaque (tptr tvoid)))
                    (Ssequence
                      (Sset _t'3
                        (Efield
                          (Ederef
                            (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                            (Tstruct __1173 noattr)) _state (tptr tvoid)))
                      (Scall None
                        (Etempvar _t'1 (tptr (Tfunction
                                               ((tptr tvoid) ::
                                                (tptr tvoid) :: nil) tvoid
                                               cc_default)))
                        ((Etempvar _t'2 (tptr tvoid)) ::
                         (Etempvar _t'3 (tptr tvoid)) :: nil)))))
                (Ssequence
                  (Sassign
                    (Efield
                      (Ederef (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                        (Tstruct __1173 noattr)) _state (tptr tvoid))
                    (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
                  (Sreturn (Some (Econst_int (Int.repr 0) tint))))))))))))
|}.

Definition f_BZ2_bzDecompressInit := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_strm, (tptr (Tstruct __1173 noattr))) ::
                (_verbosity, tint) :: (_small, tint) :: nil);
  fn_vars := nil;
  fn_temps := ((_s, (tptr (Tstruct __1313 noattr))) ::
               (_t'4, (tptr tvoid)) :: (_t'3, tint) :: (_t'2, tint) ::
               (_t'1, tint) ::
               (_t'8,
                (tptr (Tfunction ((tptr tvoid) :: tint :: tint :: nil)
                        (tptr tvoid) cc_default))) ::
               (_t'7,
                (tptr (Tfunction ((tptr tvoid) :: (tptr tvoid) :: nil) tvoid
                        cc_default))) :: (_t'6, (tptr tvoid)) ::
               (_t'5,
                (tptr (Tfunction ((tptr tvoid) :: tint :: tint :: nil)
                        (tptr tvoid) cc_default))) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Scall (Some _t'1) (Evar _bz_config_ok (Tfunction nil tint cc_default))
      nil)
    (Sifthenelse (Eunop Onotbool (Etempvar _t'1 tint) tint)
      (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 9) tint) tint)))
      Sskip))
  (Ssequence
    (Sifthenelse (Ebinop Oeq (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                   (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
      (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 2) tint) tint)))
      Sskip)
    (Ssequence
      (Ssequence
        (Sifthenelse (Ebinop One (Etempvar _small tint)
                       (Econst_int (Int.repr 0) tint) tint)
          (Sset _t'2
            (Ecast
              (Ebinop One (Etempvar _small tint)
                (Econst_int (Int.repr 1) tint) tint) tbool))
          (Sset _t'2 (Econst_int (Int.repr 0) tint)))
        (Sifthenelse (Etempvar _t'2 tint)
          (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 2) tint) tint)))
          Sskip))
      (Ssequence
        (Ssequence
          (Sifthenelse (Ebinop Olt (Etempvar _verbosity tint)
                         (Econst_int (Int.repr 0) tint) tint)
            (Sset _t'3 (Econst_int (Int.repr 1) tint))
            (Sset _t'3
              (Ecast
                (Ebinop Ogt (Etempvar _verbosity tint)
                  (Econst_int (Int.repr 4) tint) tint) tbool)))
          (Sifthenelse (Etempvar _t'3 tint)
            (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 2) tint) tint)))
            Sskip))
        (Ssequence
          (Ssequence
            (Sset _t'8
              (Efield
                (Ederef (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                  (Tstruct __1173 noattr)) _bzalloc
                (tptr (Tfunction ((tptr tvoid) :: tint :: tint :: nil)
                        (tptr tvoid) cc_default))))
            (Sifthenelse (Ebinop Oeq
                           (Etempvar _t'8 (tptr (Tfunction
                                                  ((tptr tvoid) :: tint ::
                                                   tint :: nil) (tptr tvoid)
                                                  cc_default)))
                           (Ecast (Econst_int (Int.repr 0) tint)
                             (tptr tvoid)) tint)
              (Sassign
                (Efield
                  (Ederef (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                    (Tstruct __1173 noattr)) _bzalloc
                  (tptr (Tfunction ((tptr tvoid) :: tint :: tint :: nil)
                          (tptr tvoid) cc_default)))
                (Evar _default_bzalloc (Tfunction
                                         ((tptr tvoid) :: tint :: tint ::
                                          nil) (tptr tvoid) cc_default)))
              Sskip))
          (Ssequence
            (Ssequence
              (Sset _t'7
                (Efield
                  (Ederef (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                    (Tstruct __1173 noattr)) _bzfree
                  (tptr (Tfunction ((tptr tvoid) :: (tptr tvoid) :: nil)
                          tvoid cc_default))))
              (Sifthenelse (Ebinop Oeq
                             (Etempvar _t'7 (tptr (Tfunction
                                                    ((tptr tvoid) ::
                                                     (tptr tvoid) :: nil)
                                                    tvoid cc_default)))
                             (Ecast (Econst_int (Int.repr 0) tint)
                               (tptr tvoid)) tint)
                (Sassign
                  (Efield
                    (Ederef (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                      (Tstruct __1173 noattr)) _bzfree
                    (tptr (Tfunction ((tptr tvoid) :: (tptr tvoid) :: nil)
                            tvoid cc_default)))
                  (Evar _default_bzfree (Tfunction
                                          ((tptr tvoid) :: (tptr tvoid) ::
                                           nil) tvoid cc_default)))
                Sskip))
            (Ssequence
              (Ssequence
                (Ssequence
                  (Sset _t'5
                    (Efield
                      (Ederef (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                        (Tstruct __1173 noattr)) _bzalloc
                      (tptr (Tfunction ((tptr tvoid) :: tint :: tint :: nil)
                              (tptr tvoid) cc_default))))
                  (Ssequence
                    (Sset _t'6
                      (Efield
                        (Ederef
                          (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                          (Tstruct __1173 noattr)) _opaque (tptr tvoid)))
                    (Scall (Some _t'4)
                      (Etempvar _t'5 (tptr (Tfunction
                                             ((tptr tvoid) :: tint :: tint ::
                                              nil) (tptr tvoid) cc_default)))
                      ((Etempvar _t'6 (tptr tvoid)) ::
                       (Esizeof (Tstruct __1313 noattr) tulong) ::
                       (Econst_int (Int.repr 1) tint) :: nil))))
                (Sset _s (Etempvar _t'4 (tptr tvoid))))
              (Ssequence
                (Sifthenelse (Ebinop Oeq
                               (Etempvar _s (tptr (Tstruct __1313 noattr)))
                               (Ecast (Econst_int (Int.repr 0) tint)
                                 (tptr tvoid)) tint)
                  (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 3) tint)
                                   tint)))
                  Sskip)
                (Ssequence
                  (Sassign
                    (Efield
                      (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                        (Tstruct __1313 noattr)) _strm
                      (tptr (Tstruct __1173 noattr)))
                    (Etempvar _strm (tptr (Tstruct __1173 noattr))))
                  (Ssequence
                    (Sassign
                      (Efield
                        (Ederef
                          (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                          (Tstruct __1173 noattr)) _state (tptr tvoid))
                      (Etempvar _s (tptr (Tstruct __1313 noattr))))
                    (Ssequence
                      (Sassign
                        (Efield
                          (Ederef
                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                            (Tstruct __1313 noattr)) _state tint)
                        (Econst_int (Int.repr 10) tint))
                      (Ssequence
                        (Sassign
                          (Efield
                            (Ederef
                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                              (Tstruct __1313 noattr)) _bsLive tint)
                          (Econst_int (Int.repr 0) tint))
                        (Ssequence
                          (Sassign
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                (Tstruct __1313 noattr)) _bsBuff tuint)
                            (Econst_int (Int.repr 0) tint))
                          (Ssequence
                            (Sassign
                              (Efield
                                (Ederef
                                  (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                  (Tstruct __1313 noattr))
                                _calculatedCombinedCRC tuint)
                              (Econst_int (Int.repr 0) tint))
                            (Ssequence
                              (Sassign
                                (Efield
                                  (Ederef
                                    (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                                    (Tstruct __1173 noattr)) _total_in_lo32
                                  tuint) (Econst_int (Int.repr 0) tint))
                              (Ssequence
                                (Sassign
                                  (Efield
                                    (Ederef
                                      (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                                      (Tstruct __1173 noattr)) _total_in_hi32
                                    tuint) (Econst_int (Int.repr 0) tint))
                                (Ssequence
                                  (Sassign
                                    (Efield
                                      (Ederef
                                        (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                                        (Tstruct __1173 noattr))
                                      _total_out_lo32 tuint)
                                    (Econst_int (Int.repr 0) tint))
                                  (Ssequence
                                    (Sassign
                                      (Efield
                                        (Ederef
                                          (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                                          (Tstruct __1173 noattr))
                                        _total_out_hi32 tuint)
                                      (Econst_int (Int.repr 0) tint))
                                    (Ssequence
                                      (Sassign
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                            (Tstruct __1313 noattr))
                                          _smallDecompress tuchar)
                                        (Ecast (Etempvar _small tint) tuchar))
                                      (Ssequence
                                        (Sassign
                                          (Efield
                                            (Ederef
                                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                              (Tstruct __1313 noattr)) _ll4
                                            (tptr tuchar))
                                          (Ecast
                                            (Econst_int (Int.repr 0) tint)
                                            (tptr tvoid)))
                                        (Ssequence
                                          (Sassign
                                            (Efield
                                              (Ederef
                                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                (Tstruct __1313 noattr))
                                              _ll16 (tptr tushort))
                                            (Ecast
                                              (Econst_int (Int.repr 0) tint)
                                              (tptr tvoid)))
                                          (Ssequence
                                            (Sassign
                                              (Efield
                                                (Ederef
                                                  (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                  (Tstruct __1313 noattr))
                                                _tt (tptr tuint))
                                              (Ecast
                                                (Econst_int (Int.repr 0) tint)
                                                (tptr tvoid)))
                                            (Ssequence
                                              (Sassign
                                                (Efield
                                                  (Ederef
                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                    (Tstruct __1313 noattr))
                                                  _currBlockNo tint)
                                                (Econst_int (Int.repr 0) tint))
                                              (Ssequence
                                                (Sassign
                                                  (Efield
                                                    (Ederef
                                                      (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                      (Tstruct __1313 noattr))
                                                    _verbosity tint)
                                                  (Etempvar _verbosity tint))
                                                (Sreturn (Some (Econst_int (Int.repr 0) tint)))))))))))))))))))))))))))
|}.

Definition f_unRLE_obuf_to_output_FAST := {|
  fn_return := tuchar;
  fn_callconv := cc_default;
  fn_params := ((_s, (tptr (Tstruct __1313 noattr))) :: nil);
  fn_vars := nil;
  fn_temps := ((_k1, tuchar) :: (_c_calculatedBlockCRC, tuint) ::
               (_c_state_out_ch, tuchar) :: (_c_state_out_len, tint) ::
               (_c_nblock_used, tint) :: (_c_k0, tint) ::
               (_c_tt, (tptr tuint)) :: (_c_tPos, tuint) ::
               (_cs_next_out, (tptr tschar)) :: (_cs_avail_out, tuint) ::
               (_ro_blockSize100k, tint) :: (_avail_out_INIT, tuint) ::
               (_s_save_nblockPP, tint) :: (_total_out_lo32_old, tuint) ::
               (_t'5, tint) :: (_t'4, tint) :: (_t'3, tint) ::
               (_t'2, tint) :: (_t'1, tint) :: (_t'138, tuint) ::
               (_t'137, (tptr (Tstruct __1173 noattr))) :: (_t'136, tint) ::
               (_t'135, tuchar) :: (_t'134, (tptr tschar)) ::
               (_t'133, (tptr (Tstruct __1173 noattr))) :: (_t'132, tuint) ::
               (_t'131, tuchar) :: (_t'130, tuint) :: (_t'129, tuint) ::
               (_t'128, tint) :: (_t'127, (tptr tschar)) ::
               (_t'126, (tptr (Tstruct __1173 noattr))) ::
               (_t'125, (tptr (Tstruct __1173 noattr))) :: (_t'124, tuint) ::
               (_t'123, (tptr (Tstruct __1173 noattr))) ::
               (_t'122, (tptr (Tstruct __1173 noattr))) :: (_t'121, tuint) ::
               (_t'120, (tptr (Tstruct __1173 noattr))) ::
               (_t'119, (tptr (Tstruct __1173 noattr))) :: (_t'118, tuint) ::
               (_t'117, (tptr (Tstruct __1173 noattr))) ::
               (_t'116, (tptr (Tstruct __1173 noattr))) :: (_t'115, tuint) ::
               (_t'114, (tptr (Tstruct __1173 noattr))) :: (_t'113, tint) ::
               (_t'112, tint) :: (_t'111, tint) :: (_t'110, tint) ::
               (_t'109, tint) :: (_t'108, tint) :: (_t'107, tuint) ::
               (_t'106, tuint) :: (_t'105, tuint) ::
               (_t'104, (tptr tuint)) :: (_t'103, tuint) ::
               (_t'102, tuint) :: (_t'101, tint) :: (_t'100, tint) ::
               (_t'99, tint) :: (_t'98, tint) :: (_t'97, tint) ::
               (_t'96, tint) :: (_t'95, tint) :: (_t'94, tint) ::
               (_t'93, tint) :: (_t'92, tint) :: (_t'91, tint) ::
               (_t'90, tint) :: (_t'89, tuint) :: (_t'88, tuint) ::
               (_t'87, tuint) :: (_t'86, (tptr tuint)) :: (_t'85, tuint) ::
               (_t'84, tuint) :: (_t'83, tint) :: (_t'82, tint) ::
               (_t'81, tint) :: (_t'80, tint) :: (_t'79, tint) ::
               (_t'78, tint) :: (_t'77, tint) :: (_t'76, tint) ::
               (_t'75, tint) :: (_t'74, tint) :: (_t'73, tint) ::
               (_t'72, tint) :: (_t'71, tuint) :: (_t'70, tuint) ::
               (_t'69, tuint) :: (_t'68, (tptr tuint)) :: (_t'67, tuint) ::
               (_t'66, tuint) :: (_t'65, tint) :: (_t'64, tint) ::
               (_t'63, tint) :: (_t'62, tint) :: (_t'61, tint) ::
               (_t'60, tint) :: (_t'59, tint) :: (_t'58, tint) ::
               (_t'57, tint) :: (_t'56, tint) :: (_t'55, tint) ::
               (_t'54, tint) :: (_t'53, tuint) :: (_t'52, tuint) ::
               (_t'51, tuint) :: (_t'50, (tptr tuint)) :: (_t'49, tuint) ::
               (_t'48, tuint) :: (_t'47, tint) :: (_t'46, tint) ::
               (_t'45, tint) :: (_t'44, tint) :: (_t'43, tint) ::
               (_t'42, tint) :: (_t'41, tint) :: (_t'40, tint) ::
               (_t'39, tint) :: (_t'38, tuint) :: (_t'37, tuint) ::
               (_t'36, tuint) :: (_t'35, (tptr tuint)) :: (_t'34, tuint) ::
               (_t'33, tuint) :: (_t'32, tint) :: (_t'31, tint) ::
               (_t'30, tint) :: (_t'29, tint) :: (_t'28, tint) ::
               (_t'27, tint) :: (_t'26, tint) :: (_t'25, tint) ::
               (_t'24, tint) :: (_t'23, tuchar) ::
               (_t'22, (tptr (Tstruct __1173 noattr))) ::
               (_t'21, (tptr (Tstruct __1173 noattr))) :: (_t'20, tint) ::
               (_t'19, tuint) :: (_t'18, tuint) ::
               (_t'17, (tptr (Tstruct __1173 noattr))) :: (_t'16, tuint) ::
               (_t'15, (tptr (Tstruct __1173 noattr))) ::
               (_t'14, (tptr (Tstruct __1173 noattr))) :: (_t'13, tuint) ::
               (_t'12, (tptr (Tstruct __1173 noattr))) ::
               (_t'11, (tptr (Tstruct __1173 noattr))) :: (_t'10, tuint) ::
               (_t'9, (tptr (Tstruct __1173 noattr))) ::
               (_t'8, (tptr (Tstruct __1173 noattr))) ::
               (_t'7, (tptr (Tstruct __1173 noattr))) :: (_t'6, tuchar) ::
               nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'6
      (Efield
        (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
          (Tstruct __1313 noattr)) _blockRandomised tuchar))
    (Sifthenelse (Etempvar _t'6 tuchar)
      (Sloop
        (Ssequence
          Sskip
          (Ssequence
            (Sloop
              (Ssequence
                Sskip
                (Ssequence
                  (Ssequence
                    (Sset _t'137
                      (Efield
                        (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                          (Tstruct __1313 noattr)) _strm
                        (tptr (Tstruct __1173 noattr))))
                    (Ssequence
                      (Sset _t'138
                        (Efield
                          (Ederef
                            (Etempvar _t'137 (tptr (Tstruct __1173 noattr)))
                            (Tstruct __1173 noattr)) _avail_out tuint))
                      (Sifthenelse (Ebinop Oeq (Etempvar _t'138 tuint)
                                     (Econst_int (Int.repr 0) tint) tint)
                        (Sreturn (Some (Ecast (Econst_int (Int.repr 0) tint)
                                         tuchar)))
                        Sskip)))
                  (Ssequence
                    (Ssequence
                      (Sset _t'136
                        (Efield
                          (Ederef
                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                            (Tstruct __1313 noattr)) _state_out_len tint))
                      (Sifthenelse (Ebinop Oeq (Etempvar _t'136 tint)
                                     (Econst_int (Int.repr 0) tint) tint)
                        Sbreak
                        Sskip))
                    (Ssequence
                      (Ssequence
                        (Sset _t'133
                          (Efield
                            (Ederef
                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                              (Tstruct __1313 noattr)) _strm
                            (tptr (Tstruct __1173 noattr))))
                        (Ssequence
                          (Sset _t'134
                            (Efield
                              (Ederef
                                (Etempvar _t'133 (tptr (Tstruct __1173 noattr)))
                                (Tstruct __1173 noattr)) _next_out
                              (tptr tschar)))
                          (Ssequence
                            (Sset _t'135
                              (Efield
                                (Ederef
                                  (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                  (Tstruct __1313 noattr)) _state_out_ch
                                tuchar))
                            (Sassign
                              (Ederef
                                (Ecast (Etempvar _t'134 (tptr tschar))
                                  (tptr tuchar)) tuchar)
                              (Etempvar _t'135 tuchar)))))
                      (Ssequence
                        (Ssequence
                          (Sset _t'129
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                (Tstruct __1313 noattr)) _calculatedBlockCRC
                              tuint))
                          (Ssequence
                            (Sset _t'130
                              (Efield
                                (Ederef
                                  (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                  (Tstruct __1313 noattr))
                                _calculatedBlockCRC tuint))
                            (Ssequence
                              (Sset _t'131
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                    (Tstruct __1313 noattr)) _state_out_ch
                                  tuchar))
                              (Ssequence
                                (Sset _t'132
                                  (Ederef
                                    (Ebinop Oadd
                                      (Evar _BZ2_crc32Table (tarray tuint 256))
                                      (Ebinop Oxor
                                        (Ebinop Oshr (Etempvar _t'130 tuint)
                                          (Econst_int (Int.repr 24) tint)
                                          tuint)
                                        (Ecast (Etempvar _t'131 tuchar)
                                          tuchar) tuint) (tptr tuint)) tuint))
                                (Sassign
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                      (Tstruct __1313 noattr))
                                    _calculatedBlockCRC tuint)
                                  (Ebinop Oxor
                                    (Ebinop Oshl (Etempvar _t'129 tuint)
                                      (Econst_int (Int.repr 8) tint) tuint)
                                    (Etempvar _t'132 tuint) tuint))))))
                        (Ssequence
                          (Ssequence
                            (Sset _t'128
                              (Efield
                                (Ederef
                                  (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                  (Tstruct __1313 noattr)) _state_out_len
                                tint))
                            (Sassign
                              (Efield
                                (Ederef
                                  (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                  (Tstruct __1313 noattr)) _state_out_len
                                tint)
                              (Ebinop Osub (Etempvar _t'128 tint)
                                (Econst_int (Int.repr 1) tint) tint)))
                          (Ssequence
                            (Ssequence
                              (Sset _t'125
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                    (Tstruct __1313 noattr)) _strm
                                  (tptr (Tstruct __1173 noattr))))
                              (Ssequence
                                (Sset _t'126
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                      (Tstruct __1313 noattr)) _strm
                                    (tptr (Tstruct __1173 noattr))))
                                (Ssequence
                                  (Sset _t'127
                                    (Efield
                                      (Ederef
                                        (Etempvar _t'126 (tptr (Tstruct __1173 noattr)))
                                        (Tstruct __1173 noattr)) _next_out
                                      (tptr tschar)))
                                  (Sassign
                                    (Efield
                                      (Ederef
                                        (Etempvar _t'125 (tptr (Tstruct __1173 noattr)))
                                        (Tstruct __1173 noattr)) _next_out
                                      (tptr tschar))
                                    (Ebinop Oadd
                                      (Etempvar _t'127 (tptr tschar))
                                      (Econst_int (Int.repr 1) tint)
                                      (tptr tschar))))))
                            (Ssequence
                              (Ssequence
                                (Sset _t'122
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                      (Tstruct __1313 noattr)) _strm
                                    (tptr (Tstruct __1173 noattr))))
                                (Ssequence
                                  (Sset _t'123
                                    (Efield
                                      (Ederef
                                        (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                        (Tstruct __1313 noattr)) _strm
                                      (tptr (Tstruct __1173 noattr))))
                                  (Ssequence
                                    (Sset _t'124
                                      (Efield
                                        (Ederef
                                          (Etempvar _t'123 (tptr (Tstruct __1173 noattr)))
                                          (Tstruct __1173 noattr)) _avail_out
                                        tuint))
                                    (Sassign
                                      (Efield
                                        (Ederef
                                          (Etempvar _t'122 (tptr (Tstruct __1173 noattr)))
                                          (Tstruct __1173 noattr)) _avail_out
                                        tuint)
                                      (Ebinop Osub (Etempvar _t'124 tuint)
                                        (Econst_int (Int.repr 1) tint) tuint)))))
                              (Ssequence
                                (Ssequence
                                  (Sset _t'119
                                    (Efield
                                      (Ederef
                                        (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                        (Tstruct __1313 noattr)) _strm
                                      (tptr (Tstruct __1173 noattr))))
                                  (Ssequence
                                    (Sset _t'120
                                      (Efield
                                        (Ederef
                                          (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                          (Tstruct __1313 noattr)) _strm
                                        (tptr (Tstruct __1173 noattr))))
                                    (Ssequence
                                      (Sset _t'121
                                        (Efield
                                          (Ederef
                                            (Etempvar _t'120 (tptr (Tstruct __1173 noattr)))
                                            (Tstruct __1173 noattr))
                                          _total_out_lo32 tuint))
                                      (Sassign
                                        (Efield
                                          (Ederef
                                            (Etempvar _t'119 (tptr (Tstruct __1173 noattr)))
                                            (Tstruct __1173 noattr))
                                          _total_out_lo32 tuint)
                                        (Ebinop Oadd (Etempvar _t'121 tuint)
                                          (Econst_int (Int.repr 1) tint)
                                          tuint)))))
                                (Ssequence
                                  (Sset _t'114
                                    (Efield
                                      (Ederef
                                        (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                        (Tstruct __1313 noattr)) _strm
                                      (tptr (Tstruct __1173 noattr))))
                                  (Ssequence
                                    (Sset _t'115
                                      (Efield
                                        (Ederef
                                          (Etempvar _t'114 (tptr (Tstruct __1173 noattr)))
                                          (Tstruct __1173 noattr))
                                        _total_out_lo32 tuint))
                                    (Sifthenelse (Ebinop Oeq
                                                   (Etempvar _t'115 tuint)
                                                   (Econst_int (Int.repr 0) tint)
                                                   tint)
                                      (Ssequence
                                        (Sset _t'116
                                          (Efield
                                            (Ederef
                                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                              (Tstruct __1313 noattr)) _strm
                                            (tptr (Tstruct __1173 noattr))))
                                        (Ssequence
                                          (Sset _t'117
                                            (Efield
                                              (Ederef
                                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                (Tstruct __1313 noattr))
                                              _strm
                                              (tptr (Tstruct __1173 noattr))))
                                          (Ssequence
                                            (Sset _t'118
                                              (Efield
                                                (Ederef
                                                  (Etempvar _t'117 (tptr (Tstruct __1173 noattr)))
                                                  (Tstruct __1173 noattr))
                                                _total_out_hi32 tuint))
                                            (Sassign
                                              (Efield
                                                (Ederef
                                                  (Etempvar _t'116 (tptr (Tstruct __1173 noattr)))
                                                  (Tstruct __1173 noattr))
                                                _total_out_hi32 tuint)
                                              (Ebinop Oadd
                                                (Etempvar _t'118 tuint)
                                                (Econst_int (Int.repr 1) tint)
                                                tuint)))))
                                      Sskip))))))))))))
              Sskip)
            (Ssequence
              (Ssequence
                (Sset _t'112
                  (Efield
                    (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                      (Tstruct __1313 noattr)) _nblock_used tint))
                (Ssequence
                  (Sset _t'113
                    (Efield
                      (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                        (Tstruct __1313 noattr)) _save_nblock tint))
                  (Sifthenelse (Ebinop Oeq (Etempvar _t'112 tint)
                                 (Ebinop Oadd (Etempvar _t'113 tint)
                                   (Econst_int (Int.repr 1) tint) tint) tint)
                    (Sreturn (Some (Ecast (Econst_int (Int.repr 0) tint)
                                     tuchar)))
                    Sskip)))
              (Ssequence
                (Ssequence
                  (Sset _t'110
                    (Efield
                      (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                        (Tstruct __1313 noattr)) _nblock_used tint))
                  (Ssequence
                    (Sset _t'111
                      (Efield
                        (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                          (Tstruct __1313 noattr)) _save_nblock tint))
                    (Sifthenelse (Ebinop Ogt (Etempvar _t'110 tint)
                                   (Ebinop Oadd (Etempvar _t'111 tint)
                                     (Econst_int (Int.repr 1) tint) tint)
                                   tint)
                      (Sreturn (Some (Ecast (Econst_int (Int.repr 1) tint)
                                       tuchar)))
                      Sskip)))
                (Ssequence
                  (Sassign
                    (Efield
                      (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                        (Tstruct __1313 noattr)) _state_out_len tint)
                    (Econst_int (Int.repr 1) tint))
                  (Ssequence
                    (Ssequence
                      (Sset _t'109
                        (Efield
                          (Ederef
                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                            (Tstruct __1313 noattr)) _k0 tint))
                      (Sassign
                        (Efield
                          (Ederef
                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                            (Tstruct __1313 noattr)) _state_out_ch tuchar)
                        (Etempvar _t'109 tint)))
                    (Ssequence
                      (Ssequence
                        (Sset _t'107
                          (Efield
                            (Ederef
                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                              (Tstruct __1313 noattr)) _tPos tuint))
                        (Ssequence
                          (Sset _t'108
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                (Tstruct __1313 noattr)) _blockSize100k tint))
                          (Sifthenelse (Ebinop Oge (Etempvar _t'107 tuint)
                                         (Ebinop Omul
                                           (Ecast
                                             (Econst_int (Int.repr 100000) tint)
                                             tuint)
                                           (Ecast (Etempvar _t'108 tint)
                                             tuint) tuint) tint)
                            (Sreturn (Some (Ecast
                                             (Econst_int (Int.repr 1) tint)
                                             tuchar)))
                            Sskip)))
                      (Ssequence
                        (Ssequence
                          (Sset _t'104
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                (Tstruct __1313 noattr)) _tt (tptr tuint)))
                          (Ssequence
                            (Sset _t'105
                              (Efield
                                (Ederef
                                  (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                  (Tstruct __1313 noattr)) _tPos tuint))
                            (Ssequence
                              (Sset _t'106
                                (Ederef
                                  (Ebinop Oadd (Etempvar _t'104 (tptr tuint))
                                    (Etempvar _t'105 tuint) (tptr tuint))
                                  tuint))
                              (Sassign
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                    (Tstruct __1313 noattr)) _tPos tuint)
                                (Etempvar _t'106 tuint)))))
                        (Ssequence
                          (Ssequence
                            (Sset _t'103
                              (Efield
                                (Ederef
                                  (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                  (Tstruct __1313 noattr)) _tPos tuint))
                            (Sset _k1
                              (Ecast
                                (Ecast
                                  (Ebinop Oand (Etempvar _t'103 tuint)
                                    (Econst_int (Int.repr 255) tint) tuint)
                                  tuchar) tuchar)))
                          (Ssequence
                            (Ssequence
                              (Sset _t'102
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                    (Tstruct __1313 noattr)) _tPos tuint))
                              (Sassign
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                    (Tstruct __1313 noattr)) _tPos tuint)
                                (Ebinop Oshr (Etempvar _t'102 tuint)
                                  (Econst_int (Int.repr 8) tint) tuint)))
                            (Ssequence
                              (Ssequence
                                (Sset _t'97
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                      (Tstruct __1313 noattr)) _rNToGo tint))
                                (Sifthenelse (Ebinop Oeq
                                               (Etempvar _t'97 tint)
                                               (Econst_int (Int.repr 0) tint)
                                               tint)
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'100
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                            (Tstruct __1313 noattr)) _rTPos
                                          tint))
                                      (Ssequence
                                        (Sset _t'101
                                          (Ederef
                                            (Ebinop Oadd
                                              (Evar _BZ2_rNums (tarray tint 512))
                                              (Etempvar _t'100 tint)
                                              (tptr tint)) tint))
                                        (Sassign
                                          (Efield
                                            (Ederef
                                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                              (Tstruct __1313 noattr))
                                            _rNToGo tint)
                                          (Etempvar _t'101 tint))))
                                    (Ssequence
                                      (Ssequence
                                        (Sset _t'99
                                          (Efield
                                            (Ederef
                                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                              (Tstruct __1313 noattr)) _rTPos
                                            tint))
                                        (Sassign
                                          (Efield
                                            (Ederef
                                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                              (Tstruct __1313 noattr)) _rTPos
                                            tint)
                                          (Ebinop Oadd (Etempvar _t'99 tint)
                                            (Econst_int (Int.repr 1) tint)
                                            tint)))
                                      (Ssequence
                                        (Sset _t'98
                                          (Efield
                                            (Ederef
                                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                              (Tstruct __1313 noattr)) _rTPos
                                            tint))
                                        (Sifthenelse (Ebinop Oeq
                                                       (Etempvar _t'98 tint)
                                                       (Econst_int (Int.repr 512) tint)
                                                       tint)
                                          (Sassign
                                            (Efield
                                              (Ederef
                                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                (Tstruct __1313 noattr))
                                              _rTPos tint)
                                            (Econst_int (Int.repr 0) tint))
                                          Sskip))))
                                  Sskip))
                              (Ssequence
                                (Ssequence
                                  (Sset _t'96
                                    (Efield
                                      (Ederef
                                        (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                        (Tstruct __1313 noattr)) _rNToGo
                                      tint))
                                  (Sassign
                                    (Efield
                                      (Ederef
                                        (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                        (Tstruct __1313 noattr)) _rNToGo
                                      tint)
                                    (Ebinop Osub (Etempvar _t'96 tint)
                                      (Econst_int (Int.repr 1) tint) tint)))
                                (Ssequence
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'95
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                            (Tstruct __1313 noattr)) _rNToGo
                                          tint))
                                      (Sifthenelse (Ebinop Oeq
                                                     (Etempvar _t'95 tint)
                                                     (Econst_int (Int.repr 1) tint)
                                                     tint)
                                        (Sset _t'1
                                          (Ecast
                                            (Econst_int (Int.repr 1) tint)
                                            tint))
                                        (Sset _t'1
                                          (Ecast
                                            (Econst_int (Int.repr 0) tint)
                                            tint))))
                                    (Sset _k1
                                      (Ecast
                                        (Ebinop Oxor (Etempvar _k1 tuchar)
                                          (Etempvar _t'1 tint) tint) tuchar)))
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'94
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                            (Tstruct __1313 noattr))
                                          _nblock_used tint))
                                      (Sassign
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                            (Tstruct __1313 noattr))
                                          _nblock_used tint)
                                        (Ebinop Oadd (Etempvar _t'94 tint)
                                          (Econst_int (Int.repr 1) tint)
                                          tint)))
                                    (Ssequence
                                      (Ssequence
                                        (Sset _t'92
                                          (Efield
                                            (Ederef
                                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                              (Tstruct __1313 noattr))
                                            _nblock_used tint))
                                        (Ssequence
                                          (Sset _t'93
                                            (Efield
                                              (Ederef
                                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                (Tstruct __1313 noattr))
                                              _save_nblock tint))
                                          (Sifthenelse (Ebinop Oeq
                                                         (Etempvar _t'92 tint)
                                                         (Ebinop Oadd
                                                           (Etempvar _t'93 tint)
                                                           (Econst_int (Int.repr 1) tint)
                                                           tint) tint)
                                            Scontinue
                                            Sskip)))
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'91
                                            (Efield
                                              (Ederef
                                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                (Tstruct __1313 noattr)) _k0
                                              tint))
                                          (Sifthenelse (Ebinop One
                                                         (Etempvar _k1 tuchar)
                                                         (Etempvar _t'91 tint)
                                                         tint)
                                            (Ssequence
                                              (Sassign
                                                (Efield
                                                  (Ederef
                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                    (Tstruct __1313 noattr))
                                                  _k0 tint)
                                                (Etempvar _k1 tuchar))
                                              Scontinue)
                                            Sskip))
                                        (Ssequence
                                          (Sassign
                                            (Efield
                                              (Ederef
                                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                (Tstruct __1313 noattr))
                                              _state_out_len tint)
                                            (Econst_int (Int.repr 2) tint))
                                          (Ssequence
                                            (Ssequence
                                              (Sset _t'89
                                                (Efield
                                                  (Ederef
                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                    (Tstruct __1313 noattr))
                                                  _tPos tuint))
                                              (Ssequence
                                                (Sset _t'90
                                                  (Efield
                                                    (Ederef
                                                      (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                      (Tstruct __1313 noattr))
                                                    _blockSize100k tint))
                                                (Sifthenelse (Ebinop Oge
                                                               (Etempvar _t'89 tuint)
                                                               (Ebinop Omul
                                                                 (Ecast
                                                                   (Econst_int (Int.repr 100000) tint)
                                                                   tuint)
                                                                 (Ecast
                                                                   (Etempvar _t'90 tint)
                                                                   tuint)
                                                                 tuint) tint)
                                                  (Sreturn (Some (Ecast
                                                                   (Econst_int (Int.repr 1) tint)
                                                                   tuchar)))
                                                  Sskip)))
                                            (Ssequence
                                              (Ssequence
                                                (Sset _t'86
                                                  (Efield
                                                    (Ederef
                                                      (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                      (Tstruct __1313 noattr))
                                                    _tt (tptr tuint)))
                                                (Ssequence
                                                  (Sset _t'87
                                                    (Efield
                                                      (Ederef
                                                        (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                        (Tstruct __1313 noattr))
                                                      _tPos tuint))
                                                  (Ssequence
                                                    (Sset _t'88
                                                      (Ederef
                                                        (Ebinop Oadd
                                                          (Etempvar _t'86 (tptr tuint))
                                                          (Etempvar _t'87 tuint)
                                                          (tptr tuint))
                                                        tuint))
                                                    (Sassign
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                          (Tstruct __1313 noattr))
                                                        _tPos tuint)
                                                      (Etempvar _t'88 tuint)))))
                                              (Ssequence
                                                (Ssequence
                                                  (Sset _t'85
                                                    (Efield
                                                      (Ederef
                                                        (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                        (Tstruct __1313 noattr))
                                                      _tPos tuint))
                                                  (Sset _k1
                                                    (Ecast
                                                      (Ecast
                                                        (Ebinop Oand
                                                          (Etempvar _t'85 tuint)
                                                          (Econst_int (Int.repr 255) tint)
                                                          tuint) tuchar)
                                                      tuchar)))
                                                (Ssequence
                                                  (Ssequence
                                                    (Sset _t'84
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                          (Tstruct __1313 noattr))
                                                        _tPos tuint))
                                                    (Sassign
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                          (Tstruct __1313 noattr))
                                                        _tPos tuint)
                                                      (Ebinop Oshr
                                                        (Etempvar _t'84 tuint)
                                                        (Econst_int (Int.repr 8) tint)
                                                        tuint)))
                                                  (Ssequence
                                                    (Ssequence
                                                      (Sset _t'79
                                                        (Efield
                                                          (Ederef
                                                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                            (Tstruct __1313 noattr))
                                                          _rNToGo tint))
                                                      (Sifthenelse (Ebinop Oeq
                                                                    (Etempvar _t'79 tint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tint)
                                                        (Ssequence
                                                          (Ssequence
                                                            (Sset _t'82
                                                              (Efield
                                                                (Ederef
                                                                  (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                  (Tstruct __1313 noattr))
                                                                _rTPos tint))
                                                            (Ssequence
                                                              (Sset _t'83
                                                                (Ederef
                                                                  (Ebinop Oadd
                                                                    (Evar _BZ2_rNums (tarray tint 512))
                                                                    (Etempvar _t'82 tint)
                                                                    (tptr tint))
                                                                  tint))
                                                              (Sassign
                                                                (Efield
                                                                  (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                  _rNToGo
                                                                  tint)
                                                                (Etempvar _t'83 tint))))
                                                          (Ssequence
                                                            (Ssequence
                                                              (Sset _t'81
                                                                (Efield
                                                                  (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                  _rTPos
                                                                  tint))
                                                              (Sassign
                                                                (Efield
                                                                  (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                  _rTPos
                                                                  tint)
                                                                (Ebinop Oadd
                                                                  (Etempvar _t'81 tint)
                                                                  (Econst_int (Int.repr 1) tint)
                                                                  tint)))
                                                            (Ssequence
                                                              (Sset _t'80
                                                                (Efield
                                                                  (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                  _rTPos
                                                                  tint))
                                                              (Sifthenelse 
                                                                (Ebinop Oeq
                                                                  (Etempvar _t'80 tint)
                                                                  (Econst_int (Int.repr 512) tint)
                                                                  tint)
                                                                (Sassign
                                                                  (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rTPos
                                                                    tint)
                                                                  (Econst_int (Int.repr 0) tint))
                                                                Sskip))))
                                                        Sskip))
                                                    (Ssequence
                                                      (Ssequence
                                                        (Sset _t'78
                                                          (Efield
                                                            (Ederef
                                                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                              (Tstruct __1313 noattr))
                                                            _rNToGo tint))
                                                        (Sassign
                                                          (Efield
                                                            (Ederef
                                                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                              (Tstruct __1313 noattr))
                                                            _rNToGo tint)
                                                          (Ebinop Osub
                                                            (Etempvar _t'78 tint)
                                                            (Econst_int (Int.repr 1) tint)
                                                            tint)))
                                                      (Ssequence
                                                        (Ssequence
                                                          (Ssequence
                                                            (Sset _t'77
                                                              (Efield
                                                                (Ederef
                                                                  (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                  (Tstruct __1313 noattr))
                                                                _rNToGo tint))
                                                            (Sifthenelse 
                                                              (Ebinop Oeq
                                                                (Etempvar _t'77 tint)
                                                                (Econst_int (Int.repr 1) tint)
                                                                tint)
                                                              (Sset _t'2
                                                                (Ecast
                                                                  (Econst_int (Int.repr 1) tint)
                                                                  tint))
                                                              (Sset _t'2
                                                                (Ecast
                                                                  (Econst_int (Int.repr 0) tint)
                                                                  tint))))
                                                          (Sset _k1
                                                            (Ecast
                                                              (Ebinop Oxor
                                                                (Etempvar _k1 tuchar)
                                                                (Etempvar _t'2 tint)
                                                                tint) tuchar)))
                                                        (Ssequence
                                                          (Ssequence
                                                            (Sset _t'76
                                                              (Efield
                                                                (Ederef
                                                                  (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                  (Tstruct __1313 noattr))
                                                                _nblock_used
                                                                tint))
                                                            (Sassign
                                                              (Efield
                                                                (Ederef
                                                                  (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                  (Tstruct __1313 noattr))
                                                                _nblock_used
                                                                tint)
                                                              (Ebinop Oadd
                                                                (Etempvar _t'76 tint)
                                                                (Econst_int (Int.repr 1) tint)
                                                                tint)))
                                                          (Ssequence
                                                            (Ssequence
                                                              (Sset _t'74
                                                                (Efield
                                                                  (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                  _nblock_used
                                                                  tint))
                                                              (Ssequence
                                                                (Sset _t'75
                                                                  (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _save_nblock
                                                                    tint))
                                                                (Sifthenelse 
                                                                  (Ebinop Oeq
                                                                    (Etempvar _t'74 tint)
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'75 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tint)
                                                                  Scontinue
                                                                  Sskip)))
                                                            (Ssequence
                                                              (Ssequence
                                                                (Sset _t'73
                                                                  (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _k0 tint))
                                                                (Sifthenelse 
                                                                  (Ebinop One
                                                                    (Etempvar _k1 tuchar)
                                                                    (Etempvar _t'73 tint)
                                                                    tint)
                                                                  (Ssequence
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _k0 tint)
                                                                    (Etempvar _k1 tuchar))
                                                                    Scontinue)
                                                                  Sskip))
                                                              (Ssequence
                                                                (Sassign
                                                                  (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _state_out_len
                                                                    tint)
                                                                  (Econst_int (Int.repr 3) tint))
                                                                (Ssequence
                                                                  (Ssequence
                                                                    (Sset _t'71
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _t'72
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _blockSize100k
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oge
                                                                    (Etempvar _t'71 tuint)
                                                                    (Ebinop Omul
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 100000) tint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Etempvar _t'72 tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tint)
                                                                    (Sreturn (Some 
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuchar)))
                                                                    Sskip)))
                                                                  (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'68
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tt
                                                                    (tptr tuint)))
                                                                    (Ssequence
                                                                    (Sset _t'69
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _t'70
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'68 (tptr tuint))
                                                                    (Etempvar _t'69 tuint)
                                                                    (tptr tuint))
                                                                    tuint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint)
                                                                    (Etempvar _t'70 tuint)))))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'67
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                    (Sset _k1
                                                                    (Ecast
                                                                    (Ecast
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'67 tuint)
                                                                    (Econst_int (Int.repr 255) tint)
                                                                    tuint)
                                                                    tuchar)
                                                                    tuchar)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'66
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint)
                                                                    (Ebinop Oshr
                                                                    (Etempvar _t'66 tuint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tuint)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'61
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rNToGo
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'61 tint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'64
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rTPos
                                                                    tint))
                                                                    (Ssequence
                                                                    (Sset _t'65
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _BZ2_rNums (tarray tint 512))
                                                                    (Etempvar _t'64 tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rNToGo
                                                                    tint)
                                                                    (Etempvar _t'65 tint))))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'63
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rTPos
                                                                    tint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rTPos
                                                                    tint)
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'63 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)))
                                                                    (Ssequence
                                                                    (Sset _t'62
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rTPos
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'62 tint)
                                                                    (Econst_int (Int.repr 512) tint)
                                                                    tint)
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rTPos
                                                                    tint)
                                                                    (Econst_int (Int.repr 0) tint))
                                                                    Sskip))))
                                                                    Sskip))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'60
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rNToGo
                                                                    tint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rNToGo
                                                                    tint)
                                                                    (Ebinop Osub
                                                                    (Etempvar _t'60 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'59
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rNToGo
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'59 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Sset _t'3
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint))
                                                                    (Sset _t'3
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tint))))
                                                                    (Sset _k1
                                                                    (Ecast
                                                                    (Ebinop Oxor
                                                                    (Etempvar _k1 tuchar)
                                                                    (Etempvar _t'3 tint)
                                                                    tint)
                                                                    tuchar)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'58
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _nblock_used
                                                                    tint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _nblock_used
                                                                    tint)
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'58 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'56
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _nblock_used
                                                                    tint))
                                                                    (Ssequence
                                                                    (Sset _t'57
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _save_nblock
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'56 tint)
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'57 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tint)
                                                                    Scontinue
                                                                    Sskip)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'55
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _k0 tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _k1 tuchar)
                                                                    (Etempvar _t'55 tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _k0 tint)
                                                                    (Etempvar _k1 tuchar))
                                                                    Scontinue)
                                                                    Sskip))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'53
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _t'54
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _blockSize100k
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oge
                                                                    (Etempvar _t'53 tuint)
                                                                    (Ebinop Omul
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 100000) tint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Etempvar _t'54 tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tint)
                                                                    (Sreturn (Some 
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuchar)))
                                                                    Sskip)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'50
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tt
                                                                    (tptr tuint)))
                                                                    (Ssequence
                                                                    (Sset _t'51
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _t'52
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'50 (tptr tuint))
                                                                    (Etempvar _t'51 tuint)
                                                                    (tptr tuint))
                                                                    tuint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint)
                                                                    (Etempvar _t'52 tuint)))))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'49
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                    (Sset _k1
                                                                    (Ecast
                                                                    (Ecast
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'49 tuint)
                                                                    (Econst_int (Int.repr 255) tint)
                                                                    tuint)
                                                                    tuchar)
                                                                    tuchar)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'48
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint)
                                                                    (Ebinop Oshr
                                                                    (Etempvar _t'48 tuint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tuint)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'43
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rNToGo
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'43 tint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'46
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rTPos
                                                                    tint))
                                                                    (Ssequence
                                                                    (Sset _t'47
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _BZ2_rNums (tarray tint 512))
                                                                    (Etempvar _t'46 tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rNToGo
                                                                    tint)
                                                                    (Etempvar _t'47 tint))))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'45
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rTPos
                                                                    tint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rTPos
                                                                    tint)
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'45 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)))
                                                                    (Ssequence
                                                                    (Sset _t'44
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rTPos
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'44 tint)
                                                                    (Econst_int (Int.repr 512) tint)
                                                                    tint)
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rTPos
                                                                    tint)
                                                                    (Econst_int (Int.repr 0) tint))
                                                                    Sskip))))
                                                                    Sskip))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'42
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rNToGo
                                                                    tint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rNToGo
                                                                    tint)
                                                                    (Ebinop Osub
                                                                    (Etempvar _t'42 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'41
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rNToGo
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'41 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Sset _t'4
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint))
                                                                    (Sset _t'4
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tint))))
                                                                    (Sset _k1
                                                                    (Ecast
                                                                    (Ebinop Oxor
                                                                    (Etempvar _k1 tuchar)
                                                                    (Etempvar _t'4 tint)
                                                                    tint)
                                                                    tuchar)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'40
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _nblock_used
                                                                    tint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _nblock_used
                                                                    tint)
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'40 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _state_out_len
                                                                    tint)
                                                                    (Ebinop Oadd
                                                                    (Ecast
                                                                    (Etempvar _k1 tuchar)
                                                                    tint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tint))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'38
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _t'39
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _blockSize100k
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oge
                                                                    (Etempvar _t'38 tuint)
                                                                    (Ebinop Omul
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 100000) tint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Etempvar _t'39 tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tint)
                                                                    (Sreturn (Some 
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuchar)))
                                                                    Sskip)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'35
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tt
                                                                    (tptr tuint)))
                                                                    (Ssequence
                                                                    (Sset _t'36
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _t'37
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'35 (tptr tuint))
                                                                    (Etempvar _t'36 tuint)
                                                                    (tptr tuint))
                                                                    tuint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint)
                                                                    (Etempvar _t'37 tuint)))))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'34
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _k0 tint)
                                                                    (Ecast
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'34 tuint)
                                                                    (Econst_int (Int.repr 255) tint)
                                                                    tuint)
                                                                    tuchar)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'33
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint)
                                                                    (Ebinop Oshr
                                                                    (Etempvar _t'33 tuint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tuint)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'28
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rNToGo
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'28 tint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'31
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rTPos
                                                                    tint))
                                                                    (Ssequence
                                                                    (Sset _t'32
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _BZ2_rNums (tarray tint 512))
                                                                    (Etempvar _t'31 tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rNToGo
                                                                    tint)
                                                                    (Etempvar _t'32 tint))))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'30
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rTPos
                                                                    tint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rTPos
                                                                    tint)
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'30 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)))
                                                                    (Ssequence
                                                                    (Sset _t'29
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rTPos
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'29 tint)
                                                                    (Econst_int (Int.repr 512) tint)
                                                                    tint)
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rTPos
                                                                    tint)
                                                                    (Econst_int (Int.repr 0) tint))
                                                                    Sskip))))
                                                                    Sskip))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'27
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rNToGo
                                                                    tint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rNToGo
                                                                    tint)
                                                                    (Ebinop Osub
                                                                    (Etempvar _t'27 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'26
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rNToGo
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'26 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Sset _t'5
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint))
                                                                    (Sset _t'5
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tint))))
                                                                    (Ssequence
                                                                    (Sset _t'25
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _k0 tint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _k0 tint)
                                                                    (Ebinop Oxor
                                                                    (Etempvar _t'25 tint)
                                                                    (Etempvar _t'5 tint)
                                                                    tint))))
                                                                    (Ssequence
                                                                    (Sset _t'24
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _nblock_used
                                                                    tint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _nblock_used
                                                                    tint)
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'24 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
        Sskip)
      (Ssequence
        (Sset _c_calculatedBlockCRC
          (Efield
            (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
              (Tstruct __1313 noattr)) _calculatedBlockCRC tuint))
        (Ssequence
          (Ssequence
            (Sset _t'23
              (Efield
                (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                  (Tstruct __1313 noattr)) _state_out_ch tuchar))
            (Sset _c_state_out_ch (Ecast (Etempvar _t'23 tuchar) tuchar)))
          (Ssequence
            (Sset _c_state_out_len
              (Efield
                (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                  (Tstruct __1313 noattr)) _state_out_len tint))
            (Ssequence
              (Sset _c_nblock_used
                (Efield
                  (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                    (Tstruct __1313 noattr)) _nblock_used tint))
              (Ssequence
                (Sset _c_k0
                  (Efield
                    (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                      (Tstruct __1313 noattr)) _k0 tint))
                (Ssequence
                  (Sset _c_tt
                    (Efield
                      (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                        (Tstruct __1313 noattr)) _tt (tptr tuint)))
                  (Ssequence
                    (Sset _c_tPos
                      (Efield
                        (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                          (Tstruct __1313 noattr)) _tPos tuint))
                    (Ssequence
                      (Ssequence
                        (Sset _t'22
                          (Efield
                            (Ederef
                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                              (Tstruct __1313 noattr)) _strm
                            (tptr (Tstruct __1173 noattr))))
                        (Sset _cs_next_out
                          (Efield
                            (Ederef
                              (Etempvar _t'22 (tptr (Tstruct __1173 noattr)))
                              (Tstruct __1173 noattr)) _next_out
                            (tptr tschar))))
                      (Ssequence
                        (Ssequence
                          (Sset _t'21
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                (Tstruct __1313 noattr)) _strm
                              (tptr (Tstruct __1173 noattr))))
                          (Sset _cs_avail_out
                            (Efield
                              (Ederef
                                (Etempvar _t'21 (tptr (Tstruct __1173 noattr)))
                                (Tstruct __1173 noattr)) _avail_out tuint)))
                        (Ssequence
                          (Sset _ro_blockSize100k
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                (Tstruct __1313 noattr)) _blockSize100k tint))
                          (Ssequence
                            (Sset _avail_out_INIT
                              (Etempvar _cs_avail_out tuint))
                            (Ssequence
                              (Ssequence
                                (Sset _t'20
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                      (Tstruct __1313 noattr)) _save_nblock
                                    tint))
                                (Sset _s_save_nblockPP
                                  (Ebinop Oadd (Etempvar _t'20 tint)
                                    (Econst_int (Int.repr 1) tint) tint)))
                              (Ssequence
                                (Sloop
                                  (Ssequence
                                    Sskip
                                    (Ssequence
                                      (Sifthenelse (Ebinop Ogt
                                                     (Etempvar _c_state_out_len tint)
                                                     (Econst_int (Int.repr 0) tint)
                                                     tint)
                                        (Ssequence
                                          (Sloop
                                            (Ssequence
                                              Sskip
                                              (Ssequence
                                                (Sifthenelse (Ebinop Oeq
                                                               (Etempvar _cs_avail_out tuint)
                                                               (Econst_int (Int.repr 0) tint)
                                                               tint)
                                                  (Sgoto _return_notr)
                                                  Sskip)
                                                (Ssequence
                                                  (Sifthenelse (Ebinop Oeq
                                                                 (Etempvar _c_state_out_len tint)
                                                                 (Econst_int (Int.repr 1) tint)
                                                                 tint)
                                                    Sbreak
                                                    Sskip)
                                                  (Ssequence
                                                    (Sassign
                                                      (Ederef
                                                        (Ecast
                                                          (Etempvar _cs_next_out (tptr tschar))
                                                          (tptr tuchar))
                                                        tuchar)
                                                      (Etempvar _c_state_out_ch tuchar))
                                                    (Ssequence
                                                      (Ssequence
                                                        (Sset _t'19
                                                          (Ederef
                                                            (Ebinop Oadd
                                                              (Evar _BZ2_crc32Table (tarray tuint 256))
                                                              (Ebinop Oxor
                                                                (Ebinop Oshr
                                                                  (Etempvar _c_calculatedBlockCRC tuint)
                                                                  (Econst_int (Int.repr 24) tint)
                                                                  tuint)
                                                                (Ecast
                                                                  (Etempvar _c_state_out_ch tuchar)
                                                                  tuchar)
                                                                tuint)
                                                              (tptr tuint))
                                                            tuint))
                                                        (Sset _c_calculatedBlockCRC
                                                          (Ebinop Oxor
                                                            (Ebinop Oshl
                                                              (Etempvar _c_calculatedBlockCRC tuint)
                                                              (Econst_int (Int.repr 8) tint)
                                                              tuint)
                                                            (Etempvar _t'19 tuint)
                                                            tuint)))
                                                      (Ssequence
                                                        (Sset _c_state_out_len
                                                          (Ebinop Osub
                                                            (Etempvar _c_state_out_len tint)
                                                            (Econst_int (Int.repr 1) tint)
                                                            tint))
                                                        (Ssequence
                                                          (Sset _cs_next_out
                                                            (Ebinop Oadd
                                                              (Etempvar _cs_next_out (tptr tschar))
                                                              (Econst_int (Int.repr 1) tint)
                                                              (tptr tschar)))
                                                          (Sset _cs_avail_out
                                                            (Ebinop Osub
                                                              (Etempvar _cs_avail_out tuint)
                                                              (Econst_int (Int.repr 1) tint)
                                                              tuint)))))))))
                                            Sskip)
                                          (Slabel _s_state_out_len_eq_one
                                            (Ssequence
                                              (Sifthenelse (Ebinop Oeq
                                                             (Etempvar _cs_avail_out tuint)
                                                             (Econst_int (Int.repr 0) tint)
                                                             tint)
                                                (Ssequence
                                                  (Sset _c_state_out_len
                                                    (Econst_int (Int.repr 1) tint))
                                                  (Sgoto _return_notr))
                                                Sskip)
                                              (Ssequence
                                                (Sassign
                                                  (Ederef
                                                    (Ecast
                                                      (Etempvar _cs_next_out (tptr tschar))
                                                      (tptr tuchar)) tuchar)
                                                  (Etempvar _c_state_out_ch tuchar))
                                                (Ssequence
                                                  (Ssequence
                                                    (Sset _t'18
                                                      (Ederef
                                                        (Ebinop Oadd
                                                          (Evar _BZ2_crc32Table (tarray tuint 256))
                                                          (Ebinop Oxor
                                                            (Ebinop Oshr
                                                              (Etempvar _c_calculatedBlockCRC tuint)
                                                              (Econst_int (Int.repr 24) tint)
                                                              tuint)
                                                            (Ecast
                                                              (Etempvar _c_state_out_ch tuchar)
                                                              tuchar) tuint)
                                                          (tptr tuint))
                                                        tuint))
                                                    (Sset _c_calculatedBlockCRC
                                                      (Ebinop Oxor
                                                        (Ebinop Oshl
                                                          (Etempvar _c_calculatedBlockCRC tuint)
                                                          (Econst_int (Int.repr 8) tint)
                                                          tuint)
                                                        (Etempvar _t'18 tuint)
                                                        tuint)))
                                                  (Ssequence
                                                    (Sset _cs_next_out
                                                      (Ebinop Oadd
                                                        (Etempvar _cs_next_out (tptr tschar))
                                                        (Econst_int (Int.repr 1) tint)
                                                        (tptr tschar)))
                                                    (Sset _cs_avail_out
                                                      (Ebinop Osub
                                                        (Etempvar _cs_avail_out tuint)
                                                        (Econst_int (Int.repr 1) tint)
                                                        tuint))))))))
                                        Sskip)
                                      (Ssequence
                                        (Sifthenelse (Ebinop Ogt
                                                       (Etempvar _c_nblock_used tint)
                                                       (Etempvar _s_save_nblockPP tint)
                                                       tint)
                                          (Sreturn (Some (Ecast
                                                           (Econst_int (Int.repr 1) tint)
                                                           tuchar)))
                                          Sskip)
                                        (Ssequence
                                          (Sifthenelse (Ebinop Oeq
                                                         (Etempvar _c_nblock_used tint)
                                                         (Etempvar _s_save_nblockPP tint)
                                                         tint)
                                            (Ssequence
                                              (Sset _c_state_out_len
                                                (Econst_int (Int.repr 0) tint))
                                              (Sgoto _return_notr))
                                            Sskip)
                                          (Ssequence
                                            (Sset _c_state_out_ch
                                              (Ecast (Etempvar _c_k0 tint)
                                                tuchar))
                                            (Ssequence
                                              (Sifthenelse (Ebinop Oge
                                                             (Etempvar _c_tPos tuint)
                                                             (Ebinop Omul
                                                               (Ecast
                                                                 (Econst_int (Int.repr 100000) tint)
                                                                 tuint)
                                                               (Ecast
                                                                 (Etempvar _ro_blockSize100k tint)
                                                                 tuint)
                                                               tuint) tint)
                                                (Sreturn (Some (Ecast
                                                                 (Econst_int (Int.repr 1) tint)
                                                                 tuchar)))
                                                Sskip)
                                              (Ssequence
                                                (Sset _c_tPos
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Etempvar _c_tt (tptr tuint))
                                                      (Etempvar _c_tPos tuint)
                                                      (tptr tuint)) tuint))
                                                (Ssequence
                                                  (Sset _k1
                                                    (Ecast
                                                      (Ecast
                                                        (Ebinop Oand
                                                          (Etempvar _c_tPos tuint)
                                                          (Econst_int (Int.repr 255) tint)
                                                          tuint) tuchar)
                                                      tuchar))
                                                  (Ssequence
                                                    (Sset _c_tPos
                                                      (Ebinop Oshr
                                                        (Etempvar _c_tPos tuint)
                                                        (Econst_int (Int.repr 8) tint)
                                                        tuint))
                                                    (Ssequence
                                                      (Sset _c_nblock_used
                                                        (Ebinop Oadd
                                                          (Etempvar _c_nblock_used tint)
                                                          (Econst_int (Int.repr 1) tint)
                                                          tint))
                                                      (Ssequence
                                                        (Sifthenelse 
                                                          (Ebinop One
                                                            (Etempvar _k1 tuchar)
                                                            (Etempvar _c_k0 tint)
                                                            tint)
                                                          (Ssequence
                                                            (Sset _c_k0
                                                              (Etempvar _k1 tuchar))
                                                            (Sgoto _s_state_out_len_eq_one))
                                                          Sskip)
                                                        (Ssequence
                                                          (Sifthenelse 
                                                            (Ebinop Oeq
                                                              (Etempvar _c_nblock_used tint)
                                                              (Etempvar _s_save_nblockPP tint)
                                                              tint)
                                                            (Sgoto _s_state_out_len_eq_one)
                                                            Sskip)
                                                          (Ssequence
                                                            (Sset _c_state_out_len
                                                              (Econst_int (Int.repr 2) tint))
                                                            (Ssequence
                                                              (Sifthenelse 
                                                                (Ebinop Oge
                                                                  (Etempvar _c_tPos tuint)
                                                                  (Ebinop Omul
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 100000) tint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Etempvar _ro_blockSize100k tint)
                                                                    tuint)
                                                                    tuint)
                                                                  tint)
                                                                (Sreturn (Some 
                                                                  (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuchar)))
                                                                Sskip)
                                                              (Ssequence
                                                                (Sset _c_tPos
                                                                  (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _c_tt (tptr tuint))
                                                                    (Etempvar _c_tPos tuint)
                                                                    (tptr tuint))
                                                                    tuint))
                                                                (Ssequence
                                                                  (Sset _k1
                                                                    (Ecast
                                                                    (Ecast
                                                                    (Ebinop Oand
                                                                    (Etempvar _c_tPos tuint)
                                                                    (Econst_int (Int.repr 255) tint)
                                                                    tuint)
                                                                    tuchar)
                                                                    tuchar))
                                                                  (Ssequence
                                                                    (Sset _c_tPos
                                                                    (Ebinop Oshr
                                                                    (Etempvar _c_tPos tuint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _c_nblock_used
                                                                    (Ebinop Oadd
                                                                    (Etempvar _c_nblock_used tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _c_nblock_used tint)
                                                                    (Etempvar _s_save_nblockPP tint)
                                                                    tint)
                                                                    Scontinue
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _k1 tuchar)
                                                                    (Etempvar _c_k0 tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _c_k0
                                                                    (Etempvar _k1 tuchar))
                                                                    Scontinue)
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Sset _c_state_out_len
                                                                    (Econst_int (Int.repr 3) tint))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop Oge
                                                                    (Etempvar _c_tPos tuint)
                                                                    (Ebinop Omul
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 100000) tint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Etempvar _ro_blockSize100k tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tint)
                                                                    (Sreturn (Some 
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuchar)))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Sset _c_tPos
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _c_tt (tptr tuint))
                                                                    (Etempvar _c_tPos tuint)
                                                                    (tptr tuint))
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _k1
                                                                    (Ecast
                                                                    (Ecast
                                                                    (Ebinop Oand
                                                                    (Etempvar _c_tPos tuint)
                                                                    (Econst_int (Int.repr 255) tint)
                                                                    tuint)
                                                                    tuchar)
                                                                    tuchar))
                                                                    (Ssequence
                                                                    (Sset _c_tPos
                                                                    (Ebinop Oshr
                                                                    (Etempvar _c_tPos tuint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _c_nblock_used
                                                                    (Ebinop Oadd
                                                                    (Etempvar _c_nblock_used tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _c_nblock_used tint)
                                                                    (Etempvar _s_save_nblockPP tint)
                                                                    tint)
                                                                    Scontinue
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _k1 tuchar)
                                                                    (Etempvar _c_k0 tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _c_k0
                                                                    (Etempvar _k1 tuchar))
                                                                    Scontinue)
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop Oge
                                                                    (Etempvar _c_tPos tuint)
                                                                    (Ebinop Omul
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 100000) tint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Etempvar _ro_blockSize100k tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tint)
                                                                    (Sreturn (Some 
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuchar)))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Sset _c_tPos
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _c_tt (tptr tuint))
                                                                    (Etempvar _c_tPos tuint)
                                                                    (tptr tuint))
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _k1
                                                                    (Ecast
                                                                    (Ecast
                                                                    (Ebinop Oand
                                                                    (Etempvar _c_tPos tuint)
                                                                    (Econst_int (Int.repr 255) tint)
                                                                    tuint)
                                                                    tuchar)
                                                                    tuchar))
                                                                    (Ssequence
                                                                    (Sset _c_tPos
                                                                    (Ebinop Oshr
                                                                    (Etempvar _c_tPos tuint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _c_nblock_used
                                                                    (Ebinop Oadd
                                                                    (Etempvar _c_nblock_used tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint))
                                                                    (Ssequence
                                                                    (Sset _c_state_out_len
                                                                    (Ebinop Oadd
                                                                    (Ecast
                                                                    (Etempvar _k1 tuchar)
                                                                    tint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tint))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop Oge
                                                                    (Etempvar _c_tPos tuint)
                                                                    (Ebinop Omul
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 100000) tint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Etempvar _ro_blockSize100k tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tint)
                                                                    (Sreturn (Some 
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuchar)))
                                                                    Sskip)
                                                                    (Ssequence
                                                                    (Sset _c_tPos
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _c_tt (tptr tuint))
                                                                    (Etempvar _c_tPos tuint)
                                                                    (tptr tuint))
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _c_k0
                                                                    (Ecast
                                                                    (Ebinop Oand
                                                                    (Etempvar _c_tPos tuint)
                                                                    (Econst_int (Int.repr 255) tint)
                                                                    tuint)
                                                                    tuchar))
                                                                    (Ssequence
                                                                    (Sset _c_tPos
                                                                    (Ebinop Oshr
                                                                    (Etempvar _c_tPos tuint)
                                                                    (Econst_int (Int.repr 8) tint)
                                                                    tuint))
                                                                    (Sset _c_nblock_used
                                                                    (Ebinop Oadd
                                                                    (Etempvar _c_nblock_used tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint))))))))))))))))))))))))))))))))))))))))
                                  Sskip)
                                (Ssequence
                                  (Slabel _return_notr
                                    (Ssequence
                                      (Sset _t'17
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                            (Tstruct __1313 noattr)) _strm
                                          (tptr (Tstruct __1173 noattr))))
                                      (Sset _total_out_lo32_old
                                        (Efield
                                          (Ederef
                                            (Etempvar _t'17 (tptr (Tstruct __1173 noattr)))
                                            (Tstruct __1173 noattr))
                                          _total_out_lo32 tuint))))
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'14
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                            (Tstruct __1313 noattr)) _strm
                                          (tptr (Tstruct __1173 noattr))))
                                      (Ssequence
                                        (Sset _t'15
                                          (Efield
                                            (Ederef
                                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                              (Tstruct __1313 noattr)) _strm
                                            (tptr (Tstruct __1173 noattr))))
                                        (Ssequence
                                          (Sset _t'16
                                            (Efield
                                              (Ederef
                                                (Etempvar _t'15 (tptr (Tstruct __1173 noattr)))
                                                (Tstruct __1173 noattr))
                                              _total_out_lo32 tuint))
                                          (Sassign
                                            (Efield
                                              (Ederef
                                                (Etempvar _t'14 (tptr (Tstruct __1173 noattr)))
                                                (Tstruct __1173 noattr))
                                              _total_out_lo32 tuint)
                                            (Ebinop Oadd
                                              (Etempvar _t'16 tuint)
                                              (Ebinop Osub
                                                (Etempvar _avail_out_INIT tuint)
                                                (Etempvar _cs_avail_out tuint)
                                                tuint) tuint)))))
                                    (Ssequence
                                      (Ssequence
                                        (Sset _t'9
                                          (Efield
                                            (Ederef
                                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                              (Tstruct __1313 noattr)) _strm
                                            (tptr (Tstruct __1173 noattr))))
                                        (Ssequence
                                          (Sset _t'10
                                            (Efield
                                              (Ederef
                                                (Etempvar _t'9 (tptr (Tstruct __1173 noattr)))
                                                (Tstruct __1173 noattr))
                                              _total_out_lo32 tuint))
                                          (Sifthenelse (Ebinop Olt
                                                         (Etempvar _t'10 tuint)
                                                         (Etempvar _total_out_lo32_old tuint)
                                                         tint)
                                            (Ssequence
                                              (Sset _t'11
                                                (Efield
                                                  (Ederef
                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                    (Tstruct __1313 noattr))
                                                  _strm
                                                  (tptr (Tstruct __1173 noattr))))
                                              (Ssequence
                                                (Sset _t'12
                                                  (Efield
                                                    (Ederef
                                                      (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                      (Tstruct __1313 noattr))
                                                    _strm
                                                    (tptr (Tstruct __1173 noattr))))
                                                (Ssequence
                                                  (Sset _t'13
                                                    (Efield
                                                      (Ederef
                                                        (Etempvar _t'12 (tptr (Tstruct __1173 noattr)))
                                                        (Tstruct __1173 noattr))
                                                      _total_out_hi32 tuint))
                                                  (Sassign
                                                    (Efield
                                                      (Ederef
                                                        (Etempvar _t'11 (tptr (Tstruct __1173 noattr)))
                                                        (Tstruct __1173 noattr))
                                                      _total_out_hi32 tuint)
                                                    (Ebinop Oadd
                                                      (Etempvar _t'13 tuint)
                                                      (Econst_int (Int.repr 1) tint)
                                                      tuint)))))
                                            Sskip)))
                                      (Ssequence
                                        (Sassign
                                          (Efield
                                            (Ederef
                                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                              (Tstruct __1313 noattr))
                                            _calculatedBlockCRC tuint)
                                          (Etempvar _c_calculatedBlockCRC tuint))
                                        (Ssequence
                                          (Sassign
                                            (Efield
                                              (Ederef
                                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                (Tstruct __1313 noattr))
                                              _state_out_ch tuchar)
                                            (Etempvar _c_state_out_ch tuchar))
                                          (Ssequence
                                            (Sassign
                                              (Efield
                                                (Ederef
                                                  (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                  (Tstruct __1313 noattr))
                                                _state_out_len tint)
                                              (Etempvar _c_state_out_len tint))
                                            (Ssequence
                                              (Sassign
                                                (Efield
                                                  (Ederef
                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                    (Tstruct __1313 noattr))
                                                  _nblock_used tint)
                                                (Etempvar _c_nblock_used tint))
                                              (Ssequence
                                                (Sassign
                                                  (Efield
                                                    (Ederef
                                                      (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                      (Tstruct __1313 noattr))
                                                    _k0 tint)
                                                  (Etempvar _c_k0 tint))
                                                (Ssequence
                                                  (Sassign
                                                    (Efield
                                                      (Ederef
                                                        (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                        (Tstruct __1313 noattr))
                                                      _tt (tptr tuint))
                                                    (Etempvar _c_tt (tptr tuint)))
                                                  (Ssequence
                                                    (Sassign
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                          (Tstruct __1313 noattr))
                                                        _tPos tuint)
                                                      (Etempvar _c_tPos tuint))
                                                    (Ssequence
                                                      (Ssequence
                                                        (Sset _t'8
                                                          (Efield
                                                            (Ederef
                                                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                              (Tstruct __1313 noattr))
                                                            _strm
                                                            (tptr (Tstruct __1173 noattr))))
                                                        (Sassign
                                                          (Efield
                                                            (Ederef
                                                              (Etempvar _t'8 (tptr (Tstruct __1173 noattr)))
                                                              (Tstruct __1173 noattr))
                                                            _next_out
                                                            (tptr tschar))
                                                          (Etempvar _cs_next_out (tptr tschar))))
                                                      (Ssequence
                                                        (Sset _t'7
                                                          (Efield
                                                            (Ederef
                                                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                              (Tstruct __1313 noattr))
                                                            _strm
                                                            (tptr (Tstruct __1173 noattr))))
                                                        (Sassign
                                                          (Efield
                                                            (Ederef
                                                              (Etempvar _t'7 (tptr (Tstruct __1173 noattr)))
                                                              (Tstruct __1173 noattr))
                                                            _avail_out tuint)
                                                          (Etempvar _cs_avail_out tuint)))))))))))))))))))))))))))))
  (Sreturn (Some (Ecast (Econst_int (Int.repr 0) tint) tuchar))))
|}.

Definition f_BZ2_indexIntoF := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_indx, tint) :: (_cftab, (tptr tint)) :: nil);
  fn_vars := nil;
  fn_temps := ((_nb, tint) :: (_na, tint) :: (_mid, tint) :: (_t'1, tint) ::
               nil);
  fn_body :=
(Ssequence
  (Sset _nb (Econst_int (Int.repr 0) tint))
  (Ssequence
    (Sset _na (Econst_int (Int.repr 256) tint))
    (Ssequence
      (Sloop
        (Ssequence
          (Sset _mid
            (Ebinop Oshr
              (Ebinop Oadd (Etempvar _nb tint) (Etempvar _na tint) tint)
              (Econst_int (Int.repr 1) tint) tint))
          (Ssequence
            (Sset _t'1
              (Ederef
                (Ebinop Oadd (Etempvar _cftab (tptr tint))
                  (Etempvar _mid tint) (tptr tint)) tint))
            (Sifthenelse (Ebinop Oge (Etempvar _indx tint)
                           (Etempvar _t'1 tint) tint)
              (Sset _nb (Etempvar _mid tint))
              (Sset _na (Etempvar _mid tint)))))
        (Sifthenelse (Ebinop One
                       (Ebinop Osub (Etempvar _na tint) (Etempvar _nb tint)
                         tint) (Econst_int (Int.repr 1) tint) tint)
          Sskip
          Sbreak))
      (Sreturn (Some (Etempvar _nb tint))))))
|}.

Definition f_unRLE_obuf_to_output_SMALL := {|
  fn_return := tuchar;
  fn_callconv := cc_default;
  fn_params := ((_s, (tptr (Tstruct __1313 noattr))) :: nil);
  fn_vars := nil;
  fn_temps := ((_k1, tuchar) :: (_t'15, tint) :: (_t'14, tint) ::
               (_t'13, tint) :: (_t'12, tint) :: (_t'11, tint) ::
               (_t'10, tint) :: (_t'9, tint) :: (_t'8, tint) ::
               (_t'7, tint) :: (_t'6, tint) :: (_t'5, tint) ::
               (_t'4, tint) :: (_t'3, tint) :: (_t'2, tint) ::
               (_t'1, tint) :: (_t'240, tuint) ::
               (_t'239, (tptr (Tstruct __1173 noattr))) :: (_t'238, tint) ::
               (_t'237, tuchar) :: (_t'236, (tptr tschar)) ::
               (_t'235, (tptr (Tstruct __1173 noattr))) :: (_t'234, tuint) ::
               (_t'233, tuchar) :: (_t'232, tuint) :: (_t'231, tuint) ::
               (_t'230, tint) :: (_t'229, (tptr tschar)) ::
               (_t'228, (tptr (Tstruct __1173 noattr))) ::
               (_t'227, (tptr (Tstruct __1173 noattr))) :: (_t'226, tuint) ::
               (_t'225, (tptr (Tstruct __1173 noattr))) ::
               (_t'224, (tptr (Tstruct __1173 noattr))) :: (_t'223, tuint) ::
               (_t'222, (tptr (Tstruct __1173 noattr))) ::
               (_t'221, (tptr (Tstruct __1173 noattr))) :: (_t'220, tuint) ::
               (_t'219, (tptr (Tstruct __1173 noattr))) ::
               (_t'218, (tptr (Tstruct __1173 noattr))) :: (_t'217, tuint) ::
               (_t'216, (tptr (Tstruct __1173 noattr))) :: (_t'215, tint) ::
               (_t'214, tint) :: (_t'213, tint) :: (_t'212, tint) ::
               (_t'211, tint) :: (_t'210, tint) :: (_t'209, tuint) ::
               (_t'208, tuint) :: (_t'207, tuint) :: (_t'206, tuchar) ::
               (_t'205, tuint) :: (_t'204, (tptr tuchar)) ::
               (_t'203, tushort) :: (_t'202, tuint) ::
               (_t'201, (tptr tushort)) :: (_t'200, tint) ::
               (_t'199, tint) :: (_t'198, tint) :: (_t'197, tint) ::
               (_t'196, tint) :: (_t'195, tint) :: (_t'194, tint) ::
               (_t'193, tint) :: (_t'192, tint) :: (_t'191, tint) ::
               (_t'190, tint) :: (_t'189, tint) :: (_t'188, tuint) ::
               (_t'187, tuint) :: (_t'186, tuint) :: (_t'185, tuchar) ::
               (_t'184, tuint) :: (_t'183, (tptr tuchar)) ::
               (_t'182, tushort) :: (_t'181, tuint) ::
               (_t'180, (tptr tushort)) :: (_t'179, tint) ::
               (_t'178, tint) :: (_t'177, tint) :: (_t'176, tint) ::
               (_t'175, tint) :: (_t'174, tint) :: (_t'173, tint) ::
               (_t'172, tint) :: (_t'171, tint) :: (_t'170, tint) ::
               (_t'169, tint) :: (_t'168, tint) :: (_t'167, tuint) ::
               (_t'166, tuint) :: (_t'165, tuint) :: (_t'164, tuchar) ::
               (_t'163, tuint) :: (_t'162, (tptr tuchar)) ::
               (_t'161, tushort) :: (_t'160, tuint) ::
               (_t'159, (tptr tushort)) :: (_t'158, tint) ::
               (_t'157, tint) :: (_t'156, tint) :: (_t'155, tint) ::
               (_t'154, tint) :: (_t'153, tint) :: (_t'152, tint) ::
               (_t'151, tint) :: (_t'150, tint) :: (_t'149, tint) ::
               (_t'148, tint) :: (_t'147, tint) :: (_t'146, tuint) ::
               (_t'145, tuint) :: (_t'144, tuint) :: (_t'143, tuchar) ::
               (_t'142, tuint) :: (_t'141, (tptr tuchar)) ::
               (_t'140, tushort) :: (_t'139, tuint) ::
               (_t'138, (tptr tushort)) :: (_t'137, tint) ::
               (_t'136, tint) :: (_t'135, tint) :: (_t'134, tint) ::
               (_t'133, tint) :: (_t'132, tint) :: (_t'131, tint) ::
               (_t'130, tint) :: (_t'129, tint) :: (_t'128, tuint) ::
               (_t'127, tuint) :: (_t'126, tuint) :: (_t'125, tuchar) ::
               (_t'124, tuint) :: (_t'123, (tptr tuchar)) ::
               (_t'122, tushort) :: (_t'121, tuint) ::
               (_t'120, (tptr tushort)) :: (_t'119, tint) ::
               (_t'118, tint) :: (_t'117, tint) :: (_t'116, tint) ::
               (_t'115, tint) :: (_t'114, tint) :: (_t'113, tint) ::
               (_t'112, tint) :: (_t'111, tint) :: (_t'110, tuint) ::
               (_t'109, (tptr (Tstruct __1173 noattr))) :: (_t'108, tint) ::
               (_t'107, tuchar) :: (_t'106, (tptr tschar)) ::
               (_t'105, (tptr (Tstruct __1173 noattr))) :: (_t'104, tuint) ::
               (_t'103, tuchar) :: (_t'102, tuint) :: (_t'101, tuint) ::
               (_t'100, tint) :: (_t'99, (tptr tschar)) ::
               (_t'98, (tptr (Tstruct __1173 noattr))) ::
               (_t'97, (tptr (Tstruct __1173 noattr))) :: (_t'96, tuint) ::
               (_t'95, (tptr (Tstruct __1173 noattr))) ::
               (_t'94, (tptr (Tstruct __1173 noattr))) :: (_t'93, tuint) ::
               (_t'92, (tptr (Tstruct __1173 noattr))) ::
               (_t'91, (tptr (Tstruct __1173 noattr))) :: (_t'90, tuint) ::
               (_t'89, (tptr (Tstruct __1173 noattr))) ::
               (_t'88, (tptr (Tstruct __1173 noattr))) :: (_t'87, tuint) ::
               (_t'86, (tptr (Tstruct __1173 noattr))) :: (_t'85, tint) ::
               (_t'84, tint) :: (_t'83, tint) :: (_t'82, tint) ::
               (_t'81, tint) :: (_t'80, tint) :: (_t'79, tuint) ::
               (_t'78, tuint) :: (_t'77, tuint) :: (_t'76, tuchar) ::
               (_t'75, tuint) :: (_t'74, (tptr tuchar)) ::
               (_t'73, tushort) :: (_t'72, tuint) ::
               (_t'71, (tptr tushort)) :: (_t'70, tint) :: (_t'69, tint) ::
               (_t'68, tint) :: (_t'67, tint) :: (_t'66, tint) ::
               (_t'65, tuint) :: (_t'64, tuint) :: (_t'63, tuint) ::
               (_t'62, tuchar) :: (_t'61, tuint) :: (_t'60, (tptr tuchar)) ::
               (_t'59, tushort) :: (_t'58, tuint) ::
               (_t'57, (tptr tushort)) :: (_t'56, tint) :: (_t'55, tint) ::
               (_t'54, tint) :: (_t'53, tint) :: (_t'52, tint) ::
               (_t'51, tuint) :: (_t'50, tuint) :: (_t'49, tuint) ::
               (_t'48, tuchar) :: (_t'47, tuint) :: (_t'46, (tptr tuchar)) ::
               (_t'45, tushort) :: (_t'44, tuint) ::
               (_t'43, (tptr tushort)) :: (_t'42, tint) :: (_t'41, tint) ::
               (_t'40, tint) :: (_t'39, tint) :: (_t'38, tint) ::
               (_t'37, tuint) :: (_t'36, tuint) :: (_t'35, tuint) ::
               (_t'34, tuchar) :: (_t'33, tuint) :: (_t'32, (tptr tuchar)) ::
               (_t'31, tushort) :: (_t'30, tuint) ::
               (_t'29, (tptr tushort)) :: (_t'28, tint) :: (_t'27, tint) ::
               (_t'26, tuint) :: (_t'25, tuint) :: (_t'24, tuint) ::
               (_t'23, tuchar) :: (_t'22, tuint) :: (_t'21, (tptr tuchar)) ::
               (_t'20, tushort) :: (_t'19, tuint) ::
               (_t'18, (tptr tushort)) :: (_t'17, tint) :: (_t'16, tuchar) ::
               nil);
  fn_body :=
(Ssequence
  (Sset _t'16
    (Efield
      (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
        (Tstruct __1313 noattr)) _blockRandomised tuchar))
  (Sifthenelse (Etempvar _t'16 tuchar)
    (Sloop
      (Ssequence
        Sskip
        (Ssequence
          (Sloop
            (Ssequence
              Sskip
              (Ssequence
                (Ssequence
                  (Sset _t'239
                    (Efield
                      (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                        (Tstruct __1313 noattr)) _strm
                      (tptr (Tstruct __1173 noattr))))
                  (Ssequence
                    (Sset _t'240
                      (Efield
                        (Ederef
                          (Etempvar _t'239 (tptr (Tstruct __1173 noattr)))
                          (Tstruct __1173 noattr)) _avail_out tuint))
                    (Sifthenelse (Ebinop Oeq (Etempvar _t'240 tuint)
                                   (Econst_int (Int.repr 0) tint) tint)
                      (Sreturn (Some (Ecast (Econst_int (Int.repr 0) tint)
                                       tuchar)))
                      Sskip)))
                (Ssequence
                  (Ssequence
                    (Sset _t'238
                      (Efield
                        (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                          (Tstruct __1313 noattr)) _state_out_len tint))
                    (Sifthenelse (Ebinop Oeq (Etempvar _t'238 tint)
                                   (Econst_int (Int.repr 0) tint) tint)
                      Sbreak
                      Sskip))
                  (Ssequence
                    (Ssequence
                      (Sset _t'235
                        (Efield
                          (Ederef
                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                            (Tstruct __1313 noattr)) _strm
                          (tptr (Tstruct __1173 noattr))))
                      (Ssequence
                        (Sset _t'236
                          (Efield
                            (Ederef
                              (Etempvar _t'235 (tptr (Tstruct __1173 noattr)))
                              (Tstruct __1173 noattr)) _next_out
                            (tptr tschar)))
                        (Ssequence
                          (Sset _t'237
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                (Tstruct __1313 noattr)) _state_out_ch
                              tuchar))
                          (Sassign
                            (Ederef
                              (Ecast (Etempvar _t'236 (tptr tschar))
                                (tptr tuchar)) tuchar)
                            (Etempvar _t'237 tuchar)))))
                    (Ssequence
                      (Ssequence
                        (Sset _t'231
                          (Efield
                            (Ederef
                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                              (Tstruct __1313 noattr)) _calculatedBlockCRC
                            tuint))
                        (Ssequence
                          (Sset _t'232
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                (Tstruct __1313 noattr)) _calculatedBlockCRC
                              tuint))
                          (Ssequence
                            (Sset _t'233
                              (Efield
                                (Ederef
                                  (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                  (Tstruct __1313 noattr)) _state_out_ch
                                tuchar))
                            (Ssequence
                              (Sset _t'234
                                (Ederef
                                  (Ebinop Oadd
                                    (Evar _BZ2_crc32Table (tarray tuint 256))
                                    (Ebinop Oxor
                                      (Ebinop Oshr (Etempvar _t'232 tuint)
                                        (Econst_int (Int.repr 24) tint)
                                        tuint)
                                      (Ecast (Etempvar _t'233 tuchar) tuchar)
                                      tuint) (tptr tuint)) tuint))
                              (Sassign
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                    (Tstruct __1313 noattr))
                                  _calculatedBlockCRC tuint)
                                (Ebinop Oxor
                                  (Ebinop Oshl (Etempvar _t'231 tuint)
                                    (Econst_int (Int.repr 8) tint) tuint)
                                  (Etempvar _t'234 tuint) tuint))))))
                      (Ssequence
                        (Ssequence
                          (Sset _t'230
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                (Tstruct __1313 noattr)) _state_out_len tint))
                          (Sassign
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                (Tstruct __1313 noattr)) _state_out_len tint)
                            (Ebinop Osub (Etempvar _t'230 tint)
                              (Econst_int (Int.repr 1) tint) tint)))
                        (Ssequence
                          (Ssequence
                            (Sset _t'227
                              (Efield
                                (Ederef
                                  (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                  (Tstruct __1313 noattr)) _strm
                                (tptr (Tstruct __1173 noattr))))
                            (Ssequence
                              (Sset _t'228
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                    (Tstruct __1313 noattr)) _strm
                                  (tptr (Tstruct __1173 noattr))))
                              (Ssequence
                                (Sset _t'229
                                  (Efield
                                    (Ederef
                                      (Etempvar _t'228 (tptr (Tstruct __1173 noattr)))
                                      (Tstruct __1173 noattr)) _next_out
                                    (tptr tschar)))
                                (Sassign
                                  (Efield
                                    (Ederef
                                      (Etempvar _t'227 (tptr (Tstruct __1173 noattr)))
                                      (Tstruct __1173 noattr)) _next_out
                                    (tptr tschar))
                                  (Ebinop Oadd
                                    (Etempvar _t'229 (tptr tschar))
                                    (Econst_int (Int.repr 1) tint)
                                    (tptr tschar))))))
                          (Ssequence
                            (Ssequence
                              (Sset _t'224
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                    (Tstruct __1313 noattr)) _strm
                                  (tptr (Tstruct __1173 noattr))))
                              (Ssequence
                                (Sset _t'225
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                      (Tstruct __1313 noattr)) _strm
                                    (tptr (Tstruct __1173 noattr))))
                                (Ssequence
                                  (Sset _t'226
                                    (Efield
                                      (Ederef
                                        (Etempvar _t'225 (tptr (Tstruct __1173 noattr)))
                                        (Tstruct __1173 noattr)) _avail_out
                                      tuint))
                                  (Sassign
                                    (Efield
                                      (Ederef
                                        (Etempvar _t'224 (tptr (Tstruct __1173 noattr)))
                                        (Tstruct __1173 noattr)) _avail_out
                                      tuint)
                                    (Ebinop Osub (Etempvar _t'226 tuint)
                                      (Econst_int (Int.repr 1) tint) tuint)))))
                            (Ssequence
                              (Ssequence
                                (Sset _t'221
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                      (Tstruct __1313 noattr)) _strm
                                    (tptr (Tstruct __1173 noattr))))
                                (Ssequence
                                  (Sset _t'222
                                    (Efield
                                      (Ederef
                                        (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                        (Tstruct __1313 noattr)) _strm
                                      (tptr (Tstruct __1173 noattr))))
                                  (Ssequence
                                    (Sset _t'223
                                      (Efield
                                        (Ederef
                                          (Etempvar _t'222 (tptr (Tstruct __1173 noattr)))
                                          (Tstruct __1173 noattr))
                                        _total_out_lo32 tuint))
                                    (Sassign
                                      (Efield
                                        (Ederef
                                          (Etempvar _t'221 (tptr (Tstruct __1173 noattr)))
                                          (Tstruct __1173 noattr))
                                        _total_out_lo32 tuint)
                                      (Ebinop Oadd (Etempvar _t'223 tuint)
                                        (Econst_int (Int.repr 1) tint) tuint)))))
                              (Ssequence
                                (Sset _t'216
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                      (Tstruct __1313 noattr)) _strm
                                    (tptr (Tstruct __1173 noattr))))
                                (Ssequence
                                  (Sset _t'217
                                    (Efield
                                      (Ederef
                                        (Etempvar _t'216 (tptr (Tstruct __1173 noattr)))
                                        (Tstruct __1173 noattr))
                                      _total_out_lo32 tuint))
                                  (Sifthenelse (Ebinop Oeq
                                                 (Etempvar _t'217 tuint)
                                                 (Econst_int (Int.repr 0) tint)
                                                 tint)
                                    (Ssequence
                                      (Sset _t'218
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                            (Tstruct __1313 noattr)) _strm
                                          (tptr (Tstruct __1173 noattr))))
                                      (Ssequence
                                        (Sset _t'219
                                          (Efield
                                            (Ederef
                                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                              (Tstruct __1313 noattr)) _strm
                                            (tptr (Tstruct __1173 noattr))))
                                        (Ssequence
                                          (Sset _t'220
                                            (Efield
                                              (Ederef
                                                (Etempvar _t'219 (tptr (Tstruct __1173 noattr)))
                                                (Tstruct __1173 noattr))
                                              _total_out_hi32 tuint))
                                          (Sassign
                                            (Efield
                                              (Ederef
                                                (Etempvar _t'218 (tptr (Tstruct __1173 noattr)))
                                                (Tstruct __1173 noattr))
                                              _total_out_hi32 tuint)
                                            (Ebinop Oadd
                                              (Etempvar _t'220 tuint)
                                              (Econst_int (Int.repr 1) tint)
                                              tuint)))))
                                    Sskip))))))))))))
            Sskip)
          (Ssequence
            (Ssequence
              (Sset _t'214
                (Efield
                  (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                    (Tstruct __1313 noattr)) _nblock_used tint))
              (Ssequence
                (Sset _t'215
                  (Efield
                    (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                      (Tstruct __1313 noattr)) _save_nblock tint))
                (Sifthenelse (Ebinop Oeq (Etempvar _t'214 tint)
                               (Ebinop Oadd (Etempvar _t'215 tint)
                                 (Econst_int (Int.repr 1) tint) tint) tint)
                  (Sreturn (Some (Ecast (Econst_int (Int.repr 0) tint)
                                   tuchar)))
                  Sskip)))
            (Ssequence
              (Ssequence
                (Sset _t'212
                  (Efield
                    (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                      (Tstruct __1313 noattr)) _nblock_used tint))
                (Ssequence
                  (Sset _t'213
                    (Efield
                      (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                        (Tstruct __1313 noattr)) _save_nblock tint))
                  (Sifthenelse (Ebinop Ogt (Etempvar _t'212 tint)
                                 (Ebinop Oadd (Etempvar _t'213 tint)
                                   (Econst_int (Int.repr 1) tint) tint) tint)
                    (Sreturn (Some (Ecast (Econst_int (Int.repr 1) tint)
                                     tuchar)))
                    Sskip)))
              (Ssequence
                (Sassign
                  (Efield
                    (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                      (Tstruct __1313 noattr)) _state_out_len tint)
                  (Econst_int (Int.repr 1) tint))
                (Ssequence
                  (Ssequence
                    (Sset _t'211
                      (Efield
                        (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                          (Tstruct __1313 noattr)) _k0 tint))
                    (Sassign
                      (Efield
                        (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                          (Tstruct __1313 noattr)) _state_out_ch tuchar)
                      (Etempvar _t'211 tint)))
                  (Ssequence
                    (Ssequence
                      (Sset _t'209
                        (Efield
                          (Ederef
                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                            (Tstruct __1313 noattr)) _tPos tuint))
                      (Ssequence
                        (Sset _t'210
                          (Efield
                            (Ederef
                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                              (Tstruct __1313 noattr)) _blockSize100k tint))
                        (Sifthenelse (Ebinop Oge (Etempvar _t'209 tuint)
                                       (Ebinop Omul
                                         (Ecast
                                           (Econst_int (Int.repr 100000) tint)
                                           tuint)
                                         (Ecast (Etempvar _t'210 tint) tuint)
                                         tuint) tint)
                          (Sreturn (Some (Ecast
                                           (Econst_int (Int.repr 1) tint)
                                           tuchar)))
                          Sskip)))
                    (Ssequence
                      (Ssequence
                        (Ssequence
                          (Sset _t'208
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                (Tstruct __1313 noattr)) _tPos tuint))
                          (Scall (Some _t'1)
                            (Evar _BZ2_indexIntoF (Tfunction
                                                    (tint :: (tptr tint) ::
                                                     nil) tint cc_default))
                            ((Etempvar _t'208 tuint) ::
                             (Efield
                               (Ederef
                                 (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                 (Tstruct __1313 noattr)) _cftab
                               (tarray tint 257)) :: nil)))
                        (Sset _k1 (Ecast (Etempvar _t'1 tint) tuchar)))
                      (Ssequence
                        (Ssequence
                          (Sset _t'201
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                (Tstruct __1313 noattr)) _ll16
                              (tptr tushort)))
                          (Ssequence
                            (Sset _t'202
                              (Efield
                                (Ederef
                                  (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                  (Tstruct __1313 noattr)) _tPos tuint))
                            (Ssequence
                              (Sset _t'203
                                (Ederef
                                  (Ebinop Oadd
                                    (Etempvar _t'201 (tptr tushort))
                                    (Etempvar _t'202 tuint) (tptr tushort))
                                  tushort))
                              (Ssequence
                                (Sset _t'204
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                      (Tstruct __1313 noattr)) _ll4
                                    (tptr tuchar)))
                                (Ssequence
                                  (Sset _t'205
                                    (Efield
                                      (Ederef
                                        (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                        (Tstruct __1313 noattr)) _tPos tuint))
                                  (Ssequence
                                    (Sset _t'206
                                      (Ederef
                                        (Ebinop Oadd
                                          (Etempvar _t'204 (tptr tuchar))
                                          (Ebinop Oshr
                                            (Etempvar _t'205 tuint)
                                            (Econst_int (Int.repr 1) tint)
                                            tuint) (tptr tuchar)) tuchar))
                                    (Ssequence
                                      (Sset _t'207
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                            (Tstruct __1313 noattr)) _tPos
                                          tuint))
                                      (Sassign
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                            (Tstruct __1313 noattr)) _tPos
                                          tuint)
                                        (Ebinop Oor
                                          (Ecast (Etempvar _t'203 tushort)
                                            tuint)
                                          (Ebinop Oshl
                                            (Ebinop Oand
                                              (Ebinop Oshr
                                                (Ecast
                                                  (Etempvar _t'206 tuchar)
                                                  tuint)
                                                (Ebinop Oand
                                                  (Ebinop Oshl
                                                    (Etempvar _t'207 tuint)
                                                    (Econst_int (Int.repr 2) tint)
                                                    tuint)
                                                  (Econst_int (Int.repr 4) tint)
                                                  tuint) tuint)
                                              (Econst_int (Int.repr 15) tint)
                                              tuint)
                                            (Econst_int (Int.repr 16) tint)
                                            tuint) tuint)))))))))
                        (Ssequence
                          (Ssequence
                            (Sset _t'196
                              (Efield
                                (Ederef
                                  (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                  (Tstruct __1313 noattr)) _rNToGo tint))
                            (Sifthenelse (Ebinop Oeq (Etempvar _t'196 tint)
                                           (Econst_int (Int.repr 0) tint)
                                           tint)
                              (Ssequence
                                (Ssequence
                                  (Sset _t'199
                                    (Efield
                                      (Ederef
                                        (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                        (Tstruct __1313 noattr)) _rTPos tint))
                                  (Ssequence
                                    (Sset _t'200
                                      (Ederef
                                        (Ebinop Oadd
                                          (Evar _BZ2_rNums (tarray tint 512))
                                          (Etempvar _t'199 tint) (tptr tint))
                                        tint))
                                    (Sassign
                                      (Efield
                                        (Ederef
                                          (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                          (Tstruct __1313 noattr)) _rNToGo
                                        tint) (Etempvar _t'200 tint))))
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'198
                                      (Efield
                                        (Ederef
                                          (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                          (Tstruct __1313 noattr)) _rTPos
                                        tint))
                                    (Sassign
                                      (Efield
                                        (Ederef
                                          (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                          (Tstruct __1313 noattr)) _rTPos
                                        tint)
                                      (Ebinop Oadd (Etempvar _t'198 tint)
                                        (Econst_int (Int.repr 1) tint) tint)))
                                  (Ssequence
                                    (Sset _t'197
                                      (Efield
                                        (Ederef
                                          (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                          (Tstruct __1313 noattr)) _rTPos
                                        tint))
                                    (Sifthenelse (Ebinop Oeq
                                                   (Etempvar _t'197 tint)
                                                   (Econst_int (Int.repr 512) tint)
                                                   tint)
                                      (Sassign
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                            (Tstruct __1313 noattr)) _rTPos
                                          tint)
                                        (Econst_int (Int.repr 0) tint))
                                      Sskip))))
                              Sskip))
                          (Ssequence
                            (Ssequence
                              (Sset _t'195
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                    (Tstruct __1313 noattr)) _rNToGo tint))
                              (Sassign
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                    (Tstruct __1313 noattr)) _rNToGo tint)
                                (Ebinop Osub (Etempvar _t'195 tint)
                                  (Econst_int (Int.repr 1) tint) tint)))
                            (Ssequence
                              (Ssequence
                                (Ssequence
                                  (Sset _t'194
                                    (Efield
                                      (Ederef
                                        (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                        (Tstruct __1313 noattr)) _rNToGo
                                      tint))
                                  (Sifthenelse (Ebinop Oeq
                                                 (Etempvar _t'194 tint)
                                                 (Econst_int (Int.repr 1) tint)
                                                 tint)
                                    (Sset _t'2
                                      (Ecast (Econst_int (Int.repr 1) tint)
                                        tint))
                                    (Sset _t'2
                                      (Ecast (Econst_int (Int.repr 0) tint)
                                        tint))))
                                (Sset _k1
                                  (Ecast
                                    (Ebinop Oxor (Etempvar _k1 tuchar)
                                      (Etempvar _t'2 tint) tint) tuchar)))
                              (Ssequence
                                (Ssequence
                                  (Sset _t'193
                                    (Efield
                                      (Ederef
                                        (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                        (Tstruct __1313 noattr)) _nblock_used
                                      tint))
                                  (Sassign
                                    (Efield
                                      (Ederef
                                        (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                        (Tstruct __1313 noattr)) _nblock_used
                                      tint)
                                    (Ebinop Oadd (Etempvar _t'193 tint)
                                      (Econst_int (Int.repr 1) tint) tint)))
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'191
                                      (Efield
                                        (Ederef
                                          (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                          (Tstruct __1313 noattr))
                                        _nblock_used tint))
                                    (Ssequence
                                      (Sset _t'192
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                            (Tstruct __1313 noattr))
                                          _save_nblock tint))
                                      (Sifthenelse (Ebinop Oeq
                                                     (Etempvar _t'191 tint)
                                                     (Ebinop Oadd
                                                       (Etempvar _t'192 tint)
                                                       (Econst_int (Int.repr 1) tint)
                                                       tint) tint)
                                        Scontinue
                                        Sskip)))
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'190
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                            (Tstruct __1313 noattr)) _k0
                                          tint))
                                      (Sifthenelse (Ebinop One
                                                     (Etempvar _k1 tuchar)
                                                     (Etempvar _t'190 tint)
                                                     tint)
                                        (Ssequence
                                          (Sassign
                                            (Efield
                                              (Ederef
                                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                (Tstruct __1313 noattr)) _k0
                                              tint) (Etempvar _k1 tuchar))
                                          Scontinue)
                                        Sskip))
                                    (Ssequence
                                      (Sassign
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                            (Tstruct __1313 noattr))
                                          _state_out_len tint)
                                        (Econst_int (Int.repr 2) tint))
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'188
                                            (Efield
                                              (Ederef
                                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                (Tstruct __1313 noattr))
                                              _tPos tuint))
                                          (Ssequence
                                            (Sset _t'189
                                              (Efield
                                                (Ederef
                                                  (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                  (Tstruct __1313 noattr))
                                                _blockSize100k tint))
                                            (Sifthenelse (Ebinop Oge
                                                           (Etempvar _t'188 tuint)
                                                           (Ebinop Omul
                                                             (Ecast
                                                               (Econst_int (Int.repr 100000) tint)
                                                               tuint)
                                                             (Ecast
                                                               (Etempvar _t'189 tint)
                                                               tuint) tuint)
                                                           tint)
                                              (Sreturn (Some (Ecast
                                                               (Econst_int (Int.repr 1) tint)
                                                               tuchar)))
                                              Sskip)))
                                        (Ssequence
                                          (Ssequence
                                            (Ssequence
                                              (Sset _t'187
                                                (Efield
                                                  (Ederef
                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                    (Tstruct __1313 noattr))
                                                  _tPos tuint))
                                              (Scall (Some _t'3)
                                                (Evar _BZ2_indexIntoF 
                                                (Tfunction
                                                  (tint :: (tptr tint) ::
                                                   nil) tint cc_default))
                                                ((Etempvar _t'187 tuint) ::
                                                 (Efield
                                                   (Ederef
                                                     (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                     (Tstruct __1313 noattr))
                                                   _cftab (tarray tint 257)) ::
                                                 nil)))
                                            (Sset _k1
                                              (Ecast (Etempvar _t'3 tint)
                                                tuchar)))
                                          (Ssequence
                                            (Ssequence
                                              (Sset _t'180
                                                (Efield
                                                  (Ederef
                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                    (Tstruct __1313 noattr))
                                                  _ll16 (tptr tushort)))
                                              (Ssequence
                                                (Sset _t'181
                                                  (Efield
                                                    (Ederef
                                                      (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                      (Tstruct __1313 noattr))
                                                    _tPos tuint))
                                                (Ssequence
                                                  (Sset _t'182
                                                    (Ederef
                                                      (Ebinop Oadd
                                                        (Etempvar _t'180 (tptr tushort))
                                                        (Etempvar _t'181 tuint)
                                                        (tptr tushort))
                                                      tushort))
                                                  (Ssequence
                                                    (Sset _t'183
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                          (Tstruct __1313 noattr))
                                                        _ll4 (tptr tuchar)))
                                                    (Ssequence
                                                      (Sset _t'184
                                                        (Efield
                                                          (Ederef
                                                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                            (Tstruct __1313 noattr))
                                                          _tPos tuint))
                                                      (Ssequence
                                                        (Sset _t'185
                                                          (Ederef
                                                            (Ebinop Oadd
                                                              (Etempvar _t'183 (tptr tuchar))
                                                              (Ebinop Oshr
                                                                (Etempvar _t'184 tuint)
                                                                (Econst_int (Int.repr 1) tint)
                                                                tuint)
                                                              (tptr tuchar))
                                                            tuchar))
                                                        (Ssequence
                                                          (Sset _t'186
                                                            (Efield
                                                              (Ederef
                                                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                (Tstruct __1313 noattr))
                                                              _tPos tuint))
                                                          (Sassign
                                                            (Efield
                                                              (Ederef
                                                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                (Tstruct __1313 noattr))
                                                              _tPos tuint)
                                                            (Ebinop Oor
                                                              (Ecast
                                                                (Etempvar _t'182 tushort)
                                                                tuint)
                                                              (Ebinop Oshl
                                                                (Ebinop Oand
                                                                  (Ebinop Oshr
                                                                    (Ecast
                                                                    (Etempvar _t'185 tuchar)
                                                                    tuint)
                                                                    (Ebinop Oand
                                                                    (Ebinop Oshl
                                                                    (Etempvar _t'186 tuint)
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tuint)
                                                                    tuint)
                                                                  (Econst_int (Int.repr 15) tint)
                                                                  tuint)
                                                                (Econst_int (Int.repr 16) tint)
                                                                tuint) tuint)))))))))
                                            (Ssequence
                                              (Ssequence
                                                (Sset _t'175
                                                  (Efield
                                                    (Ederef
                                                      (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                      (Tstruct __1313 noattr))
                                                    _rNToGo tint))
                                                (Sifthenelse (Ebinop Oeq
                                                               (Etempvar _t'175 tint)
                                                               (Econst_int (Int.repr 0) tint)
                                                               tint)
                                                  (Ssequence
                                                    (Ssequence
                                                      (Sset _t'178
                                                        (Efield
                                                          (Ederef
                                                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                            (Tstruct __1313 noattr))
                                                          _rTPos tint))
                                                      (Ssequence
                                                        (Sset _t'179
                                                          (Ederef
                                                            (Ebinop Oadd
                                                              (Evar _BZ2_rNums (tarray tint 512))
                                                              (Etempvar _t'178 tint)
                                                              (tptr tint))
                                                            tint))
                                                        (Sassign
                                                          (Efield
                                                            (Ederef
                                                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                              (Tstruct __1313 noattr))
                                                            _rNToGo tint)
                                                          (Etempvar _t'179 tint))))
                                                    (Ssequence
                                                      (Ssequence
                                                        (Sset _t'177
                                                          (Efield
                                                            (Ederef
                                                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                              (Tstruct __1313 noattr))
                                                            _rTPos tint))
                                                        (Sassign
                                                          (Efield
                                                            (Ederef
                                                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                              (Tstruct __1313 noattr))
                                                            _rTPos tint)
                                                          (Ebinop Oadd
                                                            (Etempvar _t'177 tint)
                                                            (Econst_int (Int.repr 1) tint)
                                                            tint)))
                                                      (Ssequence
                                                        (Sset _t'176
                                                          (Efield
                                                            (Ederef
                                                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                              (Tstruct __1313 noattr))
                                                            _rTPos tint))
                                                        (Sifthenelse 
                                                          (Ebinop Oeq
                                                            (Etempvar _t'176 tint)
                                                            (Econst_int (Int.repr 512) tint)
                                                            tint)
                                                          (Sassign
                                                            (Efield
                                                              (Ederef
                                                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                (Tstruct __1313 noattr))
                                                              _rTPos tint)
                                                            (Econst_int (Int.repr 0) tint))
                                                          Sskip))))
                                                  Sskip))
                                              (Ssequence
                                                (Ssequence
                                                  (Sset _t'174
                                                    (Efield
                                                      (Ederef
                                                        (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                        (Tstruct __1313 noattr))
                                                      _rNToGo tint))
                                                  (Sassign
                                                    (Efield
                                                      (Ederef
                                                        (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                        (Tstruct __1313 noattr))
                                                      _rNToGo tint)
                                                    (Ebinop Osub
                                                      (Etempvar _t'174 tint)
                                                      (Econst_int (Int.repr 1) tint)
                                                      tint)))
                                                (Ssequence
                                                  (Ssequence
                                                    (Ssequence
                                                      (Sset _t'173
                                                        (Efield
                                                          (Ederef
                                                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                            (Tstruct __1313 noattr))
                                                          _rNToGo tint))
                                                      (Sifthenelse (Ebinop Oeq
                                                                    (Etempvar _t'173 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                        (Sset _t'4
                                                          (Ecast
                                                            (Econst_int (Int.repr 1) tint)
                                                            tint))
                                                        (Sset _t'4
                                                          (Ecast
                                                            (Econst_int (Int.repr 0) tint)
                                                            tint))))
                                                    (Sset _k1
                                                      (Ecast
                                                        (Ebinop Oxor
                                                          (Etempvar _k1 tuchar)
                                                          (Etempvar _t'4 tint)
                                                          tint) tuchar)))
                                                  (Ssequence
                                                    (Ssequence
                                                      (Sset _t'172
                                                        (Efield
                                                          (Ederef
                                                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                            (Tstruct __1313 noattr))
                                                          _nblock_used tint))
                                                      (Sassign
                                                        (Efield
                                                          (Ederef
                                                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                            (Tstruct __1313 noattr))
                                                          _nblock_used tint)
                                                        (Ebinop Oadd
                                                          (Etempvar _t'172 tint)
                                                          (Econst_int (Int.repr 1) tint)
                                                          tint)))
                                                    (Ssequence
                                                      (Ssequence
                                                        (Sset _t'170
                                                          (Efield
                                                            (Ederef
                                                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                              (Tstruct __1313 noattr))
                                                            _nblock_used
                                                            tint))
                                                        (Ssequence
                                                          (Sset _t'171
                                                            (Efield
                                                              (Ederef
                                                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                (Tstruct __1313 noattr))
                                                              _save_nblock
                                                              tint))
                                                          (Sifthenelse 
                                                            (Ebinop Oeq
                                                              (Etempvar _t'170 tint)
                                                              (Ebinop Oadd
                                                                (Etempvar _t'171 tint)
                                                                (Econst_int (Int.repr 1) tint)
                                                                tint) tint)
                                                            Scontinue
                                                            Sskip)))
                                                      (Ssequence
                                                        (Ssequence
                                                          (Sset _t'169
                                                            (Efield
                                                              (Ederef
                                                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                (Tstruct __1313 noattr))
                                                              _k0 tint))
                                                          (Sifthenelse 
                                                            (Ebinop One
                                                              (Etempvar _k1 tuchar)
                                                              (Etempvar _t'169 tint)
                                                              tint)
                                                            (Ssequence
                                                              (Sassign
                                                                (Efield
                                                                  (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                  _k0 tint)
                                                                (Etempvar _k1 tuchar))
                                                              Scontinue)
                                                            Sskip))
                                                        (Ssequence
                                                          (Sassign
                                                            (Efield
                                                              (Ederef
                                                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                (Tstruct __1313 noattr))
                                                              _state_out_len
                                                              tint)
                                                            (Econst_int (Int.repr 3) tint))
                                                          (Ssequence
                                                            (Ssequence
                                                              (Sset _t'167
                                                                (Efield
                                                                  (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                  _tPos
                                                                  tuint))
                                                              (Ssequence
                                                                (Sset _t'168
                                                                  (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _blockSize100k
                                                                    tint))
                                                                (Sifthenelse 
                                                                  (Ebinop Oge
                                                                    (Etempvar _t'167 tuint)
                                                                    (Ebinop Omul
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 100000) tint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Etempvar _t'168 tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tint)
                                                                  (Sreturn (Some 
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuchar)))
                                                                  Sskip)))
                                                            (Ssequence
                                                              (Ssequence
                                                                (Ssequence
                                                                  (Sset _t'166
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                  (Scall (Some _t'5)
                                                                    (Evar _BZ2_indexIntoF 
                                                                    (Tfunction
                                                                    (tint ::
                                                                    (tptr tint) ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Etempvar _t'166 tuint) ::
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _cftab
                                                                    (tarray tint 257)) ::
                                                                    nil)))
                                                                (Sset _k1
                                                                  (Ecast
                                                                    (Etempvar _t'5 tint)
                                                                    tuchar)))
                                                              (Ssequence
                                                                (Ssequence
                                                                  (Sset _t'159
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _ll16
                                                                    (tptr tushort)))
                                                                  (Ssequence
                                                                    (Sset _t'160
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _t'161
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'159 (tptr tushort))
                                                                    (Etempvar _t'160 tuint)
                                                                    (tptr tushort))
                                                                    tushort))
                                                                    (Ssequence
                                                                    (Sset _t'162
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _ll4
                                                                    (tptr tuchar)))
                                                                    (Ssequence
                                                                    (Sset _t'163
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _t'164
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'162 (tptr tuchar))
                                                                    (Ebinop Oshr
                                                                    (Etempvar _t'163 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Ssequence
                                                                    (Sset _t'165
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint)
                                                                    (Ebinop Oor
                                                                    (Ecast
                                                                    (Etempvar _t'161 tushort)
                                                                    tuint)
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ebinop Oshr
                                                                    (Ecast
                                                                    (Etempvar _t'164 tuchar)
                                                                    tuint)
                                                                    (Ebinop Oand
                                                                    (Ebinop Oshl
                                                                    (Etempvar _t'165 tuint)
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 15) tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 16) tint)
                                                                    tuint)
                                                                    tuint)))))))))
                                                                (Ssequence
                                                                  (Ssequence
                                                                    (Sset _t'154
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rNToGo
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'154 tint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'157
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rTPos
                                                                    tint))
                                                                    (Ssequence
                                                                    (Sset _t'158
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _BZ2_rNums (tarray tint 512))
                                                                    (Etempvar _t'157 tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rNToGo
                                                                    tint)
                                                                    (Etempvar _t'158 tint))))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'156
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rTPos
                                                                    tint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rTPos
                                                                    tint)
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'156 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)))
                                                                    (Ssequence
                                                                    (Sset _t'155
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rTPos
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'155 tint)
                                                                    (Econst_int (Int.repr 512) tint)
                                                                    tint)
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rTPos
                                                                    tint)
                                                                    (Econst_int (Int.repr 0) tint))
                                                                    Sskip))))
                                                                    Sskip))
                                                                  (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'153
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rNToGo
                                                                    tint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rNToGo
                                                                    tint)
                                                                    (Ebinop Osub
                                                                    (Etempvar _t'153 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'152
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rNToGo
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'152 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Sset _t'6
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint))
                                                                    (Sset _t'6
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tint))))
                                                                    (Sset _k1
                                                                    (Ecast
                                                                    (Ebinop Oxor
                                                                    (Etempvar _k1 tuchar)
                                                                    (Etempvar _t'6 tint)
                                                                    tint)
                                                                    tuchar)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'151
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _nblock_used
                                                                    tint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _nblock_used
                                                                    tint)
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'151 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'149
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _nblock_used
                                                                    tint))
                                                                    (Ssequence
                                                                    (Sset _t'150
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _save_nblock
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'149 tint)
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'150 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    tint)
                                                                    Scontinue
                                                                    Sskip)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'148
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _k0 tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop One
                                                                    (Etempvar _k1 tuchar)
                                                                    (Etempvar _t'148 tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _k0 tint)
                                                                    (Etempvar _k1 tuchar))
                                                                    Scontinue)
                                                                    Sskip))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'146
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _t'147
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _blockSize100k
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oge
                                                                    (Etempvar _t'146 tuint)
                                                                    (Ebinop Omul
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 100000) tint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Etempvar _t'147 tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tint)
                                                                    (Sreturn (Some 
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuchar)))
                                                                    Sskip)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'145
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                    (Scall (Some _t'7)
                                                                    (Evar _BZ2_indexIntoF 
                                                                    (Tfunction
                                                                    (tint ::
                                                                    (tptr tint) ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Etempvar _t'145 tuint) ::
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _cftab
                                                                    (tarray tint 257)) ::
                                                                    nil)))
                                                                    (Sset _k1
                                                                    (Ecast
                                                                    (Etempvar _t'7 tint)
                                                                    tuchar)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'138
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _ll16
                                                                    (tptr tushort)))
                                                                    (Ssequence
                                                                    (Sset _t'139
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _t'140
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'138 (tptr tushort))
                                                                    (Etempvar _t'139 tuint)
                                                                    (tptr tushort))
                                                                    tushort))
                                                                    (Ssequence
                                                                    (Sset _t'141
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _ll4
                                                                    (tptr tuchar)))
                                                                    (Ssequence
                                                                    (Sset _t'142
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _t'143
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'141 (tptr tuchar))
                                                                    (Ebinop Oshr
                                                                    (Etempvar _t'142 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Ssequence
                                                                    (Sset _t'144
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint)
                                                                    (Ebinop Oor
                                                                    (Ecast
                                                                    (Etempvar _t'140 tushort)
                                                                    tuint)
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ebinop Oshr
                                                                    (Ecast
                                                                    (Etempvar _t'143 tuchar)
                                                                    tuint)
                                                                    (Ebinop Oand
                                                                    (Ebinop Oshl
                                                                    (Etempvar _t'144 tuint)
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 15) tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 16) tint)
                                                                    tuint)
                                                                    tuint)))))))))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'133
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rNToGo
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'133 tint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'136
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rTPos
                                                                    tint))
                                                                    (Ssequence
                                                                    (Sset _t'137
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _BZ2_rNums (tarray tint 512))
                                                                    (Etempvar _t'136 tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rNToGo
                                                                    tint)
                                                                    (Etempvar _t'137 tint))))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'135
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rTPos
                                                                    tint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rTPos
                                                                    tint)
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'135 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)))
                                                                    (Ssequence
                                                                    (Sset _t'134
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rTPos
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'134 tint)
                                                                    (Econst_int (Int.repr 512) tint)
                                                                    tint)
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rTPos
                                                                    tint)
                                                                    (Econst_int (Int.repr 0) tint))
                                                                    Sskip))))
                                                                    Sskip))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'132
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rNToGo
                                                                    tint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rNToGo
                                                                    tint)
                                                                    (Ebinop Osub
                                                                    (Etempvar _t'132 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'131
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rNToGo
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'131 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Sset _t'8
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint))
                                                                    (Sset _t'8
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tint))))
                                                                    (Sset _k1
                                                                    (Ecast
                                                                    (Ebinop Oxor
                                                                    (Etempvar _k1 tuchar)
                                                                    (Etempvar _t'8 tint)
                                                                    tint)
                                                                    tuchar)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'130
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _nblock_used
                                                                    tint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _nblock_used
                                                                    tint)
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'130 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)))
                                                                    (Ssequence
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _state_out_len
                                                                    tint)
                                                                    (Ebinop Oadd
                                                                    (Ecast
                                                                    (Etempvar _k1 tuchar)
                                                                    tint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tint))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'128
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _t'129
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _blockSize100k
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oge
                                                                    (Etempvar _t'128 tuint)
                                                                    (Ebinop Omul
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 100000) tint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Etempvar _t'129 tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tint)
                                                                    (Sreturn (Some 
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuchar)))
                                                                    Sskip)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'127
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                    (Scall (Some _t'9)
                                                                    (Evar _BZ2_indexIntoF 
                                                                    (Tfunction
                                                                    (tint ::
                                                                    (tptr tint) ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Etempvar _t'127 tuint) ::
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _cftab
                                                                    (tarray tint 257)) ::
                                                                    nil)))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _k0 tint)
                                                                    (Etempvar _t'9 tint)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'120
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _ll16
                                                                    (tptr tushort)))
                                                                    (Ssequence
                                                                    (Sset _t'121
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _t'122
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'120 (tptr tushort))
                                                                    (Etempvar _t'121 tuint)
                                                                    (tptr tushort))
                                                                    tushort))
                                                                    (Ssequence
                                                                    (Sset _t'123
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _ll4
                                                                    (tptr tuchar)))
                                                                    (Ssequence
                                                                    (Sset _t'124
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _t'125
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'123 (tptr tuchar))
                                                                    (Ebinop Oshr
                                                                    (Etempvar _t'124 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Ssequence
                                                                    (Sset _t'126
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint)
                                                                    (Ebinop Oor
                                                                    (Ecast
                                                                    (Etempvar _t'122 tushort)
                                                                    tuint)
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ebinop Oshr
                                                                    (Ecast
                                                                    (Etempvar _t'125 tuchar)
                                                                    tuint)
                                                                    (Ebinop Oand
                                                                    (Ebinop Oshl
                                                                    (Etempvar _t'126 tuint)
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 15) tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 16) tint)
                                                                    tuint)
                                                                    tuint)))))))))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'115
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rNToGo
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'115 tint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'118
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rTPos
                                                                    tint))
                                                                    (Ssequence
                                                                    (Sset _t'119
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _BZ2_rNums (tarray tint 512))
                                                                    (Etempvar _t'118 tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rNToGo
                                                                    tint)
                                                                    (Etempvar _t'119 tint))))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'117
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rTPos
                                                                    tint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rTPos
                                                                    tint)
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'117 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)))
                                                                    (Ssequence
                                                                    (Sset _t'116
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rTPos
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'116 tint)
                                                                    (Econst_int (Int.repr 512) tint)
                                                                    tint)
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rTPos
                                                                    tint)
                                                                    (Econst_int (Int.repr 0) tint))
                                                                    Sskip))))
                                                                    Sskip))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'114
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rNToGo
                                                                    tint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rNToGo
                                                                    tint)
                                                                    (Ebinop Osub
                                                                    (Etempvar _t'114 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'113
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _rNToGo
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _t'113 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                                    (Sset _t'10
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint))
                                                                    (Sset _t'10
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tint))))
                                                                    (Ssequence
                                                                    (Sset _t'112
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _k0 tint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _k0 tint)
                                                                    (Ebinop Oxor
                                                                    (Etempvar _t'112 tint)
                                                                    (Etempvar _t'10 tint)
                                                                    tint))))
                                                                    (Ssequence
                                                                    (Sset _t'111
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _nblock_used
                                                                    tint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _nblock_used
                                                                    tint)
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'111 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint))))))))))))))))))))))))))))))))))))))))))))))))))))
      Sskip)
    (Sloop
      (Ssequence
        Sskip
        (Ssequence
          (Sloop
            (Ssequence
              Sskip
              (Ssequence
                (Ssequence
                  (Sset _t'109
                    (Efield
                      (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                        (Tstruct __1313 noattr)) _strm
                      (tptr (Tstruct __1173 noattr))))
                  (Ssequence
                    (Sset _t'110
                      (Efield
                        (Ederef
                          (Etempvar _t'109 (tptr (Tstruct __1173 noattr)))
                          (Tstruct __1173 noattr)) _avail_out tuint))
                    (Sifthenelse (Ebinop Oeq (Etempvar _t'110 tuint)
                                   (Econst_int (Int.repr 0) tint) tint)
                      (Sreturn (Some (Ecast (Econst_int (Int.repr 0) tint)
                                       tuchar)))
                      Sskip)))
                (Ssequence
                  (Ssequence
                    (Sset _t'108
                      (Efield
                        (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                          (Tstruct __1313 noattr)) _state_out_len tint))
                    (Sifthenelse (Ebinop Oeq (Etempvar _t'108 tint)
                                   (Econst_int (Int.repr 0) tint) tint)
                      Sbreak
                      Sskip))
                  (Ssequence
                    (Ssequence
                      (Sset _t'105
                        (Efield
                          (Ederef
                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                            (Tstruct __1313 noattr)) _strm
                          (tptr (Tstruct __1173 noattr))))
                      (Ssequence
                        (Sset _t'106
                          (Efield
                            (Ederef
                              (Etempvar _t'105 (tptr (Tstruct __1173 noattr)))
                              (Tstruct __1173 noattr)) _next_out
                            (tptr tschar)))
                        (Ssequence
                          (Sset _t'107
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                (Tstruct __1313 noattr)) _state_out_ch
                              tuchar))
                          (Sassign
                            (Ederef
                              (Ecast (Etempvar _t'106 (tptr tschar))
                                (tptr tuchar)) tuchar)
                            (Etempvar _t'107 tuchar)))))
                    (Ssequence
                      (Ssequence
                        (Sset _t'101
                          (Efield
                            (Ederef
                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                              (Tstruct __1313 noattr)) _calculatedBlockCRC
                            tuint))
                        (Ssequence
                          (Sset _t'102
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                (Tstruct __1313 noattr)) _calculatedBlockCRC
                              tuint))
                          (Ssequence
                            (Sset _t'103
                              (Efield
                                (Ederef
                                  (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                  (Tstruct __1313 noattr)) _state_out_ch
                                tuchar))
                            (Ssequence
                              (Sset _t'104
                                (Ederef
                                  (Ebinop Oadd
                                    (Evar _BZ2_crc32Table (tarray tuint 256))
                                    (Ebinop Oxor
                                      (Ebinop Oshr (Etempvar _t'102 tuint)
                                        (Econst_int (Int.repr 24) tint)
                                        tuint)
                                      (Ecast (Etempvar _t'103 tuchar) tuchar)
                                      tuint) (tptr tuint)) tuint))
                              (Sassign
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                    (Tstruct __1313 noattr))
                                  _calculatedBlockCRC tuint)
                                (Ebinop Oxor
                                  (Ebinop Oshl (Etempvar _t'101 tuint)
                                    (Econst_int (Int.repr 8) tint) tuint)
                                  (Etempvar _t'104 tuint) tuint))))))
                      (Ssequence
                        (Ssequence
                          (Sset _t'100
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                (Tstruct __1313 noattr)) _state_out_len tint))
                          (Sassign
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                (Tstruct __1313 noattr)) _state_out_len tint)
                            (Ebinop Osub (Etempvar _t'100 tint)
                              (Econst_int (Int.repr 1) tint) tint)))
                        (Ssequence
                          (Ssequence
                            (Sset _t'97
                              (Efield
                                (Ederef
                                  (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                  (Tstruct __1313 noattr)) _strm
                                (tptr (Tstruct __1173 noattr))))
                            (Ssequence
                              (Sset _t'98
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                    (Tstruct __1313 noattr)) _strm
                                  (tptr (Tstruct __1173 noattr))))
                              (Ssequence
                                (Sset _t'99
                                  (Efield
                                    (Ederef
                                      (Etempvar _t'98 (tptr (Tstruct __1173 noattr)))
                                      (Tstruct __1173 noattr)) _next_out
                                    (tptr tschar)))
                                (Sassign
                                  (Efield
                                    (Ederef
                                      (Etempvar _t'97 (tptr (Tstruct __1173 noattr)))
                                      (Tstruct __1173 noattr)) _next_out
                                    (tptr tschar))
                                  (Ebinop Oadd (Etempvar _t'99 (tptr tschar))
                                    (Econst_int (Int.repr 1) tint)
                                    (tptr tschar))))))
                          (Ssequence
                            (Ssequence
                              (Sset _t'94
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                    (Tstruct __1313 noattr)) _strm
                                  (tptr (Tstruct __1173 noattr))))
                              (Ssequence
                                (Sset _t'95
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                      (Tstruct __1313 noattr)) _strm
                                    (tptr (Tstruct __1173 noattr))))
                                (Ssequence
                                  (Sset _t'96
                                    (Efield
                                      (Ederef
                                        (Etempvar _t'95 (tptr (Tstruct __1173 noattr)))
                                        (Tstruct __1173 noattr)) _avail_out
                                      tuint))
                                  (Sassign
                                    (Efield
                                      (Ederef
                                        (Etempvar _t'94 (tptr (Tstruct __1173 noattr)))
                                        (Tstruct __1173 noattr)) _avail_out
                                      tuint)
                                    (Ebinop Osub (Etempvar _t'96 tuint)
                                      (Econst_int (Int.repr 1) tint) tuint)))))
                            (Ssequence
                              (Ssequence
                                (Sset _t'91
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                      (Tstruct __1313 noattr)) _strm
                                    (tptr (Tstruct __1173 noattr))))
                                (Ssequence
                                  (Sset _t'92
                                    (Efield
                                      (Ederef
                                        (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                        (Tstruct __1313 noattr)) _strm
                                      (tptr (Tstruct __1173 noattr))))
                                  (Ssequence
                                    (Sset _t'93
                                      (Efield
                                        (Ederef
                                          (Etempvar _t'92 (tptr (Tstruct __1173 noattr)))
                                          (Tstruct __1173 noattr))
                                        _total_out_lo32 tuint))
                                    (Sassign
                                      (Efield
                                        (Ederef
                                          (Etempvar _t'91 (tptr (Tstruct __1173 noattr)))
                                          (Tstruct __1173 noattr))
                                        _total_out_lo32 tuint)
                                      (Ebinop Oadd (Etempvar _t'93 tuint)
                                        (Econst_int (Int.repr 1) tint) tuint)))))
                              (Ssequence
                                (Sset _t'86
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                      (Tstruct __1313 noattr)) _strm
                                    (tptr (Tstruct __1173 noattr))))
                                (Ssequence
                                  (Sset _t'87
                                    (Efield
                                      (Ederef
                                        (Etempvar _t'86 (tptr (Tstruct __1173 noattr)))
                                        (Tstruct __1173 noattr))
                                      _total_out_lo32 tuint))
                                  (Sifthenelse (Ebinop Oeq
                                                 (Etempvar _t'87 tuint)
                                                 (Econst_int (Int.repr 0) tint)
                                                 tint)
                                    (Ssequence
                                      (Sset _t'88
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                            (Tstruct __1313 noattr)) _strm
                                          (tptr (Tstruct __1173 noattr))))
                                      (Ssequence
                                        (Sset _t'89
                                          (Efield
                                            (Ederef
                                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                              (Tstruct __1313 noattr)) _strm
                                            (tptr (Tstruct __1173 noattr))))
                                        (Ssequence
                                          (Sset _t'90
                                            (Efield
                                              (Ederef
                                                (Etempvar _t'89 (tptr (Tstruct __1173 noattr)))
                                                (Tstruct __1173 noattr))
                                              _total_out_hi32 tuint))
                                          (Sassign
                                            (Efield
                                              (Ederef
                                                (Etempvar _t'88 (tptr (Tstruct __1173 noattr)))
                                                (Tstruct __1173 noattr))
                                              _total_out_hi32 tuint)
                                            (Ebinop Oadd
                                              (Etempvar _t'90 tuint)
                                              (Econst_int (Int.repr 1) tint)
                                              tuint)))))
                                    Sskip))))))))))))
            Sskip)
          (Ssequence
            (Ssequence
              (Sset _t'84
                (Efield
                  (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                    (Tstruct __1313 noattr)) _nblock_used tint))
              (Ssequence
                (Sset _t'85
                  (Efield
                    (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                      (Tstruct __1313 noattr)) _save_nblock tint))
                (Sifthenelse (Ebinop Oeq (Etempvar _t'84 tint)
                               (Ebinop Oadd (Etempvar _t'85 tint)
                                 (Econst_int (Int.repr 1) tint) tint) tint)
                  (Sreturn (Some (Ecast (Econst_int (Int.repr 0) tint)
                                   tuchar)))
                  Sskip)))
            (Ssequence
              (Ssequence
                (Sset _t'82
                  (Efield
                    (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                      (Tstruct __1313 noattr)) _nblock_used tint))
                (Ssequence
                  (Sset _t'83
                    (Efield
                      (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                        (Tstruct __1313 noattr)) _save_nblock tint))
                  (Sifthenelse (Ebinop Ogt (Etempvar _t'82 tint)
                                 (Ebinop Oadd (Etempvar _t'83 tint)
                                   (Econst_int (Int.repr 1) tint) tint) tint)
                    (Sreturn (Some (Ecast (Econst_int (Int.repr 1) tint)
                                     tuchar)))
                    Sskip)))
              (Ssequence
                (Sassign
                  (Efield
                    (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                      (Tstruct __1313 noattr)) _state_out_len tint)
                  (Econst_int (Int.repr 1) tint))
                (Ssequence
                  (Ssequence
                    (Sset _t'81
                      (Efield
                        (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                          (Tstruct __1313 noattr)) _k0 tint))
                    (Sassign
                      (Efield
                        (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                          (Tstruct __1313 noattr)) _state_out_ch tuchar)
                      (Etempvar _t'81 tint)))
                  (Ssequence
                    (Ssequence
                      (Sset _t'79
                        (Efield
                          (Ederef
                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                            (Tstruct __1313 noattr)) _tPos tuint))
                      (Ssequence
                        (Sset _t'80
                          (Efield
                            (Ederef
                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                              (Tstruct __1313 noattr)) _blockSize100k tint))
                        (Sifthenelse (Ebinop Oge (Etempvar _t'79 tuint)
                                       (Ebinop Omul
                                         (Ecast
                                           (Econst_int (Int.repr 100000) tint)
                                           tuint)
                                         (Ecast (Etempvar _t'80 tint) tuint)
                                         tuint) tint)
                          (Sreturn (Some (Ecast
                                           (Econst_int (Int.repr 1) tint)
                                           tuchar)))
                          Sskip)))
                    (Ssequence
                      (Ssequence
                        (Ssequence
                          (Sset _t'78
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                (Tstruct __1313 noattr)) _tPos tuint))
                          (Scall (Some _t'11)
                            (Evar _BZ2_indexIntoF (Tfunction
                                                    (tint :: (tptr tint) ::
                                                     nil) tint cc_default))
                            ((Etempvar _t'78 tuint) ::
                             (Efield
                               (Ederef
                                 (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                 (Tstruct __1313 noattr)) _cftab
                               (tarray tint 257)) :: nil)))
                        (Sset _k1 (Ecast (Etempvar _t'11 tint) tuchar)))
                      (Ssequence
                        (Ssequence
                          (Sset _t'71
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                (Tstruct __1313 noattr)) _ll16
                              (tptr tushort)))
                          (Ssequence
                            (Sset _t'72
                              (Efield
                                (Ederef
                                  (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                  (Tstruct __1313 noattr)) _tPos tuint))
                            (Ssequence
                              (Sset _t'73
                                (Ederef
                                  (Ebinop Oadd
                                    (Etempvar _t'71 (tptr tushort))
                                    (Etempvar _t'72 tuint) (tptr tushort))
                                  tushort))
                              (Ssequence
                                (Sset _t'74
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                      (Tstruct __1313 noattr)) _ll4
                                    (tptr tuchar)))
                                (Ssequence
                                  (Sset _t'75
                                    (Efield
                                      (Ederef
                                        (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                        (Tstruct __1313 noattr)) _tPos tuint))
                                  (Ssequence
                                    (Sset _t'76
                                      (Ederef
                                        (Ebinop Oadd
                                          (Etempvar _t'74 (tptr tuchar))
                                          (Ebinop Oshr (Etempvar _t'75 tuint)
                                            (Econst_int (Int.repr 1) tint)
                                            tuint) (tptr tuchar)) tuchar))
                                    (Ssequence
                                      (Sset _t'77
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                            (Tstruct __1313 noattr)) _tPos
                                          tuint))
                                      (Sassign
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                            (Tstruct __1313 noattr)) _tPos
                                          tuint)
                                        (Ebinop Oor
                                          (Ecast (Etempvar _t'73 tushort)
                                            tuint)
                                          (Ebinop Oshl
                                            (Ebinop Oand
                                              (Ebinop Oshr
                                                (Ecast
                                                  (Etempvar _t'76 tuchar)
                                                  tuint)
                                                (Ebinop Oand
                                                  (Ebinop Oshl
                                                    (Etempvar _t'77 tuint)
                                                    (Econst_int (Int.repr 2) tint)
                                                    tuint)
                                                  (Econst_int (Int.repr 4) tint)
                                                  tuint) tuint)
                                              (Econst_int (Int.repr 15) tint)
                                              tuint)
                                            (Econst_int (Int.repr 16) tint)
                                            tuint) tuint)))))))))
                        (Ssequence
                          (Ssequence
                            (Sset _t'70
                              (Efield
                                (Ederef
                                  (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                  (Tstruct __1313 noattr)) _nblock_used tint))
                            (Sassign
                              (Efield
                                (Ederef
                                  (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                  (Tstruct __1313 noattr)) _nblock_used tint)
                              (Ebinop Oadd (Etempvar _t'70 tint)
                                (Econst_int (Int.repr 1) tint) tint)))
                          (Ssequence
                            (Ssequence
                              (Sset _t'68
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                    (Tstruct __1313 noattr)) _nblock_used
                                  tint))
                              (Ssequence
                                (Sset _t'69
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                      (Tstruct __1313 noattr)) _save_nblock
                                    tint))
                                (Sifthenelse (Ebinop Oeq
                                               (Etempvar _t'68 tint)
                                               (Ebinop Oadd
                                                 (Etempvar _t'69 tint)
                                                 (Econst_int (Int.repr 1) tint)
                                                 tint) tint)
                                  Scontinue
                                  Sskip)))
                            (Ssequence
                              (Ssequence
                                (Sset _t'67
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                      (Tstruct __1313 noattr)) _k0 tint))
                                (Sifthenelse (Ebinop One
                                               (Etempvar _k1 tuchar)
                                               (Etempvar _t'67 tint) tint)
                                  (Ssequence
                                    (Sassign
                                      (Efield
                                        (Ederef
                                          (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                          (Tstruct __1313 noattr)) _k0 tint)
                                      (Etempvar _k1 tuchar))
                                    Scontinue)
                                  Sskip))
                              (Ssequence
                                (Sassign
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                      (Tstruct __1313 noattr)) _state_out_len
                                    tint) (Econst_int (Int.repr 2) tint))
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'65
                                      (Efield
                                        (Ederef
                                          (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                          (Tstruct __1313 noattr)) _tPos
                                        tuint))
                                    (Ssequence
                                      (Sset _t'66
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                            (Tstruct __1313 noattr))
                                          _blockSize100k tint))
                                      (Sifthenelse (Ebinop Oge
                                                     (Etempvar _t'65 tuint)
                                                     (Ebinop Omul
                                                       (Ecast
                                                         (Econst_int (Int.repr 100000) tint)
                                                         tuint)
                                                       (Ecast
                                                         (Etempvar _t'66 tint)
                                                         tuint) tuint) tint)
                                        (Sreturn (Some (Ecast
                                                         (Econst_int (Int.repr 1) tint)
                                                         tuchar)))
                                        Sskip)))
                                  (Ssequence
                                    (Ssequence
                                      (Ssequence
                                        (Sset _t'64
                                          (Efield
                                            (Ederef
                                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                              (Tstruct __1313 noattr)) _tPos
                                            tuint))
                                        (Scall (Some _t'12)
                                          (Evar _BZ2_indexIntoF (Tfunction
                                                                  (tint ::
                                                                   (tptr tint) ::
                                                                   nil) tint
                                                                  cc_default))
                                          ((Etempvar _t'64 tuint) ::
                                           (Efield
                                             (Ederef
                                               (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                               (Tstruct __1313 noattr))
                                             _cftab (tarray tint 257)) ::
                                           nil)))
                                      (Sset _k1
                                        (Ecast (Etempvar _t'12 tint) tuchar)))
                                    (Ssequence
                                      (Ssequence
                                        (Sset _t'57
                                          (Efield
                                            (Ederef
                                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                              (Tstruct __1313 noattr)) _ll16
                                            (tptr tushort)))
                                        (Ssequence
                                          (Sset _t'58
                                            (Efield
                                              (Ederef
                                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                (Tstruct __1313 noattr))
                                              _tPos tuint))
                                          (Ssequence
                                            (Sset _t'59
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Etempvar _t'57 (tptr tushort))
                                                  (Etempvar _t'58 tuint)
                                                  (tptr tushort)) tushort))
                                            (Ssequence
                                              (Sset _t'60
                                                (Efield
                                                  (Ederef
                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                    (Tstruct __1313 noattr))
                                                  _ll4 (tptr tuchar)))
                                              (Ssequence
                                                (Sset _t'61
                                                  (Efield
                                                    (Ederef
                                                      (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                      (Tstruct __1313 noattr))
                                                    _tPos tuint))
                                                (Ssequence
                                                  (Sset _t'62
                                                    (Ederef
                                                      (Ebinop Oadd
                                                        (Etempvar _t'60 (tptr tuchar))
                                                        (Ebinop Oshr
                                                          (Etempvar _t'61 tuint)
                                                          (Econst_int (Int.repr 1) tint)
                                                          tuint)
                                                        (tptr tuchar))
                                                      tuchar))
                                                  (Ssequence
                                                    (Sset _t'63
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                          (Tstruct __1313 noattr))
                                                        _tPos tuint))
                                                    (Sassign
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                          (Tstruct __1313 noattr))
                                                        _tPos tuint)
                                                      (Ebinop Oor
                                                        (Ecast
                                                          (Etempvar _t'59 tushort)
                                                          tuint)
                                                        (Ebinop Oshl
                                                          (Ebinop Oand
                                                            (Ebinop Oshr
                                                              (Ecast
                                                                (Etempvar _t'62 tuchar)
                                                                tuint)
                                                              (Ebinop Oand
                                                                (Ebinop Oshl
                                                                  (Etempvar _t'63 tuint)
                                                                  (Econst_int (Int.repr 2) tint)
                                                                  tuint)
                                                                (Econst_int (Int.repr 4) tint)
                                                                tuint) tuint)
                                                            (Econst_int (Int.repr 15) tint)
                                                            tuint)
                                                          (Econst_int (Int.repr 16) tint)
                                                          tuint) tuint)))))))))
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'56
                                            (Efield
                                              (Ederef
                                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                (Tstruct __1313 noattr))
                                              _nblock_used tint))
                                          (Sassign
                                            (Efield
                                              (Ederef
                                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                (Tstruct __1313 noattr))
                                              _nblock_used tint)
                                            (Ebinop Oadd
                                              (Etempvar _t'56 tint)
                                              (Econst_int (Int.repr 1) tint)
                                              tint)))
                                        (Ssequence
                                          (Ssequence
                                            (Sset _t'54
                                              (Efield
                                                (Ederef
                                                  (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                  (Tstruct __1313 noattr))
                                                _nblock_used tint))
                                            (Ssequence
                                              (Sset _t'55
                                                (Efield
                                                  (Ederef
                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                    (Tstruct __1313 noattr))
                                                  _save_nblock tint))
                                              (Sifthenelse (Ebinop Oeq
                                                             (Etempvar _t'54 tint)
                                                             (Ebinop Oadd
                                                               (Etempvar _t'55 tint)
                                                               (Econst_int (Int.repr 1) tint)
                                                               tint) tint)
                                                Scontinue
                                                Sskip)))
                                          (Ssequence
                                            (Ssequence
                                              (Sset _t'53
                                                (Efield
                                                  (Ederef
                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                    (Tstruct __1313 noattr))
                                                  _k0 tint))
                                              (Sifthenelse (Ebinop One
                                                             (Etempvar _k1 tuchar)
                                                             (Etempvar _t'53 tint)
                                                             tint)
                                                (Ssequence
                                                  (Sassign
                                                    (Efield
                                                      (Ederef
                                                        (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                        (Tstruct __1313 noattr))
                                                      _k0 tint)
                                                    (Etempvar _k1 tuchar))
                                                  Scontinue)
                                                Sskip))
                                            (Ssequence
                                              (Sassign
                                                (Efield
                                                  (Ederef
                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                    (Tstruct __1313 noattr))
                                                  _state_out_len tint)
                                                (Econst_int (Int.repr 3) tint))
                                              (Ssequence
                                                (Ssequence
                                                  (Sset _t'51
                                                    (Efield
                                                      (Ederef
                                                        (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                        (Tstruct __1313 noattr))
                                                      _tPos tuint))
                                                  (Ssequence
                                                    (Sset _t'52
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                          (Tstruct __1313 noattr))
                                                        _blockSize100k tint))
                                                    (Sifthenelse (Ebinop Oge
                                                                   (Etempvar _t'51 tuint)
                                                                   (Ebinop Omul
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 100000) tint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Etempvar _t'52 tint)
                                                                    tuint)
                                                                    tuint)
                                                                   tint)
                                                      (Sreturn (Some 
                                                        (Ecast
                                                          (Econst_int (Int.repr 1) tint)
                                                          tuchar)))
                                                      Sskip)))
                                                (Ssequence
                                                  (Ssequence
                                                    (Ssequence
                                                      (Sset _t'50
                                                        (Efield
                                                          (Ederef
                                                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                            (Tstruct __1313 noattr))
                                                          _tPos tuint))
                                                      (Scall (Some _t'13)
                                                        (Evar _BZ2_indexIntoF 
                                                        (Tfunction
                                                          (tint ::
                                                           (tptr tint) ::
                                                           nil) tint
                                                          cc_default))
                                                        ((Etempvar _t'50 tuint) ::
                                                         (Efield
                                                           (Ederef
                                                             (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                             (Tstruct __1313 noattr))
                                                           _cftab
                                                           (tarray tint 257)) ::
                                                         nil)))
                                                    (Sset _k1
                                                      (Ecast
                                                        (Etempvar _t'13 tint)
                                                        tuchar)))
                                                  (Ssequence
                                                    (Ssequence
                                                      (Sset _t'43
                                                        (Efield
                                                          (Ederef
                                                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                            (Tstruct __1313 noattr))
                                                          _ll16
                                                          (tptr tushort)))
                                                      (Ssequence
                                                        (Sset _t'44
                                                          (Efield
                                                            (Ederef
                                                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                              (Tstruct __1313 noattr))
                                                            _tPos tuint))
                                                        (Ssequence
                                                          (Sset _t'45
                                                            (Ederef
                                                              (Ebinop Oadd
                                                                (Etempvar _t'43 (tptr tushort))
                                                                (Etempvar _t'44 tuint)
                                                                (tptr tushort))
                                                              tushort))
                                                          (Ssequence
                                                            (Sset _t'46
                                                              (Efield
                                                                (Ederef
                                                                  (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                  (Tstruct __1313 noattr))
                                                                _ll4
                                                                (tptr tuchar)))
                                                            (Ssequence
                                                              (Sset _t'47
                                                                (Efield
                                                                  (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                  _tPos
                                                                  tuint))
                                                              (Ssequence
                                                                (Sset _t'48
                                                                  (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'46 (tptr tuchar))
                                                                    (Ebinop Oshr
                                                                    (Etempvar _t'47 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                (Ssequence
                                                                  (Sset _t'49
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                  (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint)
                                                                    (Ebinop Oor
                                                                    (Ecast
                                                                    (Etempvar _t'45 tushort)
                                                                    tuint)
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ebinop Oshr
                                                                    (Ecast
                                                                    (Etempvar _t'48 tuchar)
                                                                    tuint)
                                                                    (Ebinop Oand
                                                                    (Ebinop Oshl
                                                                    (Etempvar _t'49 tuint)
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 15) tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 16) tint)
                                                                    tuint)
                                                                    tuint)))))))))
                                                    (Ssequence
                                                      (Ssequence
                                                        (Sset _t'42
                                                          (Efield
                                                            (Ederef
                                                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                              (Tstruct __1313 noattr))
                                                            _nblock_used
                                                            tint))
                                                        (Sassign
                                                          (Efield
                                                            (Ederef
                                                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                              (Tstruct __1313 noattr))
                                                            _nblock_used
                                                            tint)
                                                          (Ebinop Oadd
                                                            (Etempvar _t'42 tint)
                                                            (Econst_int (Int.repr 1) tint)
                                                            tint)))
                                                      (Ssequence
                                                        (Ssequence
                                                          (Sset _t'40
                                                            (Efield
                                                              (Ederef
                                                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                (Tstruct __1313 noattr))
                                                              _nblock_used
                                                              tint))
                                                          (Ssequence
                                                            (Sset _t'41
                                                              (Efield
                                                                (Ederef
                                                                  (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                  (Tstruct __1313 noattr))
                                                                _save_nblock
                                                                tint))
                                                            (Sifthenelse 
                                                              (Ebinop Oeq
                                                                (Etempvar _t'40 tint)
                                                                (Ebinop Oadd
                                                                  (Etempvar _t'41 tint)
                                                                  (Econst_int (Int.repr 1) tint)
                                                                  tint) tint)
                                                              Scontinue
                                                              Sskip)))
                                                        (Ssequence
                                                          (Ssequence
                                                            (Sset _t'39
                                                              (Efield
                                                                (Ederef
                                                                  (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                  (Tstruct __1313 noattr))
                                                                _k0 tint))
                                                            (Sifthenelse 
                                                              (Ebinop One
                                                                (Etempvar _k1 tuchar)
                                                                (Etempvar _t'39 tint)
                                                                tint)
                                                              (Ssequence
                                                                (Sassign
                                                                  (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _k0 tint)
                                                                  (Etempvar _k1 tuchar))
                                                                Scontinue)
                                                              Sskip))
                                                          (Ssequence
                                                            (Ssequence
                                                              (Sset _t'37
                                                                (Efield
                                                                  (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                  _tPos
                                                                  tuint))
                                                              (Ssequence
                                                                (Sset _t'38
                                                                  (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _blockSize100k
                                                                    tint))
                                                                (Sifthenelse 
                                                                  (Ebinop Oge
                                                                    (Etempvar _t'37 tuint)
                                                                    (Ebinop Omul
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 100000) tint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Etempvar _t'38 tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tint)
                                                                  (Sreturn (Some 
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuchar)))
                                                                  Sskip)))
                                                            (Ssequence
                                                              (Ssequence
                                                                (Ssequence
                                                                  (Sset _t'36
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                  (Scall (Some _t'14)
                                                                    (Evar _BZ2_indexIntoF 
                                                                    (Tfunction
                                                                    (tint ::
                                                                    (tptr tint) ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Etempvar _t'36 tuint) ::
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _cftab
                                                                    (tarray tint 257)) ::
                                                                    nil)))
                                                                (Sset _k1
                                                                  (Ecast
                                                                    (Etempvar _t'14 tint)
                                                                    tuchar)))
                                                              (Ssequence
                                                                (Ssequence
                                                                  (Sset _t'29
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _ll16
                                                                    (tptr tushort)))
                                                                  (Ssequence
                                                                    (Sset _t'30
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _t'31
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'29 (tptr tushort))
                                                                    (Etempvar _t'30 tuint)
                                                                    (tptr tushort))
                                                                    tushort))
                                                                    (Ssequence
                                                                    (Sset _t'32
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _ll4
                                                                    (tptr tuchar)))
                                                                    (Ssequence
                                                                    (Sset _t'33
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _t'34
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'32 (tptr tuchar))
                                                                    (Ebinop Oshr
                                                                    (Etempvar _t'33 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Ssequence
                                                                    (Sset _t'35
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint)
                                                                    (Ebinop Oor
                                                                    (Ecast
                                                                    (Etempvar _t'31 tushort)
                                                                    tuint)
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ebinop Oshr
                                                                    (Ecast
                                                                    (Etempvar _t'34 tuchar)
                                                                    tuint)
                                                                    (Ebinop Oand
                                                                    (Ebinop Oshl
                                                                    (Etempvar _t'35 tuint)
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 15) tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 16) tint)
                                                                    tuint)
                                                                    tuint)))))))))
                                                                (Ssequence
                                                                  (Ssequence
                                                                    (Sset _t'28
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _nblock_used
                                                                    tint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _nblock_used
                                                                    tint)
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'28 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)))
                                                                  (Ssequence
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _state_out_len
                                                                    tint)
                                                                    (Ebinop Oadd
                                                                    (Ecast
                                                                    (Etempvar _k1 tuchar)
                                                                    tint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tint))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'26
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _t'27
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _blockSize100k
                                                                    tint))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oge
                                                                    (Etempvar _t'26 tuint)
                                                                    (Ebinop Omul
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 100000) tint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Etempvar _t'27 tint)
                                                                    tuint)
                                                                    tuint)
                                                                    tint)
                                                                    (Sreturn (Some 
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuchar)))
                                                                    Sskip)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'25
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                    (Scall (Some _t'15)
                                                                    (Evar _BZ2_indexIntoF 
                                                                    (Tfunction
                                                                    (tint ::
                                                                    (tptr tint) ::
                                                                    nil) tint
                                                                    cc_default))
                                                                    ((Etempvar _t'25 tuint) ::
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _cftab
                                                                    (tarray tint 257)) ::
                                                                    nil)))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _k0 tint)
                                                                    (Etempvar _t'15 tint)))
                                                                    (Ssequence
                                                                    (Ssequence
                                                                    (Sset _t'18
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _ll16
                                                                    (tptr tushort)))
                                                                    (Ssequence
                                                                    (Sset _t'19
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _t'20
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'18 (tptr tushort))
                                                                    (Etempvar _t'19 tuint)
                                                                    (tptr tushort))
                                                                    tushort))
                                                                    (Ssequence
                                                                    (Sset _t'21
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _ll4
                                                                    (tptr tuchar)))
                                                                    (Ssequence
                                                                    (Sset _t'22
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                    (Ssequence
                                                                    (Sset _t'23
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'21 (tptr tuchar))
                                                                    (Ebinop Oshr
                                                                    (Etempvar _t'22 tuint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tuint)
                                                                    (tptr tuchar))
                                                                    tuchar))
                                                                    (Ssequence
                                                                    (Sset _t'24
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _tPos
                                                                    tuint)
                                                                    (Ebinop Oor
                                                                    (Ecast
                                                                    (Etempvar _t'20 tushort)
                                                                    tuint)
                                                                    (Ebinop Oshl
                                                                    (Ebinop Oand
                                                                    (Ebinop Oshr
                                                                    (Ecast
                                                                    (Etempvar _t'23 tuchar)
                                                                    tuint)
                                                                    (Ebinop Oand
                                                                    (Ebinop Oshl
                                                                    (Etempvar _t'24 tuint)
                                                                    (Econst_int (Int.repr 2) tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 4) tint)
                                                                    tuint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 15) tint)
                                                                    tuint)
                                                                    (Econst_int (Int.repr 16) tint)
                                                                    tuint)
                                                                    tuint)))))))))
                                                                    (Ssequence
                                                                    (Sset _t'17
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _nblock_used
                                                                    tint))
                                                                    (Sassign
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                                    (Tstruct __1313 noattr))
                                                                    _nblock_used
                                                                    tint)
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'17 tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)))))))))))))))))))))))))))))))))))))
      Sskip)))
|}.

Definition f_BZ2_bzDecompress := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_strm, (tptr (Tstruct __1173 noattr))) :: nil);
  fn_vars := nil;
  fn_temps := ((_corrupt, tuchar) :: (_s, (tptr (Tstruct __1313 noattr))) ::
               (_r, tint) :: (_t'4, tint) :: (_t'3, tint) ::
               (_t'2, tuchar) :: (_t'1, tuchar) ::
               (_t'32, (tptr (Tstruct __1173 noattr))) :: (_t'31, tint) ::
               (_t'30, tuchar) :: (_t'29, tint) :: (_t'28, tint) ::
               (_t'27, tint) :: (_t'26, tuint) :: (_t'25, tuint) ::
               (_t'24, tuint) ::
               (_t'23, (tptr (Tstruct __IO_FILE noattr))) :: (_t'22, tint) ::
               (_t'21, (tptr (Tstruct __IO_FILE noattr))) :: (_t'20, tint) ::
               (_t'19, tuint) :: (_t'18, tuint) :: (_t'17, tuint) ::
               (_t'16, tuint) :: (_t'15, tuint) :: (_t'14, tuint) ::
               (_t'13, tint) :: (_t'12, tuint) :: (_t'11, tuint) ::
               (_t'10, (tptr (Tstruct __IO_FILE noattr))) :: (_t'9, tint) ::
               (_t'8, tuint) :: (_t'7, tuint) :: (_t'6, tint) ::
               (_t'5, tint) :: nil);
  fn_body :=
(Ssequence
  (Sifthenelse (Ebinop Oeq (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                 (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
    (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 2) tint) tint)))
    Sskip)
  (Ssequence
    (Sset _s
      (Efield
        (Ederef (Etempvar _strm (tptr (Tstruct __1173 noattr)))
          (Tstruct __1173 noattr)) _state (tptr tvoid)))
    (Ssequence
      (Sifthenelse (Ebinop Oeq (Etempvar _s (tptr (Tstruct __1313 noattr)))
                     (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                     tint)
        (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 2) tint) tint)))
        Sskip)
      (Ssequence
        (Ssequence
          (Sset _t'32
            (Efield
              (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                (Tstruct __1313 noattr)) _strm
              (tptr (Tstruct __1173 noattr))))
          (Sifthenelse (Ebinop One
                         (Etempvar _t'32 (tptr (Tstruct __1173 noattr)))
                         (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                         tint)
            (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 2) tint) tint)))
            Sskip))
        (Ssequence
          (Sloop
            (Ssequence
              Sskip
              (Ssequence
                (Ssequence
                  (Sset _t'31
                    (Efield
                      (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                        (Tstruct __1313 noattr)) _state tint))
                  (Sifthenelse (Ebinop Oeq (Etempvar _t'31 tint)
                                 (Econst_int (Int.repr 1) tint) tint)
                    (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 1) tint)
                                     tint)))
                    Sskip))
                (Ssequence
                  (Ssequence
                    (Sset _t'13
                      (Efield
                        (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                          (Tstruct __1313 noattr)) _state tint))
                    (Sifthenelse (Ebinop Oeq (Etempvar _t'13 tint)
                                   (Econst_int (Int.repr 2) tint) tint)
                      (Ssequence
                        (Ssequence
                          (Sset _t'30
                            (Efield
                              (Ederef
                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                (Tstruct __1313 noattr)) _smallDecompress
                              tuchar))
                          (Sifthenelse (Etempvar _t'30 tuchar)
                            (Ssequence
                              (Scall (Some _t'1)
                                (Evar _unRLE_obuf_to_output_SMALL (Tfunction
                                                                    ((tptr (Tstruct __1313 noattr)) ::
                                                                    nil)
                                                                    tuchar
                                                                    cc_default))
                                ((Etempvar _s (tptr (Tstruct __1313 noattr))) ::
                                 nil))
                              (Sset _corrupt
                                (Ecast (Etempvar _t'1 tuchar) tuchar)))
                            (Ssequence
                              (Scall (Some _t'2)
                                (Evar _unRLE_obuf_to_output_FAST (Tfunction
                                                                   ((tptr (Tstruct __1313 noattr)) ::
                                                                    nil)
                                                                   tuchar
                                                                   cc_default))
                                ((Etempvar _s (tptr (Tstruct __1313 noattr))) ::
                                 nil))
                              (Sset _corrupt
                                (Ecast (Etempvar _t'2 tuchar) tuchar)))))
                        (Ssequence
                          (Sifthenelse (Etempvar _corrupt tuchar)
                            (Sreturn (Some (Eunop Oneg
                                             (Econst_int (Int.repr 4) tint)
                                             tint)))
                            Sskip)
                          (Ssequence
                            (Ssequence
                              (Sset _t'27
                                (Efield
                                  (Ederef
                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                    (Tstruct __1313 noattr)) _nblock_used
                                  tint))
                              (Ssequence
                                (Sset _t'28
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                      (Tstruct __1313 noattr)) _save_nblock
                                    tint))
                                (Sifthenelse (Ebinop Oeq
                                               (Etempvar _t'27 tint)
                                               (Ebinop Oadd
                                                 (Etempvar _t'28 tint)
                                                 (Econst_int (Int.repr 1) tint)
                                                 tint) tint)
                                  (Ssequence
                                    (Sset _t'29
                                      (Efield
                                        (Ederef
                                          (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                          (Tstruct __1313 noattr))
                                        _state_out_len tint))
                                    (Sset _t'3
                                      (Ecast
                                        (Ebinop Oeq (Etempvar _t'29 tint)
                                          (Econst_int (Int.repr 0) tint)
                                          tint) tbool)))
                                  (Sset _t'3 (Econst_int (Int.repr 0) tint)))))
                            (Sifthenelse (Etempvar _t'3 tint)
                              (Ssequence
                                (Ssequence
                                  (Sset _t'26
                                    (Efield
                                      (Ederef
                                        (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                        (Tstruct __1313 noattr))
                                      _calculatedBlockCRC tuint))
                                  (Sassign
                                    (Efield
                                      (Ederef
                                        (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                        (Tstruct __1313 noattr))
                                      _calculatedBlockCRC tuint)
                                    (Eunop Onotint (Etempvar _t'26 tuint)
                                      tuint)))
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'22
                                      (Efield
                                        (Ederef
                                          (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                          (Tstruct __1313 noattr)) _verbosity
                                        tint))
                                    (Sifthenelse (Ebinop Oge
                                                   (Etempvar _t'22 tint)
                                                   (Econst_int (Int.repr 3) tint)
                                                   tint)
                                      (Ssequence
                                        (Sset _t'23
                                          (Evar _stderr (tptr (Tstruct __IO_FILE noattr))))
                                        (Ssequence
                                          (Sset _t'24
                                            (Efield
                                              (Ederef
                                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                (Tstruct __1313 noattr))
                                              _storedBlockCRC tuint))
                                          (Ssequence
                                            (Sset _t'25
                                              (Efield
                                                (Ederef
                                                  (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                  (Tstruct __1313 noattr))
                                                _calculatedBlockCRC tuint))
                                            (Scall None
                                              (Evar _fprintf (Tfunction
                                                               ((tptr (Tstruct __IO_FILE noattr)) ::
                                                                (tptr tschar) ::
                                                                nil) tint
                                                               {|cc_vararg:=(Some 2); cc_unproto:=false; cc_structret:=false|}))
                                              ((Etempvar _t'23 (tptr (Tstruct __IO_FILE noattr))) ::
                                               (Evar ___stringlit_3 (tarray tschar 18)) ::
                                               (Etempvar _t'24 tuint) ::
                                               (Etempvar _t'25 tuint) :: nil)))))
                                      Sskip))
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'20
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                            (Tstruct __1313 noattr))
                                          _verbosity tint))
                                      (Sifthenelse (Ebinop Oge
                                                     (Etempvar _t'20 tint)
                                                     (Econst_int (Int.repr 2) tint)
                                                     tint)
                                        (Ssequence
                                          (Sset _t'21
                                            (Evar _stderr (tptr (Tstruct __IO_FILE noattr))))
                                          (Scall None
                                            (Evar _fprintf (Tfunction
                                                             ((tptr (Tstruct __IO_FILE noattr)) ::
                                                              (tptr tschar) ::
                                                              nil) tint
                                                             {|cc_vararg:=(Some 2); cc_unproto:=false; cc_structret:=false|}))
                                            ((Etempvar _t'21 (tptr (Tstruct __IO_FILE noattr))) ::
                                             (Evar ___stringlit_4 (tarray tschar 2)) ::
                                             nil)))
                                        Sskip))
                                    (Ssequence
                                      (Ssequence
                                        (Sset _t'18
                                          (Efield
                                            (Ederef
                                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                              (Tstruct __1313 noattr))
                                            _calculatedBlockCRC tuint))
                                        (Ssequence
                                          (Sset _t'19
                                            (Efield
                                              (Ederef
                                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                (Tstruct __1313 noattr))
                                              _storedBlockCRC tuint))
                                          (Sifthenelse (Ebinop One
                                                         (Etempvar _t'18 tuint)
                                                         (Etempvar _t'19 tuint)
                                                         tint)
                                            (Sreturn (Some (Eunop Oneg
                                                             (Econst_int (Int.repr 4) tint)
                                                             tint)))
                                            Sskip)))
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'16
                                            (Efield
                                              (Ederef
                                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                (Tstruct __1313 noattr))
                                              _calculatedCombinedCRC tuint))
                                          (Ssequence
                                            (Sset _t'17
                                              (Efield
                                                (Ederef
                                                  (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                  (Tstruct __1313 noattr))
                                                _calculatedCombinedCRC tuint))
                                            (Sassign
                                              (Efield
                                                (Ederef
                                                  (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                  (Tstruct __1313 noattr))
                                                _calculatedCombinedCRC tuint)
                                              (Ebinop Oor
                                                (Ebinop Oshl
                                                  (Etempvar _t'16 tuint)
                                                  (Econst_int (Int.repr 1) tint)
                                                  tuint)
                                                (Ebinop Oshr
                                                  (Etempvar _t'17 tuint)
                                                  (Econst_int (Int.repr 31) tint)
                                                  tuint) tuint))))
                                        (Ssequence
                                          (Ssequence
                                            (Sset _t'14
                                              (Efield
                                                (Ederef
                                                  (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                  (Tstruct __1313 noattr))
                                                _calculatedCombinedCRC tuint))
                                            (Ssequence
                                              (Sset _t'15
                                                (Efield
                                                  (Ederef
                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                    (Tstruct __1313 noattr))
                                                  _calculatedBlockCRC tuint))
                                              (Sassign
                                                (Efield
                                                  (Ederef
                                                    (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                    (Tstruct __1313 noattr))
                                                  _calculatedCombinedCRC
                                                  tuint)
                                                (Ebinop Oxor
                                                  (Etempvar _t'14 tuint)
                                                  (Etempvar _t'15 tuint)
                                                  tuint))))
                                          (Sassign
                                            (Efield
                                              (Ederef
                                                (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                                (Tstruct __1313 noattr))
                                              _state tint)
                                            (Econst_int (Int.repr 14) tint))))))))
                              (Sreturn (Some (Econst_int (Int.repr 0) tint)))))))
                      Sskip))
                  (Ssequence
                    (Sset _t'5
                      (Efield
                        (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                          (Tstruct __1313 noattr)) _state tint))
                    (Sifthenelse (Ebinop Oge (Etempvar _t'5 tint)
                                   (Econst_int (Int.repr 10) tint) tint)
                      (Ssequence
                        (Ssequence
                          (Scall (Some _t'4)
                            (Evar _BZ2_decompress (Tfunction
                                                    ((tptr (Tstruct __1313 noattr)) ::
                                                     nil) tint cc_default))
                            ((Etempvar _s (tptr (Tstruct __1313 noattr))) ::
                             nil))
                          (Sset _r (Etempvar _t'4 tint)))
                        (Ssequence
                          (Sifthenelse (Ebinop Oeq (Etempvar _r tint)
                                         (Econst_int (Int.repr 4) tint) tint)
                            (Ssequence
                              (Ssequence
                                (Sset _t'9
                                  (Efield
                                    (Ederef
                                      (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                      (Tstruct __1313 noattr)) _verbosity
                                    tint))
                                (Sifthenelse (Ebinop Oge (Etempvar _t'9 tint)
                                               (Econst_int (Int.repr 3) tint)
                                               tint)
                                  (Ssequence
                                    (Sset _t'10
                                      (Evar _stderr (tptr (Tstruct __IO_FILE noattr))))
                                    (Ssequence
                                      (Sset _t'11
                                        (Efield
                                          (Ederef
                                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                            (Tstruct __1313 noattr))
                                          _storedCombinedCRC tuint))
                                      (Ssequence
                                        (Sset _t'12
                                          (Efield
                                            (Ederef
                                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                              (Tstruct __1313 noattr))
                                            _calculatedCombinedCRC tuint))
                                        (Scall None
                                          (Evar _fprintf (Tfunction
                                                           ((tptr (Tstruct __IO_FILE noattr)) ::
                                                            (tptr tschar) ::
                                                            nil) tint
                                                           {|cc_vararg:=(Some 2); cc_unproto:=false; cc_structret:=false|}))
                                          ((Etempvar _t'10 (tptr (Tstruct __IO_FILE noattr))) ::
                                           (Evar ___stringlit_5 (tarray tschar 55)) ::
                                           (Etempvar _t'11 tuint) ::
                                           (Etempvar _t'12 tuint) :: nil)))))
                                  Sskip))
                              (Ssequence
                                (Ssequence
                                  (Sset _t'7
                                    (Efield
                                      (Ederef
                                        (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                        (Tstruct __1313 noattr))
                                      _calculatedCombinedCRC tuint))
                                  (Ssequence
                                    (Sset _t'8
                                      (Efield
                                        (Ederef
                                          (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                          (Tstruct __1313 noattr))
                                        _storedCombinedCRC tuint))
                                    (Sifthenelse (Ebinop One
                                                   (Etempvar _t'7 tuint)
                                                   (Etempvar _t'8 tuint)
                                                   tint)
                                      (Sreturn (Some (Eunop Oneg
                                                       (Econst_int (Int.repr 4) tint)
                                                       tint)))
                                      Sskip)))
                                (Sreturn (Some (Etempvar _r tint)))))
                            Sskip)
                          (Ssequence
                            (Sset _t'6
                              (Efield
                                (Ederef
                                  (Etempvar _s (tptr (Tstruct __1313 noattr)))
                                  (Tstruct __1313 noattr)) _state tint))
                            (Sifthenelse (Ebinop One (Etempvar _t'6 tint)
                                           (Econst_int (Int.repr 2) tint)
                                           tint)
                              (Sreturn (Some (Etempvar _r tint)))
                              Sskip))))
                      Sskip)))))
            Sskip)
          (Ssequence
            (Sifthenelse (Eunop Onotbool (Econst_int (Int.repr 0) tint) tint)
              (Scall None
                (Evar _BZ2_bz__AssertH__fail (Tfunction (tint :: nil) tvoid
                                               cc_default))
                ((Econst_int (Int.repr 6001) tint) :: nil))
              Sskip)
            (Sreturn (Some (Econst_int (Int.repr 0) tint)))))))))
|}.

Definition f_BZ2_bzDecompressEnd := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_strm, (tptr (Tstruct __1173 noattr))) :: nil);
  fn_vars := nil;
  fn_temps := ((_s, (tptr (Tstruct __1313 noattr))) ::
               (_t'16, (tptr (Tstruct __1173 noattr))) ::
               (_t'15, (tptr tuint)) :: (_t'14, (tptr tvoid)) ::
               (_t'13,
                (tptr (Tfunction ((tptr tvoid) :: (tptr tvoid) :: nil) tvoid
                        cc_default))) :: (_t'12, (tptr tuint)) ::
               (_t'11, (tptr tushort)) :: (_t'10, (tptr tvoid)) ::
               (_t'9,
                (tptr (Tfunction ((tptr tvoid) :: (tptr tvoid) :: nil) tvoid
                        cc_default))) :: (_t'8, (tptr tushort)) ::
               (_t'7, (tptr tuchar)) :: (_t'6, (tptr tvoid)) ::
               (_t'5,
                (tptr (Tfunction ((tptr tvoid) :: (tptr tvoid) :: nil) tvoid
                        cc_default))) :: (_t'4, (tptr tuchar)) ::
               (_t'3, (tptr tvoid)) :: (_t'2, (tptr tvoid)) ::
               (_t'1,
                (tptr (Tfunction ((tptr tvoid) :: (tptr tvoid) :: nil) tvoid
                        cc_default))) :: nil);
  fn_body :=
(Ssequence
  (Sifthenelse (Ebinop Oeq (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                 (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
    (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 2) tint) tint)))
    Sskip)
  (Ssequence
    (Sset _s
      (Efield
        (Ederef (Etempvar _strm (tptr (Tstruct __1173 noattr)))
          (Tstruct __1173 noattr)) _state (tptr tvoid)))
    (Ssequence
      (Sifthenelse (Ebinop Oeq (Etempvar _s (tptr (Tstruct __1313 noattr)))
                     (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                     tint)
        (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 2) tint) tint)))
        Sskip)
      (Ssequence
        (Ssequence
          (Sset _t'16
            (Efield
              (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                (Tstruct __1313 noattr)) _strm
              (tptr (Tstruct __1173 noattr))))
          (Sifthenelse (Ebinop One
                         (Etempvar _t'16 (tptr (Tstruct __1173 noattr)))
                         (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                         tint)
            (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 2) tint) tint)))
            Sskip))
        (Ssequence
          (Ssequence
            (Sset _t'12
              (Efield
                (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                  (Tstruct __1313 noattr)) _tt (tptr tuint)))
            (Sifthenelse (Ebinop One (Etempvar _t'12 (tptr tuint))
                           (Ecast (Econst_int (Int.repr 0) tint)
                             (tptr tvoid)) tint)
              (Ssequence
                (Sset _t'13
                  (Efield
                    (Ederef (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                      (Tstruct __1173 noattr)) _bzfree
                    (tptr (Tfunction ((tptr tvoid) :: (tptr tvoid) :: nil)
                            tvoid cc_default))))
                (Ssequence
                  (Sset _t'14
                    (Efield
                      (Ederef (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                        (Tstruct __1173 noattr)) _opaque (tptr tvoid)))
                  (Ssequence
                    (Sset _t'15
                      (Efield
                        (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                          (Tstruct __1313 noattr)) _tt (tptr tuint)))
                    (Scall None
                      (Etempvar _t'13 (tptr (Tfunction
                                              ((tptr tvoid) ::
                                               (tptr tvoid) :: nil) tvoid
                                              cc_default)))
                      ((Etempvar _t'14 (tptr tvoid)) ::
                       (Etempvar _t'15 (tptr tuint)) :: nil)))))
              Sskip))
          (Ssequence
            (Ssequence
              (Sset _t'8
                (Efield
                  (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                    (Tstruct __1313 noattr)) _ll16 (tptr tushort)))
              (Sifthenelse (Ebinop One (Etempvar _t'8 (tptr tushort))
                             (Ecast (Econst_int (Int.repr 0) tint)
                               (tptr tvoid)) tint)
                (Ssequence
                  (Sset _t'9
                    (Efield
                      (Ederef (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                        (Tstruct __1173 noattr)) _bzfree
                      (tptr (Tfunction ((tptr tvoid) :: (tptr tvoid) :: nil)
                              tvoid cc_default))))
                  (Ssequence
                    (Sset _t'10
                      (Efield
                        (Ederef
                          (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                          (Tstruct __1173 noattr)) _opaque (tptr tvoid)))
                    (Ssequence
                      (Sset _t'11
                        (Efield
                          (Ederef
                            (Etempvar _s (tptr (Tstruct __1313 noattr)))
                            (Tstruct __1313 noattr)) _ll16 (tptr tushort)))
                      (Scall None
                        (Etempvar _t'9 (tptr (Tfunction
                                               ((tptr tvoid) ::
                                                (tptr tvoid) :: nil) tvoid
                                               cc_default)))
                        ((Etempvar _t'10 (tptr tvoid)) ::
                         (Etempvar _t'11 (tptr tushort)) :: nil)))))
                Sskip))
            (Ssequence
              (Ssequence
                (Sset _t'4
                  (Efield
                    (Ederef (Etempvar _s (tptr (Tstruct __1313 noattr)))
                      (Tstruct __1313 noattr)) _ll4 (tptr tuchar)))
                (Sifthenelse (Ebinop One (Etempvar _t'4 (tptr tuchar))
                               (Ecast (Econst_int (Int.repr 0) tint)
                                 (tptr tvoid)) tint)
                  (Ssequence
                    (Sset _t'5
                      (Efield
                        (Ederef
                          (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                          (Tstruct __1173 noattr)) _bzfree
                        (tptr (Tfunction
                                ((tptr tvoid) :: (tptr tvoid) :: nil) tvoid
                                cc_default))))
                    (Ssequence
                      (Sset _t'6
                        (Efield
                          (Ederef
                            (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                            (Tstruct __1173 noattr)) _opaque (tptr tvoid)))
                      (Ssequence
                        (Sset _t'7
                          (Efield
                            (Ederef
                              (Etempvar _s (tptr (Tstruct __1313 noattr)))
                              (Tstruct __1313 noattr)) _ll4 (tptr tuchar)))
                        (Scall None
                          (Etempvar _t'5 (tptr (Tfunction
                                                 ((tptr tvoid) ::
                                                  (tptr tvoid) :: nil) tvoid
                                                 cc_default)))
                          ((Etempvar _t'6 (tptr tvoid)) ::
                           (Etempvar _t'7 (tptr tuchar)) :: nil)))))
                  Sskip))
              (Ssequence
                (Ssequence
                  (Sset _t'1
                    (Efield
                      (Ederef (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                        (Tstruct __1173 noattr)) _bzfree
                      (tptr (Tfunction ((tptr tvoid) :: (tptr tvoid) :: nil)
                              tvoid cc_default))))
                  (Ssequence
                    (Sset _t'2
                      (Efield
                        (Ederef
                          (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                          (Tstruct __1173 noattr)) _opaque (tptr tvoid)))
                    (Ssequence
                      (Sset _t'3
                        (Efield
                          (Ederef
                            (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                            (Tstruct __1173 noattr)) _state (tptr tvoid)))
                      (Scall None
                        (Etempvar _t'1 (tptr (Tfunction
                                               ((tptr tvoid) ::
                                                (tptr tvoid) :: nil) tvoid
                                               cc_default)))
                        ((Etempvar _t'2 (tptr tvoid)) ::
                         (Etempvar _t'3 (tptr tvoid)) :: nil)))))
                (Ssequence
                  (Sassign
                    (Efield
                      (Ederef (Etempvar _strm (tptr (Tstruct __1173 noattr)))
                        (Tstruct __1173 noattr)) _state (tptr tvoid))
                    (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
                  (Sreturn (Some (Econst_int (Int.repr 0) tint))))))))))))
|}.

Definition f_myfeof := {|
  fn_return := tuchar;
  fn_callconv := cc_default;
  fn_params := ((_f, (tptr (Tstruct __IO_FILE noattr))) :: nil);
  fn_vars := nil;
  fn_temps := ((_c, tint) :: (_t'1, tint) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Scall (Some _t'1)
      (Evar _fgetc (Tfunction ((tptr (Tstruct __IO_FILE noattr)) :: nil) tint
                     cc_default))
      ((Etempvar _f (tptr (Tstruct __IO_FILE noattr))) :: nil))
    (Sset _c (Etempvar _t'1 tint)))
  (Ssequence
    (Sifthenelse (Ebinop Oeq (Etempvar _c tint)
                   (Eunop Oneg (Econst_int (Int.repr 1) tint) tint) tint)
      (Sreturn (Some (Ecast (Econst_int (Int.repr 1) tint) tuchar)))
      Sskip)
    (Ssequence
      (Scall None
        (Evar _ungetc (Tfunction
                        (tint :: (tptr (Tstruct __IO_FILE noattr)) :: nil)
                        tint cc_default))
        ((Etempvar _c tint) ::
         (Etempvar _f (tptr (Tstruct __IO_FILE noattr))) :: nil))
      (Sreturn (Some (Ecast (Econst_int (Int.repr 0) tint) tuchar))))))
|}.

Definition f_BZ2_bzWriteOpen := {|
  fn_return := (tptr tvoid);
  fn_callconv := cc_default;
  fn_params := ((_bzerror, (tptr tint)) ::
                (_f, (tptr (Tstruct __IO_FILE noattr))) ::
                (_blockSize100k, tint) :: (_verbosity, tint) ::
                (_workFactor, tint) :: nil);
  fn_vars := nil;
  fn_temps := ((_ret, tint) :: (_bzf, (tptr (Tstruct __1442 noattr))) ::
               (_t'6, tint) :: (_t'5, (tptr tvoid)) :: (_t'4, tint) ::
               (_t'3, tint) :: (_t'2, tint) :: (_t'1, tint) :: nil);
  fn_body :=
(Ssequence
  (Sset _bzf (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
  (Ssequence
    (Ssequence
      (Sifthenelse (Ebinop One (Etempvar _bzerror (tptr tint))
                     (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                     tint)
        (Sassign (Ederef (Etempvar _bzerror (tptr tint)) tint)
          (Econst_int (Int.repr 0) tint))
        Sskip)
      (Sifthenelse (Ebinop One (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                     (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                     tint)
        (Sassign
          (Efield
            (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
              (Tstruct __1442 noattr)) _lastErr tint)
          (Econst_int (Int.repr 0) tint))
        Sskip))
    (Ssequence
      (Ssequence
        (Ssequence
          (Ssequence
            (Sifthenelse (Ebinop Oeq
                           (Etempvar _f (tptr (Tstruct __IO_FILE noattr)))
                           (Ecast (Econst_int (Int.repr 0) tint)
                             (tptr tvoid)) tint)
              (Sset _t'1 (Econst_int (Int.repr 1) tint))
              (Sifthenelse (Ebinop Olt (Etempvar _blockSize100k tint)
                             (Econst_int (Int.repr 1) tint) tint)
                (Sset _t'1 (Ecast (Econst_int (Int.repr 1) tint) tbool))
                (Ssequence
                  (Sset _t'1
                    (Ecast
                      (Ebinop Ogt (Etempvar _blockSize100k tint)
                        (Econst_int (Int.repr 9) tint) tint) tbool))
                  (Sset _t'1 (Ecast (Etempvar _t'1 tint) tbool)))))
            (Sifthenelse (Etempvar _t'1 tint)
              (Sset _t'2 (Econst_int (Int.repr 1) tint))
              (Sifthenelse (Ebinop Olt (Etempvar _workFactor tint)
                             (Econst_int (Int.repr 0) tint) tint)
                (Sset _t'2 (Ecast (Econst_int (Int.repr 1) tint) tbool))
                (Ssequence
                  (Sset _t'2
                    (Ecast
                      (Ebinop Ogt (Etempvar _workFactor tint)
                        (Econst_int (Int.repr 250) tint) tint) tbool))
                  (Sset _t'2 (Ecast (Etempvar _t'2 tint) tbool))))))
          (Sifthenelse (Etempvar _t'2 tint)
            (Sset _t'3 (Econst_int (Int.repr 1) tint))
            (Sifthenelse (Ebinop Olt (Etempvar _verbosity tint)
                           (Econst_int (Int.repr 0) tint) tint)
              (Sset _t'3 (Ecast (Econst_int (Int.repr 1) tint) tbool))
              (Ssequence
                (Sset _t'3
                  (Ecast
                    (Ebinop Ogt (Etempvar _verbosity tint)
                      (Econst_int (Int.repr 4) tint) tint) tbool))
                (Sset _t'3 (Ecast (Etempvar _t'3 tint) tbool))))))
        (Sifthenelse (Etempvar _t'3 tint)
          (Ssequence
            (Ssequence
              (Sifthenelse (Ebinop One (Etempvar _bzerror (tptr tint))
                             (Ecast (Econst_int (Int.repr 0) tint)
                               (tptr tvoid)) tint)
                (Sassign (Ederef (Etempvar _bzerror (tptr tint)) tint)
                  (Eunop Oneg (Econst_int (Int.repr 2) tint) tint))
                Sskip)
              (Sifthenelse (Ebinop One
                             (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                             (Ecast (Econst_int (Int.repr 0) tint)
                               (tptr tvoid)) tint)
                (Sassign
                  (Efield
                    (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                      (Tstruct __1442 noattr)) _lastErr tint)
                  (Eunop Oneg (Econst_int (Int.repr 2) tint) tint))
                Sskip))
            (Sreturn (Some (Ecast (Econst_int (Int.repr 0) tint)
                             (tptr tvoid)))))
          Sskip))
      (Ssequence
        (Ssequence
          (Scall (Some _t'4)
            (Evar _ferror (Tfunction
                            ((tptr (Tstruct __IO_FILE noattr)) :: nil) tint
                            cc_default))
            ((Etempvar _f (tptr (Tstruct __IO_FILE noattr))) :: nil))
          (Sifthenelse (Etempvar _t'4 tint)
            (Ssequence
              (Ssequence
                (Sifthenelse (Ebinop One (Etempvar _bzerror (tptr tint))
                               (Ecast (Econst_int (Int.repr 0) tint)
                                 (tptr tvoid)) tint)
                  (Sassign (Ederef (Etempvar _bzerror (tptr tint)) tint)
                    (Eunop Oneg (Econst_int (Int.repr 6) tint) tint))
                  Sskip)
                (Sifthenelse (Ebinop One
                               (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                               (Ecast (Econst_int (Int.repr 0) tint)
                                 (tptr tvoid)) tint)
                  (Sassign
                    (Efield
                      (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                        (Tstruct __1442 noattr)) _lastErr tint)
                    (Eunop Oneg (Econst_int (Int.repr 6) tint) tint))
                  Sskip))
              (Sreturn (Some (Ecast (Econst_int (Int.repr 0) tint)
                               (tptr tvoid)))))
            Sskip))
        (Ssequence
          (Ssequence
            (Scall (Some _t'5)
              (Evar _malloc (Tfunction (tulong :: nil) (tptr tvoid)
                              cc_default))
              ((Esizeof (Tstruct __1442 noattr) tulong) :: nil))
            (Sset _bzf (Etempvar _t'5 (tptr tvoid))))
          (Ssequence
            (Sifthenelse (Ebinop Oeq
                           (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                           (Ecast (Econst_int (Int.repr 0) tint)
                             (tptr tvoid)) tint)
              (Ssequence
                (Ssequence
                  (Sifthenelse (Ebinop One (Etempvar _bzerror (tptr tint))
                                 (Ecast (Econst_int (Int.repr 0) tint)
                                   (tptr tvoid)) tint)
                    (Sassign (Ederef (Etempvar _bzerror (tptr tint)) tint)
                      (Eunop Oneg (Econst_int (Int.repr 3) tint) tint))
                    Sskip)
                  (Sifthenelse (Ebinop One
                                 (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                 (Ecast (Econst_int (Int.repr 0) tint)
                                   (tptr tvoid)) tint)
                    (Sassign
                      (Efield
                        (Ederef
                          (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                          (Tstruct __1442 noattr)) _lastErr tint)
                      (Eunop Oneg (Econst_int (Int.repr 3) tint) tint))
                    Sskip))
                (Sreturn (Some (Ecast (Econst_int (Int.repr 0) tint)
                                 (tptr tvoid)))))
              Sskip)
            (Ssequence
              (Ssequence
                (Sifthenelse (Ebinop One (Etempvar _bzerror (tptr tint))
                               (Ecast (Econst_int (Int.repr 0) tint)
                                 (tptr tvoid)) tint)
                  (Sassign (Ederef (Etempvar _bzerror (tptr tint)) tint)
                    (Econst_int (Int.repr 0) tint))
                  Sskip)
                (Sifthenelse (Ebinop One
                               (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                               (Ecast (Econst_int (Int.repr 0) tint)
                                 (tptr tvoid)) tint)
                  (Sassign
                    (Efield
                      (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                        (Tstruct __1442 noattr)) _lastErr tint)
                    (Econst_int (Int.repr 0) tint))
                  Sskip))
              (Ssequence
                (Sassign
                  (Efield
                    (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                      (Tstruct __1442 noattr)) _initialisedOk tuchar)
                  (Ecast (Econst_int (Int.repr 0) tint) tuchar))
                (Ssequence
                  (Sassign
                    (Efield
                      (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                        (Tstruct __1442 noattr)) _bufN tint)
                    (Econst_int (Int.repr 0) tint))
                  (Ssequence
                    (Sassign
                      (Efield
                        (Ederef
                          (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                          (Tstruct __1442 noattr)) _handle
                        (tptr (Tstruct __IO_FILE noattr)))
                      (Etempvar _f (tptr (Tstruct __IO_FILE noattr))))
                    (Ssequence
                      (Sassign
                        (Efield
                          (Ederef
                            (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                            (Tstruct __1442 noattr)) _writing tuchar)
                        (Ecast (Econst_int (Int.repr 1) tint) tuchar))
                      (Ssequence
                        (Sassign
                          (Efield
                            (Efield
                              (Ederef
                                (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                (Tstruct __1442 noattr)) _strm
                              (Tstruct __1173 noattr)) _bzalloc
                            (tptr (Tfunction
                                    ((tptr tvoid) :: tint :: tint :: nil)
                                    (tptr tvoid) cc_default)))
                          (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
                        (Ssequence
                          (Sassign
                            (Efield
                              (Efield
                                (Ederef
                                  (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                  (Tstruct __1442 noattr)) _strm
                                (Tstruct __1173 noattr)) _bzfree
                              (tptr (Tfunction
                                      ((tptr tvoid) :: (tptr tvoid) :: nil)
                                      tvoid cc_default)))
                            (Ecast (Econst_int (Int.repr 0) tint)
                              (tptr tvoid)))
                          (Ssequence
                            (Sassign
                              (Efield
                                (Efield
                                  (Ederef
                                    (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                    (Tstruct __1442 noattr)) _strm
                                  (Tstruct __1173 noattr)) _opaque
                                (tptr tvoid))
                              (Ecast (Econst_int (Int.repr 0) tint)
                                (tptr tvoid)))
                            (Ssequence
                              (Sifthenelse (Ebinop Oeq
                                             (Etempvar _workFactor tint)
                                             (Econst_int (Int.repr 0) tint)
                                             tint)
                                (Sset _workFactor
                                  (Econst_int (Int.repr 30) tint))
                                Sskip)
                              (Ssequence
                                (Ssequence
                                  (Scall (Some _t'6)
                                    (Evar _BZ2_bzCompressInit (Tfunction
                                                                ((tptr (Tstruct __1173 noattr)) ::
                                                                 tint ::
                                                                 tint ::
                                                                 tint :: nil)
                                                                tint
                                                                cc_default))
                                    ((Eaddrof
                                       (Efield
                                         (Ederef
                                           (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                           (Tstruct __1442 noattr)) _strm
                                         (Tstruct __1173 noattr))
                                       (tptr (Tstruct __1173 noattr))) ::
                                     (Etempvar _blockSize100k tint) ::
                                     (Etempvar _verbosity tint) ::
                                     (Etempvar _workFactor tint) :: nil))
                                  (Sset _ret (Etempvar _t'6 tint)))
                                (Ssequence
                                  (Sifthenelse (Ebinop One
                                                 (Etempvar _ret tint)
                                                 (Econst_int (Int.repr 0) tint)
                                                 tint)
                                    (Ssequence
                                      (Ssequence
                                        (Sifthenelse (Ebinop One
                                                       (Etempvar _bzerror (tptr tint))
                                                       (Ecast
                                                         (Econst_int (Int.repr 0) tint)
                                                         (tptr tvoid)) tint)
                                          (Sassign
                                            (Ederef
                                              (Etempvar _bzerror (tptr tint))
                                              tint) (Etempvar _ret tint))
                                          Sskip)
                                        (Sifthenelse (Ebinop One
                                                       (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                                       (Ecast
                                                         (Econst_int (Int.repr 0) tint)
                                                         (tptr tvoid)) tint)
                                          (Sassign
                                            (Efield
                                              (Ederef
                                                (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                                (Tstruct __1442 noattr))
                                              _lastErr tint)
                                            (Etempvar _ret tint))
                                          Sskip))
                                      (Ssequence
                                        (Scall None
                                          (Evar _free (Tfunction
                                                        ((tptr tvoid) :: nil)
                                                        tvoid cc_default))
                                          ((Etempvar _bzf (tptr (Tstruct __1442 noattr))) ::
                                           nil))
                                        (Sreturn (Some (Ecast
                                                         (Econst_int (Int.repr 0) tint)
                                                         (tptr tvoid))))))
                                    Sskip)
                                  (Ssequence
                                    (Sassign
                                      (Efield
                                        (Efield
                                          (Ederef
                                            (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                            (Tstruct __1442 noattr)) _strm
                                          (Tstruct __1173 noattr)) _avail_in
                                        tuint)
                                      (Econst_int (Int.repr 0) tint))
                                    (Ssequence
                                      (Sassign
                                        (Efield
                                          (Ederef
                                            (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                            (Tstruct __1442 noattr))
                                          _initialisedOk tuchar)
                                        (Ecast (Econst_int (Int.repr 1) tint)
                                          tuchar))
                                      (Sreturn (Some (Etempvar _bzf (tptr (Tstruct __1442 noattr))))))))))))))))))))))))
|}.

Definition f_BZ2_bzWrite := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_bzerror, (tptr tint)) :: (_b, (tptr tvoid)) ::
                (_buf, (tptr tvoid)) :: (_len, tint) :: nil);
  fn_vars := nil;
  fn_temps := ((_n, tint) :: (_n2, tint) :: (_ret, tint) ::
               (_bzf, (tptr (Tstruct __1442 noattr))) :: (_t'7, tint) ::
               (_t'6, tint) :: (_t'5, tulong) :: (_t'4, tint) ::
               (_t'3, tint) :: (_t'2, tint) :: (_t'1, tint) ::
               (_t'14, tuchar) ::
               (_t'13, (tptr (Tstruct __IO_FILE noattr))) ::
               (_t'12, tuint) ::
               (_t'11, (tptr (Tstruct __IO_FILE noattr))) ::
               (_t'10, (tptr (Tstruct __IO_FILE noattr))) :: (_t'9, tuint) ::
               (_t'8, tuint) :: nil);
  fn_body :=
(Ssequence
  (Sset _bzf
    (Ecast (Etempvar _b (tptr tvoid)) (tptr (Tstruct __1442 noattr))))
  (Ssequence
    (Ssequence
      (Sifthenelse (Ebinop One (Etempvar _bzerror (tptr tint))
                     (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                     tint)
        (Sassign (Ederef (Etempvar _bzerror (tptr tint)) tint)
          (Econst_int (Int.repr 0) tint))
        Sskip)
      (Sifthenelse (Ebinop One (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                     (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                     tint)
        (Sassign
          (Efield
            (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
              (Tstruct __1442 noattr)) _lastErr tint)
          (Econst_int (Int.repr 0) tint))
        Sskip))
    (Ssequence
      (Ssequence
        (Ssequence
          (Sifthenelse (Ebinop Oeq
                         (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                         (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                         tint)
            (Sset _t'1 (Econst_int (Int.repr 1) tint))
            (Sset _t'1
              (Ecast
                (Ebinop Oeq (Etempvar _buf (tptr tvoid))
                  (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
                tbool)))
          (Sifthenelse (Etempvar _t'1 tint)
            (Sset _t'2 (Econst_int (Int.repr 1) tint))
            (Sset _t'2
              (Ecast
                (Ebinop Olt (Etempvar _len tint)
                  (Econst_int (Int.repr 0) tint) tint) tbool))))
        (Sifthenelse (Etempvar _t'2 tint)
          (Ssequence
            (Ssequence
              (Sifthenelse (Ebinop One (Etempvar _bzerror (tptr tint))
                             (Ecast (Econst_int (Int.repr 0) tint)
                               (tptr tvoid)) tint)
                (Sassign (Ederef (Etempvar _bzerror (tptr tint)) tint)
                  (Eunop Oneg (Econst_int (Int.repr 2) tint) tint))
                Sskip)
              (Sifthenelse (Ebinop One
                             (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                             (Ecast (Econst_int (Int.repr 0) tint)
                               (tptr tvoid)) tint)
                (Sassign
                  (Efield
                    (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                      (Tstruct __1442 noattr)) _lastErr tint)
                  (Eunop Oneg (Econst_int (Int.repr 2) tint) tint))
                Sskip))
            (Sreturn None))
          Sskip))
      (Ssequence
        (Ssequence
          (Sset _t'14
            (Efield
              (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                (Tstruct __1442 noattr)) _writing tuchar))
          (Sifthenelse (Eunop Onotbool (Etempvar _t'14 tuchar) tint)
            (Ssequence
              (Ssequence
                (Sifthenelse (Ebinop One (Etempvar _bzerror (tptr tint))
                               (Ecast (Econst_int (Int.repr 0) tint)
                                 (tptr tvoid)) tint)
                  (Sassign (Ederef (Etempvar _bzerror (tptr tint)) tint)
                    (Eunop Oneg (Econst_int (Int.repr 1) tint) tint))
                  Sskip)
                (Sifthenelse (Ebinop One
                               (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                               (Ecast (Econst_int (Int.repr 0) tint)
                                 (tptr tvoid)) tint)
                  (Sassign
                    (Efield
                      (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                        (Tstruct __1442 noattr)) _lastErr tint)
                    (Eunop Oneg (Econst_int (Int.repr 1) tint) tint))
                  Sskip))
              (Sreturn None))
            Sskip))
        (Ssequence
          (Ssequence
            (Ssequence
              (Sset _t'13
                (Efield
                  (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                    (Tstruct __1442 noattr)) _handle
                  (tptr (Tstruct __IO_FILE noattr))))
              (Scall (Some _t'3)
                (Evar _ferror (Tfunction
                                ((tptr (Tstruct __IO_FILE noattr)) :: nil)
                                tint cc_default))
                ((Etempvar _t'13 (tptr (Tstruct __IO_FILE noattr))) :: nil)))
            (Sifthenelse (Etempvar _t'3 tint)
              (Ssequence
                (Ssequence
                  (Sifthenelse (Ebinop One (Etempvar _bzerror (tptr tint))
                                 (Ecast (Econst_int (Int.repr 0) tint)
                                   (tptr tvoid)) tint)
                    (Sassign (Ederef (Etempvar _bzerror (tptr tint)) tint)
                      (Eunop Oneg (Econst_int (Int.repr 6) tint) tint))
                    Sskip)
                  (Sifthenelse (Ebinop One
                                 (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                 (Ecast (Econst_int (Int.repr 0) tint)
                                   (tptr tvoid)) tint)
                    (Sassign
                      (Efield
                        (Ederef
                          (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                          (Tstruct __1442 noattr)) _lastErr tint)
                      (Eunop Oneg (Econst_int (Int.repr 6) tint) tint))
                    Sskip))
                (Sreturn None))
              Sskip))
          (Ssequence
            (Sifthenelse (Ebinop Oeq (Etempvar _len tint)
                           (Econst_int (Int.repr 0) tint) tint)
              (Ssequence
                (Ssequence
                  (Sifthenelse (Ebinop One (Etempvar _bzerror (tptr tint))
                                 (Ecast (Econst_int (Int.repr 0) tint)
                                   (tptr tvoid)) tint)
                    (Sassign (Ederef (Etempvar _bzerror (tptr tint)) tint)
                      (Econst_int (Int.repr 0) tint))
                    Sskip)
                  (Sifthenelse (Ebinop One
                                 (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                 (Ecast (Econst_int (Int.repr 0) tint)
                                   (tptr tvoid)) tint)
                    (Sassign
                      (Efield
                        (Ederef
                          (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                          (Tstruct __1442 noattr)) _lastErr tint)
                      (Econst_int (Int.repr 0) tint))
                    Sskip))
                (Sreturn None))
              Sskip)
            (Ssequence
              (Sassign
                (Efield
                  (Efield
                    (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                      (Tstruct __1442 noattr)) _strm (Tstruct __1173 noattr))
                  _avail_in tuint) (Etempvar _len tint))
              (Ssequence
                (Sassign
                  (Efield
                    (Efield
                      (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                        (Tstruct __1442 noattr)) _strm
                      (Tstruct __1173 noattr)) _next_in (tptr tschar))
                  (Etempvar _buf (tptr tvoid)))
                (Sloop
                  (Ssequence
                    Sskip
                    (Ssequence
                      (Sassign
                        (Efield
                          (Efield
                            (Ederef
                              (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                              (Tstruct __1442 noattr)) _strm
                            (Tstruct __1173 noattr)) _avail_out tuint)
                        (Econst_int (Int.repr 5000) tint))
                      (Ssequence
                        (Sassign
                          (Efield
                            (Efield
                              (Ederef
                                (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                (Tstruct __1442 noattr)) _strm
                              (Tstruct __1173 noattr)) _next_out
                            (tptr tschar))
                          (Efield
                            (Ederef
                              (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                              (Tstruct __1442 noattr)) _buf
                            (tarray tschar 5000)))
                        (Ssequence
                          (Ssequence
                            (Scall (Some _t'4)
                              (Evar _BZ2_bzCompress (Tfunction
                                                      ((tptr (Tstruct __1173 noattr)) ::
                                                       tint :: nil) tint
                                                      cc_default))
                              ((Eaddrof
                                 (Efield
                                   (Ederef
                                     (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                     (Tstruct __1442 noattr)) _strm
                                   (Tstruct __1173 noattr))
                                 (tptr (Tstruct __1173 noattr))) ::
                               (Econst_int (Int.repr 0) tint) :: nil))
                            (Sset _ret (Etempvar _t'4 tint)))
                          (Ssequence
                            (Sifthenelse (Ebinop One (Etempvar _ret tint)
                                           (Econst_int (Int.repr 1) tint)
                                           tint)
                              (Ssequence
                                (Ssequence
                                  (Sifthenelse (Ebinop One
                                                 (Etempvar _bzerror (tptr tint))
                                                 (Ecast
                                                   (Econst_int (Int.repr 0) tint)
                                                   (tptr tvoid)) tint)
                                    (Sassign
                                      (Ederef (Etempvar _bzerror (tptr tint))
                                        tint) (Etempvar _ret tint))
                                    Sskip)
                                  (Sifthenelse (Ebinop One
                                                 (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                                 (Ecast
                                                   (Econst_int (Int.repr 0) tint)
                                                   (tptr tvoid)) tint)
                                    (Sassign
                                      (Efield
                                        (Ederef
                                          (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                          (Tstruct __1442 noattr)) _lastErr
                                        tint) (Etempvar _ret tint))
                                    Sskip))
                                (Sreturn None))
                              Sskip)
                            (Ssequence
                              (Ssequence
                                (Sset _t'9
                                  (Efield
                                    (Efield
                                      (Ederef
                                        (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                        (Tstruct __1442 noattr)) _strm
                                      (Tstruct __1173 noattr)) _avail_out
                                    tuint))
                                (Sifthenelse (Ebinop Olt
                                               (Etempvar _t'9 tuint)
                                               (Econst_int (Int.repr 5000) tint)
                                               tint)
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'12
                                        (Efield
                                          (Efield
                                            (Ederef
                                              (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                              (Tstruct __1442 noattr)) _strm
                                            (Tstruct __1173 noattr))
                                          _avail_out tuint))
                                      (Sset _n
                                        (Ebinop Osub
                                          (Econst_int (Int.repr 5000) tint)
                                          (Etempvar _t'12 tuint) tuint)))
                                    (Ssequence
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'11
                                            (Efield
                                              (Ederef
                                                (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                                (Tstruct __1442 noattr))
                                              _handle
                                              (tptr (Tstruct __IO_FILE noattr))))
                                          (Scall (Some _t'5)
                                            (Evar _fwrite (Tfunction
                                                            ((tptr tvoid) ::
                                                             tulong ::
                                                             tulong ::
                                                             (tptr (Tstruct __IO_FILE noattr)) ::
                                                             nil) tulong
                                                            cc_default))
                                            ((Ecast
                                               (Efield
                                                 (Ederef
                                                   (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                                   (Tstruct __1442 noattr))
                                                 _buf (tarray tschar 5000))
                                               (tptr tvoid)) ::
                                             (Esizeof tuchar tulong) ::
                                             (Etempvar _n tint) ::
                                             (Etempvar _t'11 (tptr (Tstruct __IO_FILE noattr))) ::
                                             nil)))
                                        (Sset _n2
                                          (Ecast (Etempvar _t'5 tulong) tint)))
                                      (Ssequence
                                        (Sifthenelse (Ebinop One
                                                       (Etempvar _n tint)
                                                       (Etempvar _n2 tint)
                                                       tint)
                                          (Sset _t'6
                                            (Econst_int (Int.repr 1) tint))
                                          (Ssequence
                                            (Ssequence
                                              (Sset _t'10
                                                (Efield
                                                  (Ederef
                                                    (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                                    (Tstruct __1442 noattr))
                                                  _handle
                                                  (tptr (Tstruct __IO_FILE noattr))))
                                              (Scall (Some _t'7)
                                                (Evar _ferror (Tfunction
                                                                ((tptr (Tstruct __IO_FILE noattr)) ::
                                                                 nil) tint
                                                                cc_default))
                                                ((Etempvar _t'10 (tptr (Tstruct __IO_FILE noattr))) ::
                                                 nil)))
                                            (Sset _t'6
                                              (Ecast (Etempvar _t'7 tint)
                                                tbool))))
                                        (Sifthenelse (Etempvar _t'6 tint)
                                          (Ssequence
                                            (Ssequence
                                              (Sifthenelse (Ebinop One
                                                             (Etempvar _bzerror (tptr tint))
                                                             (Ecast
                                                               (Econst_int (Int.repr 0) tint)
                                                               (tptr tvoid))
                                                             tint)
                                                (Sassign
                                                  (Ederef
                                                    (Etempvar _bzerror (tptr tint))
                                                    tint)
                                                  (Eunop Oneg
                                                    (Econst_int (Int.repr 6) tint)
                                                    tint))
                                                Sskip)
                                              (Sifthenelse (Ebinop One
                                                             (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                                             (Ecast
                                                               (Econst_int (Int.repr 0) tint)
                                                               (tptr tvoid))
                                                             tint)
                                                (Sassign
                                                  (Efield
                                                    (Ederef
                                                      (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                                      (Tstruct __1442 noattr))
                                                    _lastErr tint)
                                                  (Eunop Oneg
                                                    (Econst_int (Int.repr 6) tint)
                                                    tint))
                                                Sskip))
                                            (Sreturn None))
                                          Sskip))))
                                  Sskip))
                              (Ssequence
                                (Sset _t'8
                                  (Efield
                                    (Efield
                                      (Ederef
                                        (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                        (Tstruct __1442 noattr)) _strm
                                      (Tstruct __1173 noattr)) _avail_in
                                    tuint))
                                (Sifthenelse (Ebinop Oeq
                                               (Etempvar _t'8 tuint)
                                               (Econst_int (Int.repr 0) tint)
                                               tint)
                                  (Ssequence
                                    (Ssequence
                                      (Sifthenelse (Ebinop One
                                                     (Etempvar _bzerror (tptr tint))
                                                     (Ecast
                                                       (Econst_int (Int.repr 0) tint)
                                                       (tptr tvoid)) tint)
                                        (Sassign
                                          (Ederef
                                            (Etempvar _bzerror (tptr tint))
                                            tint)
                                          (Econst_int (Int.repr 0) tint))
                                        Sskip)
                                      (Sifthenelse (Ebinop One
                                                     (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                                     (Ecast
                                                       (Econst_int (Int.repr 0) tint)
                                                       (tptr tvoid)) tint)
                                        (Sassign
                                          (Efield
                                            (Ederef
                                              (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                              (Tstruct __1442 noattr))
                                            _lastErr tint)
                                          (Econst_int (Int.repr 0) tint))
                                        Sskip))
                                    (Sreturn None))
                                  Sskip))))))))
                  Sskip)))))))))
|}.

Definition f_BZ2_bzWriteClose := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_bzerror, (tptr tint)) :: (_b, (tptr tvoid)) ::
                (_abandon, tint) :: (_nbytes_in, (tptr tuint)) ::
                (_nbytes_out, (tptr tuint)) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Scall None
  (Evar _BZ2_bzWriteClose64 (Tfunction
                              ((tptr tint) :: (tptr tvoid) :: tint ::
                               (tptr tuint) :: (tptr tuint) ::
                               (tptr tuint) :: (tptr tuint) :: nil) tvoid
                              cc_default))
  ((Etempvar _bzerror (tptr tint)) :: (Etempvar _b (tptr tvoid)) ::
   (Etempvar _abandon tint) :: (Etempvar _nbytes_in (tptr tuint)) ::
   (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) ::
   (Etempvar _nbytes_out (tptr tuint)) ::
   (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) :: nil))
|}.

Definition f_BZ2_bzWriteClose64 := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_bzerror, (tptr tint)) :: (_b, (tptr tvoid)) ::
                (_abandon, tint) :: (_nbytes_in_lo32, (tptr tuint)) ::
                (_nbytes_in_hi32, (tptr tuint)) ::
                (_nbytes_out_lo32, (tptr tuint)) ::
                (_nbytes_out_hi32, (tptr tuint)) :: nil);
  fn_vars := nil;
  fn_temps := ((_n, tint) :: (_n2, tint) :: (_ret, tint) ::
               (_bzf, (tptr (Tstruct __1442 noattr))) :: (_t'11, tint) ::
               (_t'10, tint) :: (_t'9, tint) :: (_t'8, tint) ::
               (_t'7, tint) :: (_t'6, tint) :: (_t'5, tulong) ::
               (_t'4, tint) :: (_t'3, tint) :: (_t'2, tint) ::
               (_t'1, tint) :: (_t'25, tuchar) ::
               (_t'24, (tptr (Tstruct __IO_FILE noattr))) :: (_t'23, tint) ::
               (_t'22, tuint) ::
               (_t'21, (tptr (Tstruct __IO_FILE noattr))) ::
               (_t'20, (tptr (Tstruct __IO_FILE noattr))) ::
               (_t'19, tuint) ::
               (_t'18, (tptr (Tstruct __IO_FILE noattr))) ::
               (_t'17, (tptr (Tstruct __IO_FILE noattr))) ::
               (_t'16, (tptr (Tstruct __IO_FILE noattr))) ::
               (_t'15, tuint) :: (_t'14, tuint) :: (_t'13, tuint) ::
               (_t'12, tuint) :: nil);
  fn_body :=
(Ssequence
  (Sset _bzf
    (Ecast (Etempvar _b (tptr tvoid)) (tptr (Tstruct __1442 noattr))))
  (Ssequence
    (Sifthenelse (Ebinop Oeq (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                   (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
      (Ssequence
        (Ssequence
          (Sifthenelse (Ebinop One (Etempvar _bzerror (tptr tint))
                         (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                         tint)
            (Sassign (Ederef (Etempvar _bzerror (tptr tint)) tint)
              (Econst_int (Int.repr 0) tint))
            Sskip)
          (Sifthenelse (Ebinop One
                         (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                         (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                         tint)
            (Sassign
              (Efield
                (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                  (Tstruct __1442 noattr)) _lastErr tint)
              (Econst_int (Int.repr 0) tint))
            Sskip))
        (Sreturn None))
      Sskip)
    (Ssequence
      (Ssequence
        (Sset _t'25
          (Efield
            (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
              (Tstruct __1442 noattr)) _writing tuchar))
        (Sifthenelse (Eunop Onotbool (Etempvar _t'25 tuchar) tint)
          (Ssequence
            (Ssequence
              (Sifthenelse (Ebinop One (Etempvar _bzerror (tptr tint))
                             (Ecast (Econst_int (Int.repr 0) tint)
                               (tptr tvoid)) tint)
                (Sassign (Ederef (Etempvar _bzerror (tptr tint)) tint)
                  (Eunop Oneg (Econst_int (Int.repr 1) tint) tint))
                Sskip)
              (Sifthenelse (Ebinop One
                             (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                             (Ecast (Econst_int (Int.repr 0) tint)
                               (tptr tvoid)) tint)
                (Sassign
                  (Efield
                    (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                      (Tstruct __1442 noattr)) _lastErr tint)
                  (Eunop Oneg (Econst_int (Int.repr 1) tint) tint))
                Sskip))
            (Sreturn None))
          Sskip))
      (Ssequence
        (Ssequence
          (Sifthenelse (Eunop Onotbool (Etempvar _abandon tint) tint)
            (Ssequence
              (Ssequence
                (Sset _t'24
                  (Efield
                    (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                      (Tstruct __1442 noattr)) _handle
                    (tptr (Tstruct __IO_FILE noattr))))
                (Scall (Some _t'2)
                  (Evar _ferror (Tfunction
                                  ((tptr (Tstruct __IO_FILE noattr)) :: nil)
                                  tint cc_default))
                  ((Etempvar _t'24 (tptr (Tstruct __IO_FILE noattr))) :: nil)))
              (Sset _t'1 (Ecast (Etempvar _t'2 tint) tbool)))
            (Sset _t'1 (Econst_int (Int.repr 0) tint)))
          (Sifthenelse (Etempvar _t'1 tint)
            (Ssequence
              (Ssequence
                (Sifthenelse (Ebinop One (Etempvar _bzerror (tptr tint))
                               (Ecast (Econst_int (Int.repr 0) tint)
                                 (tptr tvoid)) tint)
                  (Sassign (Ederef (Etempvar _bzerror (tptr tint)) tint)
                    (Eunop Oneg (Econst_int (Int.repr 6) tint) tint))
                  Sskip)
                (Sifthenelse (Ebinop One
                               (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                               (Ecast (Econst_int (Int.repr 0) tint)
                                 (tptr tvoid)) tint)
                  (Sassign
                    (Efield
                      (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                        (Tstruct __1442 noattr)) _lastErr tint)
                    (Eunop Oneg (Econst_int (Int.repr 6) tint) tint))
                  Sskip))
              (Sreturn None))
            Sskip))
        (Ssequence
          (Sifthenelse (Ebinop One (Etempvar _nbytes_in_lo32 (tptr tuint))
                         (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                         tint)
            (Sassign (Ederef (Etempvar _nbytes_in_lo32 (tptr tuint)) tuint)
              (Econst_int (Int.repr 0) tint))
            Sskip)
          (Ssequence
            (Sifthenelse (Ebinop One (Etempvar _nbytes_in_hi32 (tptr tuint))
                           (Ecast (Econst_int (Int.repr 0) tint)
                             (tptr tvoid)) tint)
              (Sassign (Ederef (Etempvar _nbytes_in_hi32 (tptr tuint)) tuint)
                (Econst_int (Int.repr 0) tint))
              Sskip)
            (Ssequence
              (Sifthenelse (Ebinop One
                             (Etempvar _nbytes_out_lo32 (tptr tuint))
                             (Ecast (Econst_int (Int.repr 0) tint)
                               (tptr tvoid)) tint)
                (Sassign
                  (Ederef (Etempvar _nbytes_out_lo32 (tptr tuint)) tuint)
                  (Econst_int (Int.repr 0) tint))
                Sskip)
              (Ssequence
                (Sifthenelse (Ebinop One
                               (Etempvar _nbytes_out_hi32 (tptr tuint))
                               (Ecast (Econst_int (Int.repr 0) tint)
                                 (tptr tvoid)) tint)
                  (Sassign
                    (Ederef (Etempvar _nbytes_out_hi32 (tptr tuint)) tuint)
                    (Econst_int (Int.repr 0) tint))
                  Sskip)
                (Ssequence
                  (Ssequence
                    (Sifthenelse (Eunop Onotbool (Etempvar _abandon tint)
                                   tint)
                      (Ssequence
                        (Sset _t'23
                          (Efield
                            (Ederef
                              (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                              (Tstruct __1442 noattr)) _lastErr tint))
                        (Sset _t'8
                          (Ecast
                            (Ebinop Oeq (Etempvar _t'23 tint)
                              (Econst_int (Int.repr 0) tint) tint) tbool)))
                      (Sset _t'8 (Econst_int (Int.repr 0) tint)))
                    (Sifthenelse (Etempvar _t'8 tint)
                      (Sloop
                        (Ssequence
                          Sskip
                          (Ssequence
                            (Sassign
                              (Efield
                                (Efield
                                  (Ederef
                                    (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                    (Tstruct __1442 noattr)) _strm
                                  (Tstruct __1173 noattr)) _avail_out tuint)
                              (Econst_int (Int.repr 5000) tint))
                            (Ssequence
                              (Sassign
                                (Efield
                                  (Efield
                                    (Ederef
                                      (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                      (Tstruct __1442 noattr)) _strm
                                    (Tstruct __1173 noattr)) _next_out
                                  (tptr tschar))
                                (Efield
                                  (Ederef
                                    (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                    (Tstruct __1442 noattr)) _buf
                                  (tarray tschar 5000)))
                              (Ssequence
                                (Ssequence
                                  (Scall (Some _t'3)
                                    (Evar _BZ2_bzCompress (Tfunction
                                                            ((tptr (Tstruct __1173 noattr)) ::
                                                             tint :: nil)
                                                            tint cc_default))
                                    ((Eaddrof
                                       (Efield
                                         (Ederef
                                           (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                           (Tstruct __1442 noattr)) _strm
                                         (Tstruct __1173 noattr))
                                       (tptr (Tstruct __1173 noattr))) ::
                                     (Econst_int (Int.repr 2) tint) :: nil))
                                  (Sset _ret (Etempvar _t'3 tint)))
                                (Ssequence
                                  (Ssequence
                                    (Sifthenelse (Ebinop One
                                                   (Etempvar _ret tint)
                                                   (Econst_int (Int.repr 3) tint)
                                                   tint)
                                      (Sset _t'4
                                        (Ecast
                                          (Ebinop One (Etempvar _ret tint)
                                            (Econst_int (Int.repr 4) tint)
                                            tint) tbool))
                                      (Sset _t'4
                                        (Econst_int (Int.repr 0) tint)))
                                    (Sifthenelse (Etempvar _t'4 tint)
                                      (Ssequence
                                        (Ssequence
                                          (Sifthenelse (Ebinop One
                                                         (Etempvar _bzerror (tptr tint))
                                                         (Ecast
                                                           (Econst_int (Int.repr 0) tint)
                                                           (tptr tvoid))
                                                         tint)
                                            (Sassign
                                              (Ederef
                                                (Etempvar _bzerror (tptr tint))
                                                tint) (Etempvar _ret tint))
                                            Sskip)
                                          (Sifthenelse (Ebinop One
                                                         (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                                         (Ecast
                                                           (Econst_int (Int.repr 0) tint)
                                                           (tptr tvoid))
                                                         tint)
                                            (Sassign
                                              (Efield
                                                (Ederef
                                                  (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                                  (Tstruct __1442 noattr))
                                                _lastErr tint)
                                              (Etempvar _ret tint))
                                            Sskip))
                                        (Sreturn None))
                                      Sskip))
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'19
                                        (Efield
                                          (Efield
                                            (Ederef
                                              (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                              (Tstruct __1442 noattr)) _strm
                                            (Tstruct __1173 noattr))
                                          _avail_out tuint))
                                      (Sifthenelse (Ebinop Olt
                                                     (Etempvar _t'19 tuint)
                                                     (Econst_int (Int.repr 5000) tint)
                                                     tint)
                                        (Ssequence
                                          (Ssequence
                                            (Sset _t'22
                                              (Efield
                                                (Efield
                                                  (Ederef
                                                    (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                                    (Tstruct __1442 noattr))
                                                  _strm
                                                  (Tstruct __1173 noattr))
                                                _avail_out tuint))
                                            (Sset _n
                                              (Ebinop Osub
                                                (Econst_int (Int.repr 5000) tint)
                                                (Etempvar _t'22 tuint) tuint)))
                                          (Ssequence
                                            (Ssequence
                                              (Ssequence
                                                (Sset _t'21
                                                  (Efield
                                                    (Ederef
                                                      (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                                      (Tstruct __1442 noattr))
                                                    _handle
                                                    (tptr (Tstruct __IO_FILE noattr))))
                                                (Scall (Some _t'5)
                                                  (Evar _fwrite (Tfunction
                                                                  ((tptr tvoid) ::
                                                                   tulong ::
                                                                   tulong ::
                                                                   (tptr (Tstruct __IO_FILE noattr)) ::
                                                                   nil)
                                                                  tulong
                                                                  cc_default))
                                                  ((Ecast
                                                     (Efield
                                                       (Ederef
                                                         (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                                         (Tstruct __1442 noattr))
                                                       _buf
                                                       (tarray tschar 5000))
                                                     (tptr tvoid)) ::
                                                   (Esizeof tuchar tulong) ::
                                                   (Etempvar _n tint) ::
                                                   (Etempvar _t'21 (tptr (Tstruct __IO_FILE noattr))) ::
                                                   nil)))
                                              (Sset _n2
                                                (Ecast (Etempvar _t'5 tulong)
                                                  tint)))
                                            (Ssequence
                                              (Sifthenelse (Ebinop One
                                                             (Etempvar _n tint)
                                                             (Etempvar _n2 tint)
                                                             tint)
                                                (Sset _t'6
                                                  (Econst_int (Int.repr 1) tint))
                                                (Ssequence
                                                  (Ssequence
                                                    (Sset _t'20
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                                          (Tstruct __1442 noattr))
                                                        _handle
                                                        (tptr (Tstruct __IO_FILE noattr))))
                                                    (Scall (Some _t'7)
                                                      (Evar _ferror (Tfunction
                                                                    ((tptr (Tstruct __IO_FILE noattr)) ::
                                                                    nil) tint
                                                                    cc_default))
                                                      ((Etempvar _t'20 (tptr (Tstruct __IO_FILE noattr))) ::
                                                       nil)))
                                                  (Sset _t'6
                                                    (Ecast
                                                      (Etempvar _t'7 tint)
                                                      tbool))))
                                              (Sifthenelse (Etempvar _t'6 tint)
                                                (Ssequence
                                                  (Ssequence
                                                    (Sifthenelse (Ebinop One
                                                                   (Etempvar _bzerror (tptr tint))
                                                                   (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr tvoid))
                                                                   tint)
                                                      (Sassign
                                                        (Ederef
                                                          (Etempvar _bzerror (tptr tint))
                                                          tint)
                                                        (Eunop Oneg
                                                          (Econst_int (Int.repr 6) tint)
                                                          tint))
                                                      Sskip)
                                                    (Sifthenelse (Ebinop One
                                                                   (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                                                   (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr tvoid))
                                                                   tint)
                                                      (Sassign
                                                        (Efield
                                                          (Ederef
                                                            (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                                            (Tstruct __1442 noattr))
                                                          _lastErr tint)
                                                        (Eunop Oneg
                                                          (Econst_int (Int.repr 6) tint)
                                                          tint))
                                                      Sskip))
                                                  (Sreturn None))
                                                Sskip))))
                                        Sskip))
                                    (Sifthenelse (Ebinop Oeq
                                                   (Etempvar _ret tint)
                                                   (Econst_int (Int.repr 4) tint)
                                                   tint)
                                      Sbreak
                                      Sskip)))))))
                        Sskip)
                      Sskip))
                  (Ssequence
                    (Ssequence
                      (Sifthenelse (Eunop Onotbool (Etempvar _abandon tint)
                                     tint)
                        (Ssequence
                          (Ssequence
                            (Sset _t'18
                              (Efield
                                (Ederef
                                  (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                  (Tstruct __1442 noattr)) _handle
                                (tptr (Tstruct __IO_FILE noattr))))
                            (Scall (Some _t'11)
                              (Evar _ferror (Tfunction
                                              ((tptr (Tstruct __IO_FILE noattr)) ::
                                               nil) tint cc_default))
                              ((Etempvar _t'18 (tptr (Tstruct __IO_FILE noattr))) ::
                               nil)))
                          (Sset _t'10
                            (Ecast
                              (Eunop Onotbool (Etempvar _t'11 tint) tint)
                              tbool)))
                        (Sset _t'10 (Econst_int (Int.repr 0) tint)))
                      (Sifthenelse (Etempvar _t'10 tint)
                        (Ssequence
                          (Ssequence
                            (Sset _t'17
                              (Efield
                                (Ederef
                                  (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                  (Tstruct __1442 noattr)) _handle
                                (tptr (Tstruct __IO_FILE noattr))))
                            (Scall None
                              (Evar _fflush (Tfunction
                                              ((tptr (Tstruct __IO_FILE noattr)) ::
                                               nil) tint cc_default))
                              ((Etempvar _t'17 (tptr (Tstruct __IO_FILE noattr))) ::
                               nil)))
                          (Ssequence
                            (Ssequence
                              (Sset _t'16
                                (Efield
                                  (Ederef
                                    (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                    (Tstruct __1442 noattr)) _handle
                                  (tptr (Tstruct __IO_FILE noattr))))
                              (Scall (Some _t'9)
                                (Evar _ferror (Tfunction
                                                ((tptr (Tstruct __IO_FILE noattr)) ::
                                                 nil) tint cc_default))
                                ((Etempvar _t'16 (tptr (Tstruct __IO_FILE noattr))) ::
                                 nil)))
                            (Sifthenelse (Etempvar _t'9 tint)
                              (Ssequence
                                (Ssequence
                                  (Sifthenelse (Ebinop One
                                                 (Etempvar _bzerror (tptr tint))
                                                 (Ecast
                                                   (Econst_int (Int.repr 0) tint)
                                                   (tptr tvoid)) tint)
                                    (Sassign
                                      (Ederef (Etempvar _bzerror (tptr tint))
                                        tint)
                                      (Eunop Oneg
                                        (Econst_int (Int.repr 6) tint) tint))
                                    Sskip)
                                  (Sifthenelse (Ebinop One
                                                 (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                                 (Ecast
                                                   (Econst_int (Int.repr 0) tint)
                                                   (tptr tvoid)) tint)
                                    (Sassign
                                      (Efield
                                        (Ederef
                                          (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                          (Tstruct __1442 noattr)) _lastErr
                                        tint)
                                      (Eunop Oneg
                                        (Econst_int (Int.repr 6) tint) tint))
                                    Sskip))
                                (Sreturn None))
                              Sskip)))
                        Sskip))
                    (Ssequence
                      (Sifthenelse (Ebinop One
                                     (Etempvar _nbytes_in_lo32 (tptr tuint))
                                     (Ecast (Econst_int (Int.repr 0) tint)
                                       (tptr tvoid)) tint)
                        (Ssequence
                          (Sset _t'15
                            (Efield
                              (Efield
                                (Ederef
                                  (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                  (Tstruct __1442 noattr)) _strm
                                (Tstruct __1173 noattr)) _total_in_lo32
                              tuint))
                          (Sassign
                            (Ederef (Etempvar _nbytes_in_lo32 (tptr tuint))
                              tuint) (Etempvar _t'15 tuint)))
                        Sskip)
                      (Ssequence
                        (Sifthenelse (Ebinop One
                                       (Etempvar _nbytes_in_hi32 (tptr tuint))
                                       (Ecast (Econst_int (Int.repr 0) tint)
                                         (tptr tvoid)) tint)
                          (Ssequence
                            (Sset _t'14
                              (Efield
                                (Efield
                                  (Ederef
                                    (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                    (Tstruct __1442 noattr)) _strm
                                  (Tstruct __1173 noattr)) _total_in_hi32
                                tuint))
                            (Sassign
                              (Ederef (Etempvar _nbytes_in_hi32 (tptr tuint))
                                tuint) (Etempvar _t'14 tuint)))
                          Sskip)
                        (Ssequence
                          (Sifthenelse (Ebinop One
                                         (Etempvar _nbytes_out_lo32 (tptr tuint))
                                         (Ecast
                                           (Econst_int (Int.repr 0) tint)
                                           (tptr tvoid)) tint)
                            (Ssequence
                              (Sset _t'13
                                (Efield
                                  (Efield
                                    (Ederef
                                      (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                      (Tstruct __1442 noattr)) _strm
                                    (Tstruct __1173 noattr)) _total_out_lo32
                                  tuint))
                              (Sassign
                                (Ederef
                                  (Etempvar _nbytes_out_lo32 (tptr tuint))
                                  tuint) (Etempvar _t'13 tuint)))
                            Sskip)
                          (Ssequence
                            (Sifthenelse (Ebinop One
                                           (Etempvar _nbytes_out_hi32 (tptr tuint))
                                           (Ecast
                                             (Econst_int (Int.repr 0) tint)
                                             (tptr tvoid)) tint)
                              (Ssequence
                                (Sset _t'12
                                  (Efield
                                    (Efield
                                      (Ederef
                                        (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                        (Tstruct __1442 noattr)) _strm
                                      (Tstruct __1173 noattr))
                                    _total_out_hi32 tuint))
                                (Sassign
                                  (Ederef
                                    (Etempvar _nbytes_out_hi32 (tptr tuint))
                                    tuint) (Etempvar _t'12 tuint)))
                              Sskip)
                            (Ssequence
                              (Ssequence
                                (Sifthenelse (Ebinop One
                                               (Etempvar _bzerror (tptr tint))
                                               (Ecast
                                                 (Econst_int (Int.repr 0) tint)
                                                 (tptr tvoid)) tint)
                                  (Sassign
                                    (Ederef (Etempvar _bzerror (tptr tint))
                                      tint) (Econst_int (Int.repr 0) tint))
                                  Sskip)
                                (Sifthenelse (Ebinop One
                                               (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                               (Ecast
                                                 (Econst_int (Int.repr 0) tint)
                                                 (tptr tvoid)) tint)
                                  (Sassign
                                    (Efield
                                      (Ederef
                                        (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                        (Tstruct __1442 noattr)) _lastErr
                                      tint) (Econst_int (Int.repr 0) tint))
                                  Sskip))
                              (Ssequence
                                (Scall None
                                  (Evar _BZ2_bzCompressEnd (Tfunction
                                                             ((tptr (Tstruct __1173 noattr)) ::
                                                              nil) tint
                                                             cc_default))
                                  ((Eaddrof
                                     (Efield
                                       (Ederef
                                         (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                         (Tstruct __1442 noattr)) _strm
                                       (Tstruct __1173 noattr))
                                     (tptr (Tstruct __1173 noattr))) :: nil))
                                (Scall None
                                  (Evar _free (Tfunction
                                                ((tptr tvoid) :: nil) tvoid
                                                cc_default))
                                  ((Etempvar _bzf (tptr (Tstruct __1442 noattr))) ::
                                   nil))))))))))))))))))
|}.

Definition f_BZ2_bzReadOpen := {|
  fn_return := (tptr tvoid);
  fn_callconv := cc_default;
  fn_params := ((_bzerror, (tptr tint)) ::
                (_f, (tptr (Tstruct __IO_FILE noattr))) ::
                (_verbosity, tint) :: (_small, tint) ::
                (_unused, (tptr tvoid)) :: (_nUnused, tint) :: nil);
  fn_vars := nil;
  fn_temps := ((_bzf, (tptr (Tstruct __1442 noattr))) :: (_ret, tint) ::
               (_t'7, tint) :: (_t'6, (tptr tvoid)) :: (_t'5, tint) ::
               (_t'4, tint) :: (_t'3, tint) :: (_t'2, tint) ::
               (_t'1, tint) :: (_t'11, tuchar) :: (_t'10, tint) ::
               (_t'9, tint) :: (_t'8, tint) :: nil);
  fn_body :=
(Ssequence
  (Sset _bzf (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
  (Ssequence
    (Ssequence
      (Sifthenelse (Ebinop One (Etempvar _bzerror (tptr tint))
                     (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                     tint)
        (Sassign (Ederef (Etempvar _bzerror (tptr tint)) tint)
          (Econst_int (Int.repr 0) tint))
        Sskip)
      (Sifthenelse (Ebinop One (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                     (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                     tint)
        (Sassign
          (Efield
            (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
              (Tstruct __1442 noattr)) _lastErr tint)
          (Econst_int (Int.repr 0) tint))
        Sskip))
    (Ssequence
      (Ssequence
        (Ssequence
          (Ssequence
            (Ssequence
              (Sifthenelse (Ebinop Oeq
                             (Etempvar _f (tptr (Tstruct __IO_FILE noattr)))
                             (Ecast (Econst_int (Int.repr 0) tint)
                               (tptr tvoid)) tint)
                (Sset _t'1 (Econst_int (Int.repr 1) tint))
                (Sifthenelse (Ebinop One (Etempvar _small tint)
                               (Econst_int (Int.repr 0) tint) tint)
                  (Ssequence
                    (Sset _t'1
                      (Ecast
                        (Ebinop One (Etempvar _small tint)
                          (Econst_int (Int.repr 1) tint) tint) tbool))
                    (Sset _t'1 (Ecast (Etempvar _t'1 tint) tbool)))
                  (Sset _t'1 (Ecast (Econst_int (Int.repr 0) tint) tbool))))
              (Sifthenelse (Etempvar _t'1 tint)
                (Sset _t'2 (Econst_int (Int.repr 1) tint))
                (Sifthenelse (Ebinop Olt (Etempvar _verbosity tint)
                               (Econst_int (Int.repr 0) tint) tint)
                  (Sset _t'2 (Ecast (Econst_int (Int.repr 1) tint) tbool))
                  (Ssequence
                    (Sset _t'2
                      (Ecast
                        (Ebinop Ogt (Etempvar _verbosity tint)
                          (Econst_int (Int.repr 4) tint) tint) tbool))
                    (Sset _t'2 (Ecast (Etempvar _t'2 tint) tbool))))))
            (Sifthenelse (Etempvar _t'2 tint)
              (Sset _t'3 (Econst_int (Int.repr 1) tint))
              (Sifthenelse (Ebinop Oeq (Etempvar _unused (tptr tvoid))
                             (Ecast (Econst_int (Int.repr 0) tint)
                               (tptr tvoid)) tint)
                (Ssequence
                  (Sset _t'3
                    (Ecast
                      (Ebinop One (Etempvar _nUnused tint)
                        (Econst_int (Int.repr 0) tint) tint) tbool))
                  (Sset _t'3 (Ecast (Etempvar _t'3 tint) tbool)))
                (Sset _t'3 (Ecast (Econst_int (Int.repr 0) tint) tbool)))))
          (Sifthenelse (Etempvar _t'3 tint)
            (Sset _t'4 (Econst_int (Int.repr 1) tint))
            (Sifthenelse (Ebinop One (Etempvar _unused (tptr tvoid))
                           (Ecast (Econst_int (Int.repr 0) tint)
                             (tptr tvoid)) tint)
              (Sifthenelse (Ebinop Olt (Etempvar _nUnused tint)
                             (Econst_int (Int.repr 0) tint) tint)
                (Ssequence
                  (Sset _t'4 (Ecast (Econst_int (Int.repr 1) tint) tbool))
                  (Sset _t'4 (Ecast (Etempvar _t'4 tint) tbool)))
                (Ssequence
                  (Ssequence
                    (Sset _t'4
                      (Ecast
                        (Ebinop Ogt (Etempvar _nUnused tint)
                          (Econst_int (Int.repr 5000) tint) tint) tbool))
                    (Sset _t'4 (Ecast (Etempvar _t'4 tint) tbool)))
                  (Sset _t'4 (Ecast (Etempvar _t'4 tint) tbool))))
              (Sset _t'4 (Ecast (Econst_int (Int.repr 0) tint) tbool)))))
        (Sifthenelse (Etempvar _t'4 tint)
          (Ssequence
            (Ssequence
              (Sifthenelse (Ebinop One (Etempvar _bzerror (tptr tint))
                             (Ecast (Econst_int (Int.repr 0) tint)
                               (tptr tvoid)) tint)
                (Sassign (Ederef (Etempvar _bzerror (tptr tint)) tint)
                  (Eunop Oneg (Econst_int (Int.repr 2) tint) tint))
                Sskip)
              (Sifthenelse (Ebinop One
                             (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                             (Ecast (Econst_int (Int.repr 0) tint)
                               (tptr tvoid)) tint)
                (Sassign
                  (Efield
                    (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                      (Tstruct __1442 noattr)) _lastErr tint)
                  (Eunop Oneg (Econst_int (Int.repr 2) tint) tint))
                Sskip))
            (Sreturn (Some (Ecast (Econst_int (Int.repr 0) tint)
                             (tptr tvoid)))))
          Sskip))
      (Ssequence
        (Ssequence
          (Scall (Some _t'5)
            (Evar _ferror (Tfunction
                            ((tptr (Tstruct __IO_FILE noattr)) :: nil) tint
                            cc_default))
            ((Etempvar _f (tptr (Tstruct __IO_FILE noattr))) :: nil))
          (Sifthenelse (Etempvar _t'5 tint)
            (Ssequence
              (Ssequence
                (Sifthenelse (Ebinop One (Etempvar _bzerror (tptr tint))
                               (Ecast (Econst_int (Int.repr 0) tint)
                                 (tptr tvoid)) tint)
                  (Sassign (Ederef (Etempvar _bzerror (tptr tint)) tint)
                    (Eunop Oneg (Econst_int (Int.repr 6) tint) tint))
                  Sskip)
                (Sifthenelse (Ebinop One
                               (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                               (Ecast (Econst_int (Int.repr 0) tint)
                                 (tptr tvoid)) tint)
                  (Sassign
                    (Efield
                      (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                        (Tstruct __1442 noattr)) _lastErr tint)
                    (Eunop Oneg (Econst_int (Int.repr 6) tint) tint))
                  Sskip))
              (Sreturn (Some (Ecast (Econst_int (Int.repr 0) tint)
                               (tptr tvoid)))))
            Sskip))
        (Ssequence
          (Ssequence
            (Scall (Some _t'6)
              (Evar _malloc (Tfunction (tulong :: nil) (tptr tvoid)
                              cc_default))
              ((Esizeof (Tstruct __1442 noattr) tulong) :: nil))
            (Sset _bzf (Etempvar _t'6 (tptr tvoid))))
          (Ssequence
            (Sifthenelse (Ebinop Oeq
                           (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                           (Ecast (Econst_int (Int.repr 0) tint)
                             (tptr tvoid)) tint)
              (Ssequence
                (Ssequence
                  (Sifthenelse (Ebinop One (Etempvar _bzerror (tptr tint))
                                 (Ecast (Econst_int (Int.repr 0) tint)
                                   (tptr tvoid)) tint)
                    (Sassign (Ederef (Etempvar _bzerror (tptr tint)) tint)
                      (Eunop Oneg (Econst_int (Int.repr 3) tint) tint))
                    Sskip)
                  (Sifthenelse (Ebinop One
                                 (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                 (Ecast (Econst_int (Int.repr 0) tint)
                                   (tptr tvoid)) tint)
                    (Sassign
                      (Efield
                        (Ederef
                          (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                          (Tstruct __1442 noattr)) _lastErr tint)
                      (Eunop Oneg (Econst_int (Int.repr 3) tint) tint))
                    Sskip))
                (Sreturn (Some (Ecast (Econst_int (Int.repr 0) tint)
                                 (tptr tvoid)))))
              Sskip)
            (Ssequence
              (Ssequence
                (Sifthenelse (Ebinop One (Etempvar _bzerror (tptr tint))
                               (Ecast (Econst_int (Int.repr 0) tint)
                                 (tptr tvoid)) tint)
                  (Sassign (Ederef (Etempvar _bzerror (tptr tint)) tint)
                    (Econst_int (Int.repr 0) tint))
                  Sskip)
                (Sifthenelse (Ebinop One
                               (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                               (Ecast (Econst_int (Int.repr 0) tint)
                                 (tptr tvoid)) tint)
                  (Sassign
                    (Efield
                      (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                        (Tstruct __1442 noattr)) _lastErr tint)
                    (Econst_int (Int.repr 0) tint))
                  Sskip))
              (Ssequence
                (Sassign
                  (Efield
                    (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                      (Tstruct __1442 noattr)) _initialisedOk tuchar)
                  (Ecast (Econst_int (Int.repr 0) tint) tuchar))
                (Ssequence
                  (Sassign
                    (Efield
                      (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                        (Tstruct __1442 noattr)) _handle
                      (tptr (Tstruct __IO_FILE noattr)))
                    (Etempvar _f (tptr (Tstruct __IO_FILE noattr))))
                  (Ssequence
                    (Sassign
                      (Efield
                        (Ederef
                          (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                          (Tstruct __1442 noattr)) _bufN tint)
                      (Econst_int (Int.repr 0) tint))
                    (Ssequence
                      (Sassign
                        (Efield
                          (Ederef
                            (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                            (Tstruct __1442 noattr)) _writing tuchar)
                        (Ecast (Econst_int (Int.repr 0) tint) tuchar))
                      (Ssequence
                        (Sassign
                          (Efield
                            (Efield
                              (Ederef
                                (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                (Tstruct __1442 noattr)) _strm
                              (Tstruct __1173 noattr)) _bzalloc
                            (tptr (Tfunction
                                    ((tptr tvoid) :: tint :: tint :: nil)
                                    (tptr tvoid) cc_default)))
                          (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
                        (Ssequence
                          (Sassign
                            (Efield
                              (Efield
                                (Ederef
                                  (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                  (Tstruct __1442 noattr)) _strm
                                (Tstruct __1173 noattr)) _bzfree
                              (tptr (Tfunction
                                      ((tptr tvoid) :: (tptr tvoid) :: nil)
                                      tvoid cc_default)))
                            (Ecast (Econst_int (Int.repr 0) tint)
                              (tptr tvoid)))
                          (Ssequence
                            (Sassign
                              (Efield
                                (Efield
                                  (Ederef
                                    (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                    (Tstruct __1442 noattr)) _strm
                                  (Tstruct __1173 noattr)) _opaque
                                (tptr tvoid))
                              (Ecast (Econst_int (Int.repr 0) tint)
                                (tptr tvoid)))
                            (Ssequence
                              (Swhile
                                (Ebinop Ogt (Etempvar _nUnused tint)
                                  (Econst_int (Int.repr 0) tint) tint)
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'10
                                      (Efield
                                        (Ederef
                                          (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                          (Tstruct __1442 noattr)) _bufN
                                        tint))
                                    (Ssequence
                                      (Sset _t'11
                                        (Ederef
                                          (Ecast
                                            (Etempvar _unused (tptr tvoid))
                                            (tptr tuchar)) tuchar))
                                      (Sassign
                                        (Ederef
                                          (Ebinop Oadd
                                            (Efield
                                              (Ederef
                                                (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                                (Tstruct __1442 noattr)) _buf
                                              (tarray tschar 5000))
                                            (Etempvar _t'10 tint)
                                            (tptr tschar)) tschar)
                                        (Etempvar _t'11 tuchar))))
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'9
                                        (Efield
                                          (Ederef
                                            (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                            (Tstruct __1442 noattr)) _bufN
                                          tint))
                                      (Sassign
                                        (Efield
                                          (Ederef
                                            (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                            (Tstruct __1442 noattr)) _bufN
                                          tint)
                                        (Ebinop Oadd (Etempvar _t'9 tint)
                                          (Econst_int (Int.repr 1) tint)
                                          tint)))
                                    (Ssequence
                                      (Sset _unused
                                        (Ecast
                                          (Ebinop Oadd
                                            (Econst_int (Int.repr 1) tint)
                                            (Ecast
                                              (Etempvar _unused (tptr tvoid))
                                              (tptr tuchar)) (tptr tuchar))
                                          (tptr tvoid)))
                                      (Sset _nUnused
                                        (Ebinop Osub (Etempvar _nUnused tint)
                                          (Econst_int (Int.repr 1) tint)
                                          tint))))))
                              (Ssequence
                                (Ssequence
                                  (Scall (Some _t'7)
                                    (Evar _BZ2_bzDecompressInit (Tfunction
                                                                  ((tptr (Tstruct __1173 noattr)) ::
                                                                   tint ::
                                                                   tint ::
                                                                   nil) tint
                                                                  cc_default))
                                    ((Eaddrof
                                       (Efield
                                         (Ederef
                                           (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                           (Tstruct __1442 noattr)) _strm
                                         (Tstruct __1173 noattr))
                                       (tptr (Tstruct __1173 noattr))) ::
                                     (Etempvar _verbosity tint) ::
                                     (Etempvar _small tint) :: nil))
                                  (Sset _ret (Etempvar _t'7 tint)))
                                (Ssequence
                                  (Sifthenelse (Ebinop One
                                                 (Etempvar _ret tint)
                                                 (Econst_int (Int.repr 0) tint)
                                                 tint)
                                    (Ssequence
                                      (Ssequence
                                        (Sifthenelse (Ebinop One
                                                       (Etempvar _bzerror (tptr tint))
                                                       (Ecast
                                                         (Econst_int (Int.repr 0) tint)
                                                         (tptr tvoid)) tint)
                                          (Sassign
                                            (Ederef
                                              (Etempvar _bzerror (tptr tint))
                                              tint) (Etempvar _ret tint))
                                          Sskip)
                                        (Sifthenelse (Ebinop One
                                                       (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                                       (Ecast
                                                         (Econst_int (Int.repr 0) tint)
                                                         (tptr tvoid)) tint)
                                          (Sassign
                                            (Efield
                                              (Ederef
                                                (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                                (Tstruct __1442 noattr))
                                              _lastErr tint)
                                            (Etempvar _ret tint))
                                          Sskip))
                                      (Ssequence
                                        (Scall None
                                          (Evar _free (Tfunction
                                                        ((tptr tvoid) :: nil)
                                                        tvoid cc_default))
                                          ((Etempvar _bzf (tptr (Tstruct __1442 noattr))) ::
                                           nil))
                                        (Sreturn (Some (Ecast
                                                         (Econst_int (Int.repr 0) tint)
                                                         (tptr tvoid))))))
                                    Sskip)
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'8
                                        (Efield
                                          (Ederef
                                            (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                            (Tstruct __1442 noattr)) _bufN
                                          tint))
                                      (Sassign
                                        (Efield
                                          (Efield
                                            (Ederef
                                              (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                              (Tstruct __1442 noattr)) _strm
                                            (Tstruct __1173 noattr))
                                          _avail_in tuint)
                                        (Etempvar _t'8 tint)))
                                    (Ssequence
                                      (Sassign
                                        (Efield
                                          (Efield
                                            (Ederef
                                              (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                              (Tstruct __1442 noattr)) _strm
                                            (Tstruct __1173 noattr)) _next_in
                                          (tptr tschar))
                                        (Efield
                                          (Ederef
                                            (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                            (Tstruct __1442 noattr)) _buf
                                          (tarray tschar 5000)))
                                      (Ssequence
                                        (Sassign
                                          (Efield
                                            (Ederef
                                              (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                              (Tstruct __1442 noattr))
                                            _initialisedOk tuchar)
                                          (Ecast
                                            (Econst_int (Int.repr 1) tint)
                                            tuchar))
                                        (Sreturn (Some (Etempvar _bzf (tptr (Tstruct __1442 noattr)))))))))))))))))))))))))
|}.

Definition f_BZ2_bzReadClose := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_bzerror, (tptr tint)) :: (_b, (tptr tvoid)) :: nil);
  fn_vars := nil;
  fn_temps := ((_bzf, (tptr (Tstruct __1442 noattr))) :: (_t'2, tuchar) ::
               (_t'1, tuchar) :: nil);
  fn_body :=
(Ssequence
  (Sset _bzf
    (Ecast (Etempvar _b (tptr tvoid)) (tptr (Tstruct __1442 noattr))))
  (Ssequence
    (Ssequence
      (Sifthenelse (Ebinop One (Etempvar _bzerror (tptr tint))
                     (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                     tint)
        (Sassign (Ederef (Etempvar _bzerror (tptr tint)) tint)
          (Econst_int (Int.repr 0) tint))
        Sskip)
      (Sifthenelse (Ebinop One (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                     (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                     tint)
        (Sassign
          (Efield
            (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
              (Tstruct __1442 noattr)) _lastErr tint)
          (Econst_int (Int.repr 0) tint))
        Sskip))
    (Ssequence
      (Sifthenelse (Ebinop Oeq (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                     (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                     tint)
        (Ssequence
          (Ssequence
            (Sifthenelse (Ebinop One (Etempvar _bzerror (tptr tint))
                           (Ecast (Econst_int (Int.repr 0) tint)
                             (tptr tvoid)) tint)
              (Sassign (Ederef (Etempvar _bzerror (tptr tint)) tint)
                (Econst_int (Int.repr 0) tint))
              Sskip)
            (Sifthenelse (Ebinop One
                           (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                           (Ecast (Econst_int (Int.repr 0) tint)
                             (tptr tvoid)) tint)
              (Sassign
                (Efield
                  (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                    (Tstruct __1442 noattr)) _lastErr tint)
                (Econst_int (Int.repr 0) tint))
              Sskip))
          (Sreturn None))
        Sskip)
      (Ssequence
        (Ssequence
          (Sset _t'2
            (Efield
              (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                (Tstruct __1442 noattr)) _writing tuchar))
          (Sifthenelse (Etempvar _t'2 tuchar)
            (Ssequence
              (Ssequence
                (Sifthenelse (Ebinop One (Etempvar _bzerror (tptr tint))
                               (Ecast (Econst_int (Int.repr 0) tint)
                                 (tptr tvoid)) tint)
                  (Sassign (Ederef (Etempvar _bzerror (tptr tint)) tint)
                    (Eunop Oneg (Econst_int (Int.repr 1) tint) tint))
                  Sskip)
                (Sifthenelse (Ebinop One
                               (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                               (Ecast (Econst_int (Int.repr 0) tint)
                                 (tptr tvoid)) tint)
                  (Sassign
                    (Efield
                      (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                        (Tstruct __1442 noattr)) _lastErr tint)
                    (Eunop Oneg (Econst_int (Int.repr 1) tint) tint))
                  Sskip))
              (Sreturn None))
            Sskip))
        (Ssequence
          (Ssequence
            (Sset _t'1
              (Efield
                (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                  (Tstruct __1442 noattr)) _initialisedOk tuchar))
            (Sifthenelse (Etempvar _t'1 tuchar)
              (Scall None
                (Evar _BZ2_bzDecompressEnd (Tfunction
                                             ((tptr (Tstruct __1173 noattr)) ::
                                              nil) tint cc_default))
                ((Eaddrof
                   (Efield
                     (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                       (Tstruct __1442 noattr)) _strm
                     (Tstruct __1173 noattr)) (tptr (Tstruct __1173 noattr))) ::
                 nil))
              Sskip))
          (Scall None
            (Evar _free (Tfunction ((tptr tvoid) :: nil) tvoid cc_default))
            ((Etempvar _bzf (tptr (Tstruct __1442 noattr))) :: nil)))))))
|}.

Definition f_BZ2_bzRead := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_bzerror, (tptr tint)) :: (_b, (tptr tvoid)) ::
                (_buf, (tptr tvoid)) :: (_len, tint) :: nil);
  fn_vars := nil;
  fn_temps := ((_n, tint) :: (_ret, tint) ::
               (_bzf, (tptr (Tstruct __1442 noattr))) :: (_t'13, tint) ::
               (_t'12, tint) :: (_t'11, tuchar) :: (_t'10, tint) ::
               (_t'9, tint) :: (_t'8, tint) :: (_t'7, tuchar) ::
               (_t'6, tint) :: (_t'5, tint) :: (_t'4, tulong) ::
               (_t'3, tint) :: (_t'2, tint) :: (_t'1, tint) ::
               (_t'25, tuchar) ::
               (_t'24, (tptr (Tstruct __IO_FILE noattr))) ::
               (_t'23, (tptr (Tstruct __IO_FILE noattr))) ::
               (_t'22, tuint) ::
               (_t'21, (tptr (Tstruct __IO_FILE noattr))) ::
               (_t'20, (tptr (Tstruct __IO_FILE noattr))) :: (_t'19, tint) ::
               (_t'18, (tptr (Tstruct __IO_FILE noattr))) ::
               (_t'17, tuint) :: (_t'16, tuint) :: (_t'15, tuint) ::
               (_t'14, tuint) :: nil);
  fn_body :=
(Ssequence
  (Sset _bzf
    (Ecast (Etempvar _b (tptr tvoid)) (tptr (Tstruct __1442 noattr))))
  (Ssequence
    (Ssequence
      (Sifthenelse (Ebinop One (Etempvar _bzerror (tptr tint))
                     (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                     tint)
        (Sassign (Ederef (Etempvar _bzerror (tptr tint)) tint)
          (Econst_int (Int.repr 0) tint))
        Sskip)
      (Sifthenelse (Ebinop One (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                     (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                     tint)
        (Sassign
          (Efield
            (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
              (Tstruct __1442 noattr)) _lastErr tint)
          (Econst_int (Int.repr 0) tint))
        Sskip))
    (Ssequence
      (Ssequence
        (Ssequence
          (Sifthenelse (Ebinop Oeq
                         (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                         (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                         tint)
            (Sset _t'1 (Econst_int (Int.repr 1) tint))
            (Sset _t'1
              (Ecast
                (Ebinop Oeq (Etempvar _buf (tptr tvoid))
                  (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
                tbool)))
          (Sifthenelse (Etempvar _t'1 tint)
            (Sset _t'2 (Econst_int (Int.repr 1) tint))
            (Sset _t'2
              (Ecast
                (Ebinop Olt (Etempvar _len tint)
                  (Econst_int (Int.repr 0) tint) tint) tbool))))
        (Sifthenelse (Etempvar _t'2 tint)
          (Ssequence
            (Ssequence
              (Sifthenelse (Ebinop One (Etempvar _bzerror (tptr tint))
                             (Ecast (Econst_int (Int.repr 0) tint)
                               (tptr tvoid)) tint)
                (Sassign (Ederef (Etempvar _bzerror (tptr tint)) tint)
                  (Eunop Oneg (Econst_int (Int.repr 2) tint) tint))
                Sskip)
              (Sifthenelse (Ebinop One
                             (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                             (Ecast (Econst_int (Int.repr 0) tint)
                               (tptr tvoid)) tint)
                (Sassign
                  (Efield
                    (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                      (Tstruct __1442 noattr)) _lastErr tint)
                  (Eunop Oneg (Econst_int (Int.repr 2) tint) tint))
                Sskip))
            (Sreturn (Some (Econst_int (Int.repr 0) tint))))
          Sskip))
      (Ssequence
        (Ssequence
          (Sset _t'25
            (Efield
              (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                (Tstruct __1442 noattr)) _writing tuchar))
          (Sifthenelse (Etempvar _t'25 tuchar)
            (Ssequence
              (Ssequence
                (Sifthenelse (Ebinop One (Etempvar _bzerror (tptr tint))
                               (Ecast (Econst_int (Int.repr 0) tint)
                                 (tptr tvoid)) tint)
                  (Sassign (Ederef (Etempvar _bzerror (tptr tint)) tint)
                    (Eunop Oneg (Econst_int (Int.repr 1) tint) tint))
                  Sskip)
                (Sifthenelse (Ebinop One
                               (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                               (Ecast (Econst_int (Int.repr 0) tint)
                                 (tptr tvoid)) tint)
                  (Sassign
                    (Efield
                      (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                        (Tstruct __1442 noattr)) _lastErr tint)
                    (Eunop Oneg (Econst_int (Int.repr 1) tint) tint))
                  Sskip))
              (Sreturn (Some (Econst_int (Int.repr 0) tint))))
            Sskip))
        (Ssequence
          (Sifthenelse (Ebinop Oeq (Etempvar _len tint)
                         (Econst_int (Int.repr 0) tint) tint)
            (Ssequence
              (Ssequence
                (Sifthenelse (Ebinop One (Etempvar _bzerror (tptr tint))
                               (Ecast (Econst_int (Int.repr 0) tint)
                                 (tptr tvoid)) tint)
                  (Sassign (Ederef (Etempvar _bzerror (tptr tint)) tint)
                    (Econst_int (Int.repr 0) tint))
                  Sskip)
                (Sifthenelse (Ebinop One
                               (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                               (Ecast (Econst_int (Int.repr 0) tint)
                                 (tptr tvoid)) tint)
                  (Sassign
                    (Efield
                      (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                        (Tstruct __1442 noattr)) _lastErr tint)
                    (Econst_int (Int.repr 0) tint))
                  Sskip))
              (Sreturn (Some (Econst_int (Int.repr 0) tint))))
            Sskip)
          (Ssequence
            (Sassign
              (Efield
                (Efield
                  (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                    (Tstruct __1442 noattr)) _strm (Tstruct __1173 noattr))
                _avail_out tuint) (Etempvar _len tint))
            (Ssequence
              (Sassign
                (Efield
                  (Efield
                    (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                      (Tstruct __1442 noattr)) _strm (Tstruct __1173 noattr))
                  _next_out (tptr tschar)) (Etempvar _buf (tptr tvoid)))
              (Ssequence
                (Sloop
                  (Ssequence
                    Sskip
                    (Ssequence
                      (Ssequence
                        (Ssequence
                          (Sset _t'24
                            (Efield
                              (Ederef
                                (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                (Tstruct __1442 noattr)) _handle
                              (tptr (Tstruct __IO_FILE noattr))))
                          (Scall (Some _t'3)
                            (Evar _ferror (Tfunction
                                            ((tptr (Tstruct __IO_FILE noattr)) ::
                                             nil) tint cc_default))
                            ((Etempvar _t'24 (tptr (Tstruct __IO_FILE noattr))) ::
                             nil)))
                        (Sifthenelse (Etempvar _t'3 tint)
                          (Ssequence
                            (Ssequence
                              (Sifthenelse (Ebinop One
                                             (Etempvar _bzerror (tptr tint))
                                             (Ecast
                                               (Econst_int (Int.repr 0) tint)
                                               (tptr tvoid)) tint)
                                (Sassign
                                  (Ederef (Etempvar _bzerror (tptr tint))
                                    tint)
                                  (Eunop Oneg (Econst_int (Int.repr 6) tint)
                                    tint))
                                Sskip)
                              (Sifthenelse (Ebinop One
                                             (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                             (Ecast
                                               (Econst_int (Int.repr 0) tint)
                                               (tptr tvoid)) tint)
                                (Sassign
                                  (Efield
                                    (Ederef
                                      (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                      (Tstruct __1442 noattr)) _lastErr tint)
                                  (Eunop Oneg (Econst_int (Int.repr 6) tint)
                                    tint))
                                Sskip))
                            (Sreturn (Some (Econst_int (Int.repr 0) tint))))
                          Sskip))
                      (Ssequence
                        (Ssequence
                          (Ssequence
                            (Sset _t'22
                              (Efield
                                (Efield
                                  (Ederef
                                    (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                    (Tstruct __1442 noattr)) _strm
                                  (Tstruct __1173 noattr)) _avail_in tuint))
                            (Sifthenelse (Ebinop Oeq (Etempvar _t'22 tuint)
                                           (Econst_int (Int.repr 0) tint)
                                           tint)
                              (Ssequence
                                (Ssequence
                                  (Sset _t'23
                                    (Efield
                                      (Ederef
                                        (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                        (Tstruct __1442 noattr)) _handle
                                      (tptr (Tstruct __IO_FILE noattr))))
                                  (Scall (Some _t'7)
                                    (Evar _myfeof (Tfunction
                                                    ((tptr (Tstruct __IO_FILE noattr)) ::
                                                     nil) tuchar cc_default))
                                    ((Etempvar _t'23 (tptr (Tstruct __IO_FILE noattr))) ::
                                     nil)))
                                (Sset _t'6
                                  (Ecast
                                    (Eunop Onotbool (Etempvar _t'7 tuchar)
                                      tint) tbool)))
                              (Sset _t'6 (Econst_int (Int.repr 0) tint))))
                          (Sifthenelse (Etempvar _t'6 tint)
                            (Ssequence
                              (Ssequence
                                (Ssequence
                                  (Sset _t'21
                                    (Efield
                                      (Ederef
                                        (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                        (Tstruct __1442 noattr)) _handle
                                      (tptr (Tstruct __IO_FILE noattr))))
                                  (Scall (Some _t'4)
                                    (Evar _fread (Tfunction
                                                   ((tptr tvoid) :: tulong ::
                                                    tulong ::
                                                    (tptr (Tstruct __IO_FILE noattr)) ::
                                                    nil) tulong cc_default))
                                    ((Efield
                                       (Ederef
                                         (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                         (Tstruct __1442 noattr)) _buf
                                       (tarray tschar 5000)) ::
                                     (Esizeof tuchar tulong) ::
                                     (Econst_int (Int.repr 5000) tint) ::
                                     (Etempvar _t'21 (tptr (Tstruct __IO_FILE noattr))) ::
                                     nil)))
                                (Sset _n (Ecast (Etempvar _t'4 tulong) tint)))
                              (Ssequence
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'20
                                      (Efield
                                        (Ederef
                                          (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                          (Tstruct __1442 noattr)) _handle
                                        (tptr (Tstruct __IO_FILE noattr))))
                                    (Scall (Some _t'5)
                                      (Evar _ferror (Tfunction
                                                      ((tptr (Tstruct __IO_FILE noattr)) ::
                                                       nil) tint cc_default))
                                      ((Etempvar _t'20 (tptr (Tstruct __IO_FILE noattr))) ::
                                       nil)))
                                  (Sifthenelse (Etempvar _t'5 tint)
                                    (Ssequence
                                      (Ssequence
                                        (Sifthenelse (Ebinop One
                                                       (Etempvar _bzerror (tptr tint))
                                                       (Ecast
                                                         (Econst_int (Int.repr 0) tint)
                                                         (tptr tvoid)) tint)
                                          (Sassign
                                            (Ederef
                                              (Etempvar _bzerror (tptr tint))
                                              tint)
                                            (Eunop Oneg
                                              (Econst_int (Int.repr 6) tint)
                                              tint))
                                          Sskip)
                                        (Sifthenelse (Ebinop One
                                                       (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                                       (Ecast
                                                         (Econst_int (Int.repr 0) tint)
                                                         (tptr tvoid)) tint)
                                          (Sassign
                                            (Efield
                                              (Ederef
                                                (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                                (Tstruct __1442 noattr))
                                              _lastErr tint)
                                            (Eunop Oneg
                                              (Econst_int (Int.repr 6) tint)
                                              tint))
                                          Sskip))
                                      (Sreturn (Some (Econst_int (Int.repr 0) tint))))
                                    Sskip))
                                (Ssequence
                                  (Sassign
                                    (Efield
                                      (Ederef
                                        (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                        (Tstruct __1442 noattr)) _bufN tint)
                                    (Etempvar _n tint))
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'19
                                        (Efield
                                          (Ederef
                                            (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                            (Tstruct __1442 noattr)) _bufN
                                          tint))
                                      (Sassign
                                        (Efield
                                          (Efield
                                            (Ederef
                                              (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                              (Tstruct __1442 noattr)) _strm
                                            (Tstruct __1173 noattr))
                                          _avail_in tuint)
                                        (Etempvar _t'19 tint)))
                                    (Sassign
                                      (Efield
                                        (Efield
                                          (Ederef
                                            (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                            (Tstruct __1442 noattr)) _strm
                                          (Tstruct __1173 noattr)) _next_in
                                        (tptr tschar))
                                      (Efield
                                        (Ederef
                                          (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                          (Tstruct __1442 noattr)) _buf
                                        (tarray tschar 5000)))))))
                            Sskip))
                        (Ssequence
                          (Ssequence
                            (Scall (Some _t'8)
                              (Evar _BZ2_bzDecompress (Tfunction
                                                        ((tptr (Tstruct __1173 noattr)) ::
                                                         nil) tint
                                                        cc_default))
                              ((Eaddrof
                                 (Efield
                                   (Ederef
                                     (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                     (Tstruct __1442 noattr)) _strm
                                   (Tstruct __1173 noattr))
                                 (tptr (Tstruct __1173 noattr))) :: nil))
                            (Sset _ret (Etempvar _t'8 tint)))
                          (Ssequence
                            (Ssequence
                              (Sifthenelse (Ebinop One (Etempvar _ret tint)
                                             (Econst_int (Int.repr 0) tint)
                                             tint)
                                (Sset _t'9
                                  (Ecast
                                    (Ebinop One (Etempvar _ret tint)
                                      (Econst_int (Int.repr 4) tint) tint)
                                    tbool))
                                (Sset _t'9 (Econst_int (Int.repr 0) tint)))
                              (Sifthenelse (Etempvar _t'9 tint)
                                (Ssequence
                                  (Ssequence
                                    (Sifthenelse (Ebinop One
                                                   (Etempvar _bzerror (tptr tint))
                                                   (Ecast
                                                     (Econst_int (Int.repr 0) tint)
                                                     (tptr tvoid)) tint)
                                      (Sassign
                                        (Ederef
                                          (Etempvar _bzerror (tptr tint))
                                          tint) (Etempvar _ret tint))
                                      Sskip)
                                    (Sifthenelse (Ebinop One
                                                   (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                                   (Ecast
                                                     (Econst_int (Int.repr 0) tint)
                                                     (tptr tvoid)) tint)
                                      (Sassign
                                        (Efield
                                          (Ederef
                                            (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                            (Tstruct __1442 noattr)) _lastErr
                                          tint) (Etempvar _ret tint))
                                      Sskip))
                                  (Sreturn (Some (Econst_int (Int.repr 0) tint))))
                                Sskip))
                            (Ssequence
                              (Ssequence
                                (Ssequence
                                  (Ssequence
                                    (Sifthenelse (Ebinop Oeq
                                                   (Etempvar _ret tint)
                                                   (Econst_int (Int.repr 0) tint)
                                                   tint)
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'18
                                            (Efield
                                              (Ederef
                                                (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                                (Tstruct __1442 noattr))
                                              _handle
                                              (tptr (Tstruct __IO_FILE noattr))))
                                          (Scall (Some _t'11)
                                            (Evar _myfeof (Tfunction
                                                            ((tptr (Tstruct __IO_FILE noattr)) ::
                                                             nil) tuchar
                                                            cc_default))
                                            ((Etempvar _t'18 (tptr (Tstruct __IO_FILE noattr))) ::
                                             nil)))
                                        (Sset _t'10
                                          (Ecast (Etempvar _t'11 tuchar)
                                            tbool)))
                                      (Sset _t'10
                                        (Econst_int (Int.repr 0) tint)))
                                    (Sifthenelse (Etempvar _t'10 tint)
                                      (Ssequence
                                        (Sset _t'17
                                          (Efield
                                            (Efield
                                              (Ederef
                                                (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                                (Tstruct __1442 noattr))
                                              _strm (Tstruct __1173 noattr))
                                            _avail_in tuint))
                                        (Sset _t'12
                                          (Ecast
                                            (Ebinop Oeq
                                              (Etempvar _t'17 tuint)
                                              (Econst_int (Int.repr 0) tint)
                                              tint) tbool)))
                                      (Sset _t'12
                                        (Econst_int (Int.repr 0) tint))))
                                  (Sifthenelse (Etempvar _t'12 tint)
                                    (Ssequence
                                      (Sset _t'16
                                        (Efield
                                          (Efield
                                            (Ederef
                                              (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                              (Tstruct __1442 noattr)) _strm
                                            (Tstruct __1173 noattr))
                                          _avail_out tuint))
                                      (Sset _t'13
                                        (Ecast
                                          (Ebinop Ogt (Etempvar _t'16 tuint)
                                            (Econst_int (Int.repr 0) tint)
                                            tint) tbool)))
                                    (Sset _t'13
                                      (Econst_int (Int.repr 0) tint))))
                                (Sifthenelse (Etempvar _t'13 tint)
                                  (Ssequence
                                    (Ssequence
                                      (Sifthenelse (Ebinop One
                                                     (Etempvar _bzerror (tptr tint))
                                                     (Ecast
                                                       (Econst_int (Int.repr 0) tint)
                                                       (tptr tvoid)) tint)
                                        (Sassign
                                          (Ederef
                                            (Etempvar _bzerror (tptr tint))
                                            tint)
                                          (Eunop Oneg
                                            (Econst_int (Int.repr 7) tint)
                                            tint))
                                        Sskip)
                                      (Sifthenelse (Ebinop One
                                                     (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                                     (Ecast
                                                       (Econst_int (Int.repr 0) tint)
                                                       (tptr tvoid)) tint)
                                        (Sassign
                                          (Efield
                                            (Ederef
                                              (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                              (Tstruct __1442 noattr))
                                            _lastErr tint)
                                          (Eunop Oneg
                                            (Econst_int (Int.repr 7) tint)
                                            tint))
                                        Sskip))
                                    (Sreturn (Some (Econst_int (Int.repr 0) tint))))
                                  Sskip))
                              (Ssequence
                                (Sifthenelse (Ebinop Oeq (Etempvar _ret tint)
                                               (Econst_int (Int.repr 4) tint)
                                               tint)
                                  (Ssequence
                                    (Ssequence
                                      (Sifthenelse (Ebinop One
                                                     (Etempvar _bzerror (tptr tint))
                                                     (Ecast
                                                       (Econst_int (Int.repr 0) tint)
                                                       (tptr tvoid)) tint)
                                        (Sassign
                                          (Ederef
                                            (Etempvar _bzerror (tptr tint))
                                            tint)
                                          (Econst_int (Int.repr 4) tint))
                                        Sskip)
                                      (Sifthenelse (Ebinop One
                                                     (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                                     (Ecast
                                                       (Econst_int (Int.repr 0) tint)
                                                       (tptr tvoid)) tint)
                                        (Sassign
                                          (Efield
                                            (Ederef
                                              (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                              (Tstruct __1442 noattr))
                                            _lastErr tint)
                                          (Econst_int (Int.repr 4) tint))
                                        Sskip))
                                    (Ssequence
                                      (Sset _t'15
                                        (Efield
                                          (Efield
                                            (Ederef
                                              (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                              (Tstruct __1442 noattr)) _strm
                                            (Tstruct __1173 noattr))
                                          _avail_out tuint))
                                      (Sreturn (Some (Ebinop Osub
                                                       (Etempvar _len tint)
                                                       (Etempvar _t'15 tuint)
                                                       tuint)))))
                                  Sskip)
                                (Ssequence
                                  (Sset _t'14
                                    (Efield
                                      (Efield
                                        (Ederef
                                          (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                          (Tstruct __1442 noattr)) _strm
                                        (Tstruct __1173 noattr)) _avail_out
                                      tuint))
                                  (Sifthenelse (Ebinop Oeq
                                                 (Etempvar _t'14 tuint)
                                                 (Econst_int (Int.repr 0) tint)
                                                 tint)
                                    (Ssequence
                                      (Ssequence
                                        (Sifthenelse (Ebinop One
                                                       (Etempvar _bzerror (tptr tint))
                                                       (Ecast
                                                         (Econst_int (Int.repr 0) tint)
                                                         (tptr tvoid)) tint)
                                          (Sassign
                                            (Ederef
                                              (Etempvar _bzerror (tptr tint))
                                              tint)
                                            (Econst_int (Int.repr 0) tint))
                                          Sskip)
                                        (Sifthenelse (Ebinop One
                                                       (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                                       (Ecast
                                                         (Econst_int (Int.repr 0) tint)
                                                         (tptr tvoid)) tint)
                                          (Sassign
                                            (Efield
                                              (Ederef
                                                (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                                                (Tstruct __1442 noattr))
                                              _lastErr tint)
                                            (Econst_int (Int.repr 0) tint))
                                          Sskip))
                                      (Sreturn (Some (Etempvar _len tint))))
                                    Sskip)))))))))
                  Sskip)
                (Sreturn (Some (Econst_int (Int.repr 0) tint)))))))))))
|}.

Definition f_BZ2_bzReadGetUnused := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_bzerror, (tptr tint)) :: (_b, (tptr tvoid)) ::
                (_unused, (tptr (tptr tvoid))) :: (_nUnused, (tptr tint)) ::
                nil);
  fn_vars := nil;
  fn_temps := ((_bzf, (tptr (Tstruct __1442 noattr))) :: (_t'1, tint) ::
               (_t'4, tint) :: (_t'3, tuint) :: (_t'2, (tptr tschar)) :: nil);
  fn_body :=
(Ssequence
  (Sset _bzf
    (Ecast (Etempvar _b (tptr tvoid)) (tptr (Tstruct __1442 noattr))))
  (Ssequence
    (Sifthenelse (Ebinop Oeq (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                   (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
      (Ssequence
        (Ssequence
          (Sifthenelse (Ebinop One (Etempvar _bzerror (tptr tint))
                         (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                         tint)
            (Sassign (Ederef (Etempvar _bzerror (tptr tint)) tint)
              (Eunop Oneg (Econst_int (Int.repr 2) tint) tint))
            Sskip)
          (Sifthenelse (Ebinop One
                         (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                         (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                         tint)
            (Sassign
              (Efield
                (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                  (Tstruct __1442 noattr)) _lastErr tint)
              (Eunop Oneg (Econst_int (Int.repr 2) tint) tint))
            Sskip))
        (Sreturn None))
      Sskip)
    (Ssequence
      (Ssequence
        (Sset _t'4
          (Efield
            (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
              (Tstruct __1442 noattr)) _lastErr tint))
        (Sifthenelse (Ebinop One (Etempvar _t'4 tint)
                       (Econst_int (Int.repr 4) tint) tint)
          (Ssequence
            (Ssequence
              (Sifthenelse (Ebinop One (Etempvar _bzerror (tptr tint))
                             (Ecast (Econst_int (Int.repr 0) tint)
                               (tptr tvoid)) tint)
                (Sassign (Ederef (Etempvar _bzerror (tptr tint)) tint)
                  (Eunop Oneg (Econst_int (Int.repr 1) tint) tint))
                Sskip)
              (Sifthenelse (Ebinop One
                             (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                             (Ecast (Econst_int (Int.repr 0) tint)
                               (tptr tvoid)) tint)
                (Sassign
                  (Efield
                    (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                      (Tstruct __1442 noattr)) _lastErr tint)
                  (Eunop Oneg (Econst_int (Int.repr 1) tint) tint))
                Sskip))
            (Sreturn None))
          Sskip))
      (Ssequence
        (Ssequence
          (Sifthenelse (Ebinop Oeq (Etempvar _unused (tptr (tptr tvoid)))
                         (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                         tint)
            (Sset _t'1 (Econst_int (Int.repr 1) tint))
            (Sset _t'1
              (Ecast
                (Ebinop Oeq (Etempvar _nUnused (tptr tint))
                  (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
                tbool)))
          (Sifthenelse (Etempvar _t'1 tint)
            (Ssequence
              (Ssequence
                (Sifthenelse (Ebinop One (Etempvar _bzerror (tptr tint))
                               (Ecast (Econst_int (Int.repr 0) tint)
                                 (tptr tvoid)) tint)
                  (Sassign (Ederef (Etempvar _bzerror (tptr tint)) tint)
                    (Eunop Oneg (Econst_int (Int.repr 2) tint) tint))
                  Sskip)
                (Sifthenelse (Ebinop One
                               (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                               (Ecast (Econst_int (Int.repr 0) tint)
                                 (tptr tvoid)) tint)
                  (Sassign
                    (Efield
                      (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                        (Tstruct __1442 noattr)) _lastErr tint)
                    (Eunop Oneg (Econst_int (Int.repr 2) tint) tint))
                  Sskip))
              (Sreturn None))
            Sskip))
        (Ssequence
          (Ssequence
            (Sifthenelse (Ebinop One (Etempvar _bzerror (tptr tint))
                           (Ecast (Econst_int (Int.repr 0) tint)
                             (tptr tvoid)) tint)
              (Sassign (Ederef (Etempvar _bzerror (tptr tint)) tint)
                (Econst_int (Int.repr 0) tint))
              Sskip)
            (Sifthenelse (Ebinop One
                           (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                           (Ecast (Econst_int (Int.repr 0) tint)
                             (tptr tvoid)) tint)
              (Sassign
                (Efield
                  (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                    (Tstruct __1442 noattr)) _lastErr tint)
                (Econst_int (Int.repr 0) tint))
              Sskip))
          (Ssequence
            (Ssequence
              (Sset _t'3
                (Efield
                  (Efield
                    (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                      (Tstruct __1442 noattr)) _strm (Tstruct __1173 noattr))
                  _avail_in tuint))
              (Sassign (Ederef (Etempvar _nUnused (tptr tint)) tint)
                (Etempvar _t'3 tuint)))
            (Ssequence
              (Sset _t'2
                (Efield
                  (Efield
                    (Ederef (Etempvar _bzf (tptr (Tstruct __1442 noattr)))
                      (Tstruct __1442 noattr)) _strm (Tstruct __1173 noattr))
                  _next_in (tptr tschar)))
              (Sassign
                (Ederef (Etempvar _unused (tptr (tptr tvoid))) (tptr tvoid))
                (Etempvar _t'2 (tptr tschar))))))))))
|}.

Definition f_BZ2_bzBuffToBuffCompress := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_dest, (tptr tschar)) :: (_destLen, (tptr tuint)) ::
                (_source, (tptr tschar)) :: (_sourceLen, tuint) ::
                (_blockSize100k, tint) :: (_verbosity, tint) ::
                (_workFactor, tint) :: nil);
  fn_vars := ((_strm, (Tstruct __1173 noattr)) :: nil);
  fn_temps := ((_ret, tint) :: (_t'10, tint) :: (_t'9, tint) ::
               (_t'8, tint) :: (_t'7, tint) :: (_t'6, tint) ::
               (_t'5, tint) :: (_t'4, tint) :: (_t'3, tint) ::
               (_t'2, tint) :: (_t'1, tint) :: (_t'13, tuint) ::
               (_t'12, tuint) :: (_t'11, tuint) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Ssequence
      (Ssequence
        (Ssequence
          (Ssequence
            (Ssequence
              (Ssequence
                (Ssequence
                  (Sifthenelse (Ebinop Oeq (Etempvar _dest (tptr tschar))
                                 (Ecast (Econst_int (Int.repr 0) tint)
                                   (tptr tvoid)) tint)
                    (Sset _t'1 (Econst_int (Int.repr 1) tint))
                    (Sset _t'1
                      (Ecast
                        (Ebinop Oeq (Etempvar _destLen (tptr tuint))
                          (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                          tint) tbool)))
                  (Sifthenelse (Etempvar _t'1 tint)
                    (Sset _t'2 (Econst_int (Int.repr 1) tint))
                    (Sset _t'2
                      (Ecast
                        (Ebinop Oeq (Etempvar _source (tptr tschar))
                          (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                          tint) tbool))))
                (Sifthenelse (Etempvar _t'2 tint)
                  (Sset _t'3 (Econst_int (Int.repr 1) tint))
                  (Sset _t'3
                    (Ecast
                      (Ebinop Olt (Etempvar _blockSize100k tint)
                        (Econst_int (Int.repr 1) tint) tint) tbool))))
              (Sifthenelse (Etempvar _t'3 tint)
                (Sset _t'4 (Econst_int (Int.repr 1) tint))
                (Sset _t'4
                  (Ecast
                    (Ebinop Ogt (Etempvar _blockSize100k tint)
                      (Econst_int (Int.repr 9) tint) tint) tbool))))
            (Sifthenelse (Etempvar _t'4 tint)
              (Sset _t'5 (Econst_int (Int.repr 1) tint))
              (Sset _t'5
                (Ecast
                  (Ebinop Olt (Etempvar _verbosity tint)
                    (Econst_int (Int.repr 0) tint) tint) tbool))))
          (Sifthenelse (Etempvar _t'5 tint)
            (Sset _t'6 (Econst_int (Int.repr 1) tint))
            (Sset _t'6
              (Ecast
                (Ebinop Ogt (Etempvar _verbosity tint)
                  (Econst_int (Int.repr 4) tint) tint) tbool))))
        (Sifthenelse (Etempvar _t'6 tint)
          (Sset _t'7 (Econst_int (Int.repr 1) tint))
          (Sset _t'7
            (Ecast
              (Ebinop Olt (Etempvar _workFactor tint)
                (Econst_int (Int.repr 0) tint) tint) tbool))))
      (Sifthenelse (Etempvar _t'7 tint)
        (Sset _t'8 (Econst_int (Int.repr 1) tint))
        (Sset _t'8
          (Ecast
            (Ebinop Ogt (Etempvar _workFactor tint)
              (Econst_int (Int.repr 250) tint) tint) tbool))))
    (Sifthenelse (Etempvar _t'8 tint)
      (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 2) tint) tint)))
      Sskip))
  (Ssequence
    (Sifthenelse (Ebinop Oeq (Etempvar _workFactor tint)
                   (Econst_int (Int.repr 0) tint) tint)
      (Sset _workFactor (Econst_int (Int.repr 30) tint))
      Sskip)
    (Ssequence
      (Sassign
        (Efield (Evar _strm (Tstruct __1173 noattr)) _bzalloc
          (tptr (Tfunction ((tptr tvoid) :: tint :: tint :: nil) (tptr tvoid)
                  cc_default)))
        (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
      (Ssequence
        (Sassign
          (Efield (Evar _strm (Tstruct __1173 noattr)) _bzfree
            (tptr (Tfunction ((tptr tvoid) :: (tptr tvoid) :: nil) tvoid
                    cc_default)))
          (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
        (Ssequence
          (Sassign
            (Efield (Evar _strm (Tstruct __1173 noattr)) _opaque
              (tptr tvoid))
            (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
          (Ssequence
            (Ssequence
              (Scall (Some _t'9)
                (Evar _BZ2_bzCompressInit (Tfunction
                                            ((tptr (Tstruct __1173 noattr)) ::
                                             tint :: tint :: tint :: nil)
                                            tint cc_default))
                ((Eaddrof (Evar _strm (Tstruct __1173 noattr))
                   (tptr (Tstruct __1173 noattr))) ::
                 (Etempvar _blockSize100k tint) ::
                 (Etempvar _verbosity tint) :: (Etempvar _workFactor tint) ::
                 nil))
              (Sset _ret (Etempvar _t'9 tint)))
            (Ssequence
              (Sifthenelse (Ebinop One (Etempvar _ret tint)
                             (Econst_int (Int.repr 0) tint) tint)
                (Sreturn (Some (Etempvar _ret tint)))
                Sskip)
              (Ssequence
                (Sassign
                  (Efield (Evar _strm (Tstruct __1173 noattr)) _next_in
                    (tptr tschar)) (Etempvar _source (tptr tschar)))
                (Ssequence
                  (Sassign
                    (Efield (Evar _strm (Tstruct __1173 noattr)) _next_out
                      (tptr tschar)) (Etempvar _dest (tptr tschar)))
                  (Ssequence
                    (Sassign
                      (Efield (Evar _strm (Tstruct __1173 noattr)) _avail_in
                        tuint) (Etempvar _sourceLen tuint))
                    (Ssequence
                      (Ssequence
                        (Sset _t'13
                          (Ederef (Etempvar _destLen (tptr tuint)) tuint))
                        (Sassign
                          (Efield (Evar _strm (Tstruct __1173 noattr))
                            _avail_out tuint) (Etempvar _t'13 tuint)))
                      (Ssequence
                        (Ssequence
                          (Scall (Some _t'10)
                            (Evar _BZ2_bzCompress (Tfunction
                                                    ((tptr (Tstruct __1173 noattr)) ::
                                                     tint :: nil) tint
                                                    cc_default))
                            ((Eaddrof (Evar _strm (Tstruct __1173 noattr))
                               (tptr (Tstruct __1173 noattr))) ::
                             (Econst_int (Int.repr 2) tint) :: nil))
                          (Sset _ret (Etempvar _t'10 tint)))
                        (Ssequence
                          (Sifthenelse (Ebinop Oeq (Etempvar _ret tint)
                                         (Econst_int (Int.repr 3) tint) tint)
                            (Sgoto _output_overflow)
                            Sskip)
                          (Ssequence
                            (Sifthenelse (Ebinop One (Etempvar _ret tint)
                                           (Econst_int (Int.repr 4) tint)
                                           tint)
                              (Sgoto _errhandler)
                              Sskip)
                            (Ssequence
                              (Ssequence
                                (Sset _t'11
                                  (Ederef (Etempvar _destLen (tptr tuint))
                                    tuint))
                                (Ssequence
                                  (Sset _t'12
                                    (Efield
                                      (Evar _strm (Tstruct __1173 noattr))
                                      _avail_out tuint))
                                  (Sassign
                                    (Ederef (Etempvar _destLen (tptr tuint))
                                      tuint)
                                    (Ebinop Osub (Etempvar _t'11 tuint)
                                      (Etempvar _t'12 tuint) tuint))))
                              (Ssequence
                                (Scall None
                                  (Evar _BZ2_bzCompressEnd (Tfunction
                                                             ((tptr (Tstruct __1173 noattr)) ::
                                                              nil) tint
                                                             cc_default))
                                  ((Eaddrof
                                     (Evar _strm (Tstruct __1173 noattr))
                                     (tptr (Tstruct __1173 noattr))) :: nil))
                                (Ssequence
                                  (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                                  (Ssequence
                                    (Slabel _output_overflow
                                      (Scall None
                                        (Evar _BZ2_bzCompressEnd (Tfunction
                                                                   ((tptr (Tstruct __1173 noattr)) ::
                                                                    nil) tint
                                                                   cc_default))
                                        ((Eaddrof
                                           (Evar _strm (Tstruct __1173 noattr))
                                           (tptr (Tstruct __1173 noattr))) ::
                                         nil)))
                                    (Ssequence
                                      (Sreturn (Some (Eunop Oneg
                                                       (Econst_int (Int.repr 8) tint)
                                                       tint)))
                                      (Ssequence
                                        (Slabel _errhandler
                                          (Scall None
                                            (Evar _BZ2_bzCompressEnd 
                                            (Tfunction
                                              ((tptr (Tstruct __1173 noattr)) ::
                                               nil) tint cc_default))
                                            ((Eaddrof
                                               (Evar _strm (Tstruct __1173 noattr))
                                               (tptr (Tstruct __1173 noattr))) ::
                                             nil)))
                                        (Sreturn (Some (Etempvar _ret tint)))))))))))))))))))))))
|}.

Definition f_BZ2_bzBuffToBuffDecompress := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_dest, (tptr tschar)) :: (_destLen, (tptr tuint)) ::
                (_source, (tptr tschar)) :: (_sourceLen, tuint) ::
                (_small, tint) :: (_verbosity, tint) :: nil);
  fn_vars := ((_strm, (Tstruct __1173 noattr)) :: nil);
  fn_temps := ((_ret, tint) :: (_t'7, tint) :: (_t'6, tint) ::
               (_t'5, tint) :: (_t'4, tint) :: (_t'3, tint) ::
               (_t'2, tint) :: (_t'1, tint) :: (_t'11, tuint) ::
               (_t'10, tuint) :: (_t'9, tuint) :: (_t'8, tuint) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Ssequence
      (Ssequence
        (Ssequence
          (Ssequence
            (Sifthenelse (Ebinop Oeq (Etempvar _dest (tptr tschar))
                           (Ecast (Econst_int (Int.repr 0) tint)
                             (tptr tvoid)) tint)
              (Sset _t'1 (Econst_int (Int.repr 1) tint))
              (Sset _t'1
                (Ecast
                  (Ebinop Oeq (Etempvar _destLen (tptr tuint))
                    (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
                  tbool)))
            (Sifthenelse (Etempvar _t'1 tint)
              (Sset _t'2 (Econst_int (Int.repr 1) tint))
              (Sset _t'2
                (Ecast
                  (Ebinop Oeq (Etempvar _source (tptr tschar))
                    (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
                  tbool))))
          (Sifthenelse (Etempvar _t'2 tint)
            (Sset _t'3 (Econst_int (Int.repr 1) tint))
            (Sifthenelse (Ebinop One (Etempvar _small tint)
                           (Econst_int (Int.repr 0) tint) tint)
              (Ssequence
                (Sset _t'3
                  (Ecast
                    (Ebinop One (Etempvar _small tint)
                      (Econst_int (Int.repr 1) tint) tint) tbool))
                (Sset _t'3 (Ecast (Etempvar _t'3 tint) tbool)))
              (Sset _t'3 (Ecast (Econst_int (Int.repr 0) tint) tbool)))))
        (Sifthenelse (Etempvar _t'3 tint)
          (Sset _t'4 (Econst_int (Int.repr 1) tint))
          (Sset _t'4
            (Ecast
              (Ebinop Olt (Etempvar _verbosity tint)
                (Econst_int (Int.repr 0) tint) tint) tbool))))
      (Sifthenelse (Etempvar _t'4 tint)
        (Sset _t'5 (Econst_int (Int.repr 1) tint))
        (Sset _t'5
          (Ecast
            (Ebinop Ogt (Etempvar _verbosity tint)
              (Econst_int (Int.repr 4) tint) tint) tbool))))
    (Sifthenelse (Etempvar _t'5 tint)
      (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 2) tint) tint)))
      Sskip))
  (Ssequence
    (Sassign
      (Efield (Evar _strm (Tstruct __1173 noattr)) _bzalloc
        (tptr (Tfunction ((tptr tvoid) :: tint :: tint :: nil) (tptr tvoid)
                cc_default)))
      (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
    (Ssequence
      (Sassign
        (Efield (Evar _strm (Tstruct __1173 noattr)) _bzfree
          (tptr (Tfunction ((tptr tvoid) :: (tptr tvoid) :: nil) tvoid
                  cc_default)))
        (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
      (Ssequence
        (Sassign
          (Efield (Evar _strm (Tstruct __1173 noattr)) _opaque (tptr tvoid))
          (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
        (Ssequence
          (Ssequence
            (Scall (Some _t'6)
              (Evar _BZ2_bzDecompressInit (Tfunction
                                            ((tptr (Tstruct __1173 noattr)) ::
                                             tint :: tint :: nil) tint
                                            cc_default))
              ((Eaddrof (Evar _strm (Tstruct __1173 noattr))
                 (tptr (Tstruct __1173 noattr))) ::
               (Etempvar _verbosity tint) :: (Etempvar _small tint) :: nil))
            (Sset _ret (Etempvar _t'6 tint)))
          (Ssequence
            (Sifthenelse (Ebinop One (Etempvar _ret tint)
                           (Econst_int (Int.repr 0) tint) tint)
              (Sreturn (Some (Etempvar _ret tint)))
              Sskip)
            (Ssequence
              (Sassign
                (Efield (Evar _strm (Tstruct __1173 noattr)) _next_in
                  (tptr tschar)) (Etempvar _source (tptr tschar)))
              (Ssequence
                (Sassign
                  (Efield (Evar _strm (Tstruct __1173 noattr)) _next_out
                    (tptr tschar)) (Etempvar _dest (tptr tschar)))
                (Ssequence
                  (Sassign
                    (Efield (Evar _strm (Tstruct __1173 noattr)) _avail_in
                      tuint) (Etempvar _sourceLen tuint))
                  (Ssequence
                    (Ssequence
                      (Sset _t'11
                        (Ederef (Etempvar _destLen (tptr tuint)) tuint))
                      (Sassign
                        (Efield (Evar _strm (Tstruct __1173 noattr))
                          _avail_out tuint) (Etempvar _t'11 tuint)))
                    (Ssequence
                      (Ssequence
                        (Scall (Some _t'7)
                          (Evar _BZ2_bzDecompress (Tfunction
                                                    ((tptr (Tstruct __1173 noattr)) ::
                                                     nil) tint cc_default))
                          ((Eaddrof (Evar _strm (Tstruct __1173 noattr))
                             (tptr (Tstruct __1173 noattr))) :: nil))
                        (Sset _ret (Etempvar _t'7 tint)))
                      (Ssequence
                        (Sifthenelse (Ebinop Oeq (Etempvar _ret tint)
                                       (Econst_int (Int.repr 0) tint) tint)
                          (Sgoto _output_overflow_or_eof)
                          Sskip)
                        (Ssequence
                          (Sifthenelse (Ebinop One (Etempvar _ret tint)
                                         (Econst_int (Int.repr 4) tint) tint)
                            (Sgoto _errhandler)
                            Sskip)
                          (Ssequence
                            (Ssequence
                              (Sset _t'9
                                (Ederef (Etempvar _destLen (tptr tuint))
                                  tuint))
                              (Ssequence
                                (Sset _t'10
                                  (Efield
                                    (Evar _strm (Tstruct __1173 noattr))
                                    _avail_out tuint))
                                (Sassign
                                  (Ederef (Etempvar _destLen (tptr tuint))
                                    tuint)
                                  (Ebinop Osub (Etempvar _t'9 tuint)
                                    (Etempvar _t'10 tuint) tuint))))
                            (Ssequence
                              (Scall None
                                (Evar _BZ2_bzDecompressEnd (Tfunction
                                                             ((tptr (Tstruct __1173 noattr)) ::
                                                              nil) tint
                                                             cc_default))
                                ((Eaddrof
                                   (Evar _strm (Tstruct __1173 noattr))
                                   (tptr (Tstruct __1173 noattr))) :: nil))
                              (Ssequence
                                (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                                (Ssequence
                                  (Slabel _output_overflow_or_eof
                                    (Ssequence
                                      (Sset _t'8
                                        (Efield
                                          (Evar _strm (Tstruct __1173 noattr))
                                          _avail_out tuint))
                                      (Sifthenelse (Ebinop Ogt
                                                     (Etempvar _t'8 tuint)
                                                     (Econst_int (Int.repr 0) tint)
                                                     tint)
                                        (Ssequence
                                          (Scall None
                                            (Evar _BZ2_bzDecompressEnd 
                                            (Tfunction
                                              ((tptr (Tstruct __1173 noattr)) ::
                                               nil) tint cc_default))
                                            ((Eaddrof
                                               (Evar _strm (Tstruct __1173 noattr))
                                               (tptr (Tstruct __1173 noattr))) ::
                                             nil))
                                          (Sreturn (Some (Eunop Oneg
                                                           (Econst_int (Int.repr 7) tint)
                                                           tint))))
                                        (Ssequence
                                          (Scall None
                                            (Evar _BZ2_bzDecompressEnd 
                                            (Tfunction
                                              ((tptr (Tstruct __1173 noattr)) ::
                                               nil) tint cc_default))
                                            ((Eaddrof
                                               (Evar _strm (Tstruct __1173 noattr))
                                               (tptr (Tstruct __1173 noattr))) ::
                                             nil))
                                          (Sreturn (Some (Eunop Oneg
                                                           (Econst_int (Int.repr 8) tint)
                                                           tint)))))))
                                  (Ssequence
                                    (Slabel _errhandler
                                      (Scall None
                                        (Evar _BZ2_bzDecompressEnd (Tfunction
                                                                    ((tptr (Tstruct __1173 noattr)) ::
                                                                    nil) tint
                                                                    cc_default))
                                        ((Eaddrof
                                           (Evar _strm (Tstruct __1173 noattr))
                                           (tptr (Tstruct __1173 noattr))) ::
                                         nil)))
                                    (Sreturn (Some (Etempvar _ret tint)))))))))))))))))))))
|}.

Definition f_BZ2_bzlibVersion := {|
  fn_return := (tptr tschar);
  fn_callconv := cc_default;
  fn_params := nil;
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Evar ___stringlit_6 (tarray tschar 19))))
|}.

Definition f_bzopen_or_bzdopen := {|
  fn_return := (tptr tvoid);
  fn_callconv := cc_default;
  fn_params := ((_path, (tptr tschar)) :: (_fd, tint) ::
                (_mode, (tptr tschar)) :: (_open_mode, tint) :: nil);
  fn_vars := ((_bzerr, tint) :: (_unused, (tarray tschar 5000)) ::
              (_mode2, (tarray tschar 10)) :: nil);
  fn_temps := ((_blockSize100k, tint) :: (_writing, tint) ::
               (_fp, (tptr (Tstruct __IO_FILE noattr))) ::
               (_bzfp, (tptr tvoid)) :: (_verbosity, tint) ::
               (_workFactor, tint) :: (_smallMode, tint) ::
               (_nUnused, tint) :: (_t'10, tint) :: (_t'9, (tptr tvoid)) ::
               (_t'8, (tptr tvoid)) ::
               (_t'7, (tptr (Tstruct __IO_FILE noattr))) :: (_t'6, tint) ::
               (_t'5, tint) :: (_t'4, (tptr (Tstruct __IO_FILE noattr))) ::
               (_t'3, (tptr (Tstruct __IO_FILE noattr))) ::
               (_t'2, (tptr tschar)) :: (_t'1, (tptr (tptr tushort))) ::
               (_t'20, tschar) :: (_t'19, tschar) :: (_t'18, tushort) ::
               (_t'17, tschar) :: (_t'16, (tptr tushort)) ::
               (_t'15, tschar) ::
               (_t'14, (tptr (Tstruct __IO_FILE noattr))) ::
               (_t'13, (tptr (Tstruct __IO_FILE noattr))) ::
               (_t'12, (tptr (Tstruct __IO_FILE noattr))) ::
               (_t'11, (tptr (Tstruct __IO_FILE noattr))) :: nil);
  fn_body :=
(Ssequence
  (Sset _blockSize100k (Econst_int (Int.repr 9) tint))
  (Ssequence
    (Sset _writing (Econst_int (Int.repr 0) tint))
    (Ssequence
      (Sassign
        (Ederef
          (Ebinop Oadd (Evar _mode2 (tarray tschar 10))
            (Econst_int (Int.repr 0) tint) (tptr tschar)) tschar)
        (Econst_int (Int.repr 0) tint))
      (Ssequence
        (Sassign
          (Ederef
            (Ebinop Oadd (Evar _mode2 (tarray tschar 10))
              (Econst_int (Int.repr 1) tint) (tptr tschar)) tschar)
          (Econst_int (Int.repr 0) tint))
        (Ssequence
          (Sassign
            (Ederef
              (Ebinop Oadd (Evar _mode2 (tarray tschar 10))
                (Econst_int (Int.repr 2) tint) (tptr tschar)) tschar)
            (Econst_int (Int.repr 0) tint))
          (Ssequence
            (Sassign
              (Ederef
                (Ebinop Oadd (Evar _mode2 (tarray tschar 10))
                  (Econst_int (Int.repr 3) tint) (tptr tschar)) tschar)
              (Econst_int (Int.repr 0) tint))
            (Ssequence
              (Sassign
                (Ederef
                  (Ebinop Oadd (Evar _mode2 (tarray tschar 10))
                    (Econst_int (Int.repr 4) tint) (tptr tschar)) tschar)
                (Econst_int (Int.repr 0) tint))
              (Ssequence
                (Sassign
                  (Ederef
                    (Ebinop Oadd (Evar _mode2 (tarray tschar 10))
                      (Econst_int (Int.repr 5) tint) (tptr tschar)) tschar)
                  (Econst_int (Int.repr 0) tint))
                (Ssequence
                  (Sassign
                    (Ederef
                      (Ebinop Oadd (Evar _mode2 (tarray tschar 10))
                        (Econst_int (Int.repr 6) tint) (tptr tschar)) tschar)
                    (Econst_int (Int.repr 0) tint))
                  (Ssequence
                    (Sassign
                      (Ederef
                        (Ebinop Oadd (Evar _mode2 (tarray tschar 10))
                          (Econst_int (Int.repr 7) tint) (tptr tschar))
                        tschar) (Econst_int (Int.repr 0) tint))
                    (Ssequence
                      (Sassign
                        (Ederef
                          (Ebinop Oadd (Evar _mode2 (tarray tschar 10))
                            (Econst_int (Int.repr 8) tint) (tptr tschar))
                          tschar) (Econst_int (Int.repr 0) tint))
                      (Ssequence
                        (Sassign
                          (Ederef
                            (Ebinop Oadd (Evar _mode2 (tarray tschar 10))
                              (Econst_int (Int.repr 9) tint) (tptr tschar))
                            tschar) (Econst_int (Int.repr 0) tint))
                        (Ssequence
                          (Sset _fp
                            (Ecast (Econst_int (Int.repr 0) tint)
                              (tptr tvoid)))
                          (Ssequence
                            (Sset _bzfp
                              (Ecast (Econst_int (Int.repr 0) tint)
                                (tptr tvoid)))
                            (Ssequence
                              (Sset _verbosity
                                (Econst_int (Int.repr 0) tint))
                              (Ssequence
                                (Sset _workFactor
                                  (Econst_int (Int.repr 30) tint))
                                (Ssequence
                                  (Sset _smallMode
                                    (Econst_int (Int.repr 0) tint))
                                  (Ssequence
                                    (Sset _nUnused
                                      (Econst_int (Int.repr 0) tint))
                                    (Ssequence
                                      (Sifthenelse (Ebinop Oeq
                                                     (Etempvar _mode (tptr tschar))
                                                     (Ecast
                                                       (Econst_int (Int.repr 0) tint)
                                                       (tptr tvoid)) tint)
                                        (Sreturn (Some (Ecast
                                                         (Econst_int (Int.repr 0) tint)
                                                         (tptr tvoid))))
                                        Sskip)
                                      (Ssequence
                                        (Sloop
                                          (Ssequence
                                            (Ssequence
                                              (Sset _t'20
                                                (Ederef
                                                  (Etempvar _mode (tptr tschar))
                                                  tschar))
                                              (Sifthenelse (Etempvar _t'20 tschar)
                                                Sskip
                                                Sbreak))
                                            (Ssequence
                                              (Ssequence
                                                (Sset _t'15
                                                  (Ederef
                                                    (Etempvar _mode (tptr tschar))
                                                    tschar))
                                                (Sswitch (Etempvar _t'15 tschar)
                                                  (LScons (Some 114)
                                                    (Ssequence
                                                      (Sset _writing
                                                        (Econst_int (Int.repr 0) tint))
                                                      Sbreak)
                                                    (LScons (Some 119)
                                                      (Ssequence
                                                        (Sset _writing
                                                          (Econst_int (Int.repr 1) tint))
                                                        Sbreak)
                                                      (LScons (Some 115)
                                                        (Ssequence
                                                          (Sset _smallMode
                                                            (Econst_int (Int.repr 1) tint))
                                                          Sbreak)
                                                        (LScons None
                                                          (Ssequence
                                                            (Scall (Some _t'1)
                                                              (Evar ___ctype_b_loc 
                                                              (Tfunction nil
                                                                (tptr (tptr tushort))
                                                                cc_default))
                                                              nil)
                                                            (Ssequence
                                                              (Sset _t'16
                                                                (Ederef
                                                                  (Etempvar _t'1 (tptr (tptr tushort)))
                                                                  (tptr tushort)))
                                                              (Ssequence
                                                                (Sset _t'17
                                                                  (Ederef
                                                                    (Etempvar _mode (tptr tschar))
                                                                    tschar))
                                                                (Ssequence
                                                                  (Sset _t'18
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'16 (tptr tushort))
                                                                    (Ecast
                                                                    (Ecast
                                                                    (Etempvar _t'17 tschar)
                                                                    tuchar)
                                                                    tint)
                                                                    (tptr tushort))
                                                                    tushort))
                                                                  (Sifthenelse 
                                                                    (Ebinop Oand
                                                                    (Etempvar _t'18 tushort)
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 2048) tint)
                                                                    tushort)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sset _t'19
                                                                    (Ederef
                                                                    (Etempvar _mode (tptr tschar))
                                                                    tschar))
                                                                    (Sset _blockSize100k
                                                                    (Ebinop Osub
                                                                    (Etempvar _t'19 tschar)
                                                                    (Econst_int (Int.repr 48) tint)
                                                                    tint)))
                                                                    Sskip)))))
                                                          LSnil))))))
                                              (Sset _mode
                                                (Ebinop Oadd
                                                  (Etempvar _mode (tptr tschar))
                                                  (Econst_int (Int.repr 1) tint)
                                                  (tptr tschar)))))
                                          Sskip)
                                        (Ssequence
                                          (Ssequence
                                            (Sifthenelse (Etempvar _writing tint)
                                              (Sset _t'2
                                                (Ecast
                                                  (Evar ___stringlit_8 (tarray tschar 2))
                                                  (tptr tschar)))
                                              (Sset _t'2
                                                (Ecast
                                                  (Evar ___stringlit_7 (tarray tschar 2))
                                                  (tptr tschar))))
                                            (Scall None
                                              (Evar _strcat (Tfunction
                                                              ((tptr tschar) ::
                                                               (tptr tschar) ::
                                                               nil)
                                                              (tptr tschar)
                                                              cc_default))
                                              ((Evar _mode2 (tarray tschar 10)) ::
                                               (Etempvar _t'2 (tptr tschar)) ::
                                               nil)))
                                          (Ssequence
                                            (Scall None
                                              (Evar _strcat (Tfunction
                                                              ((tptr tschar) ::
                                                               (tptr tschar) ::
                                                               nil)
                                                              (tptr tschar)
                                                              cc_default))
                                              ((Evar _mode2 (tarray tschar 10)) ::
                                               (Evar ___stringlit_9 (tarray tschar 2)) ::
                                               nil))
                                            (Ssequence
                                              (Sifthenelse (Ebinop Oeq
                                                             (Etempvar _open_mode tint)
                                                             (Econst_int (Int.repr 0) tint)
                                                             tint)
                                                (Ssequence
                                                  (Sifthenelse (Ebinop Oeq
                                                                 (Etempvar _path (tptr tschar))
                                                                 (Ecast
                                                                   (Econst_int (Int.repr 0) tint)
                                                                   (tptr tvoid))
                                                                 tint)
                                                    (Sset _t'5
                                                      (Econst_int (Int.repr 1) tint))
                                                    (Ssequence
                                                      (Scall (Some _t'6)
                                                        (Evar _strcmp 
                                                        (Tfunction
                                                          ((tptr tschar) ::
                                                           (tptr tschar) ::
                                                           nil) tint
                                                          cc_default))
                                                        ((Etempvar _path (tptr tschar)) ::
                                                         (Evar ___stringlit_10 (tarray tschar 1)) ::
                                                         nil))
                                                      (Sset _t'5
                                                        (Ecast
                                                          (Ebinop Oeq
                                                            (Etempvar _t'6 tint)
                                                            (Econst_int (Int.repr 0) tint)
                                                            tint) tbool))))
                                                  (Sifthenelse (Etempvar _t'5 tint)
                                                    (Ssequence
                                                      (Sifthenelse (Etempvar _writing tint)
                                                        (Ssequence
                                                          (Sset _t'14
                                                            (Evar _stdout (tptr (Tstruct __IO_FILE noattr))))
                                                          (Sset _t'3
                                                            (Ecast
                                                              (Etempvar _t'14 (tptr (Tstruct __IO_FILE noattr)))
                                                              (tptr (Tstruct __IO_FILE noattr)))))
                                                        (Ssequence
                                                          (Sset _t'13
                                                            (Evar _stdin (tptr (Tstruct __IO_FILE noattr))))
                                                          (Sset _t'3
                                                            (Ecast
                                                              (Etempvar _t'13 (tptr (Tstruct __IO_FILE noattr)))
                                                              (tptr (Tstruct __IO_FILE noattr))))))
                                                      (Sset _fp
                                                        (Etempvar _t'3 (tptr (Tstruct __IO_FILE noattr)))))
                                                    (Ssequence
                                                      (Scall (Some _t'4)
                                                        (Evar _fopen64 
                                                        (Tfunction
                                                          ((tptr tschar) ::
                                                           (tptr tschar) ::
                                                           nil)
                                                          (tptr (Tstruct __IO_FILE noattr))
                                                          cc_default))
                                                        ((Etempvar _path (tptr tschar)) ::
                                                         (Evar _mode2 (tarray tschar 10)) ::
                                                         nil))
                                                      (Sset _fp
                                                        (Etempvar _t'4 (tptr (Tstruct __IO_FILE noattr)))))))
                                                (Ssequence
                                                  (Scall (Some _t'7)
                                                    (Evar _fdopen (Tfunction
                                                                    (tint ::
                                                                    (tptr tschar) ::
                                                                    nil)
                                                                    (tptr (Tstruct __IO_FILE noattr))
                                                                    cc_default))
                                                    ((Etempvar _fd tint) ::
                                                     (Evar _mode2 (tarray tschar 10)) ::
                                                     nil))
                                                  (Sset _fp
                                                    (Etempvar _t'7 (tptr (Tstruct __IO_FILE noattr))))))
                                              (Ssequence
                                                (Sifthenelse (Ebinop Oeq
                                                               (Etempvar _fp (tptr (Tstruct __IO_FILE noattr)))
                                                               (Ecast
                                                                 (Econst_int (Int.repr 0) tint)
                                                                 (tptr tvoid))
                                                               tint)
                                                  (Sreturn (Some (Ecast
                                                                   (Econst_int (Int.repr 0) tint)
                                                                   (tptr tvoid))))
                                                  Sskip)
                                                (Ssequence
                                                  (Sifthenelse (Etempvar _writing tint)
                                                    (Ssequence
                                                      (Sifthenelse (Ebinop Olt
                                                                    (Etempvar _blockSize100k tint)
                                                                    (Econst_int (Int.repr 1) tint)
                                                                    tint)
                                                        (Sset _blockSize100k
                                                          (Econst_int (Int.repr 1) tint))
                                                        Sskip)
                                                      (Ssequence
                                                        (Sifthenelse 
                                                          (Ebinop Ogt
                                                            (Etempvar _blockSize100k tint)
                                                            (Econst_int (Int.repr 9) tint)
                                                            tint)
                                                          (Sset _blockSize100k
                                                            (Econst_int (Int.repr 9) tint))
                                                          Sskip)
                                                        (Ssequence
                                                          (Scall (Some _t'8)
                                                            (Evar _BZ2_bzWriteOpen 
                                                            (Tfunction
                                                              ((tptr tint) ::
                                                               (tptr (Tstruct __IO_FILE noattr)) ::
                                                               tint ::
                                                               tint ::
                                                               tint :: nil)
                                                              (tptr tvoid)
                                                              cc_default))
                                                            ((Eaddrof
                                                               (Evar _bzerr tint)
                                                               (tptr tint)) ::
                                                             (Etempvar _fp (tptr (Tstruct __IO_FILE noattr))) ::
                                                             (Etempvar _blockSize100k tint) ::
                                                             (Etempvar _verbosity tint) ::
                                                             (Etempvar _workFactor tint) ::
                                                             nil))
                                                          (Sset _bzfp
                                                            (Etempvar _t'8 (tptr tvoid))))))
                                                    (Ssequence
                                                      (Scall (Some _t'9)
                                                        (Evar _BZ2_bzReadOpen 
                                                        (Tfunction
                                                          ((tptr tint) ::
                                                           (tptr (Tstruct __IO_FILE noattr)) ::
                                                           tint :: tint ::
                                                           (tptr tvoid) ::
                                                           tint :: nil)
                                                          (tptr tvoid)
                                                          cc_default))
                                                        ((Eaddrof
                                                           (Evar _bzerr tint)
                                                           (tptr tint)) ::
                                                         (Etempvar _fp (tptr (Tstruct __IO_FILE noattr))) ::
                                                         (Etempvar _verbosity tint) ::
                                                         (Etempvar _smallMode tint) ::
                                                         (Evar _unused (tarray tschar 5000)) ::
                                                         (Etempvar _nUnused tint) ::
                                                         nil))
                                                      (Sset _bzfp
                                                        (Etempvar _t'9 (tptr tvoid)))))
                                                  (Ssequence
                                                    (Sifthenelse (Ebinop Oeq
                                                                   (Etempvar _bzfp (tptr tvoid))
                                                                   (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr tvoid))
                                                                   tint)
                                                      (Ssequence
                                                        (Ssequence
                                                          (Ssequence
                                                            (Sset _t'11
                                                              (Evar _stdin (tptr (Tstruct __IO_FILE noattr))))
                                                            (Sifthenelse 
                                                              (Ebinop One
                                                                (Etempvar _fp (tptr (Tstruct __IO_FILE noattr)))
                                                                (Etempvar _t'11 (tptr (Tstruct __IO_FILE noattr)))
                                                                tint)
                                                              (Ssequence
                                                                (Sset _t'12
                                                                  (Evar _stdout (tptr (Tstruct __IO_FILE noattr))))
                                                                (Sset _t'10
                                                                  (Ecast
                                                                    (Ebinop One
                                                                    (Etempvar _fp (tptr (Tstruct __IO_FILE noattr)))
                                                                    (Etempvar _t'12 (tptr (Tstruct __IO_FILE noattr)))
                                                                    tint)
                                                                    tbool)))
                                                              (Sset _t'10
                                                                (Econst_int (Int.repr 0) tint))))
                                                          (Sifthenelse (Etempvar _t'10 tint)
                                                            (Scall None
                                                              (Evar _fclose 
                                                              (Tfunction
                                                                ((tptr (Tstruct __IO_FILE noattr)) ::
                                                                 nil) tint
                                                                cc_default))
                                                              ((Etempvar _fp (tptr (Tstruct __IO_FILE noattr))) ::
                                                               nil))
                                                            Sskip))
                                                        (Sreturn (Some 
                                                          (Ecast
                                                            (Econst_int (Int.repr 0) tint)
                                                            (tptr tvoid)))))
                                                      Sskip)
                                                    (Sreturn (Some (Etempvar _bzfp (tptr tvoid))))))))))))))))))))))))))))))
|}.

Definition f_BZ2_bzopen := {|
  fn_return := (tptr tvoid);
  fn_callconv := cc_default;
  fn_params := ((_path, (tptr tschar)) :: (_mode, (tptr tschar)) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, (tptr tvoid)) :: nil);
  fn_body :=
(Ssequence
  (Scall (Some _t'1)
    (Evar _bzopen_or_bzdopen (Tfunction
                               ((tptr tschar) :: tint :: (tptr tschar) ::
                                tint :: nil) (tptr tvoid) cc_default))
    ((Etempvar _path (tptr tschar)) ::
     (Eunop Oneg (Econst_int (Int.repr 1) tint) tint) ::
     (Etempvar _mode (tptr tschar)) :: (Econst_int (Int.repr 0) tint) :: nil))
  (Sreturn (Some (Etempvar _t'1 (tptr tvoid)))))
|}.

Definition f_BZ2_bzdopen := {|
  fn_return := (tptr tvoid);
  fn_callconv := cc_default;
  fn_params := ((_fd, tint) :: (_mode, (tptr tschar)) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, (tptr tvoid)) :: nil);
  fn_body :=
(Ssequence
  (Scall (Some _t'1)
    (Evar _bzopen_or_bzdopen (Tfunction
                               ((tptr tschar) :: tint :: (tptr tschar) ::
                                tint :: nil) (tptr tvoid) cc_default))
    ((Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) ::
     (Etempvar _fd tint) :: (Etempvar _mode (tptr tschar)) ::
     (Econst_int (Int.repr 1) tint) :: nil))
  (Sreturn (Some (Etempvar _t'1 (tptr tvoid)))))
|}.

Definition f_BZ2_bzread := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_b, (tptr tvoid)) :: (_buf, (tptr tvoid)) :: (_len, tint) ::
                nil);
  fn_vars := ((_bzerr, tint) :: nil);
  fn_temps := ((_nread, tint) :: (_t'2, tint) :: (_t'1, tint) ::
               (_t'5, tint) :: (_t'4, tint) :: (_t'3, tint) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'5
      (Efield
        (Ederef
          (Ecast (Etempvar _b (tptr tvoid)) (tptr (Tstruct __1442 noattr)))
          (Tstruct __1442 noattr)) _lastErr tint))
    (Sifthenelse (Ebinop Oeq (Etempvar _t'5 tint)
                   (Econst_int (Int.repr 4) tint) tint)
      (Sreturn (Some (Econst_int (Int.repr 0) tint)))
      Sskip))
  (Ssequence
    (Ssequence
      (Scall (Some _t'1)
        (Evar _BZ2_bzRead (Tfunction
                            ((tptr tint) :: (tptr tvoid) :: (tptr tvoid) ::
                             tint :: nil) tint cc_default))
        ((Eaddrof (Evar _bzerr tint) (tptr tint)) ::
         (Etempvar _b (tptr tvoid)) :: (Etempvar _buf (tptr tvoid)) ::
         (Etempvar _len tint) :: nil))
      (Sset _nread (Etempvar _t'1 tint)))
    (Ssequence
      (Ssequence
        (Sset _t'3 (Evar _bzerr tint))
        (Sifthenelse (Ebinop Oeq (Etempvar _t'3 tint)
                       (Econst_int (Int.repr 0) tint) tint)
          (Sset _t'2 (Econst_int (Int.repr 1) tint))
          (Ssequence
            (Sset _t'4 (Evar _bzerr tint))
            (Sset _t'2
              (Ecast
                (Ebinop Oeq (Etempvar _t'4 tint)
                  (Econst_int (Int.repr 4) tint) tint) tbool)))))
      (Sifthenelse (Etempvar _t'2 tint)
        (Sreturn (Some (Etempvar _nread tint)))
        (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 1) tint) tint)))))))
|}.

Definition f_BZ2_bzwrite := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_b, (tptr tvoid)) :: (_buf, (tptr tvoid)) :: (_len, tint) ::
                nil);
  fn_vars := ((_bzerr, tint) :: nil);
  fn_temps := ((_t'1, tint) :: nil);
  fn_body :=
(Ssequence
  (Scall None
    (Evar _BZ2_bzWrite (Tfunction
                         ((tptr tint) :: (tptr tvoid) :: (tptr tvoid) ::
                          tint :: nil) tvoid cc_default))
    ((Eaddrof (Evar _bzerr tint) (tptr tint)) ::
     (Etempvar _b (tptr tvoid)) :: (Etempvar _buf (tptr tvoid)) ::
     (Etempvar _len tint) :: nil))
  (Ssequence
    (Sset _t'1 (Evar _bzerr tint))
    (Sifthenelse (Ebinop Oeq (Etempvar _t'1 tint)
                   (Econst_int (Int.repr 0) tint) tint)
      (Sreturn (Some (Etempvar _len tint)))
      (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 1) tint) tint))))))
|}.

Definition f_BZ2_bzflush := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_b, (tptr tvoid)) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Econst_int (Int.repr 0) tint)))
|}.

Definition f_BZ2_bzclose := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_b, (tptr tvoid)) :: nil);
  fn_vars := ((_bzerr, tint) :: nil);
  fn_temps := ((_fp, (tptr (Tstruct __IO_FILE noattr))) :: (_t'1, tint) ::
               (_t'5, tint) :: (_t'4, tuchar) ::
               (_t'3, (tptr (Tstruct __IO_FILE noattr))) ::
               (_t'2, (tptr (Tstruct __IO_FILE noattr))) :: nil);
  fn_body :=
(Ssequence
  (Sifthenelse (Ebinop Oeq (Etempvar _b (tptr tvoid))
                 (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
    (Sreturn None)
    Sskip)
  (Ssequence
    (Sset _fp
      (Efield
        (Ederef
          (Ecast (Etempvar _b (tptr tvoid)) (tptr (Tstruct __1442 noattr)))
          (Tstruct __1442 noattr)) _handle (tptr (Tstruct __IO_FILE noattr))))
    (Ssequence
      (Ssequence
        (Sset _t'4
          (Efield
            (Ederef
              (Ecast (Etempvar _b (tptr tvoid))
                (tptr (Tstruct __1442 noattr))) (Tstruct __1442 noattr))
            _writing tuchar))
        (Sifthenelse (Etempvar _t'4 tuchar)
          (Ssequence
            (Scall None
              (Evar _BZ2_bzWriteClose (Tfunction
                                        ((tptr tint) :: (tptr tvoid) ::
                                         tint :: (tptr tuint) ::
                                         (tptr tuint) :: nil) tvoid
                                        cc_default))
              ((Eaddrof (Evar _bzerr tint) (tptr tint)) ::
               (Etempvar _b (tptr tvoid)) ::
               (Econst_int (Int.repr 0) tint) ::
               (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) ::
               (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) :: nil))
            (Ssequence
              (Sset _t'5 (Evar _bzerr tint))
              (Sifthenelse (Ebinop One (Etempvar _t'5 tint)
                             (Econst_int (Int.repr 0) tint) tint)
                (Scall None
                  (Evar _BZ2_bzWriteClose (Tfunction
                                            ((tptr tint) :: (tptr tvoid) ::
                                             tint :: (tptr tuint) ::
                                             (tptr tuint) :: nil) tvoid
                                            cc_default))
                  ((Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) ::
                   (Etempvar _b (tptr tvoid)) ::
                   (Econst_int (Int.repr 1) tint) ::
                   (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) ::
                   (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) ::
                   nil))
                Sskip)))
          (Scall None
            (Evar _BZ2_bzReadClose (Tfunction
                                     ((tptr tint) :: (tptr tvoid) :: nil)
                                     tvoid cc_default))
            ((Eaddrof (Evar _bzerr tint) (tptr tint)) ::
             (Etempvar _b (tptr tvoid)) :: nil))))
      (Ssequence
        (Ssequence
          (Sset _t'2 (Evar _stdin (tptr (Tstruct __IO_FILE noattr))))
          (Sifthenelse (Ebinop One
                         (Etempvar _fp (tptr (Tstruct __IO_FILE noattr)))
                         (Etempvar _t'2 (tptr (Tstruct __IO_FILE noattr)))
                         tint)
            (Ssequence
              (Sset _t'3 (Evar _stdout (tptr (Tstruct __IO_FILE noattr))))
              (Sset _t'1
                (Ecast
                  (Ebinop One
                    (Etempvar _fp (tptr (Tstruct __IO_FILE noattr)))
                    (Etempvar _t'3 (tptr (Tstruct __IO_FILE noattr))) tint)
                  tbool)))
            (Sset _t'1 (Econst_int (Int.repr 0) tint))))
        (Sifthenelse (Etempvar _t'1 tint)
          (Scall None
            (Evar _fclose (Tfunction
                            ((tptr (Tstruct __IO_FILE noattr)) :: nil) tint
                            cc_default))
            ((Etempvar _fp (tptr (Tstruct __IO_FILE noattr))) :: nil))
          Sskip)))))
|}.

Definition v_bzerrorstrings := {|
  gvar_info := (tarray (tptr tschar) 16);
  gvar_init := (Init_addrof ___stringlit_21 (Ptrofs.repr 0) ::
                Init_addrof ___stringlit_20 (Ptrofs.repr 0) ::
                Init_addrof ___stringlit_19 (Ptrofs.repr 0) ::
                Init_addrof ___stringlit_18 (Ptrofs.repr 0) ::
                Init_addrof ___stringlit_17 (Ptrofs.repr 0) ::
                Init_addrof ___stringlit_16 (Ptrofs.repr 0) ::
                Init_addrof ___stringlit_15 (Ptrofs.repr 0) ::
                Init_addrof ___stringlit_14 (Ptrofs.repr 0) ::
                Init_addrof ___stringlit_13 (Ptrofs.repr 0) ::
                Init_addrof ___stringlit_12 (Ptrofs.repr 0) ::
                Init_addrof ___stringlit_11 (Ptrofs.repr 0) ::
                Init_addrof ___stringlit_11 (Ptrofs.repr 0) ::
                Init_addrof ___stringlit_11 (Ptrofs.repr 0) ::
                Init_addrof ___stringlit_11 (Ptrofs.repr 0) ::
                Init_addrof ___stringlit_11 (Ptrofs.repr 0) ::
                Init_addrof ___stringlit_11 (Ptrofs.repr 0) :: nil);
  gvar_readonly := false;
  gvar_volatile := false
|}.

Definition f_BZ2_bzerror := {|
  fn_return := (tptr tschar);
  fn_callconv := cc_default;
  fn_params := ((_b, (tptr tvoid)) :: (_errnum, (tptr tint)) :: nil);
  fn_vars := nil;
  fn_temps := ((_err, tint) :: (_t'1, (tptr tschar)) :: nil);
  fn_body :=
(Ssequence
  (Sset _err
    (Efield
      (Ederef
        (Ecast (Etempvar _b (tptr tvoid)) (tptr (Tstruct __1442 noattr)))
        (Tstruct __1442 noattr)) _lastErr tint))
  (Ssequence
    (Sifthenelse (Ebinop Ogt (Etempvar _err tint)
                   (Econst_int (Int.repr 0) tint) tint)
      (Sset _err (Econst_int (Int.repr 0) tint))
      Sskip)
    (Ssequence
      (Sassign (Ederef (Etempvar _errnum (tptr tint)) tint)
        (Etempvar _err tint))
      (Ssequence
        (Sset _t'1
          (Ederef
            (Ebinop Oadd (Evar _bzerrorstrings (tarray (tptr tschar) 16))
              (Ebinop Omul (Etempvar _err tint)
                (Eunop Oneg (Econst_int (Int.repr 1) tint) tint) tint)
              (tptr (tptr tschar))) (tptr tschar)))
        (Sreturn (Some (Etempvar _t'1 (tptr tschar))))))))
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
   noattr ::
 Composite __1313 Struct
   (Member_plain _strm (tptr (Tstruct __1173 noattr)) ::
    Member_plain _state tint :: Member_plain _state_out_ch tuchar ::
    Member_plain _state_out_len tint ::
    Member_plain _blockRandomised tuchar :: Member_plain _rNToGo tint ::
    Member_plain _rTPos tint :: Member_plain _bsBuff tuint ::
    Member_plain _bsLive tint :: Member_plain _blockSize100k tint ::
    Member_plain _smallDecompress tuchar :: Member_plain _currBlockNo tint ::
    Member_plain _verbosity tint :: Member_plain _origPtr tint ::
    Member_plain _tPos tuint :: Member_plain _k0 tint ::
    Member_plain _unzftab (tarray tint 256) ::
    Member_plain _nblock_used tint ::
    Member_plain _cftab (tarray tint 257) ::
    Member_plain _cftabCopy (tarray tint 257) ::
    Member_plain _tt (tptr tuint) :: Member_plain _ll16 (tptr tushort) ::
    Member_plain _ll4 (tptr tuchar) :: Member_plain _storedBlockCRC tuint ::
    Member_plain _storedCombinedCRC tuint ::
    Member_plain _calculatedBlockCRC tuint ::
    Member_plain _calculatedCombinedCRC tuint :: Member_plain _nInUse tint ::
    Member_plain _inUse (tarray tuchar 256) ::
    Member_plain _inUse16 (tarray tuchar 16) ::
    Member_plain _seqToUnseq (tarray tuchar 256) ::
    Member_plain _mtfa (tarray tuchar 4096) ::
    Member_plain _mtfbase (tarray tint 16) ::
    Member_plain _selector (tarray tuchar 18002) ::
    Member_plain _selectorMtf (tarray tuchar 18002) ::
    Member_plain _len (tarray (tarray tuchar 258) 6) ::
    Member_plain _limit (tarray (tarray tint 258) 6) ::
    Member_plain _base (tarray (tarray tint 258) 6) ::
    Member_plain _perm (tarray (tarray tint 258) 6) ::
    Member_plain _minLens (tarray tint 6) :: Member_plain _save_i tint ::
    Member_plain _save_j tint :: Member_plain _save_t tint ::
    Member_plain _save_alphaSize tint :: Member_plain _save_nGroups tint ::
    Member_plain _save_nSelectors tint :: Member_plain _save_EOB tint ::
    Member_plain _save_groupNo tint :: Member_plain _save_groupPos tint ::
    Member_plain _save_nextSym tint :: Member_plain _save_nblockMAX tint ::
    Member_plain _save_nblock tint :: Member_plain _save_es tint ::
    Member_plain _save_N tint :: Member_plain _save_curr tint ::
    Member_plain _save_zt tint :: Member_plain _save_zn tint ::
    Member_plain _save_zvec tint :: Member_plain _save_zj tint ::
    Member_plain _save_gSel tint :: Member_plain _save_gMinlen tint ::
    Member_plain _save_gLimit (tptr tint) ::
    Member_plain _save_gBase (tptr tint) ::
    Member_plain _save_gPerm (tptr tint) :: nil)
   noattr ::
 Composite __1442 Struct
   (Member_plain _handle (tptr (Tstruct __IO_FILE noattr)) ::
    Member_plain _buf (tarray tschar 5000) :: Member_plain _bufN tint ::
    Member_plain _writing tuchar ::
    Member_plain _strm (Tstruct __1173 noattr) ::
    Member_plain _lastErr tint :: Member_plain _initialisedOk tuchar :: nil)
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
     cc_default)) :: (___stringlit_7, Gvar v___stringlit_7) ::
 (___stringlit_17, Gvar v___stringlit_17) ::
 (___stringlit_6, Gvar v___stringlit_6) ::
 (___stringlit_4, Gvar v___stringlit_4) ::
 (___stringlit_5, Gvar v___stringlit_5) ::
 (___stringlit_3, Gvar v___stringlit_3) ::
 (___stringlit_9, Gvar v___stringlit_9) ::
 (___stringlit_20, Gvar v___stringlit_20) ::
 (___stringlit_18, Gvar v___stringlit_18) ::
 (___stringlit_21, Gvar v___stringlit_21) ::
 (___stringlit_11, Gvar v___stringlit_11) ::
 (___stringlit_15, Gvar v___stringlit_15) ::
 (___stringlit_1, Gvar v___stringlit_1) ::
 (___stringlit_2, Gvar v___stringlit_2) ::
 (___stringlit_12, Gvar v___stringlit_12) ::
 (___stringlit_19, Gvar v___stringlit_19) ::
 (___stringlit_13, Gvar v___stringlit_13) ::
 (___stringlit_14, Gvar v___stringlit_14) ::
 (___stringlit_8, Gvar v___stringlit_8) ::
 (___stringlit_10, Gvar v___stringlit_10) ::
 (___stringlit_16, Gvar v___stringlit_16) ::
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
 (_malloc, Gfun(External EF_malloc (tulong :: nil) (tptr tvoid) cc_default)) ::
 (_free, Gfun(External EF_free ((tptr tvoid) :: nil) tvoid cc_default)) ::
 (_exit,
   Gfun(External (EF_external "exit"
                   (mksignature (AST.Xint :: nil) AST.Xvoid cc_default))
     (tint :: nil) tvoid cc_default)) :: (_stdin, Gvar v_stdin) ::
 (_stdout, Gvar v_stdout) :: (_stderr, Gvar v_stderr) ::
 (_fclose,
   Gfun(External (EF_external "fclose"
                   (mksignature (AST.Xptr :: nil) AST.Xint cc_default))
     ((tptr (Tstruct __IO_FILE noattr)) :: nil) tint cc_default)) ::
 (_fflush,
   Gfun(External (EF_external "fflush"
                   (mksignature (AST.Xptr :: nil) AST.Xint cc_default))
     ((tptr (Tstruct __IO_FILE noattr)) :: nil) tint cc_default)) ::
 (_fopen64,
   Gfun(External (EF_external "fopen64"
                   (mksignature (AST.Xptr :: AST.Xptr :: nil) AST.Xptr
                     cc_default)) ((tptr tschar) :: (tptr tschar) :: nil)
     (tptr (Tstruct __IO_FILE noattr)) cc_default)) ::
 (_fdopen,
   Gfun(External (EF_external "fdopen"
                   (mksignature (AST.Xint :: AST.Xptr :: nil) AST.Xptr
                     cc_default)) (tint :: (tptr tschar) :: nil)
     (tptr (Tstruct __IO_FILE noattr)) cc_default)) ::
 (_fprintf,
   Gfun(External (EF_external "fprintf"
                   (mksignature (AST.Xptr :: AST.Xptr :: nil) AST.Xint
                     {|cc_vararg:=(Some 2); cc_unproto:=false; cc_structret:=false|}))
     ((tptr (Tstruct __IO_FILE noattr)) :: (tptr tschar) :: nil) tint
     {|cc_vararg:=(Some 2); cc_unproto:=false; cc_structret:=false|})) ::
 (_fgetc,
   Gfun(External (EF_external "fgetc"
                   (mksignature (AST.Xptr :: nil) AST.Xint cc_default))
     ((tptr (Tstruct __IO_FILE noattr)) :: nil) tint cc_default)) ::
 (_ungetc,
   Gfun(External (EF_external "ungetc"
                   (mksignature (AST.Xint :: AST.Xptr :: nil) AST.Xint
                     cc_default))
     (tint :: (tptr (Tstruct __IO_FILE noattr)) :: nil) tint cc_default)) ::
 (_fread,
   Gfun(External (EF_external "fread"
                   (mksignature
                     (AST.Xptr :: AST.Xlong :: AST.Xlong :: AST.Xptr :: nil)
                     AST.Xlong cc_default))
     ((tptr tvoid) :: tulong :: tulong ::
      (tptr (Tstruct __IO_FILE noattr)) :: nil) tulong cc_default)) ::
 (_fwrite,
   Gfun(External (EF_external "fwrite"
                   (mksignature
                     (AST.Xptr :: AST.Xlong :: AST.Xlong :: AST.Xptr :: nil)
                     AST.Xlong cc_default))
     ((tptr tvoid) :: tulong :: tulong ::
      (tptr (Tstruct __IO_FILE noattr)) :: nil) tulong cc_default)) ::
 (_ferror,
   Gfun(External (EF_external "ferror"
                   (mksignature (AST.Xptr :: nil) AST.Xint cc_default))
     ((tptr (Tstruct __IO_FILE noattr)) :: nil) tint cc_default)) ::
 (___ctype_b_loc,
   Gfun(External (EF_external "__ctype_b_loc"
                   (mksignature nil AST.Xptr cc_default)) nil
     (tptr (tptr tushort)) cc_default)) ::
 (_strcat,
   Gfun(External (EF_external "strcat"
                   (mksignature (AST.Xptr :: AST.Xptr :: nil) AST.Xptr
                     cc_default)) ((tptr tschar) :: (tptr tschar) :: nil)
     (tptr tschar) cc_default)) ::
 (_strcmp,
   Gfun(External (EF_external "strcmp"
                   (mksignature (AST.Xptr :: AST.Xptr :: nil) AST.Xint
                     cc_default)) ((tptr tschar) :: (tptr tschar) :: nil)
     tint cc_default)) :: (_BZ2_rNums, Gvar v_BZ2_rNums) ::
 (_BZ2_crc32Table, Gvar v_BZ2_crc32Table) ::
 (_BZ2_compressBlock,
   Gfun(External (EF_external "BZ2_compressBlock"
                   (mksignature (AST.Xptr :: AST.Xint8unsigned :: nil)
                     AST.Xvoid cc_default))
     ((tptr (Tstruct __1293 noattr)) :: tuchar :: nil) tvoid cc_default)) ::
 (_BZ2_decompress,
   Gfun(External (EF_external "BZ2_decompress"
                   (mksignature (AST.Xptr :: nil) AST.Xint cc_default))
     ((tptr (Tstruct __1313 noattr)) :: nil) tint cc_default)) ::
 (_BZ2_bz__AssertH__fail, Gfun(Internal f_BZ2_bz__AssertH__fail)) ::
 (_bz_config_ok, Gfun(Internal f_bz_config_ok)) ::
 (_default_bzalloc, Gfun(Internal f_default_bzalloc)) ::
 (_default_bzfree, Gfun(Internal f_default_bzfree)) ::
 (_prepare_new_block, Gfun(Internal f_prepare_new_block)) ::
 (_init_RL, Gfun(Internal f_init_RL)) ::
 (_isempty_RL, Gfun(Internal f_isempty_RL)) ::
 (_BZ2_bzCompressInit, Gfun(Internal f_BZ2_bzCompressInit)) ::
 (_add_pair_to_block, Gfun(Internal f_add_pair_to_block)) ::
 (_flush_RL, Gfun(Internal f_flush_RL)) ::
 (_copy_input_until_stop, Gfun(Internal f_copy_input_until_stop)) ::
 (_copy_output_until_stop, Gfun(Internal f_copy_output_until_stop)) ::
 (_handle_compress, Gfun(Internal f_handle_compress)) ::
 (_BZ2_bzCompress, Gfun(Internal f_BZ2_bzCompress)) ::
 (_BZ2_bzCompressEnd, Gfun(Internal f_BZ2_bzCompressEnd)) ::
 (_BZ2_bzDecompressInit, Gfun(Internal f_BZ2_bzDecompressInit)) ::
 (_unRLE_obuf_to_output_FAST, Gfun(Internal f_unRLE_obuf_to_output_FAST)) ::
 (_BZ2_indexIntoF, Gfun(Internal f_BZ2_indexIntoF)) ::
 (_unRLE_obuf_to_output_SMALL, Gfun(Internal f_unRLE_obuf_to_output_SMALL)) ::
 (_BZ2_bzDecompress, Gfun(Internal f_BZ2_bzDecompress)) ::
 (_BZ2_bzDecompressEnd, Gfun(Internal f_BZ2_bzDecompressEnd)) ::
 (_myfeof, Gfun(Internal f_myfeof)) ::
 (_BZ2_bzWriteOpen, Gfun(Internal f_BZ2_bzWriteOpen)) ::
 (_BZ2_bzWrite, Gfun(Internal f_BZ2_bzWrite)) ::
 (_BZ2_bzWriteClose, Gfun(Internal f_BZ2_bzWriteClose)) ::
 (_BZ2_bzWriteClose64, Gfun(Internal f_BZ2_bzWriteClose64)) ::
 (_BZ2_bzReadOpen, Gfun(Internal f_BZ2_bzReadOpen)) ::
 (_BZ2_bzReadClose, Gfun(Internal f_BZ2_bzReadClose)) ::
 (_BZ2_bzRead, Gfun(Internal f_BZ2_bzRead)) ::
 (_BZ2_bzReadGetUnused, Gfun(Internal f_BZ2_bzReadGetUnused)) ::
 (_BZ2_bzBuffToBuffCompress, Gfun(Internal f_BZ2_bzBuffToBuffCompress)) ::
 (_BZ2_bzBuffToBuffDecompress, Gfun(Internal f_BZ2_bzBuffToBuffDecompress)) ::
 (_BZ2_bzlibVersion, Gfun(Internal f_BZ2_bzlibVersion)) ::
 (_bzopen_or_bzdopen, Gfun(Internal f_bzopen_or_bzdopen)) ::
 (_BZ2_bzopen, Gfun(Internal f_BZ2_bzopen)) ::
 (_BZ2_bzdopen, Gfun(Internal f_BZ2_bzdopen)) ::
 (_BZ2_bzread, Gfun(Internal f_BZ2_bzread)) ::
 (_BZ2_bzwrite, Gfun(Internal f_BZ2_bzwrite)) ::
 (_BZ2_bzflush, Gfun(Internal f_BZ2_bzflush)) ::
 (_BZ2_bzclose, Gfun(Internal f_BZ2_bzclose)) ::
 (_bzerrorstrings, Gvar v_bzerrorstrings) ::
 (_BZ2_bzerror, Gfun(Internal f_BZ2_bzerror)) :: nil).

Definition public_idents : list ident :=
(_BZ2_bzerror :: _BZ2_bzclose :: _BZ2_bzflush :: _BZ2_bzwrite ::
 _BZ2_bzread :: _BZ2_bzdopen :: _BZ2_bzopen :: _BZ2_bzlibVersion ::
 _BZ2_bzBuffToBuffDecompress :: _BZ2_bzBuffToBuffCompress ::
 _BZ2_bzReadGetUnused :: _BZ2_bzRead :: _BZ2_bzReadClose ::
 _BZ2_bzReadOpen :: _BZ2_bzWriteClose64 :: _BZ2_bzWriteClose ::
 _BZ2_bzWrite :: _BZ2_bzWriteOpen :: _BZ2_bzDecompressEnd ::
 _BZ2_bzDecompress :: _BZ2_indexIntoF :: _BZ2_bzDecompressInit ::
 _BZ2_bzCompressEnd :: _BZ2_bzCompress :: _BZ2_bzCompressInit ::
 _BZ2_bz__AssertH__fail :: _BZ2_decompress :: _BZ2_compressBlock ::
 _BZ2_crc32Table :: _BZ2_rNums :: _strcmp :: _strcat :: ___ctype_b_loc ::
 _ferror :: _fwrite :: _fread :: _ungetc :: _fgetc :: _fprintf :: _fdopen ::
 _fopen64 :: _fflush :: _fclose :: _stderr :: _stdout :: _stdin :: _exit ::
 _free :: _malloc :: ___builtin_debug :: ___builtin_write32_reversed ::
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


