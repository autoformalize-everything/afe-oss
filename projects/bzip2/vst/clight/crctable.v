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
  Definition source_file := "crctable.c".
  Definition normalized := true.
End Info.

Definition _BZ2_crc32Table : ident := $"BZ2_crc32Table".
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

Definition v_BZ2_crc32Table := {|
  gvar_info := (tarray tuint 256);
  gvar_init := (Init_int32 (Int.repr 0) :: Init_int32 (Int.repr 79764919) ::
                Init_int32 (Int.repr 159529838) ::
                Init_int32 (Int.repr 222504665) ::
                Init_int32 (Int.repr 319059676) ::
                Init_int32 (Int.repr 398814059) ::
                Init_int32 (Int.repr 445009330) ::
                Init_int32 (Int.repr 507990021) ::
                Init_int32 (Int.repr 638119352) ::
                Init_int32 (Int.repr 583659535) ::
                Init_int32 (Int.repr 797628118) ::
                Init_int32 (Int.repr 726387553) ::
                Init_int32 (Int.repr 890018660) ::
                Init_int32 (Int.repr 835552979) ::
                Init_int32 (Int.repr 1015980042) ::
                Init_int32 (Int.repr 944750013) ::
                Init_int32 (Int.repr 1276238704) ::
                Init_int32 (Int.repr 1221641927) ::
                Init_int32 (Int.repr 1167319070) ::
                Init_int32 (Int.repr 1095957929) ::
                Init_int32 (Int.repr 1595256236) ::
                Init_int32 (Int.repr 1540665371) ::
                Init_int32 (Int.repr 1452775106) ::
                Init_int32 (Int.repr 1381403509) ::
                Init_int32 (Int.repr 1780037320) ::
                Init_int32 (Int.repr 1859660671) ::
                Init_int32 (Int.repr 1671105958) ::
                Init_int32 (Int.repr 1733955601) ::
                Init_int32 (Int.repr 2031960084) ::
                Init_int32 (Int.repr 2111593891) ::
                Init_int32 (Int.repr 1889500026) ::
                Init_int32 (Int.repr 1952343757) ::
                Init_int32 (Int.repr (-1742489888)) ::
                Init_int32 (Int.repr (-1662866601)) ::
                Init_int32 (Int.repr (-1851683442)) ::
                Init_int32 (Int.repr (-1788833735)) ::
                Init_int32 (Int.repr (-1960329156)) ::
                Init_int32 (Int.repr (-1880695413)) ::
                Init_int32 (Int.repr (-2103051438)) ::
                Init_int32 (Int.repr (-2040207643)) ::
                Init_int32 (Int.repr (-1104454824)) ::
                Init_int32 (Int.repr (-1159051537)) ::
                Init_int32 (Int.repr (-1213636554)) ::
                Init_int32 (Int.repr (-1284997759)) ::
                Init_int32 (Int.repr (-1389417084)) ::
                Init_int32 (Int.repr (-1444007885)) ::
                Init_int32 (Int.repr (-1532160278)) ::
                Init_int32 (Int.repr (-1603531939)) ::
                Init_int32 (Int.repr (-734892656)) ::
                Init_int32 (Int.repr (-789352409)) ::
                Init_int32 (Int.repr (-575645954)) ::
                Init_int32 (Int.repr (-646886583)) ::
                Init_int32 (Int.repr (-952755380)) ::
                Init_int32 (Int.repr (-1007220997)) ::
                Init_int32 (Int.repr (-827056094)) ::
                Init_int32 (Int.repr (-898286187)) ::
                Init_int32 (Int.repr (-231047128)) ::
                Init_int32 (Int.repr (-151282273)) ::
                Init_int32 (Int.repr (-71779514)) ::
                Init_int32 (Int.repr (-8804623)) ::
                Init_int32 (Int.repr (-515967244)) ::
                Init_int32 (Int.repr (-436212925)) ::
                Init_int32 (Int.repr (-390279782)) ::
                Init_int32 (Int.repr (-327299027)) ::
                Init_int32 (Int.repr 881225847) ::
                Init_int32 (Int.repr 809987520) ::
                Init_int32 (Int.repr 1023691545) ::
                Init_int32 (Int.repr 969234094) ::
                Init_int32 (Int.repr 662832811) ::
                Init_int32 (Int.repr 591600412) ::
                Init_int32 (Int.repr 771767749) ::
                Init_int32 (Int.repr 717299826) ::
                Init_int32 (Int.repr 311336399) ::
                Init_int32 (Int.repr 374308984) ::
                Init_int32 (Int.repr 453813921) ::
                Init_int32 (Int.repr 533576470) ::
                Init_int32 (Int.repr 25881363) ::
                Init_int32 (Int.repr 88864420) ::
                Init_int32 (Int.repr 134795389) ::
                Init_int32 (Int.repr 214552010) ::
                Init_int32 (Int.repr 2023205639) ::
                Init_int32 (Int.repr 2086057648) ::
                Init_int32 (Int.repr 1897238633) ::
                Init_int32 (Int.repr 1976864222) ::
                Init_int32 (Int.repr 1804852699) ::
                Init_int32 (Int.repr 1867694188) ::
                Init_int32 (Int.repr 1645340341) ::
                Init_int32 (Int.repr 1724971778) ::
                Init_int32 (Int.repr 1587496639) ::
                Init_int32 (Int.repr 1516133128) ::
                Init_int32 (Int.repr 1461550545) ::
                Init_int32 (Int.repr 1406951526) ::
                Init_int32 (Int.repr 1302016099) ::
                Init_int32 (Int.repr 1230646740) ::
                Init_int32 (Int.repr 1142491917) ::
                Init_int32 (Int.repr 1087903418) ::
                Init_int32 (Int.repr (-1398421865)) ::
                Init_int32 (Int.repr (-1469785312)) ::
                Init_int32 (Int.repr (-1524105735)) ::
                Init_int32 (Int.repr (-1578704818)) ::
                Init_int32 (Int.repr (-1079922613)) ::
                Init_int32 (Int.repr (-1151291908)) ::
                Init_int32 (Int.repr (-1239184603)) ::
                Init_int32 (Int.repr (-1293773166)) ::
                Init_int32 (Int.repr (-1968362705)) ::
                Init_int32 (Int.repr (-1905510760)) ::
                Init_int32 (Int.repr (-2094067647)) ::
                Init_int32 (Int.repr (-2014441994)) ::
                Init_int32 (Int.repr (-1716953613)) ::
                Init_int32 (Int.repr (-1654112188)) ::
                Init_int32 (Int.repr (-1876203875)) ::
                Init_int32 (Int.repr (-1796572374)) ::
                Init_int32 (Int.repr (-525066777)) ::
                Init_int32 (Int.repr (-462094256)) ::
                Init_int32 (Int.repr (-382327159)) ::
                Init_int32 (Int.repr (-302564546)) ::
                Init_int32 (Int.repr (-206542021)) ::
                Init_int32 (Int.repr (-143559028)) ::
                Init_int32 (Int.repr (-97365931)) ::
                Init_int32 (Int.repr (-17609246)) ::
                Init_int32 (Int.repr (-960696225)) ::
                Init_int32 (Int.repr (-1031934488)) ::
                Init_int32 (Int.repr (-817968335)) ::
                Init_int32 (Int.repr (-872425850)) ::
                Init_int32 (Int.repr (-709327229)) ::
                Init_int32 (Int.repr (-780559564)) ::
                Init_int32 (Int.repr (-600130067)) ::
                Init_int32 (Int.repr (-654598054)) ::
                Init_int32 (Int.repr 1762451694) ::
                Init_int32 (Int.repr 1842216281) ::
                Init_int32 (Int.repr 1619975040) ::
                Init_int32 (Int.repr 1682949687) ::
                Init_int32 (Int.repr 2047383090) ::
                Init_int32 (Int.repr 2127137669) ::
                Init_int32 (Int.repr 1938468188) ::
                Init_int32 (Int.repr 2001449195) ::
                Init_int32 (Int.repr 1325665622) ::
                Init_int32 (Int.repr 1271206113) ::
                Init_int32 (Int.repr 1183200824) ::
                Init_int32 (Int.repr 1111960463) ::
                Init_int32 (Int.repr 1543535498) ::
                Init_int32 (Int.repr 1489069629) ::
                Init_int32 (Int.repr 1434599652) ::
                Init_int32 (Int.repr 1363369299) ::
                Init_int32 (Int.repr 622672798) ::
                Init_int32 (Int.repr 568075817) ::
                Init_int32 (Int.repr 748617968) ::
                Init_int32 (Int.repr 677256519) ::
                Init_int32 (Int.repr 907627842) ::
                Init_int32 (Int.repr 853037301) ::
                Init_int32 (Int.repr 1067152940) ::
                Init_int32 (Int.repr 995781531) ::
                Init_int32 (Int.repr 51762726) ::
                Init_int32 (Int.repr 131386257) ::
                Init_int32 (Int.repr 177728840) ::
                Init_int32 (Int.repr 240578815) ::
                Init_int32 (Int.repr 269590778) ::
                Init_int32 (Int.repr 349224269) ::
                Init_int32 (Int.repr 429104020) ::
                Init_int32 (Int.repr 491947555) ::
                Init_int32 (Int.repr (-248556018)) ::
                Init_int32 (Int.repr (-168932423)) ::
                Init_int32 (Int.repr (-122852000)) ::
                Init_int32 (Int.repr (-60002089)) ::
                Init_int32 (Int.repr (-500490030)) ::
                Init_int32 (Int.repr (-420856475)) ::
                Init_int32 (Int.repr (-341238852)) ::
                Init_int32 (Int.repr (-278395381)) ::
                Init_int32 (Int.repr (-685261898)) ::
                Init_int32 (Int.repr (-739858943)) ::
                Init_int32 (Int.repr (-559578920)) ::
                Init_int32 (Int.repr (-630940305)) ::
                Init_int32 (Int.repr (-1004286614)) ::
                Init_int32 (Int.repr (-1058877219)) ::
                Init_int32 (Int.repr (-845023740)) ::
                Init_int32 (Int.repr (-916395085)) ::
                Init_int32 (Int.repr (-1119974018)) ::
                Init_int32 (Int.repr (-1174433591)) ::
                Init_int32 (Int.repr (-1262701040)) ::
                Init_int32 (Int.repr (-1333941337)) ::
                Init_int32 (Int.repr (-1371866206)) ::
                Init_int32 (Int.repr (-1426332139)) ::
                Init_int32 (Int.repr (-1481064244)) ::
                Init_int32 (Int.repr (-1552294533)) ::
                Init_int32 (Int.repr (-1690935098)) ::
                Init_int32 (Int.repr (-1611170447)) ::
                Init_int32 (Int.repr (-1833673816)) ::
                Init_int32 (Int.repr (-1770699233)) ::
                Init_int32 (Int.repr (-2009983462)) ::
                Init_int32 (Int.repr (-1930228819)) ::
                Init_int32 (Int.repr (-2119160460)) ::
                Init_int32 (Int.repr (-2056179517)) ::
                Init_int32 (Int.repr 1569362073) ::
                Init_int32 (Int.repr 1498123566) ::
                Init_int32 (Int.repr 1409854455) ::
                Init_int32 (Int.repr 1355396672) ::
                Init_int32 (Int.repr 1317987909) ::
                Init_int32 (Int.repr 1246755826) ::
                Init_int32 (Int.repr 1192025387) ::
                Init_int32 (Int.repr 1137557660) ::
                Init_int32 (Int.repr 2072149281) ::
                Init_int32 (Int.repr 2135122070) ::
                Init_int32 (Int.repr 1912620623) ::
                Init_int32 (Int.repr 1992383480) ::
                Init_int32 (Int.repr 1753615357) ::
                Init_int32 (Int.repr 1816598090) ::
                Init_int32 (Int.repr 1627664531) ::
                Init_int32 (Int.repr 1707420964) ::
                Init_int32 (Int.repr 295390185) ::
                Init_int32 (Int.repr 358241886) ::
                Init_int32 (Int.repr 404320391) ::
                Init_int32 (Int.repr 483945776) ::
                Init_int32 (Int.repr 43990325) ::
                Init_int32 (Int.repr 106832002) ::
                Init_int32 (Int.repr 186451547) ::
                Init_int32 (Int.repr 266083308) ::
                Init_int32 (Int.repr 932423249) ::
                Init_int32 (Int.repr 861060070) ::
                Init_int32 (Int.repr 1041341759) ::
                Init_int32 (Int.repr 986742920) ::
                Init_int32 (Int.repr 613929101) ::
                Init_int32 (Int.repr 542559546) ::
                Init_int32 (Int.repr 756411363) ::
                Init_int32 (Int.repr 701822548) ::
                Init_int32 (Int.repr (-978770311)) ::
                Init_int32 (Int.repr (-1050133554)) ::
                Init_int32 (Int.repr (-869589737)) ::
                Init_int32 (Int.repr (-924188512)) ::
                Init_int32 (Int.repr (-693284699)) ::
                Init_int32 (Int.repr (-764654318)) ::
                Init_int32 (Int.repr (-550540341)) ::
                Init_int32 (Int.repr (-605129092)) ::
                Init_int32 (Int.repr (-475935807)) ::
                Init_int32 (Int.repr (-413084042)) ::
                Init_int32 (Int.repr (-366743377)) ::
                Init_int32 (Int.repr (-287118056)) ::
                Init_int32 (Int.repr (-257573603)) ::
                Init_int32 (Int.repr (-194731862)) ::
                Init_int32 (Int.repr (-114850189)) ::
                Init_int32 (Int.repr (-35218492)) ::
                Init_int32 (Int.repr (-1984365303)) ::
                Init_int32 (Int.repr (-1921392450)) ::
                Init_int32 (Int.repr (-2143631769)) ::
                Init_int32 (Int.repr (-2063868976)) ::
                Init_int32 (Int.repr (-1698919467)) ::
                Init_int32 (Int.repr (-1635936670)) ::
                Init_int32 (Int.repr (-1824608069)) ::
                Init_int32 (Int.repr (-1744851700)) ::
                Init_int32 (Int.repr (-1347415887)) ::
                Init_int32 (Int.repr (-1418654458)) ::
                Init_int32 (Int.repr (-1506661409)) ::
                Init_int32 (Int.repr (-1561119128)) ::
                Init_int32 (Int.repr (-1129027987)) ::
                Init_int32 (Int.repr (-1200260134)) ::
                Init_int32 (Int.repr (-1254728445)) ::
                Init_int32 (Int.repr (-1309196108)) :: nil);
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
 (_BZ2_crc32Table, Gvar v_BZ2_crc32Table) :: nil).

Definition public_idents : list ident :=
(_BZ2_crc32Table :: ___builtin_debug :: ___builtin_write32_reversed ::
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


