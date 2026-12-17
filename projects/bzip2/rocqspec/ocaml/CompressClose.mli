
type 'a option =
| Some of 'a
| None

type positive =
| XI of positive
| XO of positive
| XH

type n =
| N0
| Npos of positive

module Pos :
 sig
  val pred_double : positive -> positive

  type mask =
  | IsNul
  | IsPos of positive
  | IsNeg

  val succ_double_mask : mask -> mask

  val double_mask : mask -> mask

  val double_pred_mask : positive -> mask

  val sub_mask : positive -> positive -> mask

  val sub_mask_carry : positive -> positive -> mask
 end

module N :
 sig
  val sub : n -> n -> n
 end

type alloc = { alloc_live : n; alloc_fail_in : n option }

val alloc_give : alloc -> alloc

val compress_close : alloc -> alloc
