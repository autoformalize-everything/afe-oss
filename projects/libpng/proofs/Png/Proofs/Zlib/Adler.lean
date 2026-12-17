import Png.Spec.Zlib
import Png.Decoder.Zlib

/-!
# Proofs: the decoder's Adler-32 is the spec's

The check value that ends a zlib datastream (`png-3.md §10.1`), RFC 1950's Adler-32, is computed
by two definitions that keep the running sums in different shapes:

* the spec's `Png.Spec.Zlib.adler32` folds `Png.Spec.Zlib.adlerStep` over the bytes, from the packed
  sum `1` (`b` in the high 16 bits, `a` in the low ones), unpacking and packing the sums at every
  byte;
* the decoder's `Png.Decoder.Zlib.adler32` is `Png.Decoder.Zlib.adlerLoop` from `a = 1`, `b = 0`,
  which keeps the two sums apart and packs them once, at the end.

`adlerLoop_eq_foldl` says they agree: the loop from the sums `a` and `b` is the fold from the packed
sum, for every `a` and `b` below 65536. Both compute the new sums with the same `UInt32` operations,
so what is left to show is that the packing loses nothing. `adlerStep_pack` unpacks
`(b <<< 16) ||| a` to `a` and `b` (`pack_and`, `pack_shiftRight`) when both are below 65536; the
sums that a step produces are reduced modulo 65521, hence below 65536 again (`toNat_mod_lt`), so the
induction on the bytes goes through, and the start `a = 1`, `b = 0` is below 65536.

`adler32_eq` is the case `a = 1`, `b = 0`, for every list of bytes (the empty one included, whose
sum is the start value packed); `Png.Proofs.Zlib.decoder_adler32_eq_spec` states it for the two
modules. `adlerStep_pack` is also what the proof of the stored-blocks reference
(`Png.Proofs.Zlib.decoder_stored_eq_spec`) uses for each byte it copies, since that reference keeps
the sums apart on the decoder's side and packed on the spec's. The module follows no C source: both
sides are Lean definitions of RFC 1950's algorithm.
-/

namespace Png.Proofs.Zlib.Adler

/-- The packed sum of `a` and `b`, both below 65536, is `b * 65536 + a`. -/
theorem toNat_pack (a b : UInt32) (ha : a.toNat < 65536) (hb : b.toNat < 65536) :
    ((b <<< 16) ||| a).toNat = b.toNat * 65536 + a.toNat := by
  rw [UInt32.toNat_or, UInt32.toNat_shiftLeft]
  have h16 : (16 : UInt32).toNat % 32 = 16 := by decide
  rw [h16, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have := Nat.shiftLeft_add_eq_or_of_lt (i := 16) (b := a.toNat) (by simpa using ha) b.toNat
  rw [Nat.shiftLeft_eq] at this
  omega

/-- The low 16 bits of a packed sum are `a`. -/
theorem pack_and (a b : UInt32) (ha : a.toNat < 65536) (hb : b.toNat < 65536) :
    ((b <<< 16) ||| a) &&& 0xFFFF = a := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, toNat_pack a b ha hb]
  have h : (0xFFFF : UInt32).toNat = 2 ^ 16 - 1 := by decide
  rw [h, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The high 16 bits of a packed sum are `b`. -/
theorem pack_shiftRight (a b : UInt32) (ha : a.toNat < 65536) (hb : b.toNat < 65536) :
    ((b <<< 16) ||| a) >>> 16 = b := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_shiftRight, toNat_pack a b ha hb]
  have h16 : (16 : UInt32).toNat % 32 = 16 := by decide
  rw [h16, Nat.shiftRight_eq_div_pow]
  omega

/-- The spec's step on a packed sum is the decoder's on the two sums: the new `a` adds the byte,
the new `b` adds the new `a`, both modulo 65521 (RFC 1950 section 2.2, the `ADLER32` field; its
sample code is in section 9). -/
theorem adlerStep_pack (a b : UInt32) (x : UInt8) (ha : a.toNat < 65536) (hb : b.toNat < 65536) :
    Png.Spec.Zlib.adlerStep ((b <<< 16) ||| a) x =
      (((b + (a + x.toUInt32) % 65521) % 65521) <<< 16) ||| ((a + x.toUInt32) % 65521) := by
  simp only [Png.Spec.Zlib.adlerStep, pack_and a b ha hb, pack_shiftRight a b ha hb]

/-- A sum reduced modulo 65521 is below 65536. -/
theorem toNat_mod_lt (a : UInt32) : (a % 65521).toNat < 65536 := by
  rw [UInt32.toNat_mod]
  have h : (65521 : UInt32).toNat = 65521 := by decide
  rw [h]
  have := Nat.mod_lt a.toNat (show 65521 > 0 by omega)
  omega

/-- The decoder's loop from the sums `a` and `b` is the spec's fold from the packed sum. -/
theorem adlerLoop_eq_foldl (xs : List UInt8) (a b : UInt32) (ha : a.toNat < 65536)
    (hb : b.toNat < 65536) :
    Png.Decoder.Zlib.adlerLoop a b xs = xs.foldl Png.Spec.Zlib.adlerStep ((b <<< 16) ||| a) := by
  induction xs generalizing a b with
  | nil => simp [Png.Decoder.Zlib.adlerLoop]
  | cons x xs ih =>
    simp only [Png.Decoder.Zlib.adlerLoop, List.foldl_cons, adlerStep_pack a b x ha hb]
    exact ih _ _ (toNat_mod_lt _) (toNat_mod_lt _)

/-- The decoder's one-pass Adler-32 is the spec's. -/
theorem adler32_eq (bytes : List UInt8) :
    Png.Decoder.Zlib.adler32 bytes = Png.Spec.Zlib.adler32 bytes := by
  have h := adlerLoop_eq_foldl bytes 1 0 (by decide) (by decide)
  have h1 : ((0 : UInt32) <<< 16) ||| 1 = 1 := by decide
  rw [h1] at h
  exact h

end Png.Proofs.Zlib.Adler
