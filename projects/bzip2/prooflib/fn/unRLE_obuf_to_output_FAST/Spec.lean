module

public import ProofLib
public import ProofLib.ABI.V2

/-!
Safety contract for the FAST output routine (bzlib.c:535-682). The walk can
encounter an arbitrary link. Its bound is the machine's unsigned product,
not the number of entries used in this particular block.
-/

public section
set_option autoImplicit false

namespace Bzip2ProofLib.Fn.unRLE_obuf_to_output_FAST

open Arm64 AtomSep AtomSep.ABI.V2 AtomSep.ObjLink

abbrev X := BitVec 64
abbrev W := BitVec 32
abbrev B := BitVec 8

/-- Parameters fixed by the caller. The capacity calculation wraps in
32 bits before conversion to a byte length. All three tables may be
shared with readers. Their contents are immaterial to safety. -/
structure Input where
  strm : X
  tt : X
  out : X
  avail : W
  size : W
  rnd : B
  saved : W
  table : List B
  crc : List B
  nums : List B
  dt : Dfrac
  dc : Dfrac
  dr : Dfrac
  ht : 4 * (size * 100000#32).toNat ≤ table.length
  hc : 4 * 256 ≤ crc.length
  hr : 4 * 512 ≤ nums.length

@[expose] def byteCell (p : X) : SepProp := ∃ₛ (b : B), ptsTo p .full [b]
@[expose] def wordCell (p : X) : SepProp := ∃ₛ (x : W), ptsTo p .full (leBytes32 x)
@[expose] def randomIndex (p : X) (flag : B) : SepProp :=
  ∃ₛ (x : W), ⌜flag ≠ 0 → x.toNat < 512⌝ ∗ ptsTo p .full (leBytes32 x)

@[expose] def buffer (u : Input) : SepProp :=
  ∃ₛ (bs : List B), ⌜bs.length = u.avail.toNat⌝ ∗ ptsTo u.out .full bs

/-- Mutable scalars, in address order within each struct. In DState these
are state_out_ch, state_out_len, rNToGo, rTPos, tPos, k0, nblock_used
and calculatedBlockCRC. The last two words belong to bz_stream and hold
the low and high halves of total_out. The randomisation cursor is bounded
only on paths that use it (decompress.c:574-580). -/
@[expose] def fields (s : X) (u : Input) : SepProp :=
  byteCell (s + 12#64) ∗ wordCell (s + 16#64) ∗ wordCell (s + 24#64) ∗
  randomIndex (s + 28#64) u.rnd ∗ wordCell (s + 60#64) ∗ wordCell (s + 64#64) ∗
  wordCell (s + 0x444#64) ∗ wordCell (s + 0xc70#64) ∗
  wordCell (u.strm + 36#64) ∗ wordCell (u.strm + 40#64)

/-- Memory shared across iterations. The plain path stores the same tt pointer back. -/
@[expose] def fixed (s : X) (u : Input) : SepProp :=
  ptsTo s .full (leBytes64 u.strm) ∗ ptsTo (s + 20#64) .full [u.rnd] ∗
  ptsTo (s + 40#64) .full (leBytes32 u.size) ∗ ptsTo (s + 0xc50#64) .full (leBytes64 u.tt) ∗
  ptsTo (s + 0xfa50#64) .full (leBytes32 u.saved)

/-- p and a are the current next_out and avail_out in memory. The output
slice always covers the original extent, including any unreported bytes
written before a plain-path corruption return (bzlib.c:633-634). -/
@[expose] def memory (s : X) (u : Input) (rn ct p : X) (a : W) : SepProp :=
  fixed s u ∗ fields s u ∗ ptsTo (u.strm + 24#64) .full (leBytes64 p) ∗
  ptsTo (u.strm + 32#64) .full (leBytes32 a) ∗ buffer u ∗
  ptsTo u.tt u.dt u.table ∗ ptsTo rn u.dr u.nums ∗ ptsTo ct u.dc u.crc

@[expose] def safeSpec (pl : LinkPlacement) (u : Input) : CallSpec :=
  .fn1
    (pre := fun s => memory s u (pl.symAddr "BZ2_rNums") (pl.symAddr "BZ2_crc32Table")
      u.out u.avail)
    (post := fun s _ => ∃ₛ (p : X) (a : W),
      memory s u (pl.symAddr "BZ2_rNums") (pl.symAddr "BZ2_crc32Table") p a)

end Bzip2ProofLib.Fn.unRLE_obuf_to_output_FAST
