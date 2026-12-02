import Batteries.Tactic.OpenPrivate
import Bzip2.Oracle.Compress.MainSort
import Bzip2.Proofs.Compress.Fallback.Quick

namespace Bzip2.Proofs.Compress.MainSort.Partition

open Bzip2.Proofs.Compress.Fallback.Partition (SameIn Within)
open private swap from Bzip2.Oracle.Compress.MainSort

/-- The first inner loop of the partition. -/
def scanLo (p : Array Nat) (key : Nat → Nat) (med : Nat) (unHi unLo ltLo : Int) :
    Array Nat × Int × Int := Id.run do
  let mut p := p
  let mut unLo := unLo
  let mut ltLo := ltLo
  repeat
    if unLo > unHi then break
    let c := key p[unLo.toNat]!
    if c == med then
      p := swap p unLo.toNat ltLo.toNat
      ltLo := ltLo + 1
      unLo := unLo + 1
    else if c > med then break
    else unLo := unLo + 1
  return (p, unLo, ltLo)

/-- The second inner loop of the partition. -/
def scanHi (p : Array Nat) (key : Nat → Nat) (med : Nat) (unLo unHi gtHi : Int) :
    Array Nat × Int × Int := Id.run do
  let mut p := p
  let mut unHi := unHi
  let mut gtHi := gtHi
  repeat
    if unLo > unHi then break
    let c := key p[unHi.toNat]!
    if c == med then
      p := swap p unHi.toNat gtHi.toNat
      gtHi := gtHi - 1
      unHi := unHi - 1
    else if c < med then break
    else unHi := unHi - 1
  return (p, unHi, gtHi)

/-- The partition loop. -/
def partition (p : Array Nat) (key : Nat → Nat) (lo hi : Int) (med : Nat) :
    Array Nat × Int × Int × Int × Int := Id.run do
  let mut p := p
  let mut unLo := lo
  let mut ltLo := lo
  let mut unHi := hi
  let mut gtHi := hi
  repeat
    let r := scanLo p key med unHi unLo ltLo
    p := r.1
    unLo := r.2.1
    ltLo := r.2.2
    let r := scanHi p key med unLo unHi gtHi
    p := r.1
    unHi := r.2.1
    gtHi := r.2.2
    if unLo > unHi then break
    p := swap p unLo.toNat unHi.toNat
    unLo := unLo + 1
    unHi := unHi - 1
  return (p, unLo, ltLo, unHi, gtHi)

/-- Block swap. -/
def swapBlock (p : Array Nat) (a b : Int) (n : Nat) : Array Nat := Id.run do
  let mut p := p
  for j in [0:n] do
    p := swap p (a + j).toNat (b + j).toNat
  return p

/-- The two block swaps. -/
def swaps (q : Array Nat) (lo hi unLo ltLo unHi gtHi : Int) : Array Nat :=
  let leftN := min (ltLo - lo) (unLo - ltLo)
  let p := swapBlock q lo (unLo - leftN) leftN.toNat
  let rightN : Int := min (hi - gtHi) (gtHi - unHi)
  swapBlock p unLo (hi - rightN + 1) rightN.toNat

end Bzip2.Proofs.Compress.MainSort.Partition
