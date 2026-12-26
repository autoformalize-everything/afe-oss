import fn.mainSort.Lifted

/-!
# `mainSort`: a bound on the blocks of a run

`rank l` bounds the blocks that a run takes from the label `l` on, as a number that depends on the
label only. Every step the proofs take goes to a label of lower rank (`Reach.one`, `RadixMem`), so
a run from the entry takes at most `rank` of the entry label, below `2 ^ 44`, whatever memory
holds (`fuelBound`, `Proof.lean`).

A loop that counts up to a constant or down to 0 has a rank by its counter. The first scan of step
2 (`blocksort.c:923`) counts up to a value in memory: its counter is an `Int32`, so `2 ^ 32` minus
it is a bound. The numbers are sums of these parts: one trip of the main loop is `14 * 2 ^ 32 +
4000`, and a gap of the Shell sort of the running order (`blocksort.c:846-859`) `2 ^ 20`. The
bound is generous, not tight.
-/

namespace Bzip2.Bridge.Fn.mainSort

open Bzip2.Bridge

/-- A bound on the blocks of a run from a label to the return block, for the labels the proofs
meet. -/
def rank : Label → Nat
  | .bb _ _ _ _ _ _ _ => 15436508798998
  | .bb33 _ _ _ _ _ _ _ _ _ _ _ => 15436508798997
  | .bb36 _ _ _ _ _ _ _ _ _ _ _ => 15436508798996
  | .bb37 x_013 _ _ _ _ _ _ _ _ _ _ _ => 15427917815829 + 2 * (x_013.val + 1).toNat
  | .bb39 _ _ _ _ _ _ _ _ _ _ _ x_013 => 15427917815828 + 2 * (x_013.val + 1).toNat
  | .bb44 _ _ _ _ _ _ _ _ _ _ _ => 15427916767252
  | .bb50 x_114 _ _ _ _ _ _ _ _ _ _ _ _ => 15419325784085 + 2 * (x_114.val + 1).toNat
  | .bb52 _ _ _ _ _ _ _ _ _ _ _ x_114 _ => 15419325784084 + 2 * (x_114.val + 1).toNat
  | .bb118 x_215 _ _ _ _ _ _ _ _ _ _ _ _ => 15410734800917 + 2 * (x_215.val + 1).toNat
  | .bb120 _ _ _ _ _ _ _ _ _ _ _ x_215 _ => 15410734800916 + 2 * (x_215.val + 1).toNat
  | .bb138 x_316 _ _ _ _ _ _ _ _ _ _ _ => 15410733752341 + 2 * (34 - x_316.val.toNat)
  | .bb140 _ _ _ _ _ _ _ _ _ _ _ x_316 => 15410733752340 + 2 * (34 - x_316.val.toNat)
  | .bb152 _ _ _ _ _ _ _ _ _ _ _ => 15410732703766
  | .bb154 _ _ _ _ _ _ _ _ _ _ _ => 15410732703765
  | .bb157 _ _ _ _ _ _ _ _ _ _ _ => 15410732703764
  | .bb158 x_417 _ _ _ _ _ _ _ _ _ _ _ => 15410731655189 + 2 * (65537 - x_417.val.toNat)
  | .bb160 _ _ _ _ _ _ _ _ _ _ _ x_417 => 15410731655188 + 2 * (65537 - x_417.val.toNat)
  | .bb171 _ _ _ _ _ _ _ _ _ _ _ => 15410730606612
  | .bb178 x_518 _ _ _ _ _ _ _ _ _ _ _ _ => 15402139623445 + 2 * (x_518.val + 1).toNat
  | .bb180 _ _ _ _ _ _ _ _ _ _ _ x_518 _ => 15402139623444 + 2 * (x_518.val + 1).toNat
  | .bb258 x_619 _ _ _ _ _ _ _ _ _ _ _ _ => 15393548640277 + 2 * (x_619.val + 1).toNat
  | .bb260 _ _ _ _ _ _ _ _ _ _ _ x_619 _ => 15393548640276 + 2 * (x_619.val + 1).toNat
  | .bb281 x_720 _ _ _ _ _ _ _ _ _ _ _ => 15393547591700 + 2 * (257 - x_720.val.toNat)
  | .bb283 _ _ _ _ _ _ _ _ _ _ _ x_720 => 15393547591699 + 2 * (257 - x_720.val.toNat)
  | .bb291 x_01 _ _ _ _ _ _ _ _ _ _ _ => 15393546543124 + (400 - x_01.val.toNat)
  | .bb297 x_1 _ _ _ _ _ _ _ _ _ _ _ => 15393163812884 + x_1.val.toNat * 1048576
  | .bb299 x_821 _ _ _ _ _ _ _ _ _ _ _ i298 =>
    15393163814886 + i298.val.toNat * 1048576 + (256 - x_821.val.toNat) * 2000
  | .bb301 _ _ _ _ _ _ _ _ _ _ _ i298 x_821 =>
    15393163814885 + i298.val.toNat * 1048576 + (256 - x_821.val.toNat) * 2000
  | .bb305 x_210 _ _ _ _ _ _ _ _ _ _ _ i298 x_821 _ =>
    15393163812889 + i298.val.toNat * 1048576 + (256 - x_821.val.toNat) * 2000 + 2 *
      x_210.val.toNat
  | .bb335 _ _ _ _ _ _ _ _ _ _ _ i298 x_821 _ x_210 =>
    15393163812888 + i298.val.toNat * 1048576 + (256 - x_821.val.toNat) * 2000 + 2 *
      x_210.val.toNat
  | .bb348 _ _ _ _ _ _ _ _ _ _ _ _ i298 x_821 _ =>
    15393163812887 + i298.val.toNat * 1048576 + (256 - x_821.val.toNat) * 2000
  | .bb354 _ _ _ _ _ _ _ _ _ _ _ i298 => 15393163812885 + i298.val.toNat * 1048576
  | .bb357 x_922 _ _ _ _ _ _ _ _ _ _ _ _ => 10 + (256 - x_922.val.toNat) * 60129546144
  | .bb359 _ _ _ _ _ _ _ _ _ _ _ x_922 _ => 60129546054 + (255 - x_922.val.toNat) * 60129546144
  | .bb363 x_412 _ _ _ _ _ _ _ _ _ _ _ _ x_922 _ =>
    60129543304 + (255 - x_922.val.toNat) * 60129546144 + 10 * (256 - x_412.val.toNat)
  | .bb365 _ _ _ _ _ _ _ _ _ _ _ x_922 _ x_412 _ =>
    60129543303 + (255 - x_922.val.toNat) * 60129546144 + 10 * (256 - x_412.val.toNat)
  | .bb367 _ _ _ _ _ _ _ _ _ _ _ x_922 _ x_412 _ =>
    60129543302 + (255 - x_922.val.toNat) * 60129546144 + 10 * (256 - x_412.val.toNat)
  | .bb375 _ _ _ _ _ _ _ _ _ _ _ x_922 _ x_412 _ _ =>
    60129543301 + (255 - x_922.val.toNat) * 60129546144 + 10 * (256 - x_412.val.toNat)
  | .bb387 _ _ _ _ _ _ _ _ _ _ _ x_922 _ x_412 _ _ _ _ =>
    60129543300 + (255 - x_922.val.toNat) * 60129546144 + 10 * (256 - x_412.val.toNat)
  | .bb389 _ _ _ _ _ _ _ _ _ _ _ x_922 _ x_412 _ _ _ _ =>
    60129543299 + (255 - x_922.val.toNat) * 60129546144 + 10 * (256 - x_412.val.toNat)
  | .bb394 _ _ _ _ _ _ _ _ _ _ _ x_922 _ x_412 _ _ _ _ =>
    60129543298 + (255 - x_922.val.toNat) * 60129546144 + 10 * (256 - x_412.val.toNat)
  | .bb403 _ _ _ _ _ _ _ _ _ _ _ _ x_922 _ x_412 _ =>
    60129543297 + (255 - x_922.val.toNat) * 60129546144 + 10 * (256 - x_412.val.toNat)
  | .bb409 _ _ _ _ _ _ _ _ _ _ _ _ x_922 _ x_412 =>
    60129543296 + (255 - x_922.val.toNat) * 60129546144 + 10 * (256 - x_412.val.toNat)
  | .bb411 _ _ _ _ _ _ _ _ _ _ _ x_922 _ _ => 60129543286 + (255 - x_922.val.toNat) * 60129546144
  | .bb416 _ _ _ _ _ _ _ _ _ _ _ x_922 _ _ => 60129543285 + (255 - x_922.val.toNat) * 60129546144
  | .bb417 _ _ _ _ _ _ _ _ _ _ _ x_922 _ _ => 60129543284 + (255 - x_922.val.toNat) * 60129546144
  | .bb418 x_5 _ _ _ _ _ _ _ _ _ _ _ x_922 _ _ =>
    60129542766 + (255 - x_922.val.toNat) * 60129546144 + 2 * (256 - x_5.val.toNat)
  | .bb420 _ _ _ _ _ _ _ _ _ _ _ x_922 _ _ x_5 =>
    60129542765 + (255 - x_922.val.toNat) * 60129546144 + 2 * (256 - x_5.val.toNat)
  | .bb441 _ _ _ _ _ _ _ _ _ _ _ x_922 _ _ => 60129542764 + (255 - x_922.val.toNat) * 60129546144
  | .bb447 x_6 _ _ _ _ _ _ _ _ _ _ _ x_922 _ _ =>
    42949673574 + (255 - x_922.val.toNat) * 60129546144 + 4 * (4294967296 - x_6.val.toNat)
  | .bb452 _ _ _ _ _ _ _ _ _ _ _ x_922 _ _ x_6 =>
    42949673573 + (255 - x_922.val.toNat) * 60129546144 + 4 * (4294967296 - x_6.val.toNat)
  | .bb468 _ _ _ _ _ _ _ _ _ _ _ x_922 _ _ x_6 _ _ =>
    42949673572 + (255 - x_922.val.toNat) * 60129546144 + 4 * (4294967296 - x_6.val.toNat)
  | .bb476 _ _ _ _ _ _ _ _ _ _ _ x_922 _ _ x_6 =>
    42949673571 + (255 - x_922.val.toNat) * 60129546144 + 4 * (4294967296 - x_6.val.toNat)
  | .bb478 _ _ _ _ _ _ _ _ _ _ _ x_922 _ _ => 42949673570 + (255 - x_922.val.toNat) * 60129546144
  | .bb486 x_7 _ _ _ _ _ _ _ _ _ _ _ x_922 _ _ =>
    25769804386 + (255 - x_922.val.toNat) * 60129546144 + 4 * (x_7.val + 1).toNat
  | .bb491 _ _ _ _ _ _ _ _ _ _ _ x_922 _ _ x_7 =>
    25769804385 + (255 - x_922.val.toNat) * 60129546144 + 4 * (x_7.val + 1).toNat
  | .bb507 _ _ _ _ _ _ _ _ _ _ _ x_922 _ _ x_7 _ _ =>
    25769804384 + (255 - x_922.val.toNat) * 60129546144 + 4 * (x_7.val + 1).toNat
  | .bb515 _ _ _ _ _ _ _ _ _ _ _ x_922 _ _ x_7 =>
    25769804383 + (255 - x_922.val.toNat) * 60129546144 + 4 * (x_7.val + 1).toNat
  | .bb517 _ _ _ _ _ _ _ _ _ _ _ x_922 _ _ => 25769804320 + (255 - x_922.val.toNat) * 60129546144
  | .bb526 _ _ _ _ _ _ _ _ _ _ _ x_922 _ _ => 25769804319 + (255 - x_922.val.toNat) * 60129546144
  | .bb531 _ _ _ _ _ _ _ _ _ _ _ x_922 _ _ => 25769804318 + (255 - x_922.val.toNat) * 60129546144
  | .bb537 _ _ _ _ _ _ _ _ _ _ _ x_922 _ _ => 25769804317 + (255 - x_922.val.toNat) * 60129546144
  | .bb538 _ _ _ _ _ _ _ _ _ _ _ x_922 _ _ => 25769804316 + (255 - x_922.val.toNat) * 60129546144
  | .bb539 x_8 _ _ _ _ _ _ _ _ _ _ _ x_922 _ _ =>
    25769803796 + (255 - x_922.val.toNat) * 60129546144 + 2 * (256 - x_8.val.toNat)
  | .bb541 _ _ _ _ _ _ _ _ _ _ _ x_922 _ _ x_8 =>
    25769803795 + (255 - x_922.val.toNat) * 60129546144 + 2 * (256 - x_8.val.toNat)
  | .bb550 _ _ _ _ _ _ _ _ _ _ _ x_922 _ _ => 25769803794 + (255 - x_922.val.toNat) * 60129546144
  | .bb554 _ _ _ _ _ _ _ _ _ _ _ x_922 _ _ => 25769803793 + (255 - x_922.val.toNat) * 60129546144
  | .bb567 x_0 _ _ _ _ _ _ _ _ _ _ _ x_922 _ _ _ =>
    17179869200 + (255 - x_922.val.toNat) * 60129546144 + 2 * (4294967296 - x_0.val.toNat)
  | .bb570 _ _ _ _ _ _ _ _ _ _ _ x_922 _ _ _ x_0 =>
    17179869199 + (255 - x_922.val.toNat) * 60129546144 + 2 * (4294967296 - x_0.val.toNat)
  | .bb572 _ _ _ _ _ _ _ _ _ _ _ x_922 _ _ _ _ =>
    17179869198 + (255 - x_922.val.toNat) * 60129546144
  | .bb574 x_9 _ _ _ _ _ _ _ _ _ _ _ x_922 _ _ _ _ =>
    14 + (255 - x_922.val.toNat) * 60129546144 + 4 * (x_9.val + 1).toNat
  | .bb576 _ _ _ _ _ _ _ _ _ _ _ x_922 _ _ _ _ x_9 =>
    13 + (255 - x_922.val.toNat) * 60129546144 + 4 * (x_9.val + 1).toNat
  | .bb586 _ _ _ _ _ _ _ _ _ _ _ x_922 _ _ _ _ x_9 _ _ =>
    12 + (255 - x_922.val.toNat) * 60129546144 + 4 * (x_9.val + 1).toNat
  | .bb591 _ _ _ _ _ _ _ _ _ _ _ x_922 _ _ _ _ x_9 =>
    11 + (255 - x_922.val.toNat) * 60129546144 + 4 * (x_9.val + 1).toNat
  | .bb593 _ _ _ _ _ _ _ _ _ _ _ x_922 _ _ _ => 13 + (255 - x_922.val.toNat) * 60129546144
  | .bb597 _ _ _ _ _ _ _ _ _ _ _ x_922 _ => 12 + (255 - x_922.val.toNat) * 60129546144
  | .bb600 _ _ _ _ _ _ _ _ _ _ _ x_922 _ => 11 + (255 - x_922.val.toNat) * 60129546144
  | .bb602 _ _ _ => 2
  | .bb604 _ _ => 1
  | .bb608 => 0

/-- `rank l' < rank l`, for labels with their counters in sight. Each module adds its own
abbreviations of labels. -/
syntax "rank_lt" : tactic

macro_rules
  | `(tactic| rank_lt) => `(tactic| (
      simp only [rank, Bits.ofBitVec, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt,
        BitVec.reduceToNat, BitVec.reduceAdd]
      try omega))

end Bzip2.Bridge.Fn.mainSort
