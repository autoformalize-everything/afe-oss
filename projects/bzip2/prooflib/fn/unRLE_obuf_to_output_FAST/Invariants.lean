module

public import fn.unRLE_obuf_to_output_FAST.Memory
import ProofLib.IPM

public section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Bzip2ProofLib.Fn.unRLE_obuf_to_output_FAST

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open VDec.IR VDec.Lift VDec.V2
open Bzip2ProofLib.Atoms.Bzlib Bzip2ProofLib.Decomp.unRLE_obuf_to_output_FAST

/-!
Block entry conditions, in the parameter order of Decomp.lean. Registers
unconstrained by safety range over all 64-bit words (or all flag states).
At a run boundary, i counts bytes emitted and a is the remaining room.
In blocks 39, 40 and 42 the cursor and room still refer to the beginning
of the run, with j additional bytes written. In both modes a successful
unsigned compare supplies a byte bound at the next tt load. Only the
randomised path advances the in-memory cursor before the return sequence.
-/

@[expose] def At0 (c : Context) : Prop :=
    initial c ⊢ go c 0 [.i64 c.s]

@[expose] def At1 (c : Context) : Prop :=
    c.u.rnd ≠ 0 →
    initial c ⊢ go c 1 [.i64 c.s]

@[expose] def At2 (c : Context) : Prop :=
    c.u.rnd ≠ 0 → 0 < c.u.avail.toNat →
    initial c ⊢ go c 2 [.i64 c.s, .i64 c.u.strm]

/-- Randomised path. Block 31 writes one byte before either edge back
to block 3, so the room is strictly below n there and in block 32. -/
@[expose] def At3 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a : W) (x8 x13 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat < n → c.u.rnd ≠ 0 →
    mem c (cursor c.u i) a ⊢ go c 3 [.i64 (BitVec.zeroExtend 64 a), .i64 x8, .i64 c.s, .i64 c.u.strm,
      .i64 (c.cfg.symAddr 1), .i64 64080#64, .i64 100000#64, .i64 (c.cfg.symAddr 0), .i64 x13,
      .i64 x14]

@[expose] def At4 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a : W) (x8 x13 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → c.u.rnd ≠ 0 → 0 < a.toNat →
    mem c (cursor c.u i) a ⊢ go c 4 [.i64 x8, .i64 c.s, .i64 c.u.strm, .i64 (c.cfg.symAddr 1),
      .i64 64080#64, .i64 100000#64, .i64 (c.cfg.symAddr 0), .i64 x13, .i64 x14]

@[expose] def At5 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a : W) (x13 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → c.u.rnd ≠ 0 →
    mem c (cursor c.u i) a ⊢ go c 5 [.i64 c.s, .i64 64080#64, .i64 100000#64, .i64 (c.cfg.symAddr 0),
      .i64 c.u.strm, .i64 (c.cfg.symAddr 1), .i64 x13, .i64 x14]

@[expose] def At6 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a : W) (x16 x18 x13 x14 : X) (fl : PState),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → c.u.rnd ≠ 0 →
    mem c (cursor c.u i) a ⊢ go c 6 [.i64 c.s, .i64 100000#64, .i64 x16, .i64 x18,
      .i64 (c.cfg.symAddr 0), .i64 c.u.strm, .i64 (c.cfg.symAddr 1), .i64 x13, .i64 64080#64,
      .i64 x14, .flags fl]

@[expose] def At7 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a : W) (x8 x16 x18 x13 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → c.u.rnd ≠ 0 →
    mem c (cursor c.u i) a ⊢ go c 7 [.i64 c.s, .i64 x8, .i64 100000#64, .i64 x16, .i64 x18,
      .i64 (c.cfg.symAddr 0), .i64 c.u.strm, .i64 (c.cfg.symAddr 1), .i64 x13, .i64 64080#64,
      .i64 x14]

@[expose] def At8 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a t : W) (x16 x18 x1 x13 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → c.u.rnd ≠ 0 → 4 * t.toNat + 4 ≤ c.u.table.length →
    mem c (cursor c.u i) a ⊢ go c 8 [.i64 c.s, .i64 (BitVec.zeroExtend 64 t), .i64 x16, .i64 x18,
      .i64 (c.cfg.symAddr 0), .i64 c.u.strm, .i64 x1, .i64 (c.cfg.symAddr 1),
      .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 x13, .i64 64080#64, .i64 x14,
      .i64 100000#64]

@[expose] def At9 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a t : W) (x16 x18 x4 x1 x13 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → c.u.rnd ≠ 0 →
    mem c (cursor c.u i) a ⊢ go c 9 [.i64 c.s, .i64 (c.cfg.symAddr 0), .i64 x16, .i64 x18,
      .i64 c.u.strm, .i64 x4, .i64 x1, .i64 (c.cfg.symAddr 1), .i64 (BitVec.zeroExtend 64 t),
      .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 x13, .i64 c.u.tt, .i64 64080#64,
      .i64 x14, .i64 100000#64]

@[expose] def At10 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a t : W) (x2 x16 x18 x4 x1 x13 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → c.u.rnd ≠ 0 →
    mem c (cursor c.u i) a ⊢ go c 10 [.i64 x2, .i64 x16, .i64 x18, .i64 c.s, .i64 c.u.strm, .i64 x4,
      .i64 x1, .i64 (c.cfg.symAddr 1), .i64 (BitVec.zeroExtend 64 t),
      .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 x13, .i64 c.u.tt,
      .i64 (c.cfg.symAddr 0), .i64 64080#64, .i64 x14, .i64 100000#64]

@[expose] def At11 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a t : W) (x5 x4 x1 x13 x16 x2 x18 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → c.u.rnd ≠ 0 →
    mem c (cursor c.u i) a ⊢ go c 11 [.i64 x5, .i64 x4, .i64 x1, .i64 c.s,
      .i64 (BitVec.zeroExtend 64 t), .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 x13,
      .i64 c.u.strm, .i64 c.u.tt, .i64 (c.cfg.symAddr 1), .i64 x16, .i64 x2, .i64 x18,
      .i64 (c.cfg.symAddr 0), .i64 x14, .i64 64080#64, .i64 100000#64]

@[expose] def At12 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a t : W) (x13 x5 x16 x2 x18 x1 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → c.u.rnd ≠ 0 →
    mem c (cursor c.u i) a ⊢ go c 12 [.i64 (BitVec.zeroExtend 64 t),
      .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 c.s, .i64 x13, .i64 c.u.tt, .i64 x5,
      .i64 x16, .i64 x2, .i64 x18, .i64 (c.cfg.symAddr 0), .i64 c.u.strm, .i64 x1,
      .i64 (c.cfg.symAddr 1), .i64 x14, .i64 64080#64, .i64 100000#64]

@[expose] def At13 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a t : W) (x5 x16 x2 x18 x1 x14 x13 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → c.u.rnd ≠ 0 → 4 * t.toNat + 4 ≤ c.u.table.length →
    mem c (cursor c.u i) a ⊢ go c 13 [.i64 c.u.tt, .i64 (BitVec.zeroExtend 64 t), .i64 c.s, .i64 x5,
      .i64 x16, .i64 x2, .i64 x18, .i64 (c.cfg.symAddr 0), .i64 c.u.strm, .i64 x1,
      .i64 (c.cfg.symAddr 1), .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 x14,
      .i64 64080#64, .i64 100000#64, .i64 x13]

@[expose] def At14 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a t : W) (x16 x2 x18 x6 x1 x14 x13 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → c.u.rnd ≠ 0 →
    mem c (cursor c.u i) a ⊢ go c 14 [.i64 c.s, .i64 (c.cfg.symAddr 0), .i64 x16, .i64 x2, .i64 x18,
      .i64 c.u.strm, .i64 x6, .i64 x1, .i64 (c.cfg.symAddr 1), .i64 (BitVec.zeroExtend 64 t),
      .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 x14, .i64 c.u.tt, .i64 64080#64,
      .i64 100000#64, .i64 x13]

@[expose] def At15 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a t : W) (x5 x16 x2 x18 x6 x1 x14 x13 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → c.u.rnd ≠ 0 →
    mem c (cursor c.u i) a ⊢ go c 15 [.i64 x5, .i64 x16, .i64 x2, .i64 x18, .i64 c.s, .i64 c.u.strm,
      .i64 x6, .i64 x1, .i64 (c.cfg.symAddr 1), .i64 (BitVec.zeroExtend 64 t),
      .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 x14, .i64 c.u.tt,
      .i64 (c.cfg.symAddr 0), .i64 64080#64, .i64 100000#64, .i64 x13]

@[expose] def At16 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a t : W) (x5 x6 x1 x14 x16 x3 x18 x13 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → c.u.rnd ≠ 0 →
    mem c (cursor c.u i) a ⊢ go c 16 [.i64 x5, .i64 x6, .i64 x1, .i64 c.s,
      .i64 (BitVec.zeroExtend 64 t), .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 x14,
      .i64 c.u.strm, .i64 c.u.tt, .i64 (c.cfg.symAddr 1), .i64 x16, .i64 x3, .i64 x18,
      .i64 (c.cfg.symAddr 0), .i64 64080#64, .i64 100000#64, .i64 x13]

@[expose] def At17 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a t : W) (x14 x5 x16 x3 x18 x1 x13 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → c.u.rnd ≠ 0 →
    mem c (cursor c.u i) a ⊢ go c 17 [.i64 (BitVec.zeroExtend 64 t),
      .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 c.s, .i64 x14, .i64 c.u.tt, .i64 x5,
      .i64 x16, .i64 x3, .i64 x18, .i64 (c.cfg.symAddr 0), .i64 c.u.strm, .i64 x1,
      .i64 (c.cfg.symAddr 1), .i64 64080#64, .i64 100000#64, .i64 x13]

@[expose] def At18 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a t : W) (x5 x16 x3 x18 x1 x13 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → c.u.rnd ≠ 0 → 4 * t.toNat + 4 ≤ c.u.table.length →
    mem c (cursor c.u i) a ⊢ go c 18 [.i64 c.u.tt, .i64 (BitVec.zeroExtend 64 t), .i64 c.s, .i64 x5,
      .i64 x16, .i64 x3, .i64 x18, .i64 (c.cfg.symAddr 0), .i64 c.u.strm, .i64 x1,
      .i64 (c.cfg.symAddr 1), .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 64080#64,
      .i64 100000#64, .i64 x13, .i64 x14]

@[expose] def At19 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a t : W) (x16 x3 x18 x6 x1 x13 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → c.u.rnd ≠ 0 →
    mem c (cursor c.u i) a ⊢ go c 19 [.i64 c.s, .i64 (c.cfg.symAddr 0), .i64 x16, .i64 x3, .i64 x18,
      .i64 c.u.strm, .i64 x6, .i64 x1, .i64 (c.cfg.symAddr 1), .i64 (BitVec.zeroExtend 64 t),
      .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 c.u.tt, .i64 64080#64, .i64 100000#64,
      .i64 x13, .i64 x14]

@[expose] def At20 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a t : W) (x5 x16 x3 x18 x6 x1 x13 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → c.u.rnd ≠ 0 →
    mem c (cursor c.u i) a ⊢ go c 20 [.i64 x5, .i64 x16, .i64 x3, .i64 x18, .i64 c.s, .i64 c.u.strm,
      .i64 x6, .i64 x1, .i64 (c.cfg.symAddr 1), .i64 (BitVec.zeroExtend 64 t),
      .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 c.u.tt, .i64 (c.cfg.symAddr 0),
      .i64 64080#64, .i64 100000#64, .i64 x13, .i64 x14]

@[expose] def At21 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a t : W) (x4 x6 x1 x16 x13 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → c.u.rnd ≠ 0 →
    mem c (cursor c.u i) a ⊢ go c 21 [.i64 x4, .i64 x6, .i64 x1, .i64 c.s,
      .i64 (BitVec.zeroExtend 64 t), .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)),
      .i64 c.u.strm, .i64 c.u.tt, .i64 (c.cfg.symAddr 1), .i64 x16, .i64 (c.cfg.symAddr 0),
      .i64 64080#64, .i64 100000#64, .i64 x13, .i64 x14]

@[expose] def At22 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a t : W) (x4 x16 x13 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → c.u.rnd ≠ 0 →
    mem c (cursor c.u i) a ⊢ go c 22 [.i64 (BitVec.zeroExtend 64 t),
      .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 c.u.tt, .i64 c.s, .i64 x4, .i64 x16,
      .i64 (c.cfg.symAddr 0), .i64 c.u.strm, .i64 (c.cfg.symAddr 1), .i64 64080#64, .i64 100000#64,
      .i64 x13, .i64 x14]

@[expose] def At23 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a t : W) (x4 x16 x13 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → c.u.rnd ≠ 0 → 4 * t.toNat + 4 ≤ c.u.table.length →
    mem c (cursor c.u i) a ⊢ go c 23 [.i64 c.u.tt, .i64 (BitVec.zeroExtend 64 t), .i64 c.s, .i64 x4,
      .i64 x16, .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 (c.cfg.symAddr 0),
      .i64 c.u.strm, .i64 (c.cfg.symAddr 1), .i64 64080#64, .i64 100000#64, .i64 x13, .i64 x14]

@[expose] def At24 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a t : W) (x2 x16 x13 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → c.u.rnd ≠ 0 →
    mem c (cursor c.u i) a ⊢ go c 24 [.i64 c.s, .i64 (c.cfg.symAddr 0), .i64 x2, .i64 x16,
      .i64 (BitVec.zeroExtend 64 t), .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 c.u.tt,
      .i64 c.u.strm, .i64 (c.cfg.symAddr 1), .i64 64080#64, .i64 100000#64, .i64 x13, .i64 x14]

@[expose] def At25 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a t : W) (x4 x2 x16 x13 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → c.u.rnd ≠ 0 →
    mem c (cursor c.u i) a ⊢ go c 25 [.i64 x4, .i64 x2, .i64 x16, .i64 c.s,
      .i64 (BitVec.zeroExtend 64 t), .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 c.u.tt,
      .i64 (c.cfg.symAddr 0), .i64 c.u.strm, .i64 (c.cfg.symAddr 1), .i64 64080#64, .i64 100000#64,
      .i64 x13, .i64 x14]

@[expose] def At26 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a t : W) (x1 x16 x13 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → c.u.rnd ≠ 0 → 4 * t.toNat + 4 ≤ c.u.table.length →
    mem c (cursor c.u i) a ⊢ go c 26 [.i64 c.u.tt, .i64 (BitVec.zeroExtend 64 t), .i64 c.s, .i64 x1,
      .i64 x16, .i64 (c.cfg.symAddr 0), .i64 c.u.strm, .i64 (c.cfg.symAddr 1), .i64 64080#64,
      .i64 100000#64, .i64 x13, .i64 x14]

@[expose] def At27 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a : W) (x16 x8 x13 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → c.u.rnd ≠ 0 →
    mem c (cursor c.u i) a ⊢ go c 27 [.i64 c.s, .i64 (c.cfg.symAddr 0), .i64 x16, .i64 x8,
      .i64 c.u.strm, .i64 (c.cfg.symAddr 1), .i64 64080#64, .i64 100000#64, .i64 x13, .i64 x14]

@[expose] def At28 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a : W) (x1 x16 x8 x13 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → c.u.rnd ≠ 0 →
    mem c (cursor c.u i) a ⊢ go c 28 [.i64 x1, .i64 x16, .i64 c.s, .i64 x8, .i64 c.u.strm,
      .i64 (c.cfg.symAddr 1), .i64 64080#64, .i64 100000#64, .i64 (c.cfg.symAddr 0), .i64 x13,
      .i64 x14]

@[expose] def At29 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a : W) (x4 x13 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → c.u.rnd ≠ 0 →
    mem c (cursor c.u i) a ⊢ go c 29 [.i64 c.s, .i64 x4, .i64 c.u.strm, .i64 (c.cfg.symAddr 1),
      .i64 64080#64, .i64 100000#64, .i64 (c.cfg.symAddr 0), .i64 x13, .i64 x14]

@[expose] def At30 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a : W) (x13 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → c.u.rnd ≠ 0 →
    mem c (cursor c.u i) a ⊢ go c 30 [.i64 c.u.strm, .i64 c.s, .i64 (c.cfg.symAddr 1), .i64 64080#64,
      .i64 100000#64, .i64 (c.cfg.symAddr 0), .i64 x13, .i64 x14]

@[expose] def At31 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a : W) (x13 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → c.u.rnd ≠ 0 → 0 < a.toNat →
    mem c (cursor c.u i) a ⊢ go c 31 [.i64 c.s, .i64 c.u.strm, .i64 (c.cfg.symAddr 1), .i64 64080#64,
      .i64 100000#64, .i64 (c.cfg.symAddr 0), .i64 x13, .i64 x14]

@[expose] def At32 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a : W) (x8 x13 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat < n → c.u.rnd ≠ 0 →
    mem c (cursor c.u i) a ⊢ go c 32 [.i64 c.u.strm, .i64 (BitVec.zeroExtend 64 a), .i64 x8,
      .i64 c.s, .i64 (c.cfg.symAddr 1), .i64 64080#64, .i64 100000#64, .i64 (c.cfg.symAddr 0),
      .i64 x13, .i64 x14]

@[expose] def At33 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a : W) (x2 x13 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → c.u.rnd ≠ 0 →
    mem c (cursor c.u i) a ⊢ go c 33 [.i64 c.s, .i64 x2, .i64 c.u.strm, .i64 (c.cfg.symAddr 1),
      .i64 64080#64, .i64 100000#64, .i64 (c.cfg.symAddr 0), .i64 x13, .i64 x14]

@[expose] def At34 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a : W) (x18 x13 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → c.u.rnd ≠ 0 →
    mem c (cursor c.u i) a ⊢ go c 34 [.i64 c.s, .i64 x18, .i64 c.u.strm, .i64 (c.cfg.symAddr 1),
      .i64 64080#64, .i64 100000#64, .i64 (c.cfg.symAddr 0), .i64 x13, .i64 x14]

/-! The plain path keeps the cursor in x12 and room in w13. Block 44
starts a new run. To get there again, block 36 must see a positive run
length or the room must already have decreased. In the inner loop x4
counts the bytes emitted within this run, with k bounding the remaining
space from that offset. -/

@[expose] def At35 (c : Context) : Prop :=
    initial c ⊢ go c 35 [.i64 c.s]

@[expose] def At36 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a ch len : W) (x2 x1 x15 x8 x16 x9 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → ch.toNat < 256 →
    (len.slt 1#32 = false ∨ a.toNat < n) →
    initial c ⊢ go c 36 [.i64 (BitVec.zeroExtend 64 len), .i64 x2, .i64 x1, .i64 x15,
      .i64 (BitVec.zeroExtend 64 a), .i64 c.s, .i64 x8, .i64 x16,
      .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 x9, .i64 (BitVec.zeroExtend 64 ch),
      .i64 c.u.tt, .i64 (cursor c.u i), .i64 (c.cfg.symAddr 1), .i64 x14]

@[expose] def At37 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a ch : W) (x8 x3 x9 x2 x16 x1 x15 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → ch.toNat < 256 →
    initial c ⊢ go c 37 [.i64 (BitVec.zeroExtend 64 a), .i64 c.s, .i64 x8, .i64 x3, .i64 x9,
      .i64 (BitVec.zeroExtend 64 ch), .i64 x2, .i64 c.u.tt, .i64 x16, .i64 x1, .i64 (cursor c.u i),
      .i64 (c.cfg.symAddr 1), .i64 x15, .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)),
      .i64 x14]

@[expose] def At38 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a ch : W) (x3 x9 x8 x2 x1 x15 x16 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → 0 < a.toNat → ch.toNat < 256 →
    initial c ⊢ go c 38 [.i64 x3, .i64 (BitVec.zeroExtend 64 a), .i64 (cursor c.u i),
      .i64 (BitVec.zeroExtend 64 ch), .i64 x9, .i64 (c.cfg.symAddr 1), .i64 c.s, .i64 x8, .i64 x2,
      .i64 x1, .i64 x15, .i64 c.u.tt, .i64 x16, .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)),
      .i64 x14]

@[expose] def At39 (c : Context) (n : Nat) (k : Nat) : Prop :=
  ∀ (i : Nat) (a : W) (j : Nat) (ch : W) (x6 x9 x8 x2 x1 x15 x3 x16 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → j < a.toNat → a.toNat - j ≤ k → ch.toNat < 256 →
    initial c ⊢ go c 39 [.i64 x6, .i64 (BitVec.ofNat 64 j), .i64 (BitVec.zeroExtend 64 a),
      .i64 (cursor c.u i), .i64 (BitVec.zeroExtend 64 ch), .i64 x9, .i64 (BitVec.zeroExtend 64 a),
      .i64 (c.cfg.symAddr 1), .i64 c.s, .i64 x8, .i64 x2, .i64 x1, .i64 x15, .i64 x3, .i64 c.u.tt,
      .i64 x16, .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 x14]

@[expose] def At40 (c : Context) (n : Nat) (k : Nat) : Prop :=
  ∀ (i : Nat) (a : W) (j : Nat) (ch : W) (x9 x6 x3 x8 x2 x1 x15 x16 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → j < a.toNat → a.toNat - j ≤ k → ch.toNat < 256 →
    initial c ⊢ go c 40 [.i64 (BitVec.zeroExtend 64 ch), .i64 x9, .i64 (cursor c.u i),
      .i64 (BitVec.ofNat 64 j), .i64 (BitVec.zeroExtend 64 a), .i64 (c.cfg.symAddr 1), .i64 x6,
      .i64 (BitVec.zeroExtend 64 a), .i64 x3, .i64 c.s, .i64 x8, .i64 x2, .i64 x1, .i64 x15,
      .i64 c.u.tt, .i64 x16, .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 x14]

@[expose] def At41 (c : Context) : Prop :=
  ∀ (x12 x4 x3 x8 x9 x10 x2 x16 x1 : X),
    initial c ⊢ go c 41 [.i64 x12, .i64 x4, .i64 x3, .i64 c.s, .i64 x8, .i64 x9, .i64 x10, .i64 x2,
      .i64 c.u.tt, .i64 x16, .i64 x1]

@[expose] def At42 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a : W) (j : Nat) (ch : W) (x9 x8 x2 x1 x15 x16 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → j < a.toNat → ch.toNat < 256 →
    initial c ⊢ go c 42 [.i64 (BitVec.zeroExtend 64 a), .i64 (BitVec.ofNat 64 j),
      .i64 (cursor c.u i), .i64 (BitVec.zeroExtend 64 ch), .i64 x9, .i64 (c.cfg.symAddr 1), .i64 c.s,
      .i64 x8, .i64 x2, .i64 x1, .i64 x15, .i64 c.u.tt, .i64 x16,
      .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 x14]

@[expose] def At43 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a ch : W) (x9 x2 x1 x15 x16 x8 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → 0 < a.toNat → ch.toNat < 256 →
    initial c ⊢ go c 43 [.i64 (BitVec.zeroExtend 64 ch), .i64 x9, .i64 (cursor c.u i),
      .i64 (BitVec.zeroExtend 64 a), .i64 (c.cfg.symAddr 1), .i64 x2, .i64 x1, .i64 x15, .i64 x16,
      .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 c.s, .i64 x8, .i64 c.u.tt, .i64 x14]

@[expose] def At44 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a : W) (x2 x1 x15 x16 x8 x9 x10 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n →
    initial c ⊢ go c 44 [.i64 x2, .i64 x1, .i64 x15, .i64 x16,
      .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 c.s, .i64 x8,
      .i64 (BitVec.zeroExtend 64 a), .i64 c.u.tt, .i64 x9, .i64 x10, .i64 (cursor c.u i), .i64 x14,
      .i64 (c.cfg.symAddr 1)]

@[expose] def At45 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a : W) (x15 x5 x16 x8 x4 x9 x10 x14 : X) (fl : PState),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n →
    initial c ⊢ go c 45 [.i64 x15, .i64 x5, .i64 x16,
      .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 c.s, .i64 x8,
      .i64 (BitVec.zeroExtend 64 a), .i64 c.u.tt, .i64 x4, .i64 x9, .i64 x10, .i64 (cursor c.u i),
      .i64 x14, .i64 (c.cfg.symAddr 1), .flags fl]

@[expose] def At46 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a : W) (x16 x4 x5 x14 x9 x15 x8 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n →
    initial c ⊢ go c 46 [.i64 x16, .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 c.u.tt,
      .i64 x4, .i64 x5, .i64 (BitVec.zeroExtend 64 a), .i64 x14, .i64 x9, .i64 (cursor c.u i),
      .i64 (c.cfg.symAddr 1), .i64 x15, .i64 c.s, .i64 x8]

@[expose] def At47 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a : W) (x16 x4 x5 x14 x9 x15 x8 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → 4 * (x16.truncate 32).toNat + 4 ≤ c.u.table.length →
    initial c ⊢ go c 47 [.i64 c.u.tt, .i64 x16, .i64 x4, .i64 x5, .i64 (BitVec.zeroExtend 64 a),
      .i64 x14, .i64 x9, .i64 (cursor c.u i), .i64 (c.cfg.symAddr 1),
      .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 x15, .i64 c.s, .i64 x8]

@[expose] def At48 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a ch t : W) (x4 x14 x5 x15 x9 x2 x8 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → ch.toNat < 256 →
    initial c ⊢ go c 48 [.i64 x4, .i64 x14, .i64 (BitVec.zeroExtend 64 t),
      .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 x5, .i64 c.u.tt, .i64 x15,
      .i64 (BitVec.zeroExtend 64 a), .i64 (BitVec.zeroExtend 64 ch), .i64 x9, .i64 (cursor c.u i),
      .i64 (c.cfg.symAddr 1), .i64 x2, .i64 c.s, .i64 x8]

@[expose] def At49 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a ch : W) (x5 x9 x2 x15 x8 x16 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → ch.toNat < 256 →
    initial c ⊢ go c 49 [.i64 x5, .i64 (BitVec.zeroExtend 64 a), .i64 (BitVec.zeroExtend 64 ch),
      .i64 x9, .i64 (cursor c.u i), .i64 (c.cfg.symAddr 1), .i64 x2, .i64 x15, .i64 c.s, .i64 x8,
      .i64 x16, .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 c.u.tt, .i64 x14]

@[expose] def At50 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a ch : W) (x9 x2 x1 x15 x8 x16 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → ch.toNat < 256 →
    initial c ⊢ go c 50 [.i64 (BitVec.zeroExtend 64 a), .i64 (BitVec.zeroExtend 64 ch), .i64 x9,
      .i64 (cursor c.u i), .i64 (c.cfg.symAddr 1), .i64 x2, .i64 x1, .i64 x15, .i64 c.s, .i64 x8,
      .i64 x16, .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 c.u.tt, .i64 x14]

@[expose] def At51 (c : Context) : Prop :=
  ∀ (x8 x13 x9 x10 x2 x16 x1 x12 : X),
    initial c ⊢ go c 51 [.i64 c.s, .i64 x8, .i64 x13, .i64 x9, .i64 x10, .i64 x2, .i64 c.u.tt,
      .i64 x16, .i64 x1, .i64 x12]

@[expose] def At52 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a ch t : W) (x4 x15 x14 x5 x8 x9 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → ch.toNat < 256 →
    initial c ⊢ go c 52 [.i64 (BitVec.zeroExtend 64 t),
      .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 c.u.tt, .i64 x4, .i64 x15, .i64 x14,
      .i64 x5, .i64 (BitVec.zeroExtend 64 a), .i64 c.s, .i64 x8, .i64 x9,
      .i64 (BitVec.zeroExtend 64 ch), .i64 (cursor c.u i), .i64 (c.cfg.symAddr 1)]

@[expose] def At53 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a ch t : W) (x4 x15 x14 x5 x8 x9 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → ch.toNat < 256 → 4 * t.toNat + 4 ≤ c.u.table.length
    →
    initial c ⊢ go c 53 [.i64 c.u.tt, .i64 (BitVec.zeroExtend 64 t), .i64 x4, .i64 x15, .i64 x14,
      .i64 x5, .i64 (BitVec.zeroExtend 64 a), .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)),
      .i64 c.s, .i64 x8, .i64 x9, .i64 (BitVec.zeroExtend 64 ch), .i64 (cursor c.u i),
      .i64 (c.cfg.symAddr 1)]

@[expose] def At54 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a ch len t : W) (x6 x4 x5 x15 x14 x8 x9 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → ch.toNat < 256 →
    (len.slt 1#32 = false ∨ a.toNat < n) →
    initial c ⊢ go c 54 [.i64 x6, .i64 x4, .i64 x5, .i64 (BitVec.zeroExtend 64 len),
      .i64 (BitVec.zeroExtend 64 t), .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 x15,
      .i64 (BitVec.zeroExtend 64 a), .i64 c.u.tt, .i64 x14, .i64 c.s, .i64 x8, .i64 x9,
      .i64 (BitVec.zeroExtend 64 ch), .i64 (cursor c.u i), .i64 (c.cfg.symAddr 1)]

@[expose] def At55 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a ch t : W) (x4 x15 x14 x5 x8 x9 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → ch.toNat < 256 →
    initial c ⊢ go c 55 [.i64 (BitVec.zeroExtend 64 t),
      .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 c.u.tt, .i64 x4, .i64 x15, .i64 x14,
      .i64 x5, .i64 (BitVec.zeroExtend 64 a), .i64 c.s, .i64 x8, .i64 x9,
      .i64 (BitVec.zeroExtend 64 ch), .i64 (cursor c.u i), .i64 (c.cfg.symAddr 1)]

@[expose] def At56 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a ch t : W) (x4 x15 x14 x5 x8 x9 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → ch.toNat < 256 → 4 * t.toNat + 4 ≤ c.u.table.length
    →
    initial c ⊢ go c 56 [.i64 c.u.tt, .i64 (BitVec.zeroExtend 64 t), .i64 x4, .i64 x15, .i64 x14,
      .i64 x5, .i64 (BitVec.zeroExtend 64 a), .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)),
      .i64 c.s, .i64 x8, .i64 x9, .i64 (BitVec.zeroExtend 64 ch), .i64 (cursor c.u i),
      .i64 (c.cfg.symAddr 1)]

@[expose] def At57 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a ch len t : W) (x7 x4 x5 x15 x8 x9 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → ch.toNat < 256 →
    (len.slt 1#32 = false ∨ a.toNat < n) →
    initial c ⊢ go c 57 [.i64 x7, .i64 x4, .i64 (BitVec.zeroExtend 64 t), .i64 x5,
      .i64 (BitVec.zeroExtend 64 len), .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 x15,
      .i64 (BitVec.zeroExtend 64 a), .i64 c.u.tt, .i64 c.s, .i64 x8, .i64 x9,
      .i64 (BitVec.zeroExtend 64 ch), .i64 (cursor c.u i), .i64 (c.cfg.symAddr 1), .i64 x14]

@[expose] def At58 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a ch t : W) (x4 x15 x8 x9 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → ch.toNat < 256 →
    initial c ⊢ go c 58 [.i64 (BitVec.zeroExtend 64 t),
      .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 c.u.tt, .i64 x4, .i64 x15,
      .i64 (BitVec.zeroExtend 64 a), .i64 c.s, .i64 x8, .i64 x9, .i64 (BitVec.zeroExtend 64 ch),
      .i64 (cursor c.u i), .i64 (c.cfg.symAddr 1), .i64 x14]

@[expose] def At59 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a ch t : W) (x4 x15 x8 x9 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → ch.toNat < 256 → 4 * t.toNat + 4 ≤ c.u.table.length
    →
    initial c ⊢ go c 59 [.i64 c.u.tt, .i64 (BitVec.zeroExtend 64 t),
      .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 x4, .i64 x15,
      .i64 (BitVec.zeroExtend 64 a), .i64 c.s, .i64 x8, .i64 x9, .i64 (BitVec.zeroExtend 64 ch),
      .i64 (cursor c.u i), .i64 (c.cfg.symAddr 1), .i64 x14]

@[expose] def At60 (c : Context) (n : Nat) : Prop :=
  ∀ (i : Nat) (a ch t : W) (x16 x4 x15 x8 x9 x14 : X),
    i + a.toNat ≤ c.u.avail.toNat → a.toNat ≤ n → ch.toNat < 256 → 4 * t.toNat + 4 ≤ c.u.table.length
    →
    initial c ⊢ go c 60 [.i64 c.u.tt, .i64 (BitVec.zeroExtend 64 t), .i64 x16, .i64 x4, .i64 x15,
      .i64 (BitVec.zeroExtend 64 a), .i64 c.s, .i64 x8,
      .i64 (BitVec.zeroExtend 64 (c.u.size * 100000#32)), .i64 x9, .i64 (BitVec.zeroExtend 64 ch),
      .i64 (cursor c.u i), .i64 (c.cfg.symAddr 1), .i64 x14]

@[expose] def At61 (c : Context) : Prop :=
  ∀ (p : X) (a : W),
    mem c p a ⊢ go c 61 []

@[expose] def At62 (c : Context) : Prop :=
  ∀ (x12 x4 x3 x8 x9 x10 x2 x16 x1 : X),
    initial c ⊢ go c 62 [.i64 x12, .i64 x4, .i64 x3, .i64 c.s, .i64 x8, .i64 x9, .i64 x10, .i64 x2,
      .i64 c.u.tt, .i64 x16, .i64 x1]

@[expose] def At63 (c : Context) : Prop :=
  ∀ (x8 x13 x9 x10 x3 x2 x16 x1 x12 : X),
    initial c ⊢ go c 63 [.i64 c.s, .i64 x8, .i64 x13, .i64 x9, .i64 x10, .i64 x3, .i64 x2,
      .i64 c.u.tt, .i64 x16, .i64 x1, .i64 x12]

@[expose] def At64 (c : Context) : Prop :=
  ∀ (x9 x10 x3 x2 x16 x1 x12 x13 : X),
    initial c ⊢ go c 64 [.i64 c.u.strm, .i64 c.s, .i64 x9, .i64 x10, .i64 x3, .i64 x2, .i64 c.u.tt,
      .i64 x16, .i64 x1, .i64 x12, .i64 x13]

@[expose] def At65 (c : Context) : Prop :=
  ∀ (x9 x10 x3 x2 x16 x1 x12 x13 : X),
    initial c ⊢ go c 65 [.i64 c.s, .i64 x9, .i64 x10, .i64 x3, .i64 x2, .i64 c.u.tt, .i64 x16,
      .i64 x1, .i64 c.u.strm, .i64 x12, .i64 x13]

@[expose] def At66 (c : Context) : Prop :=
  ∀ (p : X) (a : W) (x8 : X),
    mem c p a ⊢ go c 66 [.i64 x8]

@[expose] def At67 (c : Context) : Prop :=
  ∀ (p : X) (a : W),
    mem c p a ⊢ go c 67 []

@[expose] def At68 (c : Context) : Prop :=
  ∀ (x8 x13 x9 x10 x2 x16 x1 x12 : X),
    initial c ⊢ go c 68 [.i64 c.s, .i64 x8, .i64 x13, .i64 x9, .i64 x10, .i64 x2, .i64 c.u.tt,
      .i64 x16, .i64 x1, .i64 x12]

@[expose] def At69 (c : Context) : Prop :=
  ∀ (x15 x5 x8 x13 x9 x10 x16 x12 : X),
    initial c ⊢ go c 69 [.i64 x15, .i64 x5, .i64 c.s, .i64 x8, .i64 x13, .i64 x9, .i64 x10,
      .i64 c.u.tt, .i64 x16, .i64 x12]

end Bzip2ProofLib.Fn.unRLE_obuf_to_output_FAST
