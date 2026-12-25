import fn.unRLE_obuf_to_output_SMALL.PlainLoop

/-!
# `unRLE_obuf_to_output_SMALL` refines `Output.run true`

`unRLE_obuf_to_output_SMALL (s)` (`bzlib.c:705-804`) writes the decoded block, walking `s->ll16`
and `s->ll4` and finding each byte with `BZ2_indexIntoF` (`BZ_GET_SMALL`,
`bzlib_private.h:475-479`), into `s->strm->next_out`; the Oracle function is
`Bzip2.Oracle.Stream.Decompress.Output.run` with `small = true` (the caller, `bzlib.c:820-821`,
calls the small function when `s->smallDecompress` is true). Both of its loops, randomised
(`bzlib.c:710-757`) and plain (`bzlib.c:759-803`), are the Oracle's `smallLoop`.

* `Hyps glob m L o A lo hi`: the memory `m` holds the Oracle state `o` in the `DState` at
  `L.sb`/`L.so`, the room `A` and the counts `lo`, `hi` in its `bz_stream`, and the walk of
  `o.tt` in `ll16`, `ll4` and `cftab` (`LL`: the byte of entry `i` is the `cftab` bucket of `i`,
  its link `ll16[i] | ll4[i] << 16`). The `DState`, stream fields, output range, `ll16` and `ll4`
  may share objects; `Apart` separates their bytes.
* `after m L o A lo hi`: the memory the call leaves: `m` with the `DState`'s fields holding
  `(run true o A).state` (`dS`), the `bz_stream`'s `next_out`, `avail_out` and `total_out`
  advanced by the bytes reported (`zOut`), and the output buffer holding `(run true o A).bytes`
  from `next_out`; every other byte as it was.
* `unRLE_obuf_to_output_SMALL_refines`: from `m`, in an `Env` whose `BZ2_indexIntoF` meets
  `IndexIntoF`, `lifted` returns `1` exactly when the Oracle reports the block corrupt, and leaves
  `after`, within `fuelBound` blocks.
-/

namespace Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL

open Bzip2.Bridge Bzip2.Oracle Bzip2.Oracle.Decompress.Block Bzip2.Oracle.Stream.Decompress.Output

/-- The `DState`'s fields that hold an Oracle state. -/
def dS (s : State) : DSv :=
  ⟨s.stateOutCh.toBitVec, BitVec.ofNat 32 s.stateOutLen, BitVec.ofNat 32 s.walk.rand.rNToGo,
    BitVec.ofNat 32 s.walk.rand.rTPos, BitVec.ofNat 32 s.walk.tPos, BitVec.ofNat 32 s.k0.toNat,
    BitVec.ofNat 32 s.walk.used, s.crc.toBitVec⟩

/-- The `bz_stream`'s fields after `n` bytes are reported with `a` bytes of room left, from
`next_out` originally `L.nextOut` and `total_out` = `hi * 2 ^ 32 + lo`. -/
def zOut (L : Lay) (lo hi : BitVec 32) (n a : Nat) : ZSv :=
  ⟨np L n, BitVec.ofNat 32 a, lo + BitVec.ofNat 32 n,
    hi + BitVec.ofNat 32 ((lo.toNat + n) / 2 ^ 32)⟩

/-- The `bz_stream`'s fields as the call finds them. -/
def zIn (L : Lay) (A : Nat) (lo hi : BitVec 32) : ZSv := ⟨np L 0, BitVec.ofNat 32 A, lo, hi⟩

/-- The registers the Oracle starts from (`Output.run`). -/
def regs0 (o : State) (A : Nat) : Regs :=
  ⟨o.stateOutLen, o.stateOutCh, o.k0, o.walk, o.crc, A, ByteArray.empty⟩

/-- The fields the call writes: in a randomised block also the mask's. -/
def dsOf (rnd : Bool) (d : DSv) : List (Nat × List Byte) := if rnd then randDs d else fastDs d

/-- The reported bytes consume exactly the room deducted from `avail_out`. -/
def Fits (o : State) (A : Nat) : Prop :=
  (run true o A).bytes.size + (run true o A).avail = A

/-- The memory after the call. -/
def after (m : Mem) (L : Lay) (o : State) (A : Nat) (lo hi : BitVec 32) : Mem :=
  cur m L (dsOf o.randomised (dS (run true o A).state))
    (zsF (zOut L lo hi (run true o A).bytes.size (run true o A).avail))
    (run true o A).bytes.data.toList

/-- What `unRLE_obuf_to_output_SMALL` assumes of the memory: the objects (`LayOk`, and `RandOk`
for the table of a randomised block), the block's walk in `ll16`, `ll4` and `cftab` (`LL`), the
`DState`'s and `bz_stream`'s fields holding the Oracle state `o`, the room `A` and `total_out`
(`lo`, `hi`), and the bounds the decoder's states meet. -/
structure Hyps (glob : String → Ptr) (m : Mem) (L : Lay) (o : State) (A : Nat)
    (lo hi : BitVec 32) : Prop where
  lay : LayOk glob m L
  rnums : o.randomised = true → RandOk glob m L
  tab : ∃ c, LL L o.tt o.nblock c
  nb : o.nblock + 8 < 2 ^ 31
  bs : ∃ bs, bs ≤ 9 ∧ o.nblock ≤ 100000 * bs ∧
    readBytes L.os.bytes (L.so + 40) 4 = encode 32 (BitVec.ofNat 32 bs)
  nbv : readBytes L.os.bytes (L.so + 64080) 4 = encode 32 (BitVec.ofNat 32 o.nblock)
  rnd : readBytes L.os.bytes (L.so + 20) 1 = [.val (if o.randomised then 1 else 0)]
  ch : readBytes L.os.bytes (L.so + 12) 1 = [.val o.stateOutCh.toBitVec]
  len : readBytes L.os.bytes (L.so + 16) 4 = encode 32 (BitVec.ofNat 32 o.stateOutLen)
  rn : o.randomised = true →
    readBytes L.os.bytes (L.so + 24) 4 = encode 32 (BitVec.ofNat 32 o.walk.rand.rNToGo)
  rt : o.randomised = true →
    readBytes L.os.bytes (L.so + 28) 4 = encode 32 (BitVec.ofNat 32 o.walk.rand.rTPos)
  tpos : readBytes L.os.bytes (L.so + 60) 4 = encode 32 (BitVec.ofNat 32 o.walk.tPos)
  k0 : readBytes L.os.bytes (L.so + 64) 4 = encode 32 (BitVec.ofNat 32 o.k0.toNat)
  used : readBytes L.os.bytes (L.so + 1092) 4 = encode 32 (BitVec.ofNat 32 o.walk.used)
  crc : readBytes L.os.bytes (L.so + 3184) 4 = encode 32 o.crc.toBitVec
  next : readBytes L.oz.bytes (L.zo + 24) 8 = encodePtr L.nextOut
  avail : readBytes L.oz.bytes (L.zo + 32) 4 = encode 32 (BitVec.ofNat 32 A)
  lo : readBytes L.oz.bytes (L.zo + 36) 4 = encode 32 lo
  hi : readBytes L.oz.bytes (L.zo + 40) 4 = encode 32 hi
  A32 : A < 2 ^ 32
  room : L.oo + A = L.limit
  tposLt : o.walk.tPos < o.nblock
  usedLe : o.walk.used ≤ o.nblock + 2
  lenLt : o.stateOutLen < 2 ^ 31
  rnLt : o.randomised = true → o.walk.rand.rNToGo < 2 ^ 31
  rtLt : o.randomised = true → o.walk.rand.rTPos < 512

/-- Enough fuel for any call: `5 * A + 40 * nblock + 121` blocks. -/
def fuelBound : Nat := 2 ^ 40

/-! ## The memory as the call finds it -/

theorem cur_self {glob : String → Ptr} {m : Mem} {L : Lay} (h : LayOk glob m L)
    {ds zs : List (Nat × List Byte)} (hd : Disj ds) (hz : Disj zs)
    (hds : ∀ f ∈ ds, L.so + f.1 + f.2.length ≤ L.os.bytes.size ∧
      readBytes L.os.bytes (L.so + f.1) f.2.length = f.2)
    (hzs : ∀ f ∈ zs, L.zo + f.1 + f.2.length ≤ L.oz.bytes.size ∧
      readBytes L.oz.bytes (L.zo + f.1) f.2.length = f.2) :
    cur m L ds zs [] = m := by
  apply Array.ext_getElem?
  intro b
  cases ho : m[b]? with
  | none => simp only [cur, Array.getElem?_mapIdx, ho, Option.map_none]
  | some o =>
    have same : ∀ {i obj}, m[i]? = some obj → b = i → obj = o := by
      rintro i obj hi rfl
      exact Option.some.inj (hi.symm.trans ho)
    have he : curBytes L ds zs [] b o.bytes = o.bytes := by
      apply ext! (by simp)
      intro p hp
      rw [curBytes_get _ _ _ _ _ _ _ (by simpa using hp), curByte, put_self _ _ _ hd hds,
        put_self _ _ _ hz hzs]
      split_ifs with hs hz hb
      · rw [same h.s_obj hs.1]
      · rw [same h.z_obj hz.1]
      · obtain ⟨hi, hl, hu⟩ := hb
        rw [same (h.b_obj (by omega)) hi]
        rfl
      · rfl
    rw [cur_obj ho, he]

section
variable {glob : String → Ptr} {m : Mem} {L : Lay} {o : State} {A : Nat} {lo hi : BitVec 32}

theorem zIn_self (h : Hyps glob m L o A lo hi) :
    ∀ f ∈ zsF (zIn L A lo hi), L.zo + f.1 + f.2.length ≤ L.oz.bytes.size ∧
      readBytes L.oz.bytes (L.zo + f.1) f.2.length = f.2 := by
  have hz := h.lay.z_size
  intro f hf
  simp only [zsF, zIn, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact ⟨by simp; omega, by simpa [np] using h.next⟩
  · exact ⟨by simp; omega, by simpa using h.avail⟩
  · exact ⟨by simp; omega, by simpa using h.lo⟩
  · exact ⟨by simp; omega, by simpa using h.hi⟩

theorem fast_self (h : Hyps glob m L o A lo hi) :
    cur m L (fastDs (dS o)) (zsF (zIn L A lo hi)) [] = m := by
  have hs := h.lay.s_size
  apply cur_self h.lay (fastDs_disj _) (zsF_disj _) _ (zIn_self h)
  intro f hf
  simp only [fastDs, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by simp; omega, by simpa [dS] using h.ch⟩
  · exact ⟨by simp; omega, by simpa [dS] using h.len⟩
  · exact ⟨by simp; omega, by simpa [dS] using h.tpos⟩
  · exact ⟨by simp; omega, by simpa [dS] using h.k0⟩
  · exact ⟨by simp; omega, by simpa [dS] using h.used⟩
  · exact ⟨by simp; omega, by simpa [dS] using h.crc⟩

theorem rand_self (h : Hyps glob m L o A lo hi) (hp : o.randomised = true) :
    cur m L (randDs (dS o)) (zsF (zIn L A lo hi)) [] = m := by
  have hs := h.lay.s_size
  apply cur_self h.lay (randDs_disj _) (zsF_disj _) _ (zIn_self h)
  intro f hf
  simp only [randDs, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by simp; omega, by simpa [dS] using h.ch⟩
  · exact ⟨by simp; omega, by simpa [dS] using h.len⟩
  · exact ⟨by simp; omega, by simpa [dS] using h.rn hp⟩
  · exact ⟨by simp; omega, by simpa [dS] using h.rt hp⟩
  · exact ⟨by simp; omega, by simpa [dS] using h.tpos⟩
  · exact ⟨by simp; omega, by simpa [dS] using h.k0⟩
  · exact ⟨by simp; omega, by simpa [dS] using h.used⟩
  · exact ⟨by simp; omega, by simpa [dS] using h.crc⟩

end

theorem zOut_zero (L : Lay) (A : Nat) (lo hi : BitVec 32) : zOut L lo hi 0 A = zIn L A lo hi := by
  have := lo.isLt
  simp only [zOut, zIn, Nat.add_zero, Nat.div_eq_of_lt this]
  congr 1 <;> simp

section run
variable {E : Env} {m : Mem} {L : Lay} {o : State} {A : Nat} {lo hi : BitVec 32}

/-- The entry block: the test of `s->blockRandomised` (`bzlib.c:709`). -/
theorem bb_run (h : LayOk E.glob m L) {ds : List (Nat × List Byte)} (hc : Clear ds 20 1)
    {v : BitVec 8} (hv : readBytes L.os.bytes (L.so + 20) 1 = [.val v])
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb (.mem L.sb L.so))).run (cur m L ds zs out) =
      .ok (.jump (if v != 0 then .bb4 (.mem L.sb L.so) else .bb515 (.mem L.sb L.so)),
        cur m L ds zs out) := by
  simp only [bits_simp, Bits.run_branch, run_bind, step, bb, gep_s h 20 (by norm_num) (by norm_num),
    load_rnd h hc hv]
  split <;> rfl

theorem run_small (rf : Regs) (c : Bool)
    (heq : smallLoop o.tt o.randomised o.nblock (o.nblock + 4) (regs0 o A) = (rf, c)) :
    Bzip2.Oracle.Stream.Decompress.Output.run true o A = ⟨o.save rf, rf.out, rf.avail, c⟩ := by
  have hr0 :
      ({ len := o.stateOutLen, ch := o.stateOutCh, k0 := o.k0, walk := o.walk, crc := o.crc,
         avail := A, out := ByteArray.empty } : Regs) = regs0 o A := rfl
  simp only [Bzip2.Oracle.Stream.Decompress.Output.run, hr0, heq, Bool.true_or, ↓reduceIte]

theorem zR_regs0 (L : Lay) (o : State) (A : Nat) (lo hi : BitVec 32) :
    zR L (zIn L A lo hi) (regs0 o A) = zIn L A lo hi :=
  zOut_zero L A lo hi

theorem nb20 (h : Hyps E.glob m L o A lo hi) : o.nblock ≤ 2 ^ 20 := by
  obtain ⟨bs, hbs, hnbs, _⟩ := h.bs
  omega

/-- A randomised block: `bb4`, then `rand_loop`. -/
theorem rand_refines (hix : IndexIntoF E) (hs : StackRoom E m 0) (h : Hyps E.glob m L o A lo hi)
    (hp : o.randomised = true) :
    Fits o A ∧ ∃ k, k ≤ 5 * A + 40 * o.nblock + 121 ∧ ∀ fuel,
      (lifted E (fuel + k) (.mem L.sb L.so)).run m =
        .ok (if (run true o A).corrupt then 1 else 0, after m L o A lo hi) := by
  obtain ⟨bs, hbs, hnbs, hbsv⟩ := h.bs
  obtain ⟨c, htt⟩ := h.tab
  have hnb := h.nb
  have hI : InvR o.nblock A (regs0 o A) :=
    ⟨h.tposLt, h.usedLe, h.lenLt, h.rnLt hp, h.rtLt hp, by simp [regs0]⟩
  obtain ⟨hav, k, hk, hg⟩ := rand_loop (E := E) h.lay (h.rnums hp) hix hs htt (nb20 h) hnb h.nbv
    bs hbs hbsv hnbs (zIn L A lo hi) A h.A32 h.room.le (o.nblock + 4) (regs0 o A) hI
    (by show o.nblock + 3 - o.walk.used ≤ o.nblock + 4; omega)
  simp only [regs0] at hk
  rcases heq : smallLoop o.tt true o.nblock (o.nblock + 4) (regs0 o A) with ⟨rf, cr⟩
  rw [heq] at hav hg
  have heq' : smallLoop o.tt o.randomised o.nblock (o.nblock + 4) (regs0 o A) = (rf, cr) := by
    rw [hp]; exact heq
  refine ⟨?_, k + 1, by omega, fun fuel => ?_⟩
  · simp only [Fits, run_small rf cr heq']
    exact hav
  have hmr : MR m L (zIn L A lo hi) (regs0 o A) = m := by
    rw [MR, zR_regs0]; exact rand_self h hp
  have hv : readBytes L.os.bytes (L.so + 20) 1 = [.val 1] := by simpa [hp] using h.rnd
  have c1 : ((1 : BitVec 8) != 0) = true := by decide
  have e1 : (step E (.bb (.mem L.sb L.so))).run (MR m L (zIn L A lo hi) (regs0 o A)) =
      .ok (.jump (.bb4 (.mem L.sb L.so)), MR m L (zIn L A lo hi) (regs0 o A)) := by
    rw [MR, bb_run h.lay (clear_rand _).2.1 hv]
    simp only [c1, ↓reduceIte]
  simp only [lifted]
  conv_lhs => rw [← hmr]
  rw [show fuel + (k + 1) = fuel + k + 1 by omega, run_jump e1]
  refine (hg fuel).trans ?_
  simp only [after, dsOf, run_small rf cr heq', hp, ↓reduceIte]
  rfl

/-- A plain block: `bb515`, then `plain_loop`. -/
theorem plain_refines (hix : IndexIntoF E) (hs : StackRoom E m 0) (h : Hyps E.glob m L o A lo hi)
    (hp : o.randomised = false) :
    Fits o A ∧ ∃ k, k ≤ 5 * A + 40 * o.nblock + 121 ∧ ∀ fuel,
      (lifted E (fuel + k) (.mem L.sb L.so)).run m =
        .ok (if (run true o A).corrupt then 1 else 0, after m L o A lo hi) := by
  obtain ⟨bs, hbs, hnbs, hbsv⟩ := h.bs
  obtain ⟨c, htt⟩ := h.tab
  have hnb := h.nb
  have hI : InvF o.nblock A (regs0 o A) :=
    ⟨h.tposLt, h.usedLe, h.lenLt, by simp [regs0]⟩
  obtain ⟨hav, k, hk, hg⟩ := plain_loop (E := E) h.lay hix hs htt (nb20 h) hnb h.nbv
    bs hbs hbsv hnbs (zIn L A lo hi) A h.A32 h.room.le (o.nblock + 4) (regs0 o A) hI
    (by show o.nblock + 3 - o.walk.used ≤ o.nblock + 4; omega)
  simp only [regs0] at hk
  rcases heq : smallLoop o.tt false o.nblock (o.nblock + 4) (regs0 o A) with ⟨rf, cr⟩
  rw [heq] at hav hg
  have heq' : smallLoop o.tt o.randomised o.nblock (o.nblock + 4) (regs0 o A) = (rf, cr) := by
    rw [hp]; exact heq
  refine ⟨?_, k + 1, by omega, fun fuel => ?_⟩
  · simp only [Fits, run_small rf cr heq']
    exact hav
  have hmf : MF m L (zIn L A lo hi) (regs0 o A) = m := by
    rw [MF, zR_regs0]; exact fast_self h
  have hv : readBytes L.os.bytes (L.so + 20) 1 = [.val 0] := by simpa [hp] using h.rnd
  have c1 : ((0 : BitVec 8) != 0) = false := by decide
  have e1 : (step E (.bb (.mem L.sb L.so))).run (MF m L (zIn L A lo hi) (regs0 o A)) =
      .ok (.jump (.bb515 (.mem L.sb L.so)), MF m L (zIn L A lo hi) (regs0 o A)) := by
    rw [MF, bb_run h.lay (clear_fast _).2.1 hv]
    simp only [c1, Bool.false_eq_true, ↓reduceIte]
  simp only [lifted]
  conv_lhs => rw [← hmf]
  rw [show fuel + (k + 1) = fuel + k + 1 by omega, run_jump e1]
  refine (hg fuel).trans ?_
  simp only [after, dsOf, run_small rf cr heq', hp, Bool.false_eq_true, ↓reduceIte]
  rfl

end run

/-- **`unRLE_obuf_to_output_SMALL` refines `Output.run true`**: in an `Env` whose
`BZ2_indexIntoF` meets `IndexIntoF`, on a memory with room for the stack (none) that meets
`Hyps` for the Oracle state `o`, the room `A` and `total_out` = `hi * 2 ^ 32 + lo`, the lifted
function returns `1` exactly when `Output.run true o A` reports the block corrupt, and leaves
`after`: the `DState` holding the Oracle's state, the `bz_stream` advanced by the Oracle's bytes,
the output buffer holding them, every other byte as it was. The bytes and the room left add up to
`A` (`Fits`), and `fuelBound` blocks suffice. -/
theorem unRLE_obuf_to_output_SMALL_refines (E : Env) (hix : IndexIntoF E) {m : Mem} {L : Lay}
    {o : State} {A : Nat} {lo hi : BitVec 32} (hroom : StackRoom E m 0)
    (h : Hyps E.glob m L o A lo hi) :
    Fits o A ∧ ∃ k, k ≤ fuelBound ∧ ∀ fuel,
      (lifted E (fuel + k) (.mem L.sb L.so)).run m =
        .ok (if (run true o A).corrupt then 1 else 0, after m L o A lo hi) := by
  have hA := h.A32
  have hnb := h.nb
  cases hp : o.randomised
  · obtain ⟨hf, k, hk, e⟩ := plain_refines hix hroom h hp
    exact ⟨hf, k, by unfold fuelBound; omega, e⟩
  · obtain ⟨hf, k, hk, e⟩ := rand_refines hix hroom h hp
    exact ⟨hf, k, by unfold fuelBound; omega, e⟩

/-- **No undefined behaviour, and termination**, under the same hypotheses. -/
theorem unRLE_obuf_to_output_SMALL_safe (E : Env) (hix : IndexIntoF E) {m : Mem} {L : Lay}
    {o : State} {A : Nat} {lo hi : BitVec 32} (hroom : StackRoom E m 0)
    (h : Hyps E.glob m L o A lo hi) :
    ∃ k, ∀ fuel, ∃ r m', (lifted E (fuel + k) (.mem L.sb L.so)).run m = .ok (r, m') := by
  obtain ⟨-, k, -, e⟩ := unRLE_obuf_to_output_SMALL_refines E hix hroom h
  exact ⟨k, fun fuel => ⟨_, _, e fuel⟩⟩

end Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL
