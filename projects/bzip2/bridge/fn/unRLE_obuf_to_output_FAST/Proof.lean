import fn.unRLE_obuf_to_output_FAST.RandLoop

/-!
# `unRLE_obuf_to_output_FAST` refines `Output.run false`

`unRLE_obuf_to_output_FAST (s)` (`bzlib.c:535-682`) writes the decoded block from `s->tt` into
`s->strm->next_out`; the Oracle function is `Bzip2.Oracle.Stream.Decompress.Output.run` with
`small = false` (the caller, `bzlib.c:820-823`, calls the fast function when `s->smallDecompress`
is false).

* `Hyps glob m L o A lo hi`: the memory `m` holds the Oracle state `o` in the `DState` at
  `L.sb`/`L.so`, the room `A` and the counts `lo`, `hi` in its `bz_stream`, and `o.tt` in the
  `tt` array (`TT`). These ranges and the output range can share an object. `Apart` separates
  their bytes, including for a stream embedded next to its buffer and a `bzalloc` that
  supplies both `DState` and `tt` from one arena (`bzlib.c:505-510`, `decompress.c:218`,
  `bzlib_private.h:102`). The stream view covers its four output fields. At zero capacity
  the output range is empty and `L.nextOut` holds the original pointer value.
* `after m L o A lo hi`: the memory the call leaves: `m` with the `DState`'s fields holding
  `(run false o A).state` (`dS`), the `bz_stream`'s `next_out`, `avail_out` and `total_out`
  advanced by the bytes reported (`zOut`), and the output buffer holding `written o A` from
  `next_out`; every other byte as it was.
* `unRLE_obuf_to_output_FAST_refines`: from `m`, `lifted` returns `1` exactly when the Oracle
  reports the block corrupt, and leaves `after`, within `fuelBound` blocks.

On a plain block found corrupt (`bzlib.c:633-634`) the C function has already written this call's
bytes to the output buffer (`bzlib.c:615`, `bzlib.c:626`) and skips the register saves.
`written` is then `fastLoop`'s bytes, which the Oracle does not report, and the `DState` and
`bz_stream` are as they were (`(run false o A).state = o`, no bytes, `A` left).
-/

namespace Bzip2.Bridge.Fn.unRLE_obuf_to_output_FAST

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

/-- The bytes the call leaves from `next_out`: the Oracle's, but for a plain block found corrupt
(`bzlib.c:633-634`), where they are all the bytes `fastLoop` wrote in this call, unreported. -/
def written (o : State) (A : Nat) : ByteArray :=
  if !o.randomised && (run false o A).corrupt then
    (fastLoop o.tt o.nblock (3 * o.nblock + 12) .top (regs0 o A)).1.out
  else (run false o A).bytes

/-- The physical writes fit, even when unreported. Reported bytes consume exactly the
space deducted from `avail_out`. -/
def Fits (o : State) (A : Nat) : Prop :=
  (written o A).size ≤ A ∧ (run false o A).bytes.size + (run false o A).avail = A

/-- The memory after the call. -/
def after (m : Mem) (L : Lay) (o : State) (A : Nat) (lo hi : BitVec 32) : Mem :=
  cur m L (dsOf o.randomised (dS (run false o A).state))
    (zsF (zOut L lo hi (run false o A).bytes.size (run false o A).avail)) (written o A).data.toList

/-- What `unRLE_obuf_to_output_FAST` assumes: the objects (`LayOk`, and `RandOk` for the table
of a randomised block), the block (`TT`), the `DState`'s and `bz_stream`'s fields holding the
Oracle state `o`, the room `A` and `total_out` (`lo`, `hi`), and the bounds the decoder's states
meet. -/
structure Hyps (glob : String → Ptr) (m : Mem) (L : Lay) (o : State) (A : Nat)
    (lo hi : BitVec 32) : Prop where
  lay : LayOk glob m L
  rnums : o.randomised = true → RandOk glob m L
  tt : TT L o.tt o.nblock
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

/-- Enough fuel for any call: `3 * A + 60 * nblock + 126` blocks plain, `5 * A + 40 * nblock +
121` randomised. -/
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

theorem sub_ofNat32 (A a n : Nat) (h : n + a = A) (hA : A < 2 ^ 32) :
    BitVec.ofNat 32 A - BitVec.ofNat 32 a = BitVec.ofNat 32 n := by
  subst h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt (by omega : a < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]
  omega

/-- `total_out_hi32` after `n` more bytes, as the exit of the plain loop computes it
(`bzlib.c:664-667`). -/
theorem hi_ult (lo hi : BitVec 32) (n : Nat) (hn : n < 2 ^ 32) :
    (if BitVec.ult (lo + BitVec.ofNat 32 n) lo = true then hi + 1 else hi) =
      hi + BitVec.ofNat 32 ((lo.toNat + n) / 2 ^ 32) := by
  have hl := lo.isLt
  have e : (lo + BitVec.ofNat 32 n).toNat = (lo.toNat + n) % 2 ^ 32 := by
    simp [BitVec.toNat_add]
  by_cases hc : lo.toNat + n < 2 ^ 32
  · have h0 : (lo.toNat + n) / 2 ^ 32 = 0 := Nat.div_eq_of_lt hc
    have hu : BitVec.ult (lo + BitVec.ofNat 32 n) lo = false := by
      simp only [BitVec.ult, e, Nat.mod_eq_of_lt hc]; simp
    rw [hu, h0]; simp
  · have h1 : (lo.toNat + n) / 2 ^ 32 = 1 := by omega
    have hu : BitVec.ult (lo + BitVec.ofNat 32 n) lo = true := by
      simp only [BitVec.ult, e]; simp; omega
    rw [hu, h1]; simp

section run
variable {E : Env} {m : Mem} {L : Lay} {o : State} {A : Nat} {lo hi : BitVec 32}

/-- The entry block: the test of `s->blockRandomised` (`bzlib.c:540`). -/
theorem bb_run (h : LayOk E.glob m L) {ds : List (Nat × List Byte)} (hc : Clear ds 20 1)
    {v : BitVec 8} (hv : readBytes L.os.bytes (L.so + 20) 1 = [.val v])
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb (.mem L.sb L.so))).run (cur m L ds zs out) =
      .ok (.jump (if v != 0 then .bb34 (.mem L.sb L.so) else .bb461 (.mem L.sb L.so)),
        cur m L ds zs out) := by
  simp only [bits_simp, Bits.run_branch, run_bind, step, bb,gep_s h 20 (by norm_num) (by norm_num),
    load_rnd h hc hv]
  split <;> rfl

theorem bsize_empty : ByteArray.empty.size = 0 := rfl

theorem run_rand (hp : o.randomised = true) (rf : Regs) (c : Bool)
    (heq : smallLoop o.tt true o.nblock (o.nblock + 4) (regs0 o A) = (rf, c)) :
    Bzip2.Oracle.Stream.Decompress.Output.run false o A = ⟨o.save rf, rf.out, rf.avail, c⟩ := by
  have hr0 :
      ({ len := o.stateOutLen, ch := o.stateOutCh, k0 := o.k0, walk := o.walk, crc := o.crc,
         avail := A, out := ByteArray.empty } : Regs) = regs0 o A := rfl
  simp only [Bzip2.Oracle.Stream.Decompress.Output.run, hr0, hp, heq, Bool.or_true, ↓reduceIte]

theorem run_plain (hp : o.randomised = false) (rf : Regs) (c : Bool)
    (heq : fastLoop o.tt o.nblock (3 * o.nblock + 12) .top (regs0 o A) = (rf, c)) :
    Bzip2.Oracle.Stream.Decompress.Output.run false o A =
      if c then ⟨o, ByteArray.empty, A, true⟩ else ⟨o.save rf, rf.out, rf.avail, false⟩ := by
  have hr0 :
      ({ len := o.stateOutLen, ch := o.stateOutCh, k0 := o.k0, walk := o.walk, crc := o.crc,
         avail := A, out := ByteArray.empty } : Regs) = regs0 o A := rfl
  cases c <;> simp only [Bzip2.Oracle.Stream.Decompress.Output.run, hr0, hp, heq,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte]

theorem zR_regs0 (L : Lay) (o : State) (A : Nat) (lo hi : BitVec 32) :
    zR L (zIn L A lo hi) (regs0 o A) = zIn L A lo hi :=
  zOut_zero L A lo hi

/-- A randomised block: `bb34`, then `rand_loop`. -/
theorem rand_refines (h : Hyps E.glob m L o A lo hi) (hp : o.randomised = true) :
    Fits o A ∧ ∃ k, k ≤ 5 * A + 40 * o.nblock + 121 ∧ ∀ fuel,
      (lifted E (fuel + k) (.mem L.sb L.so)).run m =
        .ok (if (run false o A).corrupt then 1 else 0, after m L o A lo hi) := by
  obtain ⟨bs, hbs, hnbs, hbsv⟩ := h.bs
  have hnb := h.nb
  have hI : InvR o.nblock A (regs0 o A) :=
    ⟨h.tposLt, h.usedLe, h.lenLt, h.rnLt hp, h.rtLt hp, by simp [regs0]⟩
  obtain ⟨hav, k, hk, hg⟩ := rand_loop (E := E) h.lay (h.rnums hp) h.tt hnb h.nbv bs hbs hbsv hnbs
    (zIn L A lo hi) A h.A32 h.room.le (o.nblock + 4) (regs0 o A) hI
    (by show o.nblock + 3 - o.walk.used ≤ o.nblock + 4; omega)
  simp only [regs0] at hk
  rcases heq : smallLoop o.tt true o.nblock (o.nblock + 4) (regs0 o A) with ⟨rf, c⟩
  rw [heq] at hav hg
  refine ⟨?_, k + 1, by omega, fun fuel => ?_⟩
  · simp only [Fits, written, run_rand hp rf c heq, hp, Bool.not_true, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨Nat.le.intro hav, hav⟩
  have hmr : MR m L (zIn L A lo hi) (regs0 o A) = m := by
    rw [MR, zR_regs0]; exact rand_self h hp
  have hv : readBytes L.os.bytes (L.so + 20) 1 = [.val 1] := by simpa [hp] using h.rnd
  have c1 : ((1 : BitVec 8) != 0) = true := by decide
  have e1 : (step E (.bb (.mem L.sb L.so))).run (MR m L (zIn L A lo hi) (regs0 o A)) =
      .ok (.jump (.bb34 (.mem L.sb L.so)), MR m L (zIn L A lo hi) (regs0 o A)) := by
    rw [MR, bb_run h.lay (clear_rand _).2.1 hv]
    simp only [c1, ↓reduceIte]
  simp only [lifted]
  conv_lhs => rw [← hmr]
  rw [show fuel + (k + 1) = fuel + k + 1 by omega, run_jump e1]
  refine (hg fuel).trans ?_
  simp only [after, written, dsOf, run_rand hp rf c heq, hp, Bool.not_true, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  rfl

/-- A plain block: `bb461`, then `fast_loop`, then `exit_run`. -/
theorem plain_refines (h : Hyps E.glob m L o A lo hi) (hp : o.randomised = false) :
    Fits o A ∧ ∃ k, k ≤ 3 * A + 60 * o.nblock + 126 ∧ ∀ fuel,
      (lifted E (fuel + k) (.mem L.sb L.so)).run m =
        .ok (if (run false o A).corrupt then 1 else 0, after m L o A lo hi) := by
  obtain ⟨bs, hbs, hnbs, hbsv⟩ := h.bs
  have hnb := h.nb
  have hA := h.A32
  have hI : Inv o.nblock A (regs0 o A) := ⟨h.tposLt, h.usedLe, h.lenLt, by simp [regs0]⟩
  obtain ⟨hinv, k, hk, hg⟩ := fast_loop (E := E) h.lay (dS o) (zIn L A lo hi) h.tt hnb hbs hnbs
    h.room.le h.A32 (3 * o.nblock + 12) .top (regs0 o A) hI
    (by simp only [μ, regs0]; omega)
  simp only [μ, regs0] at hk
  rcases heq : fastLoop o.tt o.nblock (3 * o.nblock + 12) .top (regs0 o A) with ⟨rf, c⟩
  rw [heq] at hinv hg
  have hav : rf.out.size + rf.avail = A := hinv.avail
  refine ⟨?_, k + 6, by omega, fun fuel => ?_⟩
  · cases c <;> simp only [Fits, written, run_plain hp rf _ heq, heq, hp, Bool.not_false,
      Bool.true_and, Bool.false_eq_true, ↓reduceIte, bsize_empty] <;> omega
  have hm := fast_self h
  have hv : readBytes L.os.bytes (L.so + 20) 1 = [.val 0] := by simpa [hp] using h.rnd
  have e1 := bb_run (E := E) h.lay (clear_fast (dS o)).2.1 hv (zsF (zIn L A lo hi)) []
  have c1 : ((0 : BitVec 8) != 0) = false := by decide
  simp only [c1, Bool.false_eq_true, ↓reduceIte] at e1
  have e2 := bb461_run (E := E) h.lay (dS o) (zIn L A lo hi) (BitVec.ofNat 32 bs)
    (BitVec.ofNat 32 o.nblock) hbsv h.nbv (saddOverflow_ofNat32 o.nblock 1 (by omega))
  have hlab : Label.bb489 (dS o).tpos (zIn L A lo hi).next (dS o).k0 (dS o).used (dS o).len
      (dS o).ch (dS o).crc (zIn L A lo hi).avail (.mem L.sb L.so) (.mem L.tb L.tof)
      (zIn L A lo hi).avail (BitVec.ofNat 32 bs) (BitVec.ofNat 32 o.nblock + 1 : BitVec 32) =
      lab L A bs o.nblock .top (regs0 o A) := by
    simp only [lab, regs0, ofNat_add_one32]
    rfl
  rw [hlab] at e2
  have hx : cur m L (fastDs (dS o)) (zsF (zIn L A lo hi)) [] =
      XF m L (dS o) (zIn L A lo hi) (regs0 o A).out := rfl
  simp only [lifted]
  conv_lhs => rw [← hm]
  rw [show fuel + (k + 6) = fuel + 4 + k + 1 + 1 by omega, run_jump e1, run_jump e2, hx, hg]
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [XF, exitL, exit_run h.lay]
    have hn : rf.out.size < 2 ^ 32 := by omega
    rw [sub_ofNat32 A rf.avail rf.out.size hav hA, hi_ult _ _ _ hn]
    simp only [after, written, dsOf, run_plain hp rf false heq, hp, Bool.not_false,
      Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [↓reduceIte]
    simp only [after, written, dsOf, run_plain hp rf true heq, heq, hp, Bool.not_false,
      Bool.true_and, Bool.false_eq_true, ↓reduceIte, bsize_empty, zOut_zero]
    rfl

end run

/-- **`unRLE_obuf_to_output_FAST` refines `Output.run false`**: on a memory that meets `Hyps`
for the Oracle state `o`, the room `A` and `total_out` = `hi * 2 ^ 32 + lo`, the lifted function
returns `1` exactly when `Output.run false o A` reports the block corrupt, and leaves `after`:
the `DState` holding the Oracle's state, the `bz_stream` advanced by the Oracle's bytes, the
output buffer holding `written o A` (the Oracle's bytes, but on a corrupt plain block all the
bytes `fastLoop` wrote, unreported), every other byte as it was. All writes fit (`Fits`) and
`fuelBound` blocks suffice. -/
theorem unRLE_obuf_to_output_FAST_refines (E : Env) {m : Mem} {L : Lay} {o : State} {A : Nat}
    {lo hi : BitVec 32} (h : Hyps E.glob m L o A lo hi) (_hroom : StackRoom E m 0) :
    Fits o A ∧ ∃ k, k ≤ fuelBound ∧ ∀ fuel,
      (lifted E (fuel + k) (.mem L.sb L.so)).run m =
        .ok (if (run false o A).corrupt then 1 else 0, after m L o A lo hi) := by
  have hA := h.A32
  have hnb := h.nb
  cases hp : o.randomised
  · obtain ⟨hf, k, hk, e⟩ := plain_refines h hp
    exact ⟨hf, k, by unfold fuelBound; omega, e⟩
  · obtain ⟨hf, k, hk, e⟩ := rand_refines h hp
    exact ⟨hf, k, by unfold fuelBound; omega, e⟩

/-- **No undefined behaviour, and termination**, under `Hyps`. -/
theorem unRLE_obuf_to_output_FAST_safe (E : Env) {m : Mem} {L : Lay} {o : State} {A : Nat}
    {lo hi : BitVec 32} (h : Hyps E.glob m L o A lo hi) (hroom : StackRoom E m 0) :
    ∃ k, ∀ fuel, ∃ r m', (lifted E (fuel + k) (.mem L.sb L.so)).run m = .ok (r, m') := by
  obtain ⟨-, k, -, e⟩ := unRLE_obuf_to_output_FAST_refines E h hroom
  exact ⟨k, fun fuel => ⟨_, _, e fuel⟩⟩

end Bzip2.Bridge.Fn.unRLE_obuf_to_output_FAST
