import fn.BZ2_bzRead.State
import fn.BZ2_bzBuffToBuffDecompress.Compose
import Bzip2.Bridge.Lifted.Globals
import Bzip2.Proofs.Bwt.Forward

/-!
# `BZ2_bzRead`: the call of `BZ2_bzDecompress` (`bzlib.c:1202`)

`decompress_run`: from the invariant of the loop, with room in the output, the call does what
`Decompress.step` answers. After it `Rest` holds, `BZ2_bzReadClose` may be called, and if the
decompressor has not halted, the handle is ready for the next call.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzRead

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Region Contract)
open Bzip2.Oracle (Stream.Decompress.step)
open Bzip2.Oracle.Stdio (File Code Handle ReadState maxUnused)
open Bzip2.Bridge.Fn.BZ2_decompress (At Reg Bytes Disj Layout PState Frame GrowingFrame idx pcCode
  enc32_length encodePtr_length)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (OState Call CallPre CallPost Outside Arrays PassWrites
  allocated bytesOf bytesOf_length advance advance_advance at_append renewLayout startCall Table32)
open Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress (joined joined_lo joined_hi)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen (errPtr errBytes ReadIn CloseIn CloseAt ReadAt Mine Unread
  Place)
open Bzip2.Proofs.StreamInvariance.Resume (ParserOk parserOk_win)

/-! ## The Oracle's call -/

/-- `step_ends` for every state that a read handle may be in, `idle` (after `BZ_STREAM_END`)
included: that call answers `BZ_SEQUENCE_ERROR` (`bzlib.c:818`). -/
theorem step_ends' {s : OState} {u : ByteArray} {A : Nat} {al : Bzip2.Oracle.Stream.Alloc}
    (live : ∀ status, s.stage ≠ .halted status) (ok : ParserOk s.parser s.parser.pc)
    (small : s.stage ≠ .idle → s.parser.bsLive < 80) :
    StepEnds s u A al (Stream.Decompress.step s u A al) := by
  by_cases h : s.stage = .idle
  · rcases s with ⟨stage, parser, out, cc⟩
    dsimp only at h
    subst h
    have e : Stream.Decompress.step ⟨.idle, parser, out, cc⟩ u A al =
      ({ status := .sequenceError, consumed := 0 - 0, produced := .empty, allocs := al.live },
        ⟨.idle, { parser with inp := .empty, pos := 0, inEnd := 0, alloc := {} }, out, cc⟩,
        al) := rfl
    rw [e]
    exact
      { progress := fun c => by cases c
        live := fun _ status c => by cases c
        parserOk := parserOk_win ok .empty 0 0 {}
        header := fun c => by cases c }
  · exact step_ends live ok (small h)

section
variable {E : Env} {L : Lib} {m0 : Mem} {a : Args} {h0 : Handle} {s0 : OState}
  {σ : ReadState} {m m' : Mem}

/-- What is not the handle's is not the decompressor's. -/
theorem outside_of {hb : Nat} {Y : Layout} {p : PState} (pl : Place hb Y) {b k : Nat}
    (old : b < m.size) (h : ¬ Mine hb Y p b k) : Outside Y p m b k where
  old := old
  d c := h (Or.inr (Or.inl c.1))
  s c := h (Or.inl (c.1.trans pl.sb))
  arrays c := h (Or.inr (Or.inr c))
  heap := pl.heap b k

/-- A constant table is as it was when the call began. -/
theorem table_run (F : Fixed E L m0 a h0 s0) (r : Rest L m0 a h0 s0 σ m) {Y : Layout} {p : PState}
    (pl : Place a.hb Y) (mine : ∀ b k, Mine a.hb Y p b k → a.mine' m0 b k) {g : Global}
    (hg : g ∈ Globals.all) {n A : Nat} {entry : Nat → BitVec 32}
    (t : Table m0 a (E.glob g.name) n entry) :
    ∃ b o, Table32 Y p a.ob A m (E.glob g.name) n entry b o := by
  obtain ⟨b, o, e, al, ⟨x, hx, hl, hs, ent⟩, n1, n2, n3⟩ := t
  have lt := Stdio.lt_size hx
  have own := F.hc.own_globals F.pre.ready g hg e
  have same := r.step.object hx own fun i c => by
    rcases c with (c | c | c) | c
    · exact n3 i c
    · exact n1 c.2.1
    · exact n2 i c
    · omega
  have not : ∀ k, ¬ Mine a.hb Y p b k := fun k c =>
    (mine b k c).elim (n2 k) fun c => by omega
  have old : b < m.size := Nat.lt_of_lt_of_le lt r.step.size_le
  exact ⟨b, o, e, ⟨x, same, hl, hs, ent⟩, al, fun c => not 0 (Or.inr (Or.inl c)),
    fun c => not 0 (Or.inl (c.trans pl.sb)), fun _ => n1, fun k _ _ => outside_of pl old (not k)⟩

theorem crc_mem : Globals.BZ2_crc32Table ∈ Globals.all := by
  simp only [Globals.all, List.mem_cons, true_or, or_true]

theorem rnums_mem : Globals.BZ2_rNums ∈ Globals.all := by
  simp only [Globals.all, List.mem_cons, true_or, or_true]

theorem pcCode_header {pc : Bzip2.Oracle.Stream.Decompress.Machine.Pc} (h : idx pc ≤ 3) :
    ∃ c : Nat, 10 ≤ c ∧ c ≤ 13 ∧ pcCode pc = BitVec.ofNat 32 c :=
  ⟨10 + idx pc, by omega, by omega, rfl⟩

/-- The call's parameters. -/
def theCall (a : Args) (σ : ReadState) (t : BitVec 64) : Call :=
  { buf := σ.unused, start := 0, avail := σ.unused.size, room := a.len.toNat - σ.out.size
    alloc := σ.alloc, totalIn := t, nextOut := advance a.buf a.ob a.oo σ.out.size, ob := a.ob
    oo := a.oo + σ.out.size }

/-- The layout with the window of the call: `next_in` is at byte `off` of `buf`. -/
abbrev windowed (Y : Layout) (hb off : Nat) : Layout :=
  renewLayout Y Y.pb hb (8 + off) 0 (encodePtr (.mem hb ((8 + off : Nat) : Int)))

/-- **`BZ2_bzDecompress`'s precondition.** -/
theorem call_pre (F : Fixed E L m0 a h0 s0) (I : Inv L m0 a h0 s0 σ m)
    (heap : ∀ db, InHeader a.hb db m → Mallocs E db m a.alloc)
    {Y : Layout} {g : BZ2_decompress.Ghost}
    (r : ReadAt L a.hb a.f a.verbosity Y g σ.state (held h0 σ .ok) m)
    (i : ∀ b k, Mine a.hb Y σ.state.parser b k → a.mine' m0 b k)
    {off n : Nat} (u1 : off + σ.unused.size ≤ n) (u2 : n ≤ maxUnused)
    (u4 : At m a.hb 5016 (encodePtr (.mem a.hb ((8 + off : Nat) : Int))))
    (u5 : At m a.hb 5024 (encode 32 (BitVec.ofNat 32 σ.unused.size)))
    (u6 : ∀ k < σ.unused.size, At m a.hb (8 + off + k) [.val (σ.unused.get! k).toBitVec]) :
    ∃ t, CallPre E (windowed Y a.hb off) g σ.state (theCall a σ t) m := by
  have pl := r.close.place
  have ds := r.close.distinct
  have m5 : maxUnused = 5000 := rfl
  obtain ⟨r0, hf0, own0⟩ := I.reg
  have hbl : a.hb < m.size := BZ2_bzDecompress.lt_of_reg r0
  have base := r.stream.base r.live
  obtain ⟨lo, hi, h1, h2⟩ := base.totalIn
  have loop := F.pre.loop h0 s0 F.reads
  have obl : a.ob < m.size :=
    Nat.lt_of_lt_of_le (BZ2_bzDecompress.lt_of_reg loop.buf.2) I.step.size_le
  have len32 := a.len.isLt
  have ne : a.hb ≠ Y.db := fun e => ds.state (e.symm.trans pl.sb.symm)
  -- the parser with the call's window
  have e1 : ∀ t, (((theCall a σ t).begin σ.state).parser).pos = 0 := fun _ => rfl
  have e2 : ∀ t, (((theCall a σ t).begin σ.state).parser).inEnd = σ.unused.size := fun _ => by
    show min (0 + σ.unused.size) σ.unused.size = _
    omega
  have out : ∀ t k, 8 ≤ k → k < 5016 → Outside (windowed Y a.hb off)
      ((theCall a σ t).begin σ.state).parser m a.hb k :=
    fun t k k1 k2 =>
      { old := hbl
        d := fun c => ne c.1
        s := fun c => by
          have := c.2.1
          have : (windowed Y a.hb off).s = 5016 := pl.s
          omega
        arrays := fun c => (ds.arrays _ _ c).2 pl.sb.symm
        heap := pl.heap _ _ }
  refine ⟨joined lo hi,
    { handle := r.stream.window _ _ _ _ _
      live := r.live
      blocks := ?_
      caller := ?_ }⟩
  swap
  · have c := r.credit
    have sz := loop.size
    have ps := I.pos
    have : (theCall a σ (joined lo hi)).inEnd = σ.unused.size := e2 (joined lo hi)
    rw [this]
    simp only [held] at c
    show _ + 8 * (σ.unused.size - 0) ≤ _
    omega
  have tot0 : joined lo hi + BitVec.ofNat 64 0 = joined lo hi := BitVec.add_zero _
  refine
    { source :=
        { pos_le := by rw [e1, e2]; omega
          end_le := by rw [e2]; exact Nat.le_refl _
          small := by rw [e1, e2]; omega
          availIn := ?_
          totalLo := ?_
          totalHi := ?_
          cursor := ?_
          obj := fun _ => ?_
          bytes := fun k _ k2 => ?_
          outside := fun k _ k2 => ?_ }
      sink :=
        { next := ?_
          avail := ?_
          A32 := by show a.len.toNat - σ.out.size < _; omega
          buffer := fun _ => ?_
          outside := fun k k1 k2 => ?_
          stream := Or.inl fun c => F.ob_ne (c.trans pl.sb) }
      tables := ⟨?_, ?_⟩
      apart := fun k _ _ c => F.ob_ne c.1.symm
      header := fun st ix => ?_
      room := I.stackRoom F
      verbosity := by rw [r.verbosity]; exact (F.pre.read h0 s0 F.reads.handle F.reads.strm).2 }
  · rw [e1, e2]
    show At m Y.sb (Y.s + 8) _
    rw [pl.sb, pl.s]
    exact u5
  · rw [e1]
    show At m Y.sb (Y.s + 12) (encode 32 ((joined lo hi + BitVec.ofNat 64 0).extractLsb' 0 32))
    rw [tot0, joined_lo]
    exact h1
  · rw [e1]
    show At m Y.sb (Y.s + 16) (encode 32 ((joined lo hi + BitVec.ofNat 64 0).extractLsb' 32 32))
    rw [tot0, joined_hi]
    exact h2
  · rw [e1]
    have e : (windowed Y a.hb off).nextBytes 0 =
      encodePtr (.mem a.hb ((8 + off : Nat) : Int)) := rfl
    refine ⟨Nat.le_refl _, by rw [e, encodePtr_length], ?_, fun _ => e⟩
    rw [e]
    show At m Y.sb Y.s _
    rw [pl.sb, pl.s]
    exact u4
  · obtain ⟨x, hx, hl, -, hs⟩ := r0
    refine ⟨x, hx, hl, ?_⟩
    rw [e2]
    show 8 + off + σ.unused.size ≤ _
    omega
  · rw [e2] at k2
    exact u6 k k2
  · rw [e2] at k2
    exact out _ (8 + off + k) (by omega) (by omega)
  · show At m Y.sb (Y.s + 24) _
    rw [pl.sb, pl.s]
    exact I.nextOut
  · show At m Y.sb (Y.s + 32) _
    rw [pl.sb, pl.s]
    exact I.availOut
  · refine ⟨?_, ?_⟩
    · show advance a.buf a.ob a.oo σ.out.size = .mem a.ob ((a.oo + σ.out.size : Nat) : Int)
      unfold advance
      split
      · rename_i z
        rw [loop.buf.1, z, Nat.add_zero]
      · rfl
    · obtain ⟨x, hx, hl, hw, hs⟩ := I.out_reg F
      have := I.outLe
      exact ⟨x, hx, hl, hw, by
        show a.oo + σ.out.size + (a.len.toNat - σ.out.size) ≤ _
        omega⟩
  · have k2' : k < a.oo + σ.out.size + (a.len.toNat - σ.out.size) := k2
    have k1' : a.oo + σ.out.size ≤ k := k1
    have := I.outLe
    exact outside_of (Y := windowed Y a.hb off) ⟨pl.sb, pl.s, pl.d, pl.name, pl.context, pl.heap,
      pl.base, pl.owns⟩ obl fun c => (F.out_apart (k := k) (by omega) (by omega)).2.1 (i _ _ c)
  · exact table_run F I.toRest (Y := windowed Y a.hb off)
      (p := ((theCall a σ (joined lo hi)).begin σ.state).parser) ⟨pl.sb, pl.s, pl.d,
      pl.name, pl.context, pl.heap, pl.base, pl.owns⟩ i (g := Globals.BZ2_crc32Table)
      crc_mem loop.crc
  · exact table_run F I.toRest (Y := windowed Y a.hb off)
      (p := ((theCall a σ (joined lo hi)).begin σ.state).parser) ⟨pl.sb, pl.s, pl.d,
      pl.name, pl.context, pl.heap, pl.base, pl.owns⟩ i (g := Globals.BZ2_rNums)
      rnums_mem loop.rnums
  · have P := r.stream.parsing st
    have st8 := P.state
    have sl := base.slot
    unfold Layout.dp at sl
    rw [pl.d, Nat.zero_add] at st8
    rw [pl.sb, pl.s, pl.d] at sl
    obtain ⟨c, c1, c2, c3⟩ := pcCode_header ix
    have hp := heap Y.db ⟨sl, c, c1, c2, c3 ▸ st8⟩
    refine header_call (L := windowed Y a.hb off) (p := ((theCall a σ _).begin σ.state).parser)
      ?_ pl.d pl.name pl.owns pl.heap
    show Mallocs E Y.db m σ.alloc
    rw [I.header st ix]
    exact hp

end

end Bzip2.Bridge.Fn.BZ2_bzRead
