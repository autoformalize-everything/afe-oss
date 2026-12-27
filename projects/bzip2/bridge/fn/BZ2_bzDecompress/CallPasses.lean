import fn.BZ2_bzDecompress.Pass

/-!
# `BZ2_bzDecompress`: all the passes of the loop

`passes_run`: from the loop's first block `bb15` the lifted code returns, by induction on
`passBound` (`Count.lean`), which every pass that goes on lowers. One step of the induction is
`pass_run` (`Pass.lean`); `After.trans` puts what two runs of passes did to the memory together,
the second one with the output window that the first one left.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_bzDecompress

open Bzip2.Bridge
open Bzip2.Oracle
open Bzip2.Oracle.Stream
open Bzip2.Oracle.Stream.Decompress
open Bzip2.Bridge.Fn.BZ2_decompress (Layout Ghost PState At Reg Frame GrowingFrame Preserves
  Bytes Disj cap idx enc32_length encodePtr_length)

/-! ## Two runs of passes -/

theorem at_append {m : Mem} {b o : Nat} {x y : List Byte} (h : At m b o x)
    (k : At m b (o + x.length) y) : At m b o (x ++ y) := by
  obtain ⟨obj, hb, hs, he⟩ := h
  obtain ⟨obj', hb', hs', he'⟩ := k
  rw [hb, Option.some.injEq] at hb'
  subst hb'
  refine ⟨obj, hb, by rw [List.length_append]; omega, fun j hj => ?_⟩
  rw [List.length_append] at hj
  rcases Nat.lt_or_ge j x.length with c | c
  · rw [he j c, List.getElem?_append_left c]
  · rw [List.getElem?_append_right c, ← he' (j - x.length) (by omega)]
    congr 1
    omega

theorem bytesOf_append (x y : ByteArray) : bytesOf (x ++ y) = bytesOf x ++ bytesOf y := by
  simp only [bytesOf, ByteArray.data_append, Array.toList_append, List.map_append]

theorem advance_advance (nextOut : Ptr) (ob oo n1 n2 : Nat) :
    advance (advance nextOut ob oo n1) ob (oo + n1) n2 = advance nextOut ob oo (n1 + n2) := by
  unfold advance
  by_cases h2 : n2 = 0
  · subst h2
    simp
  · rw [ite_eq_right h2, ite_eq_right (by omega), Nat.add_assoc]

/-- Two frames, the second of writes that on the first memory's objects are among the first's. -/
theorem GrowingFrame.trans_old {W W' : Nat → Nat → Prop} {m m1 m2 : Mem}
    (h : GrowingFrame W m m1) (k : GrowingFrame W' m1 m2)
    (hw : ∀ b j, b < m.size → W' b j → W b j) : GrowingFrame W m m2 := by
  refine ⟨h.same.trans k.same, fun b obj hb => ?_⟩
  have old : b < m.size := (Array.getElem?_eq_some_iff.mp hb).1
  obtain ⟨y, hy, l, w, kd, sz, ad, bytes⟩ := h.obj b obj hb
  obtain ⟨z, hz, l', w', kd', sz', ad', bytes'⟩ := k.obj b y hy
  exact ⟨z, hz, l'.trans l, w'.trans w, kd'.trans kd, sz'.trans sz, ad'.trans ad,
    fun j n => (bytes' j fun c => n (hw b j old c)).trans (bytes j n)⟩

theorem Moved.trans {L L1 L2 : Layout} {p p1 p2 : PState} {m m1 : Mem} (h : Moved L L1 p p1 m)
    (k : Moved L1 L2 p1 p2 m1) (size : m.size ≤ m1.size) : Moved L L2 p p2 m := by
  refine ⟨k.layout.trans (congrArg (fun X : Layout =>
    { X with pb := L2.pb, tb := L2.tb, t := L2.t, lb := L2.lb, l := L2.l }) h.layout),
    fun b j old w => ?_, fun x => k.shape (h.shape x)⟩
  rcases k.arrays b j (Nat.lt_of_lt_of_le old size) w with w | w
  · exact h.arrays b j old w
  · rw [h.heap] at w
    exact Or.inr w

section
variable {E : Env} {L L1 L2 : Layout} {g g1 g2 : Ghost} {s s1 s2 : OState} {t : BitVec 64}
  {nextOut : Ptr} {ob oo A : Nat} {m m1 m2 : Mem} {o1 o2 : ByteArray}

/-- What two runs of passes did, one after the other. -/
theorem After.trans (c : Caller E L g s t nextOut ob oo A m)
    (h : After E L g s t nextOut ob oo A m L1 g1 s1 o1 m1)
    (go : 4 ≤ idx s1.parser.pc) (has : ∃ b, BZ2_decompress.ArrayObj L1 s1.parser b)
    (k : After E L1 g1 s1 t (advance nextOut ob oo o1.size) ob (oo + o1.size) (A - o1.size) m1
      L2 g2 s2 o2 m2) :
    After E L g s t nextOut ob oo A m L2 g2 s2 (o1 ++ o2) m2 := by
  have size : m.size ≤ m1.size := h.frame.same.1
  have r1 := h.delivered.room
  have r2 := k.delivered.room
  have e : (o1 ++ o2).size = o1.size + o2.size := ByteArray.size_append
  have sb := h.moved.sb
  have so := h.moved.s
  refine
    { handle := k.handle
      verbosity := k.verbosity.trans h.verbosity
      moved := h.moved.trans k.moved size
      made := h.made.trans k.made k.frame go has
      frame := GrowingFrame.trans_old h.frame k.frame (h.moved.writes (by omega) (by omega))
      delivered := ?_
      source := k.source }
  refine
    { room := by omega
      next := ?_
      avail := ?_
      total := fun lo hi x y => ?_
      bytes := fun nz => ?_ }
  · have := k.delivered.next
    rwa [sb, so, advance_advance, ← e] at this
  · have := k.delivered.avail
    rwa [sb, so, Nat.sub_sub, ← e] at this
  · obtain ⟨x1, y1⟩ := h.delivered.total lo hi x y
    have two := k.delivered.total _ _ (by rw [sb, so]; exact x1) (by rw [sb, so]; exact y1)
    rw [sb, so] at two
    have lo2 : lo + BitVec.ofNat 32 o1.size + BitVec.ofNat 32 o2.size =
        lo + BitVec.ofNat 32 (o1.size + o2.size) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hi2 : hi + BitVec.ofNat 32 ((lo.toNat + o1.size) / 2 ^ 32) +
        BitVec.ofNat 32 (((lo + BitVec.ofNat 32 o1.size).toNat + o2.size) / 2 ^ 32) =
        hi + BitVec.ofNat 32 ((lo.toNat + (o1.size + o2.size)) / 2 ^ 32) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [lo2, hi2, ← e] at two
    exact two
  · rw [bytesOf_append]
    have first : o1.size ≠ 0 → At m2 ob oo (bytesOf o1) := fun n1 => by
      refine Preserves.at_ k.frame.obj (h.delivered.bytes n1) fun j j1 j2 => ?_
      rw [bytesOf_length] at j2
      exact (h.moved.outside size (c.sink.outside j j1 (by omega))).not_writes
        (by unfold Bytes; omega)
    have second : o2.size ≠ 0 → At m2 ob (oo + (bytesOf o1).length) (bytesOf o2) := fun n2 => by
      rw [bytesOf_length]
      exact k.delivered.bytes n2
    by_cases n1 : o1.size = 0
    · have z1 : bytesOf o1 = [] := List.length_eq_zero_iff.mp (by rw [bytesOf_length]; exact n1)
      have := second (by omega)
      rw [z1] at this ⊢
      exact this
    · by_cases n2 : o2.size = 0
      · have z2 : bytesOf o2 = [] := List.length_eq_zero_iff.mp (by rw [bytesOf_length]; exact n2)
        rw [z2, List.append_nil]
        exact first n1
      · exact at_append (first n1) (second n2)

end

/-- Passes after passes. -/
theorem Passes.trans {s s1 s2 : OState} {a a1 a2 k k' : Nat} {p p1 p2 : ByteArray}
    {n n1 n2 : BitVec 32} (h : Passes s a p n k s1 a1 p1 n1)
    (h' : Passes s1 a1 p1 n1 k' s2 a2 p2 n2) :
    Passes s a p n (k + k') s2 a2 p2 n2 := by
  induction h' with
  | zero => exact h
  | succ _ hp ih => exact .succ ih hp

/-- After a pass the parser is past the level byte: at `blkhdr1` after a block is written out
(`bzlib.c:836`), and at the end of a block after a call. -/
theorem passes_late {s s' : OState} {a a' k : Nat} {p p' : ByteArray} {n n' : BitVec 32}
    (some : 1 ≤ k) (h : Passes s a p n k s' a' p' n') : 4 ≤ idx s'.parser.pc := by
  cases h with
  | zero => omega
  | succ _ hp =>
    rcases pass_next hp with ⟨_, _, e⟩ | ⟨_, _, e, o, r⟩
    · rw [e]
      change 4 ≤ idx .blkhdr1
      decide
    · rw [e]
      have := parser_block_pc (m' := (Parser.run _).2) (Prod.ext r rfl)
      omega

/-- And a block array is there. -/
theorem passes_array {L : Layout} {g : Ghost} {m : Mem} {s s' : OState} {a a' k : Nat}
    {p p' : ByteArray} {n n' : BitVec 32} (some : 1 ≤ k) (h : Passes s a p n k s' a' p' n')
    (H : Handle L g s' m) : ∃ b, BZ2_decompress.ArrayObj L s'.parser b := by
  have late := passes_late some h
  cases h with
  | zero => omega
  | succ _ hp =>
    rcases pass_next hp with ⟨_, e, _⟩ | ⟨_, e, _⟩
    · have hb := has_array (L := L) (H.parsing e).inv.toInvCommon late
      exact hb
    · have hb := has_array (L := L) (H.output e).inv.toInvCommon (by decide)
      exact hb

/-! ## The loop -/

/-- **The loop of `BZ2_bzDecompress`** (`bzlib.c:817-853`) from its first block `bb15`, on a memory
that holds the Oracle's state `s` (`Handle`), which has not halted, with the caller's windows
(`Caller`) and `currBlockNo` small enough for the input there is (`Room`). It returns within
`16 * (passBound s + 1)` blocks. There are passes of the Oracle's loop (`Passes`) from `s` to a
state whose `pass` ends the call with `status`, the state `s'` and the bytes `produced ++ out`;
the code returns `status`, and `After` relates the memory after it to `s'` and `out`. -/
theorem passes_run {E : Env} (specs : Specs E) (t : BitVec 64) (ob : Nat) :
    ∀ (n : Nat) (L : Layout) (g : Ghost) (s : OState) (m : Mem) (nextOut : Ptr) (oo A : Nat)
      (produced : ByteArray), passBound s ≤ n →
      Handle L g s m → (∀ status, s.stage ≠ .halted status) →
      Caller E L g s t nextOut ob oo A m → Room g.currBlockNo s →
      ∃ (L' : Layout) (g' : Ghost) (s' : OState) (out : ByteArray) (m' : Mem) (status : Status)
        (k : Nat),
        After E L g s t nextOut ob oo A m L' g' s' out m' ∧ k ≤ 16 * (passBound s + 1) ∧
        (∀ fuel, (Step.run (step E) (fuel + k) (.bb15 (.mem L.db (L.d : Int)))).run m =
          .ok (Bits.ofBitVec (BitVec.ofInt 32 status.code), m')) ∧
        ∃ j s1 a1 p1 n1, Passes s A produced g.currBlockNo j s1 a1 p1 n1 ∧
          pass s1 a1 p1 = .inl (status, s', produced ++ out) ∧ g'.currBlockNo = tick n1 s1 := by
  intro n
  induction n with
  | zero =>
    intro L g s m nextOut oo A produced le h live c room
    obtain ⟨L', g', s', out, m', after, ⟨status, k, hk, run, last, -⟩ |
      ⟨-, -, -, -, -, -, -, falls, -⟩⟩ := pass_run specs h live c room.bounded produced
    · exact ⟨L', g', s', out, m', status, k, after, by omega, run, last⟩
    · omega
  | succ n ih =>
    intro L g s m nextOut oo A produced le h live c room
    obtain ⟨L', g', s', out, m', after, ⟨status, k, hk, run, last, -⟩ |
      ⟨k, j, hk, some, run, passes, -, falls, live', c'⟩⟩ :=
      pass_run specs h live c room.bounded produced
    · exact ⟨L', g', s', out, m', status, k, after, by omega, run, last⟩
    · obtain ⟨L2, g2, s2, out2, m2, status, k2, after2, hk2, run2, j2, s1, a1, p1, n1, passes2,
        ends, count⟩ := ih L' g' s' m' _ _ _ (produced ++ out) (by omega) after.handle live' c'
          (room_passes passes room)
      refine ⟨L2, g2, s2, out ++ out2, m2, status, k2 + k,
        after.trans c (passes_late some passes) (passes_array some passes after.handle) after2,
        by omega,
        fun fuel => ?_, j + j2, s1, a1, p1, n1, passes.trans passes2, ?_, count⟩
      · rw [← Nat.add_assoc, run, run2]
      · rw [ends, ByteArray.append_assoc]

end Bzip2.Bridge.Fn.BZ2_bzDecompress
