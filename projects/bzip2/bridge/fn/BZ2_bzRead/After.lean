import fn.BZ2_bzRead.Call

/-!
# `BZ2_bzRead`: after the call of `BZ2_bzDecompress`

`after_call`: what `CallPost` says, in the terms of the loop. `decompress_run` puts it together with
`call_pre`.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzRead

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Region Contract)
open Bzip2.Oracle (Stream.Decompress.step)
open Bzip2.Oracle.Stdio (File Code Handle ReadState maxUnused)
open Bzip2.Bridge.Fn.BZ2_decompress (At Reg Bytes Disj Layout PState Frame GrowingFrame idx
  enc32_length encodePtr_length)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (OState Call CallPre CallPost Arrays PassWrites
  allocated bytesOf bytesOf_append bytesOf_length advance advance_advance at_append Distinct)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen (ReadIn CloseIn CloseAt ReadAt Mine Unread Place)

section
variable {E : Env} {L : Lib} {m0 : Mem} {a : Args} {h0 : Handle} {s0 : OState}
  {σ : ReadState} {m m' : Mem}

/-- What the call leaves of the objects: the C library's bytes, the metadata of every old object,
and where the new ones come from (`Made`, `fn/BZ2_bzDecompress/PassEnv.lean`), for a parser that was
in the state `p` and is in `p'`. The loop does not need it; `HeaderHeap.lean` does. -/
structure Objects (E : Env) (L : Lib) (p p' : PState) (m m' : Mem) : Prop where
  agree : Stdio.AgreeOn (L.Own m) m m'
  old : ∃ W, BZ2_decompress.Preserves W m m'
  made : ∃ X X' : Layout, X.allocName = "default_bzalloc" ∧
    BZ2_bzDecompress.Made E X X' p p' m m'

/-- **After the call.** -/
theorem after_call (F : Fixed E L m0 a h0 s0) (I : Inv L m0 a h0 s0 σ m)
    {Y : Layout} {g : BZ2_decompress.Ghost}
    (r : ReadAt L a.hb a.f a.verbosity Y g σ.state (held h0 σ .ok) m)
    (i : ∀ b k, Mine a.hb Y σ.state.parser b k → a.mine' m0 b k)
    {off n : Nat} (u1 : off + σ.unused.size ≤ n) (u2 : n ≤ maxUnused)
    (u3 : At m a.hb 5008 (encode 32 (BitVec.ofNat 32 n)))
    (u6 : ∀ k < σ.unused.size, At m a.hb (8 + off + k) [.val (σ.unused.get! k).toBitVec])
    {t : BitVec 64} {rb : Bits 32} {L' : Layout} {g' : BZ2_decompress.Ghost}
    (post : CallPost E (windowed Y a.hb off) g σ.state (theCall a σ t) m
      (Stream.Decompress.step σ.state σ.unused (a.len.toNat - σ.out.size) σ.alloc) rb L' g' m')
    (ends : StepEnds σ.state σ.unused (a.len.toNat - σ.out.size) σ.alloc
      (Stream.Decompress.step σ.state σ.unused (a.len.toNat - σ.out.size) σ.alloc)) :
    let σ' := called a.len.toNat σ σ.unused σ.file
    Objects E L σ.state.parser σ'.state.parser m m' ∧
      Rest L m0 a h0 s0 σ' m' ∧ CloseIn L a.hb a.f (a.mine' m0) (held h0 σ' .ok) m' ∧
      ((∀ status, σ'.state.stage ≠ .halted status) →
        ReadIn L a.hb a.f a.verbosity (a.mine' m0) (held h0 σ' .ok) m') := by
  intro σ'
  have pl := r.close.place
  have ds := r.close.distinct
  have m5 : maxUnused = 5000 := rfl
  have len32 := a.len.isLt
  have outLe := I.outLe
  obtain ⟨r0, hf0, own0⟩ := I.reg
  have ready := F.hc.holds_ready I.file.1
  have loop := F.pre.loop h0 s0 F.reads
  have ne : a.hb ≠ Y.db := fun e => ds.state (e.symm.trans pl.sb.symm)
  -- the bytes that the call may change
  have writes : ∀ b k, PassWrites (windowed Y a.hb off) σ.state.parser a.ob (a.oo + σ.out.size)
      (a.len.toNat - σ.out.size) b k →
      (Mine a.hb Y σ.state.parser b k ∧ (b = a.hb → 5016 ≤ k ∧ k < 5060)) ∨
        (b = a.ob ∧ a.oo + σ.out.size ≤ k ∧ k < a.oo + a.len.toNat) := by
    rintro b k (c | c | c | c | c)
    · exact Or.inl ⟨Or.inr (Or.inl c.1), fun e => absurd (e.symm.trans c.1) ne⟩
    · have c1 : b = Y.sb := c.1
      have c2 : Y.s ≤ k ∧ k < Y.s + 44 := c.2
      rw [pl.s] at c2
      exact Or.inl ⟨Or.inl (c1.trans pl.sb), fun _ => c2⟩
    · exact Or.inl ⟨Or.inr (Or.inr c), fun e => absurd (e.trans pl.sb.symm) (ds.arrays _ _ c).2⟩
    · exact absurd c (pl.heap b k)
    · obtain ⟨c1, c2, c3⟩ := c
      exact Or.inr ⟨c1, c2, by omega⟩
  have G := post.frame
  have free : ∀ b k, b < m.size → PassWrites (windowed Y a.hb off) σ.state.parser a.ob
      (a.oo + σ.out.size) (a.len.toNat - σ.out.size) b k → ¬ L.Own m b k := fun b k _ w => by
    rcases writes b k w with ⟨c, -⟩ | ⟨rfl, c1, c2⟩
    · exact r.close.apart b k c
    · exact I.out_own F (by omega) c2
  obtain ⟨S, own, holds⟩ := step_of_growing F.hc ready free G
  have keep : ∀ {o : Nat} {bs : List Byte}, At m a.hb o bs → o + bs.length ≤ 5016 ∨ 5060 ≤ o →
      At m' a.hb o bs := fun ha hr => G.at_ ha fun k k1 k2 w => by
    rcases writes _ _ w with ⟨-, c⟩ | ⟨c, -⟩
    · have := c rfl
      omega
    · exact F.ob_ne c.symm
  have step' : L.Step (a.changed m0) m0 m' := changed_trans I.step S fun b k w => by
    rcases writes b k w with ⟨c, -⟩ | ⟨rfl, c1, c2⟩
    · exact (i b k c).elim (fun c => Or.inl (Or.inr (Or.inr c))) Or.inr
    · exact Or.inl (Or.inr (Or.inl ⟨⟨h0, s0, F.reads⟩, rfl, by omega, c2⟩))
  -- the layout
  have mv := post.moved
  have db' : L'.db = Y.db := mv.db
  have pl' : Place a.hb L' :=
    { sb := mv.sb.trans pl.sb
      s := mv.s.trans pl.s
      d := mv.d.trans pl.d
      name := mv.allocName.trans pl.name
      context := mv.context.trans pl.context
      heap := fun b k c => pl.heap b k (by
        have e : L'.heap = Y.heap := mv.heap
        exact e ▸ c)
      base := by
        have e : L'.owns = Y.owns := mv.owns
        rw [e]; exact pl.base
      owns := by
        have e : L'.owns = Y.owns := mv.owns
        rw [e]; exact pl.owns }
  have mine' : ∀ b k, Mine a.hb L' σ'.state.parser b k →
      Mine a.hb Y σ.state.parser b k ∨ m.size ≤ b := by
    rintro b k (c | c | c)
    · exact Or.inl (Or.inl c)
    · exact Or.inl (Or.inr (Or.inl (c.trans db')))
    · by_cases lt : b < m.size
      · exact (mv.arrays b k lt c).elim (fun c => Or.inl (Or.inr (Or.inr c)))
          fun c => absurd c (pl.heap b k)
      · exact Or.inr (by omega)
  have inside : ∀ b k, Mine a.hb L' σ'.state.parser b k → a.mine' m0 b k := fun b k c =>
    (mine' b k c).elim (i b k) fun c => Or.inr (Nat.le_trans I.step.size_le c)
  have ds' : Distinct L' σ'.state.parser :=
    post.distinct (r.stream.window _ _ _ _ _) (ds.window _ _ _ _ _) pl.heap
  have close : CloseAt L a.hb a.f L' σ'.state.parser σ.file .ok m' :=
    { place := pl'
      object := by
        obtain ⟨x, hx, hl, hw, hk, hs⟩ := r.close.object
        obtain ⟨y, h2, l2, w2, k2, s2, -⟩ := G.obj _ x hx
        exact ⟨y, h2, l2.trans hl, w2.trans hw, k2.trans hk, s2.trans hs⟩
      handle := keep hf0 (by rw [encodePtr_length]; omega)
      file := holds _ _ _ I.file.1
      opened := I.file.2
      writing := keep r.close.writing (by simp)
      lastErr := keep r.close.lastErr (by omega)
      initialised := keep r.close.initialised (by omega)
      stream := post.close
      bzfree := keep r.close.bzfree (by omega)
      opaque_ := keep r.close.opaque_ (by omega)
      state := by
        rw [db']
        exact BZ2_bzReadOpen.HeapObject.frame r.close.state G
      distinct := ds'
      apart := fun b k c => by
        rw [own]
        rcases mine' b k c with c | c
        · exact r.close.apart b k c
        · intro o
          have := F.hc.own_lt ready o
          omega }
  have del := post.output
  have sb' : (windowed Y a.hb off).sb = a.hb := pl.sb
  have s' : (windowed Y a.hb off).s = 5016 := pl.s
  have dl : (Stream.Decompress.step σ.state σ.unused (a.len.toNat - σ.out.size)
    σ.alloc).1.produced.size ≤ a.len.toNat - σ.out.size := del.room
  have osz : σ'.out.size = σ.out.size + (Stream.Decompress.step σ.state σ.unused
      (a.len.toNat - σ.out.size) σ.alloc).1.produced.size := ByteArray.size_append
  have con : (Stream.Decompress.step σ.state σ.unused (a.len.toNat - σ.out.size)
      σ.alloc).1.consumed ≤ σ.unused.size := by
    have := post.consumed
    have e : (theCall a σ t).inEnd - (theCall a σ t).start = σ.unused.size := by
      show min (0 + σ.unused.size) σ.unused.size - 0 = _
      omega
    omega
  refine ⟨⟨agree_of_growing free G, ⟨_, G.obj⟩, windowed Y a.hb off, L',
      pl.name, post.made⟩, ?_,
    ⟨L', σ'.state, rfl, close, inside⟩, fun live => ⟨L', g', σ'.state, ?_, inside⟩⟩
  · exact
      { nextOut := by
          have := del.next
          rw [sb', s'] at this
          rw [osz, ← advance_advance]
          exact this
        availOut := by
          have := del.avail
          rw [sb', s'] at this
          rw [osz, ← Nat.sub_sub]
          exact this
        outLe := by omega
        bytes := fun pos => by
          show At m' a.ob a.oo (bytesOf (σ.out ++ _))
          rw [bytesOf_append]
          have first : At m' a.ob a.oo (bytesOf σ.out) := by
            by_cases z : σ.out.size = 0
            · obtain ⟨x, hx, hl, hw, hs⟩ := G.reg (I.out_reg F)
              have nil : bytesOf σ.out = [] := List.length_eq_zero_iff.mp (by
                rw [bytesOf_length]; exact z)
              rw [nil]
              exact ⟨x, hx, by simp only [List.length_nil]; omega, fun k hk => by simp at hk⟩
            · refine G.at_ (I.bytes (by omega)) fun k k1 k2 w => ?_
              rw [bytesOf_length] at k2
              rcases writes _ _ w with ⟨c, -⟩ | ⟨-, c, -⟩
              · exact (F.out_apart k1 (by omega)).2.1 (i _ _ c)
              · omega
          by_cases z : (Stream.Decompress.step σ.state σ.unused (a.len.toNat - σ.out.size)
              σ.alloc).1.produced.size = 0
          · have nil := List.length_eq_zero_iff.mp ((bytesOf_length _).trans z)
            rw [nil, List.append_nil]
            exact first
          · refine at_append first ?_
            rw [bytesOf_length]
            exact del.bytes z
        step := step'
        others := I.others.trans fun d g G _ h => holds d g G h
        data := I.data
        pos := I.pos
        allocs := by
          have h1 := post.allocs
          have h2 := I.allocs
          have e : (theCall a σ t).alloc = σ.alloc := rfl
          rw [e] at h1
          have e1 : σ'.alloc = (Stream.Decompress.step σ.state σ.unused
            (a.len.toNat - σ.out.size) σ.alloc).2.2 := rfl
          have e2 : σ'.state = (Stream.Decompress.step σ.state σ.unused
            (a.len.toNat - σ.out.size) σ.alloc).2.1 := rfl
          rw [e1, e2]
          omega }
  · have src := post.input live
    have usz : σ'.unused.size = σ.unused.size - (Stream.Decompress.step σ.state σ.unused
        (a.len.toNat - σ.out.size) σ.alloc).1.consumed := by
      show (σ.unused.extract _ σ.unused.size).size = _
      rw [ByteArray.size_extract]
      omega
    have iend : (theCall a σ t).inEnd = σ.unused.size := by
      show min (0 + σ.unused.size) σ.unused.size = _
      omega
    have sb2 : L'.sb = a.hb := pl'.sb
    have s2 : L'.s = 5016 := pl'.s
    generalize hq : (Stream.Decompress.step σ.state σ.unused (a.len.toNat - σ.out.size)
        σ.alloc).1.consumed = q at *
    have un : Unread a.hb σ'.unused m' := by
      refine ⟨off + q, n, by omega, u2, keep u3 (by rw [enc32_length]; omega), ?_, ?_,
        fun k hk => ?_⟩
      · have h1 := src.cursor.slot
        rw [sb2, s2] at h1
        have e : L'.nextBytes (0 + q) = encodePtr (.mem a.hb ((8 + (off + q) : Nat) : Int)) := by
          have ib : L'.ib = a.hb := mv.ib
          have io : L'.io = 8 + off := mv.io
          have st : L'.inputStart = 0 := mv.inputStart
          have nx : L'.initialNext = encodePtr (.mem a.hb ((8 + off : Nat) : Int)) :=
            mv.initialNext
          unfold Layout.nextBytes
          rw [ib, io, st, nx]
          split
          · rename_i z
            rw [show off + q = off by omega]
          · rw [show 8 + off + (0 + q) = 8 + (off + q) by omega]
        exact e ▸ h1
      · have h1 := src.availIn
        rw [sb2, s2] at h1
        have e : (BZ2_bzDecompress.renewState (Stream.Decompress.step σ.state σ.unused
          (a.len.toNat - σ.out.size) σ.alloc).2.1.parser (theCall a σ t).buf
          ((theCall a σ t).start + q) (theCall a σ t).inEnd (Stream.Decompress.step σ.state
          σ.unused (a.len.toNat - σ.out.size) σ.alloc).2.2).inEnd -
          (0 + q) = σ'.unused.size := by
          show (theCall a σ t).inEnd - (0 + q) = _
          omega
        rw [← e]
        exact h1
      · have k' : q + k < σ.unused.size := by omega
        have h1 := keep (u6 (q + k) k') (by simp only [List.length_singleton]; omega)
        have e : σ'.unused.get! k = σ.unused.get! (q + k) := by
          show (σ.unused.extract _ σ.unused.size).get! k = _
          rw [hq]
          exact Bzip2.Proofs.Bwt.Forward.get!_extract _ _ _ _ (Nat.le_refl _) (by omega)
        rw [e, show 8 + (off + q) + k = 8 + off + (q + k) by omega]
        exact h1
    exact
      { strm := rfl
        live := live
        close := close
        stream := post.handle
        parser := ends.parserOk
        verbosity := post.verbosity.trans r.verbosity
        unread := un
        credit := by
          have h1 := post.blocks
          have h2 := r.credit
          have e1 : (held h0 σ' .ok).unused.size = σ'.unused.size := rfl
          have e2 : (held h0 σ' .ok).file.pos = σ.file.pos := rfl
          have e3 : (held h0 σ .ok).unused.size = σ.unused.size := rfl
          have e4 : (held h0 σ .ok).file.pos = σ.file.pos := rfl
          have e5 : σ'.state = (Stream.Decompress.step σ.state σ.unused
            (a.len.toNat - σ.out.size) σ.alloc).2.1 := rfl
          rw [e1, e2, e5]
          rw [e3, e4] at h2
          rw [hq] at h1
          omega }

/-- **The call of `BZ2_bzDecompress`**, from the invariant. -/
theorem decompress_run (F : Fixed E L m0 a h0 s0) (I : Inv L m0 a h0 s0 σ m)
    (heap : ∀ db, InHeader a.hb db m → Mallocs E db m a.alloc) :
    let r := Stream.Decompress.step σ.state σ.unused (a.len.toNat - σ.out.size) σ.alloc
    let σ' := called a.len.toNat σ σ.unused σ.file
    ∃ m', (E.call "BZ2_bzDecompress" [.ptr (.mem a.hb ((5016 : Nat) : Int))]).run m =
        .ok (.int 32 (Bits.ofBitVec (BitVec.ofInt 32 r.1.status.code)), m') ∧
      StepEnds σ.state σ.unused (a.len.toNat - σ.out.size) σ.alloc r ∧
      Objects E L σ.state.parser σ'.state.parser m m' ∧
      Rest L m0 a h0 s0 σ' m' ∧ CloseIn L a.hb a.f (a.mine' m0) (held h0 σ' .ok) m' ∧
      ((∀ status, σ'.state.stage ≠ .halted status) →
        ReadIn L a.hb a.f a.verbosity (a.mine' m0) (held h0 σ' .ok) m') := by
  intro st σ'
  obtain ⟨Y, g, s, r, i⟩ := id I.handle
  have es : s = σ.state := by
    have := r.strm
    simp only [held, Bzip2.Oracle.Stdio.Strm.decompress.injEq] at this
    exact this.symm
  subst es
  have pl := r.close.place
  obtain ⟨off, n, u1, u2, u3, u4, u5, u6⟩ := r.unread
  obtain ⟨t, pre⟩ := call_pre F I heap r i u1 u2 u4 u5 u6
  have args : [Val.ptr (.mem a.hb ((5016 : Nat) : Int))] =
      [.ptr (windowed Y a.hb off).sp] := by
    show _ = [Val.ptr (.mem Y.sb (Y.s : Int))]
    rw [pl.sb, pl.s]
  have reads : BZ2_bzDecompress.Reads E [Val.ptr (.mem a.hb ((5016 : Nat) : Int))] m
    (windowed Y a.hb off) g σ.state (theCall a σ t) := ⟨args, pre⟩
  obtain ⟨v, m', run, sp⟩ := F.dec.2 _ m (I.stackRoom F) ⟨_, _, _, _, reads⟩
  obtain ⟨rb, L', g', rfl, post⟩ := sp _ _ _ _ reads
  have ends : StepEnds σ.state σ.unused (a.len.toNat - σ.out.size) σ.alloc st :=
    step_ends' r.live r.parser fun h => by
      cases c : σ.state.stage with
      | parsing =>
        have : σ.state.parser.bsLive < 32 := (r.stream.parsing c).inv.bsLive
        omega
      | output =>
        have : σ.state.parser.bsLive < 32 := (r.stream.output c).inv.bsLive
        omega
      | idle => exact absurd c h
      | halted status => exact absurd c (r.live status)
  refine ⟨m', ?_, ends, after_call F I r i u1 u2 u3 u6 post ends⟩
  rw [run, post.status]
  rfl

end

end Bzip2.Bridge.Fn.BZ2_bzRead
