import fn.bzopen_or_bzdopen.Open

/-!
# The inner open (`bzlib.c:1439-1448`)

`Inner` is what a caller needs of either call: `BZ2_bzWriteOpen` for a mode string that writes and
`BZ2_bzReadOpen` for one that reads. `inner_write` and `inner_read` give it from the two `Spec`s.
Both have `bzerr` for `bzerror`, one of the function's stack objects, so what they leave has to
outlive it: `Inner.handle` says that the handle does.
-/

namespace Bzip2.Bridge.Fn.bzopen_or_bzdopen

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Region Shape AgreeOn)
open Bzip2.Oracle.Stdio (File Handle Host Mode Reply Code writeOpen readOpen openMode)
open Bzip2.Oracle.Stream (Alloc)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (Alive)
open Bzip2.Bridge.Fn.BZ2_decompress (Reg)

variable {E : Env} {L : Lib}

/-! ## The Oracle -/

/-- The Oracle's inner open of the file `F`. -/
def inner (a : Args) (F : File) : Reply Unit :=
  if a.parsed.writing then
    writeOpen (some F) (min (max a.parsed.blockSize100k 1) 9 : Nat) 0 30 a.alloc
  else readOpen (some F) 0 (if a.parsed.small then 1 else 0) (some .empty) 0 a.alloc

/-- What the Oracle answers for the arguments `a`. -/
def answer (a : Args) : Reply Unit :=
  openMode a.host (a.path.map text) (a.mode.map text) (a.openMode != 0) a.alloc

theorem answer_null {a : Args} (h : a.mode = none) :
    answer a = { code := none, value := (), handle := none, file := none, alloc := a.alloc } := by
  unfold answer
  rw [h]
  rfl

theorem file_eq (a : Args) : (if (!(a.openMode != 0) && Oracle.Stdio.emptyPath (a.path.map text)) =
      true then
      some { (if a.parsed.writing then a.host.stdout else a.host.stdin) with std := true }
    else a.host.opened.map ({ · with std := false })) = a.file := by
  unfold Args.file Args.std
  rw [bne, Bool.not_not]

theorem answer_eq {a : Args} {s : List (BitVec 8)} (h : a.mode = some s) :
    answer a = match a.file with
      | none => { code := none, value := (), handle := none, file := none, alloc := a.alloc }
      | some F => { code := none, value := (), handle := (inner a F).handle
                    file := some (if (inner a F).handle.isNone && !F.std then F.fclose else F)
                    alloc := (inner a F).alloc } := by
  have p : a.parsed = Oracle.Stdio.parseMode (text s) := by unfold Args.parsed; rw [h]; rfl
  rw [← file_eq a]
  unfold answer openMode inner
  rw [h, p]
  rfl

theorem writeOpen_file (F : File) (x y z : Int) (al : Alloc) :
    (writeOpen (some F) x y z al).file = some F := by
  unfold writeOpen
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl

theorem readOpen_file (F : File) (x y z : Int) (u : Option ByteArray) (al : Alloc) :
    (readOpen (some F) x y u z al).file = some F := by
  unfold readOpen
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl

theorem inner_file (a : Args) (F : File) : (inner a F).file = some F := by
  unfold inner
  split
  · exact writeOpen_file _ _ _ _ _
  · exact readOpen_file _ _ _ _ _ _

/-! ## What it leaves -/

/-- What the inner open on `f`, called in `m2`, leaves in `m3`: the pointer `p`, which owns the
blocks `own`. `m` is the memory before the whole call. -/
structure Inner (E : Env) (L : Lib) (a : Args) (m : Mem) (F : File) (f : Ptr) (m2 : Mem) (p : Ptr)
    (own : List Nat) (m3 : Mem) : Prop where
  run : (innerOpen E a m.size f).run m2 = .ok (.ptr p, m3)
  step : L.Step (fun b _ => m.size ≤ b) m2 m3
  others : L.Others f m2 m3
  file : L.Holds a.dir f F m3
  null : (inner a F).handle = none → p = .null ∧ own = []
  good : (inner a F).handle ≠ none → Usable m3 p ∧ p ≠ .null
  handle : ∀ m', Left L m m3 m' → HandleAt E L f p own m' (inner a F).handle
  count : (inner a F).alloc.live = a.alloc.live + own.length
  new : ∀ b ∈ own, m2.size ≤ b ∧ Alive m3 b
  rest : ∀ b, m2.size ≤ b → Alive m3 b → b ∈ own ∨ ∃ r m',
    (callExt E "ferror" [.ptr f]).run (BZ2_bzReadOpen.setErr m2 (some (m.size, 0)) 0) =
      .ok (r, m') ∧ b < m'.size

/-- What the caller's preparations leave for the inner open. -/
structure Ready (L : Lib) (m m2 : Mem) : Prop where
  ready : L.Ready m2
  size : m.size + 3 ≤ m2.size
  err : Local m2 m.size 4 ∧ ∀ i, ¬ L.Own m2 m.size i
  unused : Local m2 (m.size + 1) 5000

theorem Local.step {W : Region} {m m' : Mem} {b n : Nat} (h : Local m b n) (st : L.Step W m m')
    (ap : ∀ i, ¬ L.Own m b i) : Local m' b n ∧ ∀ i, ¬ L.Own m' b i := by
  obtain ⟨x, hx, hl, hw, hk, hs⟩ := h
  obtain ⟨y, hy, sh, -⟩ := st.keeps b 0 x hx (ap 0)
  exact ⟨⟨y, hy, sh.live.trans hl, sh.writable.trans hw, sh.kind.trans hk, sh.size.trans hs⟩,
    fun i => st.apart (Stdio.lt_size hx) (ap i)⟩

theorem ready_of (hc : Callees E L) {m m1 m2 : Mem} (ready : L.Ready m) (en : Entered m m1)
    {W : Region} (st : L.Step W m1 m2) : Ready L m m2 := by
  obtain ⟨-, own1, -⟩ := hc.frame ready (en.agree _)
  have ap : ∀ b, m.size ≤ b → ∀ i, ¬ L.Own m1 b i := fun b hb i h => by
    rw [own1] at h
    have := hc.own_lt ready h
    omega
  exact ⟨st.ready, by have := st.size_le; have := en.size; omega,
    en.err.step st (ap _ (Nat.le_refl _)), (en.unused.step st (ap _ (by omega))).1⟩

/-- An object that was made after the entry block is none of the three, and so stays. -/
theorem Left.keeps {m m3 m' : Mem} (h : Left L m m3 m') {b : Nat} (hb : m.size + 3 ≤ b) :
    m'[b]? = m3[b]? := h.same b fun c => by unfold Ours at c; omega

/-! ## `BZ2_bzWriteOpen` -/

theorem level_toInt (a : Args) :
    (level a).toInt = ((min (max a.parsed.blockSize100k 1) 9 : Nat) : Int) := by
  unfold level
  have : min (max a.parsed.blockSize100k 1) 9 ≤ 9 := Nat.min_le_right _ _
  generalize min (max a.parsed.blockSize100k 1) 9 = k at *
  rw [BitVec.toInt_eq_toNat_of_lt] <;> rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem setErr_eq (m : Mem) (n : Nat) (v : BitVec 32) :
    BZ2_bzWriteOpen.setErr (some ⟨n, 0⟩) v m = BZ2_bzReadOpen.setErr m (some (n, 0)) v :=
  BZ2_decompress.write_eq_putBytes _ _ _ _

theorem inner_write (hc : Callees E L) {ok : Mem → Nat → Bool} {place : Mem → Nat → Nat}
    (heap : BZ2_bzWriteOpen.Heap E ok fun m n => some (place m n))
    (wr : BZ2_bzWriteOpen.Spec E (E.call "BZ2_bzWriteOpen")) {m m2 : Mem} {a : Args}
    (w : a.parsed.writing = true) (pre : Pre E L ok place m a) (mn : a.mode ≠ none) {F : File}
    (hF : a.file = some F) {f : Ptr} (rd : Ready L m m2) (room : StackRoom E m2 0)
    (hold : L.Holds a.dir f F m2) (open_ : F.closed = false)
    (run : (opening E a).run m = .ok (f, m2))
    (same : ∀ b x, m[b]? = some x → (∀ i, ¬ L.Own m b i) → m2[b]? = some x) :
    ∃ p own m3, Inner E L a m F f m2 p own m3 := by
  have dir : a.dir = .write := by unfold Args.dir; rw [w]; rfl
  rw [dir] at hold
  obtain ⟨tb, tof, ot, ht⟩ := pre.table mn
  have tlt := Stdio.lt_size ht.obj
  have ht2 : m2[tb]? = some ot := same _ _ ht.obj
    (hc.own_globals pre.ready Globals.BZ2_crc32Table (by simp [Globals.all]) ht.glob_eq)
  have rsize := rd.size
  have pre2 : BZ2_bzWriteOpen.Pre E L m2 (some ⟨m.size, 0⟩) f (some F) ⟨tb, tof⟩ := by
    refine ⟨rd.ready, ⟨hold, open_⟩, fun x e => ?_, ot,
      { ht with obj := ht2, ne := show tb ≠ m2.size by omega }⟩
    cases e
    obtain ⟨⟨x, hx, hl, hw, -, hs⟩, ap⟩ := rd.err
    exact ⟨⟨rfl, x, hx, hl, hw, by rw [hs]⟩, fun i _ _ => ap i,
      fun e => absurd e (by show m.size ≠ tb; omega)⟩
  have pend : BZ2_bzWriteOpen.ReachesMalloc f (some F) (level a) 0 30 →
      BZ2_bzWriteOpen.Pending a.alloc (BZ2_bzWriteOpen.mallocFailure E ok
        (fun m n => some (place m n)) (some ⟨m.size, 0⟩) f (level a) m2) := by
    rintro ⟨-, fe⟩
    have h := pre.alloc mn (fun F' e => fe F' (by rw [← e, hF]))
      (by rw [hF]; exact Option.some_ne_none _)
    unfold mallocFailure at h
    rw [run] at h
    simp only [w, ↓reduceIte] at h
    exact h
  obtain ⟨p, m3, run3, ⟨post, -⟩⟩ := wr L ok _ hc.write heap m2 (some ⟨m.size, 0⟩) f (some F)
    ⟨tb, tof⟩ (level a) 0 30 a.alloc room pre2 pend
  rw [level_toInt, show (0 : BitVec 32).toInt = 0 from rfl,
    show (30 : BitVec 32).toInt = 30 from rfl] at post
  have R : writeOpen (some F) (min (max a.parsed.blockSize100k 1) 9 : Nat) 0 30 a.alloc =
      inner a F := by
    unfold inner
    rw [w, ite_eq_left rfl]
  rw [R] at post
  obtain ⟨own, res, count, rest⟩ := post.result
  have st : L.Step (fun b _ => m.size ≤ b) m2 m3 := post.step.mono fun b i c => by
    obtain ⟨x, e, hb, -⟩ := c
    cases e
    exact Nat.le_of_eq hb.symm
  refine ⟨p, own, m3, ?_, st, post.others, ?_, fun e => ?_, fun e => ?_, fun m' lf => ?_, count,
    fun b hb => ?_, fun b hb al => ?_⟩
  · unfold innerOpen
    rw [w, ite_eq_left rfl]
    exact run3
  · rw [dir]
    exact post.file F (inner_file a F)
  · rw [e] at res
    exact res
  · obtain ⟨h, e⟩ := Option.ne_none_iff_exists'.mp e
    rw [e] at res
    obtain ⟨Y, v, rfl, -, -, rep, -⟩ := res
    exact rep.usable
  · cases e : (inner a F).handle with
    | none => rw [e] at res; exact res
    | some h =>
      rw [e] at res
      obtain ⟨Y, v, hp, ho, new, rep, vb⟩ := res
      refine .inl ⟨Y, v, hp, ho, rep.frame hc.write.toFramed ⟨lf.size, fun b i o ho' hr => ?_⟩,
        vb⟩
      refine ⟨o, (lf.same b fun c => ?_).trans ho', .refl o, rfl⟩
      rcases hr with hr | hr
      · rcases List.mem_cons.mp hr with rfl | hr
        · obtain ⟨os, ob, r⟩ := rep.rep
          obtain ⟨t, tt⟩ := r.others.table
          have := tt.glob_eq.symm.trans ht.glob_eq
          rw [Ptr.mem.injEq] at this
          unfold Ours at c
          omega
        · have := new b (by rw [ho]; exact hr)
          unfold Ours at c
          omega
      · exact (lf.ours b c).2 i hr
  · cases e : (inner a F).handle with
    | none => rw [e] at res; rw [res.2] at hb; cases hb
    | some h =>
      rw [e] at res
      obtain ⟨Y, v, -, ho, new, rep, -⟩ := res
      obtain ⟨x, hx, -, hl⟩ := rep.heap b (by rw [← ho]; exact hb)
      exact ⟨new b hb, x, hx, hl⟩
  · obtain ⟨x, hx, hl⟩ := al
    refine (rest b x hb hx hl).imp id ?_
    rintro ⟨r, m', h, lt⟩
    rw [setErr_eq] at h
    exact ⟨r, m', h, lt⟩

/-! ## `BZ2_bzReadOpen` -/

theorem take_live {a a' : Alloc} (h : a.take = some a') : a'.live = a.live + 1 := by
  unfold Alloc.take at h
  split at h <;> cases h <;> rfl

theorem take_none {a : Alloc} : a.take = none ↔ a.failIn = some 0 := by
  unfold Alloc.take
  split <;> simp_all

/-- When no handle is made, nothing stays allocated. -/
theorem readOpen_live (F : File) (x y z : Int) (u : Option ByteArray) (al : Alloc)
    (h : (readOpen (some F) x y u z al).handle = none) :
    (readOpen (some F) x y u z al).alloc.live = al.live := by
  revert h
  unfold readOpen
  dsimp only
  split
  · exact fun _ => rfl
  · split
    · exact fun _ => rfl
    · split
      · exact fun _ => rfl
      · rename_i a1 t1
        cases t2 : a1.take with
        | none =>
          intro _
          have e : Oracle.Stream.Decompress.init (y == 1) a1 =
              (.memError, none, a1.afterFailure) := by
            unfold Oracle.Stream.Decompress.init; rw [t2]
          rw [e]
          have := take_live t1
          show a1.live - 1 = al.live
          omega
        | some a2 =>
          intro h
          have e : ∃ st, Oracle.Stream.Decompress.init (y == 1) a1 = (.ok, some st, a2) := by
            unfold Oracle.Stream.Decompress.init; rw [t2]; exact ⟨_, rfl⟩
          obtain ⟨st, e⟩ := e
          rw [e] at h
          cases h

/-- One `malloc`, as the Oracle's allocator has it. -/
theorem attempt_of {ok : Mem → Nat → Bool} {place : Mem → Nat → Nat}
    (heap : BZ2_bzWriteOpen.Heap E ok fun m n => some (place m n)) {m : Mem} {n : Nat} {a : Alloc}
    (hn : n < 2 ^ 64) (h : a.failIn = some 0 ↔ ok m n = false) :
    BZ2_bzReadOpen.Attempt E m n a := by
  have r := heap.malloc (BitVec.ofNat 64 n) m
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at r
  unfold BZ2_bzReadOpen.Attempt
  split
  · rename_i t
    rw [h.mp (take_none.mp t), ite_eq_right Bool.false_ne_true] at r
    exact r
  · rename_i a' t
    have : ok m n = true := by
      cases c : ok m n with
      | true => rfl
      | false => rw [take_none.mpr (h.mpr c)] at t; cases t
    rw [this, ite_eq_left rfl] at r
    exact ⟨place m n, r⟩

/-- What a pending failure says of two allocations, of which `o1` and `o2` say whether `malloc` has
room. -/
theorem pending_two {a : Alloc} {o1 o2 : Bool}
    (h : Pending 2 a (if o1 = false then some 0 else if o2 = false then some 1 else none)) :
    (a.failIn = some 0 ↔ o1 = false) ∧
      ∀ a', a.take = some a' → o1 = true ∧ (a'.failIn = some 0 ↔ o2 = false) := by
  obtain ⟨live, failIn⟩ := a
  unfold Pending at h
  unfold Alloc.take
  rcases failIn with _ | _ | _ | k <;> cases o1 <;> cases o2 <;> simp_all

/-- `malloc` and `free` for `BZ2_bzReadOpen`, from the failure that the Oracle's allocator has
pending. -/
theorem mallocs_of {ok : Mem → Nat → Bool} {place : Mem → Nat → Nat}
    (heap : BZ2_bzWriteOpen.Heap E ok fun m n => some (place m n)) {a : Args} {n : Nat} {f : Ptr}
    {m2 m' : Mem} {r : Val}
    (hr : (callExt E "ferror" [.ptr f]).run (BZ2_bzReadOpen.setErr m2 (some (n, 0)) 0) =
      .ok (r, m'))
    (pend : Pending 2 a.alloc (readFailure E ok place (some (n, 0)) f m2)) :
    BZ2_bzReadOpen.Mallocs E m' (readArgs a n f) := by
  unfold readFailure at pend
  rw [hr] at pend
  obtain ⟨p1, p2⟩ := pending_two pend
  refine ⟨attempt_of heap (by decide) p1, fun m a' sc t => attempt_of heap (by decide) ?_,
    heap.free⟩
  obtain ⟨o1, p2⟩ := p2 a' t
  obtain ⟨x, hx, hm⟩ := sc.2 rfl
  have ex : x = place m' 5104 := by
    have r := heap.malloc (BitVec.ofNat 64 5104) m'
    rw [show (BitVec.ofNat 64 5104).toNat = 5104 from rfl, o1, ite_eq_left rfl, hx] at r
    have e := (Array.push_eq_push.mp (congrArg Prod.snd (Except.ok.inj r))).1
    exact Option.some.inj (congrArg Obj.addr e)
  rw [hm, ex]
  exact p2

theorem inner_read (hc : Callees E L) {ok : Mem → Nat → Bool} {place : Mem → Nat → Nat}
    (heap : BZ2_bzWriteOpen.Heap E ok fun m n => some (place m n))
    (re : BZ2_bzReadOpen.Spec E (E.call "BZ2_bzReadOpen")) {m m2 : Mem} {a : Args}
    (w : a.parsed.writing = false) (pre : Pre E L ok place m a) (mn : a.mode ≠ none) {F : File}
    (hF : a.file = some F) {f : Ptr} (rd : Ready L m m2) (room : StackRoom E m2 0)
    (hold : L.Holds a.dir f F m2) (open_ : F.closed = false)
    (run : (opening E a).run m = .ok (f, m2)) :
    ∃ p own m3, Inner E L a m F f m2 p own m3 := by
  have dir : a.dir = .read := by unfold Args.dir; rw [w]; rfl
  rw [dir] at hold
  have rsize := rd.size
  have pre2 : BZ2_bzReadOpen.Pre E L m2 (readArgs a m.size f) := by
    refine ⟨fun b o e => ?_, rd.ready, fun e => ?_, fun F' e => ?_, fun e => (by cases e),
      fun u e => ⟨?_, Ptr.noConfusion⟩, fun u _ h => absurd h (Int.lt_irrefl 0),
      fun fe r m' hr => ?_⟩
    · cases e
      obtain ⟨⟨x, hx, hl, hw, -, hs⟩, ap⟩ := rd.err
      exact ⟨⟨x, hx, hl, hw, by rw [hs]⟩, rfl, fun k _ _ => ap k⟩
    · have e : a.file = none := e
      rw [hF] at e; cases e
    · have e : a.file = some F' := e
      rw [hF] at e; cases e
      exact ⟨hold, open_⟩
    · obtain ⟨x, hx, hl, -⟩ := rd.unused
      exact ⟨x, hx, hl⟩
    · refine mallocs_of heap hr ?_
      have h := pre.alloc mn fe (by rw [hF]; exact Option.some_ne_none _)
      unfold mallocFailure at h
      rw [run] at h
      simp only [w, Bool.false_eq_true, ↓reduceIte] at h
      exact h
  obtain ⟨p, m3, run3, post⟩ := re L hc.read m2 (readArgs a m.size f) room pre2
  have R : readOpen (readArgs a m.size f).oracleFile (readArgs a m.size f).verbosity.toInt
      (readArgs a m.size f).small.toInt (readArgs a m.size f).bytes
      (readArgs a m.size f).nUnused.toInt (readArgs a m.size f).alloc = inner a F := by
    unfold inner readArgs
    rw [w, ite_eq_right Bool.false_ne_true, hF]
    cases a.parsed.small <;> rfl
  rw [R] at post
  have st : L.Step (fun b _ => m.size ≤ b) m2 m3 := post.step.mono fun b i c => by
    have : b = m.size := c.1
    omega
  obtain ⟨n, own, begins, -, count, ge, alive⟩ := post.allocs
  have count : a.alloc.live + own.length = (inner a F).alloc.live := count
  have ge2 : m2.size ≤ n := by
    rcases begins with rfl | ⟨r, m', hr, rfl⟩
    · exact Nat.le_refl _
    · have hr : (callExt E "ferror" [.ptr f]).run
          (BZ2_bzReadOpen.setErr m2 (some (m.size, 0)) 0) = .ok (r, m') := hr
      have G := (BZ2_bzReadOpen.setErr_frame m2 (some (m.size, 0)) 0).growing
      obtain ⟨s1, -, h1⟩ := BZ2_bzReadOpen.stream_step hc.read (e := some (m.size, 0)) rd.ready
        (fun b k (c : b = m.size ∧ 0 ≤ k ∧ k < 0 + 4) => by rw [c.1]; exact rd.err.2 k)
        (G.mono fun _ _ w => Or.inl w)
      obtain ⟨r0, m0, h0, -, -, s0, -⟩ := hc.ferror .read f F _ (h1 _ _ _ hold) open_
      cases h0.symm.trans hr
      exact Nat.le_trans s1.size_le s0.size_le
  have nohandle : (inner a F).handle = none → own = [] := fun e => by
    have : (inner a F).alloc.live = a.alloc.live := by
      revert e
      unfold inner
      rw [w, ite_eq_right Bool.false_ne_true]
      exact readOpen_live _ _ _ _ _ _
    exact List.eq_nil_of_length_eq_zero (by omega)
  refine ⟨p, own, m3, ?_, st, post.others, ?_, fun e => ⟨post.null e, nohandle e⟩, fun e => ?_,
    fun m' lf => ?_, count.symm, fun b hb => ?_, fun b hb al => ?_⟩
  · unfold innerOpen
    rw [w, ite_eq_right Bool.false_ne_true]
    exact run3
  · rw [dir]
    exact post.file F (inner_file a F)
  · obtain ⟨h, e⟩ := Option.ne_none_iff_exists'.mp e
    obtain ⟨hb, -, -, rfl, -, db, -, ⟨x, hx, hl⟩, -⟩ := post.handle h e
    exact ⟨⟨x, hx, hl⟩, Ptr.noConfusion⟩
  · cases e : (inner a F).handle with
    | none => exact ⟨post.null e, nohandle e⟩
    | some h =>
      obtain ⟨hb, le, first, hp, ⟨Y, g, s, rep⟩, db, dle, al, -, ap, keep⟩ := post.handle h e
      refine .inr ⟨hb, s, rep.strm, hp, (alive hb (first n begins)).mp al, ?_⟩
      refine keep m' (lf.keeps (by omega)) (lf.keeps (by omega))
        (lf.holds _ _ _ rep.close.file) fun k => ?_
      rw [lf.own]
      exact ap k
  · have := ge b hb
    exact ⟨by omega, (alive b this).mpr hb⟩
  · by_cases c : n ≤ b
    · exact .inl ((alive b c).mp al)
    · rcases begins with rfl | ⟨r, m', hr, rfl⟩
      · omega
      · exact .inr ⟨r, m', hr, by omega⟩

/-- **The inner open**, whichever it is. -/
theorem inner_open (hc : Callees E L) {ok : Mem → Nat → Bool} {place : Mem → Nat → Nat}
    (heap : BZ2_bzWriteOpen.Heap E ok fun m n => some (place m n))
    (re : BZ2_bzReadOpen.Spec E (E.call "BZ2_bzReadOpen"))
    (wr : BZ2_bzWriteOpen.Spec E (E.call "BZ2_bzWriteOpen")) {m m2 : Mem} {a : Args}
    (pre : Pre E L ok place m a) (mn : a.mode ≠ none) {F : File}
    (hF : a.file = some F) {f : Ptr} (rd : Ready L m m2) (room : StackRoom E m2 0)
    (hold : L.Holds a.dir f F m2) (open_ : F.closed = false)
    (run : (opening E a).run m = .ok (f, m2))
    (same : ∀ b x, m[b]? = some x → (∀ i, ¬ L.Own m b i) → m2[b]? = some x) :
    ∃ p own m3, Inner E L a m F f m2 p own m3 := by
  cases w : a.parsed.writing with
  | true => exact inner_write hc heap wr w pre mn hF rd room hold open_ run same
  | false => exact inner_read hc heap re w pre mn hF rd room hold open_ run

end Bzip2.Bridge.Fn.bzopen_or_bzdopen
