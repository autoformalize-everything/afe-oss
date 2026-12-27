import fn.BZ2_bzRead.Refill
import Bzip2.Bridge.Stdio.Meets
import fn.myfeof.Lifted

/-!
# What the model of C's stdio does to the objects

`Bzip2/Bridge/Stdio/Model.lean` is a C library that meets the contract for C's stdio. The contract
says nothing of the objects that the library makes for itself, or of the size of its own, and so
not where `malloc` can put a block after a call. `Kept f m m'` says it for the model and the calls
that `BZ2_bzRead` makes on the stream `f`: no object is new, every object but the library's state
has the metadata it had, and the state is the one it was but for the position and the error
indicator of `f`'s file.

* `kept_ferror`, `kept_fread`, `kept_myfeof`: the calls, for an `Env` whose stdio is the model's;
* `kept_refill`: one way to the call of `BZ2_bzDecompress` (`Refill`, `Contract.lean`);
* `state_size`: how much larger the state can be.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzRead

open Bzip2.Bridge
open Bzip2.Bridge.Stdio
open Bzip2.Bridge.Stdio.Model (base stream stateObj find)
open Bzip2.Bridge.Stdio.Codec (State)
open Bzip2.Oracle.Stdio (File)
open Bzip2.Bridge.Fn.BZ2_decompress (Frame GrowingFrame Reg)

/-! ## The state of the library -/

/-- The file `F` at another position, with another error indicator. -/
def moved (F : File) (p : Nat) (e : Bool) : File := { F with pos := p, error := e }

/-- The state `S` with the file `F` for its stream `k`. -/
def withFile (S : State) (k : Nat) (d : Dir) (F : File) : State :=
  { S with streams := S.streams.set k (d, F) }

/-- What the calls on the stream `f` keep. -/
structure Kept (f : Ptr) (m m' : Mem) : Prop where
  size : m'.size = m.size
  shape : ∀ b o, b ≠ base + 4 → m[b]? = some o → ∃ o', m'[b]? = some o' ∧ Shape o o'
  state : ∀ S k d F, Model.At m S → f = stream k → S.streams[k]? = some (d, F) →
    ∃ p e, Model.At m' (withFile S k d (moved F p e))

theorem stream_inj {j k : Nat} (h : stream j = stream k) : j = k := by
  simpa [stream] using h

theorem set_same {α : Type} : ∀ (l : List α) (k : Nat) (x : α), l[k]? = some x → l.set k x = l
  | [], _, _, h => by simp at h
  | y :: l, 0, x, h => by simp at h; simp [h]
  | y :: l, k + 1, x, h => by
    simp only [List.getElem?_cons_succ] at h
    simp [set_same l k x h]

namespace Kept

variable {f : Ptr} {m m1 m2 : Mem}

theorem refl (f : Ptr) (m : Mem) : Kept f m m where
  size := rfl
  shape _ o _ h := ⟨o, h, Shape.refl o⟩
  state S k d F hS _ hk := ⟨F.pos, F.error, by
    have e : withFile S k d (moved F F.pos F.error) = S := by
      show ({ S with streams := S.streams.set k (d, F) } : State) = S
      rw [set_same _ _ _ hk]
    rw [e]; exact hS⟩

theorem trans (h : Kept f m m1) (k : Kept f m1 m2) : Kept f m m2 where
  size := k.size.trans h.size
  shape b o hb ho := by
    obtain ⟨o1, h1, s1⟩ := h.shape b o hb ho
    obtain ⟨o2, h2, s2⟩ := k.shape b o1 hb h1
    exact ⟨o2, h2, ⟨s2.size.trans s1.size, s2.kind.trans s1.kind, s2.live.trans s1.live,
      s2.writable.trans s1.writable, s2.addr.trans s1.addr⟩⟩
  state S j d F hS hf hj := by
    obtain ⟨p, e, h1⟩ := h.state S j d F hS hf hj
    have lt : j < S.streams.length := (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨p', e', h2⟩ := k.state _ j d (moved F p e) h1 hf (by simp [withFile, lt])
    refine ⟨p', e', ?_⟩
    have eq : withFile (withFile S j d (moved F p e)) j d (moved (moved F p e) p' e') =
        withFile S j d (moved F p' e') := by
      simp [withFile, moved, List.set_set]
    rwa [eq] at h2

/-- Another file for the stream. -/
theorem store {S : State} {k : Nat} {d : Dir} {F : File} (h : find m f = some (S, k, d, F))
    (p : Nat) (e : Bool) : Kept f m (Model.store m S k d (moved F p e)) where
  size := by simp [Model.store]
  shape b o hb ho := by
    refine ⟨o, ?_, Shape.refl o⟩
    unfold Model.store
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, ite_eq_right (Ne.symm hb), ho]
  state S' j d' F' hS hf hj := by
    subst hf
    rw [Meets.find_stream hS hj] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨p, e, Meets.at_set hS (by simpa [withFile] using hS.two)⟩

/-- Stores into an object that is not the library's. -/
theorem of_frame {W : Nat → Nat → Prop} (F : Frame W m m1)
    (apart : ∀ b k, W b k → ¬ Model.lib.Own m b k) : Kept f m m1 where
  size := F.size
  shape b o _ ho := by
    obtain ⟨o', h, l, w, k, s, a, -⟩ := F.obj b o ho
    exact ⟨o', h, ⟨s, k, l, w, a⟩⟩
  state S j d G hS hf hj := by
    have A := agree_of_growing (L := Model.lib) (fun b k _ w => apart b k w) F.growing
    obtain ⟨p, e, h⟩ := (Kept.refl f m).state S j d G hS hf hj
    exact ⟨p, e, Meets.at_agree h A⟩

/-- The library writes bytes at `b`. -/
theorem poke {b o : Nat} (bs : List (BitVec 8)) (apart : ¬ (base ≤ b ∧ b < base + 5)) :
    Kept f m (Model.poke m b o bs) := by
  unfold Model.poke
  split
  · rename_i x hx
    have get : ∀ c, (m.set! b { x with bytes := writeBytes x.bytes o (bs.map .val) })[c]? =
        if c = b then some { x with bytes := writeBytes x.bytes o (bs.map .val) } else m[c]? :=
      getElem?_set! m _ (lt_size hx)
    refine ⟨by simp, fun c y _ hy => ?_, fun S j d G hS hf hj => ?_⟩
    · rw [get]
      by_cases e : c = b
      · subst e
        rw [hx, Option.some.injEq] at hy
        subst hy
        exact ⟨_, ite_eq_left rfl, ⟨StackNeutral.writeBytes_size _ _ _, rfl, rfl, rfl, rfl⟩⟩
      · rw [ite_eq_right e]
        exact ⟨y, hy, Shape.refl y⟩
    · obtain ⟨p, e, h⟩ := (Kept.refl f m).state S j d G hS hf hj
      refine ⟨p, e, ?_⟩
      constructor
      all_goals first
        | exact h.two
        | rw [get, ite_eq_right (by omega)]
      · exact h.stdin
      · exact h.stdout
      · exact h.ctype
      · exact h.table
      · exact h.state
  · exact Kept.refl f m

end Kept

/-! ## The calls -/

/-- A run of `x` keeps what the calls on `f` keep. -/
def Keeps {α : Type} (f : Ptr) (x : M α) : Prop :=
  ∀ m r m', x.run m = .ok (r, m') → Kept f m m'

theorem Keeps.pure {α : Type} {f : Ptr} (a : α) : Keeps f (Pure.pure a : M α) := by
  intro m r m' h
  rw [run_pure] at h
  cases h
  exact .refl f m

theorem Keeps.ub {α : Type} {f : Ptr} (w : String) : Keeps f (Bridge.ub w : M α) := by
  intro m r m' h
  rw [run_ub] at h
  cases h

theorem Keeps.bind {α β : Type} {f : Ptr} {x : M α} {g : α → M β} (hx : Keeps f x)
    (hg : ∀ a, Keeps f (g a)) : Keeps f (x >>= g) := by
  intro m r m' h
  rw [run_bind] at h
  rcases e : x.run m with _ | ⟨a, m1⟩
  · rw [e] at h
    cases h
  · rw [e] at h
    exact (hx m a m1 e).trans (hg a m1 r m' h)

theorem Keeps.asInt {f : Ptr} (w : Nat) (v : Val) : Keeps f (v.asInt w) := by
  unfold Val.asInt
  split
  · split
    · exact .pure _
    · exact .ub _
  · exact .ub _

theorem Keeps.asPtr {f : Ptr} (v : Val) : Keeps f v.asPtr := by
  unfold Val.asPtr
  split
  · exact .pure _
  · exact .ub _

theorem Keeps.branch {f : Ptr} (c : Bits 1) : Keeps f c.branch := by
  unfold Bits.branch
  split
  · exact .pure _
  · exact .ub _

/-- A call on one stream that moves it. -/
theorem Keeps.onFile {f : Ptr} (op : File → Val × File)
    (h : ∀ F, ∃ p e, (op F).2 = moved F p e) : Keeps f (Model.onFile f op) := by
  intro m r m' run
  unfold Model.onFile at run
  rw [run_bind, run_get] at run
  dsimp only at run
  cases e : find m f with
  | none =>
    rw [e] at run
    cases run
  | some x =>
    obtain ⟨S, k, d, F⟩ := x
    rw [e] at run
    obtain ⟨p, i, eq⟩ := h F
    have : m' = Model.store m S k d (op F).2 := by
      cases run
      rfl
    rw [this, eq]
    exact .store e p i

theorem fgetc_moved (F : File) : ∃ p e, F.fgetc.2 = moved F p e := by
  unfold File.fgetc
  split
  · exact ⟨_, F.error, rfl⟩
  · exact ⟨F.pos, _, rfl⟩

theorem ungetc_moved (F : File) (c : UInt8) : ∃ p e, F.ungetc c = moved F p e := by
  unfold File.ungetc
  split
  · exact ⟨_, F.error, rfl⟩
  · exact ⟨F.pos, F.error, rfl⟩

/-- The checks of an external call's arguments change nothing. -/
theorem check_same (w : String) (v : Val) (m : Mem) (r : Unit) (m' : Mem)
    (h : (v.check w).run m = .ok (r, m')) : m' = m := by
  unfold Val.check at h
  split at h
  all_goals first
    | (split at h <;> cases h; rfl)
    | (cases h; rfl)
    | rename_i p
  cases p with
  | null | fn => cases h; rfl
  | noprov | invalid => cases h
  | mem b o =>
    simp only [Bridge.usable, run_bind, run_get] at h
    split at h
    · split at h <;> cases h
      rfl
    · cases h

theorem call_of_callExt {E : Env} {name : String} {args : List Val} {m m' : Mem} {r : Val}
    (h : (callExt E name args).run m = .ok (r, m')) : (E.call name args).run m = .ok (r, m') := by
  unfold callExt at h
  suffices hs : ∀ (l : List Val) (u : PUnit) (m1 : Mem),
      (l.forM (Val.checkArg name)).run m = .ok (u, m1) → m1 = m by
    rw [run_bind] at h
    rcases e : (args.forM (Val.checkArg name)).run m with _ | ⟨u, m1⟩
    · rw [e] at h
      cases h
    · rw [e] at h
      rwa [hs args u m1 e] at h
  intro l
  induction l with
  | nil => intro u m1 e; cases e; rfl
  | cons v l ih =>
    intro u m1 e
    change ((Val.checkArg name v) >>= fun _ => l.forM (Val.checkArg name)).run m = _ at e
    rw [run_bind] at e
    rcases c : (Val.checkArg name v).run m with _ | ⟨u', m2⟩
    · rw [c] at e
      cases e
    · rw [c] at e
      obtain rfl := check_same _ v m u' m2 c
      exact ih u m1 e

theorem Keeps.callExt {E : Env} {f : Ptr} {name : String} {args : List Val}
    (h : Keeps f (E.call name args)) : Keeps f (callExt E name args) :=
  fun m r m' run => h m r m' (call_of_callExt run)

/-- The environment's stdio calls that `BZ2_bzRead` and `myfeof` make are the model's. -/
structure ModelStdio (E : Env) : Prop where
  ferror : ∀ args, E.call "ferror" args = Model.call "ferror" args
  fread : ∀ args, E.call "fread" args = Model.call "fread" args
  feof : ∃ E' n, (∀ args, E'.call "fgetc" args = Model.call "fgetc" args) ∧
    (∀ args, E'.call "ungetc" args = Model.call "ungetc" args) ∧
    ∀ args, E.call "myfeof" args = myfeof.entry E' n args

section
variable {E : Env} {f : Ptr} {m m' : Mem} {r : Val}

theorem kept_ferror (h : ModelStdio E) (run : (callExt E "ferror" [.ptr f]).run m = .ok (r, m')) :
    Kept f m m' := by
  refine Keeps.callExt ?_ m r m' run
  rw [h.ferror]
  exact .onFile _ fun F => ⟨F.pos, F.error, rfl⟩

theorem kept_fread (h : ModelStdio E) {b : Nat} (apart : ¬ (base ≤ b ∧ b < base + 5))
    (run : (callExt E "fread" [.ptr (.mem b ((8 : Nat) : Int)), .int 64 (1 : BitVec 64),
      .int 64 (5000 : BitVec 64), .ptr f]).run m = .ok (r, m')) : Kept f m m' := by
  have e := call_of_callExt run
  rw [h.fread] at e
  change (Model.fread b ((8 : Nat) : Int) (Bits.ofBitVec 5000) f).run m = _ at e
  unfold Model.fread at e
  rw [run_bind, run_get] at e
  dsimp only at e
  cases c : find m f with
  | none =>
    rw [c] at e
    cases e
  | some x =>
    obtain ⟨S, k, d, F⟩ := x
    rw [c] at e
    cases e
    exact (Kept.store c _ _).trans (.poke _ apart)

theorem kept_myfeof (h : ModelStdio E) (run : (E.call "myfeof" [.ptr f]).run m = .ok (r, m')) :
    Kept f m m' := by
  obtain ⟨E', n, hg, hu, he⟩ := h.feof
  rw [he] at run
  have fgetc : Keeps f (Bridge.callExt E' "fgetc" [.ptr f]) := .callExt (by
    rw [hg]
    exact .onFile _ fgetc_moved)
  have ungetc : ∀ i : Bits 32, Keeps f (Bridge.callExt E' "ungetc" [.int 32 i, .ptr f]) :=
    fun i => .callExt (by
      rw [hu]
      exact .bind (.asInt 32 _) fun c => .onFile _ fun F => ungetc_moved F _)
  -- the blocks of `myfeof`: each keeps, and goes to one on the same stream
  let on : myfeof.Label → Prop := fun
    | .bb a | .bb3 a _ => a = f
    | .bb5 _ => True
  have block : ∀ l, on l → ∀ m s m', (myfeof.step E' l).run m = .ok (s, m') →
      Kept f m m' ∧ ∀ l', s = .jump l' → on l' := by
    have goes : ∀ {β : Type} {x : M β} {g : β → M (Step myfeof.Label (Bits 8))} {m s m'},
        Keeps f x → (∀ b m s m', (g b).run m = .ok (s, m') →
          Kept f m m' ∧ ∀ l', s = .jump l' → on l') → (x >>= g).run m = .ok (s, m') →
        Kept f m m' ∧ ∀ l', s = .jump l' → on l' := by
      intro β x g m s m' hx hg run
      rw [run_bind] at run
      rcases e : x.run m with _ | ⟨b, m1⟩
      · rw [e] at run
        cases run
      · rw [e] at run
        obtain ⟨k, n⟩ := hg b m1 s m' run
        exact ⟨(hx m b m1 e).trans k, n⟩
    have jump : ∀ {l m s m'}, on l → (pure (.jump l) : M (Step myfeof.Label (Bits 8))).run m =
        .ok (s, m') → Kept f m m' ∧ ∀ l', s = .jump l' → on l' := by
      intro l m s m' hl run
      rw [run_pure] at run
      cases run
      exact ⟨.refl f _, fun l' e => by cases e; exact hl⟩
    rintro (a | ⟨a, i⟩ | x) hl m s m' go
    · obtain rfl : a = f := hl
      refine goes (.bind fgetc fun v => .asInt 32 v) (fun i m s m' go => ?_) go
      refine goes (.branch _) (fun c m s m' go => ?_) go
      split at go
      · exact jump (l := .bb5 _) trivial go
      · exact jump (l := .bb3 _ _) rfl go
    · obtain rfl : a = f := hl
      exact goes (.bind (ungetc i) fun v => .asInt 32 v) (fun _ m s m' go =>
        jump (l := .bb5 (Bits.ofBitVec 0)) trivial go) go
    · change (pure (.ret x) : M (Step myfeof.Label (Bits 8))).run m = _ at go
      rw [run_pure] at go
      cases go
      exact ⟨.refl f _, fun l' e => by cases e⟩
  have all : ∀ n l, on l → Keeps f (Step.run (myfeof.step E') n l) := by
    intro n
    induction n with
    | zero => intro l _ m r m' h; cases h
    | succ n ih =>
      intro l hl m r m' h
      unfold Step.run at h
      rw [run_bind] at h
      rcases e : (myfeof.step E' l).run m with _ | ⟨s, m1⟩
      · rw [e] at h
        cases h
      · rw [e] at h
        obtain ⟨k, next⟩ := block l hl m s m1 e
        cases s with
        | jump l' => exact k.trans (ih l' (next l' rfl) m1 r m' h)
        | ret x =>
          change (pure x : M (Bits 8)).run m1 = _ at h
          rw [run_pure] at h
          cases h
          exact k
  change (myfeof.lifted E' n f >>= fun r => pure (Val.int 8 r)).run m = _ at run
  exact Keeps.bind (all n (.bb f) rfl) (fun _ => .pure _) m r m' run

theorem kept_refill (h : ModelStdio E) {hb : Nat} (apart : ¬ (base ≤ hb ∧ hb < base + 5))
    (R : Refill E f hb m m') : Kept f m m' := by
  cases R with
  | input a _ _ => exact kept_ferror h a
  | atEnd a _ c _ => exact (kept_ferror h a).trans (kept_myfeof h c)
  | read a _ c d _ g =>
    refine ((((kept_ferror h a).trans (kept_myfeof h c)).trans (kept_fread h apart d)).trans
      (kept_ferror h g)).trans ?_
    unfold refilled
    have put : ∀ m o bs, Kept f m (BZ2_hbCreateDecodeTables.putBytes m hb o bs) := fun m o bs =>
      .of_frame (BZ2_decompress.frame_put m hb o bs) fun b k w c => by
        obtain ⟨rfl, -⟩ := w
        exact apart c
    exact ((put _ _ _).trans (put _ _ _)).trans (put _ _ _)

end

/-! ## The size of the library's state -/

theorem file_size (F : File) (p : Nat) (e : Bool) :
    (Codec.file.put (moved F p e)).length + F.pos + F.error.toNat =
      (Codec.file.put F).length + p + e.toNat := by
  simp only [Codec.file, Codec.via, Codec.pair, Codec.nat, Codec.bool, moved, List.length_append,
    List.length_replicate, List.length_singleton]
  omega

theorem put_set {α β : Type} (A : α → List β) : ∀ (l : List α) (k : Nat) (x y : α),
    l[k]? = some y →
    ((l.set k x).flatMap A).length + (A y).length = (l.flatMap A).length + (A x).length
  | [], _, _, _, h => by simp at h
  | z :: l, 0, x, y, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [List.set_cons_zero, List.flatMap_cons, List.length_append]
    omega
  | z :: l, k + 1, x, y, h => by
    have := put_set A l k x y (by simpa using h)
    simp only [List.set_cons_succ, List.flatMap_cons, List.length_append]
    omega

/-- The library's state is larger by what the file's position has gone up, and by the error
indicator. -/
theorem state_size {S : State} {k : Nat} {d : Dir} {F : File} (h : S.streams[k]? = some (d, F))
    (p : Nat) (e : Bool) :
    (stateObj (withFile S k d (moved F p e))).bytes.size + F.pos + F.error.toNat =
      (stateObj S).bytes.size + p + e.toNat := by
  have h1 := put_set (Codec.pair Codec.dir Codec.file).put S.streams k (d, moved F p e) (d, F) h
  have h2 := file_size F p e
  simp only [stateObj, Model.owned, List.size_toArray, List.length_map, Codec.state, Codec.via,
    withFile]
  simp only [Codec.pair, Codec.list, List.length_append, List.length_set] at h1 ⊢
  omega

end Bzip2.Bridge.Fn.BZ2_bzRead
