import fn.BZ2_bzWrite.Handle
import fn.BZ2_bzWriteOpen.Refines

/-!
# After `BZ2_bzWriteOpen`

A handle that `BZ2_bzWriteOpen` has just made is one that `BZ2_bzWrite` takes: `able_open` proves
`WriteRep`, `Able` and `Placed` from the postcondition of its `Spec`, for a verbosity below 2, a
`malloc` that gives addresses C allows, and the sort's constant table where the linker puts it.
`Post.next` (`Spec.lean`) gives the same for the calls after the first.

`WriteRep` says nothing of the bytes of `ftab` nor of the `bzFile`'s address. They follow from
`ExactMemory`: of the five blocks the call leaves, the three workspaces are as `malloc` made them,
undefined (`Blank`), and the other two, the `bzFile` and the state, have the addresses that it gave
(`Made`). The handle owns these five (`owns`), its `bzFile` and state have defined fields, so its
`ftab` is one of the blank ones.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzWrite

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib)
open Bzip2.Oracle.Stdio (File Handle Writer writeOpen setErr)
open Bzip2.Oracle.Stream (Alloc)
open Bzip2.Oracle.Stream.Compress (State)
open Bzip2.Proofs.Stdio.Write (init_some Ready)
open BZ2_bzCompressInit (field fresh grab grab_old grab_size grab_target heapObj prepared
  size_prepared size_write get?_write_ne get?_write_same initialized initialized_ne filled_ne
  size_installed mem_some Allocation Outcome)
open BZ2_bzDecompressInit (Address write Callbacks)
open BZ2_compressBlock (Layout)
open BZ2_bzWriteOpen (WriteRep FullPost ExactMemory handlePtr blocks errRegion atInit attempts
  strmAt noCallbacks opened factor fresh_old initialized_eq)
open private gaps from Bzip2.Oracle.Compress.MainSort

/-! ## Blocks as `malloc` made them -/

/-- Block `b` is live, `k` bytes at the address `a`. -/
def Made (m : Mem) (b : Nat) (a : Option Nat) (k : Nat) : Prop :=
  ∃ o, m[b]? = some o ∧ o.live = true ∧ o.addr = a ∧ o.bytes.size = k

/-- Nothing has been stored in block `b`. -/
def Blank (m : Mem) (b : Nat) : Prop := ∃ k a, m[b]? = some (heapObj k a)

theorem Made.keep {m m' : Mem} {b k : Nat} {a : Option Nat} (h : Made m b a k)
    (e : m'[b]? = m[b]?) : Made m' b a k := by
  obtain ⟨o, ho, r⟩ := h
  exact ⟨o, e.trans ho, r⟩

theorem Blank.keep {m m' : Mem} {b : Nat} (h : Blank m b) (e : m'[b]? = m[b]?) : Blank m' b := by
  obtain ⟨k, a, ho⟩ := h
  exact ⟨k, a, e.trans ho⟩

theorem Made.write {m : Mem} {b k : Nat} {a : Option Nat} (h : Made m b a k) (p : Address)
    (i : Nat) (bs : List Byte) : Made (write m p i bs) b a k := by
  obtain ⟨o, ho, hl, ha, hk⟩ := h
  by_cases hb : p.block = b
  · subst hb
    exact ⟨_, get?_write_same ho i bs, hl, ha, (StackNeutral.writeBytes_size ..).trans hk⟩
  · exact ⟨o, (get?_write_ne hb _ _).trans ho, hl, ha, hk⟩

theorem Blank.byte {m : Mem} {b : Nat} (h : Blank m b) {o : Obj} (ho : m[b]? = some o) (x : Nat) :
    o.bytes[x]! = .undef := by
  obtain ⟨k, a, e⟩ := h
  rw [ho] at e
  cases e
  by_cases hx : x < k
  · rw [getElem!_pos _ x (by simpa [heapObj] using hx)]
    simp [heapObj]
  · rw [getElem!_neg _ x (by simpa [heapObj] using hx)]
    rfl

/-- A blank block has no field that holds an integer. -/
theorem Blank.no_field {m : Mem} {b : Nat} (h : Blank m b) {o : Obj} (ho : m[b]? = some o)
    {i : Nat} {v : BitVec 32} (e : readBytes o.bytes i 4 = encode 32 v) : False := by
  obtain ⟨k, a, h⟩ := h
  rw [ho] at h
  cases h
  have hv : Byte.val (v.extractLsb' 0 8) ∈ readBytes (heapObj k a).bytes i 4 := by
    rw [e]
    simp [encode, List.range_succ]
  unfold readBytes at hv
  rw [Array.mem_toList_iff] at hv
  obtain ⟨j, hj, e'⟩ := Array.mem_iff_getElem.mp hv
  simp [heapObj] at e'

/-! ## The initializer's blocks -/

/-- The blocks that a complete `BZ2_bzCompressInit` has: the state as `malloc` placed it, and the
three workspaces blank. -/
theorem fresh_new {ok : Mem → Nat → Bool} {place : Mem → Nat → Option Nat} {level : BitVec 32}
    {m0 : Mem} {s : Address} (h0 : (fresh ok place level m0 s).state.target.isSome = true)
    (hc : (fresh ok place level m0 s).complete = true) :
    let M := (fresh ok place level m0 s).ftab.linked ⟨m0.size, 0⟩ 40
    (fresh ok place level m0 s).state.target = some ⟨m0.size, 0⟩ ∧ ok m0 55768 = true ∧
      Made M m0.size (place m0 55768) 55768 ∧ Blank M (m0.size + 1) ∧ Blank M (m0.size + 2) ∧
      Blank M (m0.size + 3) := by
  set o := fresh ok place level m0 s with ho
  have g0 : o.state = grab ok place m0 55768 := rfl
  have g1 : o.arr1 = grab ok place (prepared o.state.memory s ⟨m0.size, 0⟩)
    (BZ2_bzCompressInit.arr1Items level).toNat := rfl
  have g2 : o.arr2 = grab ok place (o.arr1.linked ⟨m0.size, 0⟩ 24)
    (BZ2_bzCompressInit.arr2Items level).toNat := rfl
  have g3 : o.ftab = grab ok place (o.arr2.linked ⟨m0.size, 0⟩ 32) 262148 := rfl
  simp only [Outcome.complete, Bool.and_eq_true] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  obtain ⟨d, h0⟩ := Option.isSome_iff_exists.mp h0
  obtain ⟨p1, h1⟩ := Option.isSome_iff_exists.mp h1
  obtain ⟨p2, h2⟩ := Option.isSome_iff_exists.mp h2
  obtain ⟨p3, h3⟩ := Option.isSome_iff_exists.mp h3
  have k0 : ok m0 55768 = true := by
    by_contra hk
    rw [g0] at h0
    unfold grab at h0
    rw [ite_neg hk] at h0
    cases h0
  obtain ⟨rfl, m1⟩ := grab_target (g0 ▸ h0)
  obtain ⟨-, m2⟩ := grab_target (g1 ▸ h1)
  obtain ⟨-, m3⟩ := grab_target (g2 ▸ h2)
  obtain ⟨-, m4⟩ := grab_target (g3 ▸ h3)
  rw [← g0] at m1
  rw [← g1] at m2
  rw [← g2] at m3
  rw [← g3] at m4
  have z1 : o.state.memory.size = m0.size + 1 := by rw [m1]; simp
  have z2 : o.arr1.memory.size = m0.size + 2 := by rw [m2]; simp [size_prepared, z1]
  have z2' : (o.arr1.linked ⟨m0.size, 0⟩ 24).size = m0.size + 2 := by
    unfold Allocation.linked; rw [size_write, z2]
  have z3 : o.arr2.memory.size = m0.size + 3 := by rw [m3]; simp [z2']
  have z3' : (o.arr2.linked ⟨m0.size, 0⟩ 32).size = m0.size + 3 := by
    unfold Allocation.linked; rw [size_write, z3]
  -- each step keeps what is there
  have w (r : Allocation) (i b : Nat) (hb : m0.size ≠ b) :
      (r.linked ⟨m0.size, 0⟩ i)[b]? = r.memory[b]? := by
    unfold Allocation.linked; exact get?_write_ne hb _ _
  have s1 (b : Nat) (hb : b < m0.size + 1) :
      o.arr1.memory[b]? = (prepared o.state.memory s ⟨m0.size, 0⟩)[b]? := by
    rw [g1]; exact grab_old (by rw [size_prepared, z1]; exact hb)
  have s2 (b : Nat) (hb : b < m0.size + 2) :
      o.arr2.memory[b]? = (o.arr1.linked ⟨m0.size, 0⟩ 24)[b]? := by
    rw [g2]; exact grab_old (by rw [z2']; exact hb)
  have s3 (b : Nat) (hb : b < m0.size + 3) :
      o.ftab.memory[b]? = (o.arr2.linked ⟨m0.size, 0⟩ 32)[b]? := by
    rw [g3]; exact grab_old (by rw [z3']; exact hb)
  have b1 : Blank o.arr1.memory (m0.size + 1) := by
    refine ⟨(BZ2_bzCompressInit.arr1Items level).toNat,
      place (prepared o.state.memory s ⟨m0.size, 0⟩) (BZ2_bzCompressInit.arr1Items level).toNat, ?_⟩
    rw [m2, ← z1, ← size_prepared o.state.memory s ⟨m0.size, 0⟩]
    exact Array.getElem?_push_size
  have b2 : Blank o.arr2.memory (m0.size + 2) := by
    refine ⟨(BZ2_bzCompressInit.arr2Items level).toNat,
      place (o.arr1.linked ⟨m0.size, 0⟩ 24) (BZ2_bzCompressInit.arr2Items level).toNat, ?_⟩
    rw [m3, ← z2']
    exact Array.getElem?_push_size
  have b3 : Blank o.ftab.memory (m0.size + 3) := by
    refine ⟨262148, place (o.arr2.linked ⟨m0.size, 0⟩ 32) 262148, ?_⟩
    rw [m4, ← z3']
    exact Array.getElem?_push_size
  have a0 : Made o.state.memory m0.size (place m0 55768) 55768 :=
    ⟨heapObj 55768 (place m0 55768), by rw [m1]; exact Array.getElem?_push_size, rfl, rfl,
      by simp [heapObj]⟩
  have a1 : Made o.arr1.memory m0.size (place m0 55768) 55768 := by
    refine Made.keep ?_ (s1 _ (by omega))
    unfold prepared
    exact (((a0.write _ _ _).write _ _ _).write _ _ _).write _ _ _
  have a2 : Made o.arr2.memory m0.size (place m0 55768) 55768 :=
    Made.keep (a1.write _ _ _) (s2 _ (by omega))
  have a3 : Made o.ftab.memory m0.size (place m0 55768) 55768 :=
    Made.keep (a2.write _ _ _) (s3 _ (by omega))
  refine ⟨h0, k0, a3.write _ _ _, ?_, ?_, b3.keep (w _ _ _ (by omega))⟩
  · exact ((b1.keep (w _ _ _ (by omega))).keep (s2 _ (by omega))).keep (w _ _ _ (by omega))
      |>.keep (s3 _ (by omega)) |>.keep (w _ _ _ (by omega))
  · exact (b2.keep (w _ _ _ (by omega))).keep (s3 _ (by omega)) |>.keep (w _ _ _ (by omega))

theorem Made.initialized {m : Mem} {b k : Nat} {a : Option Nat} (h : Made m b a k)
    (s d : Address) (a1 a2 : Ptr) (v : BitVec 32) (st : State) :
    Made (initialized m s d a1 a2 v st) b a k := by
  have h' : Made (BZ2_bzCompressInit.filled m s d a1 a2 v st) b a k := by
    unfold BZ2_bzCompressInit.filled BZ2_bzCompressInit.runFields BZ2_bzCompressInit.attached
      BZ2_bzCompressInit.aliases BZ2_bzCompressInit.stateFields
    dsimp only
    repeat apply Made.write
    exact h
  rw [initialized_eq]
  generalize BZ2_bzCompressInit.filled m s d a1 a2 v st = m' at h' ⊢
  obtain ⟨o, ho, hl, ha, hk⟩ := h'
  unfold Made
  rw [Array.getElem?_modify, ho]
  by_cases hb : d.block = b
  · rw [ite_pos hb]
    exact ⟨_, rfl, hl, ha, by simpa [prepare_new_block.est_size] using hk⟩
  · rw [ite_neg hb]
    exact ⟨o, rfl, hl, ha, hk⟩

/-! ## The handle owns the five blocks -/

/-- The new handle's compressor has been given nothing yet. -/
theorem runs_open {F : File} {x v y : Int} {al : Alloc} {h : Handle} {w : Writer}
    (ho : (writeOpen (some F) x v y al).handle = some h) (s : h.strm = .compress w) :
    Runs w.state := by
  unfold writeOpen at ho
  dsimp only at ho
  split at ho
  · cases ho
  split at ho
  · cases ho
  split at ho
  · cases ho
  split at ho
  · rename_i st state a hinit
    simp only [setErr, Option.map_some, Option.some.injEq] at ho
    subst ho
    obtain ⟨hl, wf, rfl⟩ := init_some _ _ _ _ _ _ hinit
    cases s
    have hmax : 0 < Bzip2.Oracle.Compress.Blocks.nblockMax x.toNat := by
      unfold Bzip2.Oracle.Compress.Blocks.nblockMax
      omega
    exact Ready.runs ⟨⟨_, _, Bzip2.Proofs.StreamInvariance.Roundtrip.Inv.sInv_init _ wf hl⟩, rfl,
      fun _ => hmax, Nat.zero_le _, Nat.zero_le _⟩
  · cases ho

section
variable {E : Env} {Lb : Lib} {ok : Mem → Nat → Bool} {place : Mem → Nat → Option Nat}
  {err : Option Address} {f p : Ptr} {level v wf : BitVec 32} {live : Nat} {m m' : Mem}
  {F : File} {al : Alloc} {h : Handle} {t : Address}

/-- The five blocks of a call that makes a handle, and that they are the ones the handle owns. The
`bzFile`'s block is `n`, the first after the objects there were when `ferror` had returned
(`bzlib.c:934`, `bzlib.c:937`). -/
theorem owns (hc : BZ2_bzWriteOpen.Callees E Lb) (hs : StackRoom E m 0)
    (pre : BZ2_bzWriteOpen.Pre E Lb m err f (some F) t)
    (pend : BZ2_bzWriteOpen.Pending al (BZ2_bzWriteOpen.mallocFailure E ok place err f level m))
    (ho : (writeOpen (some F) level.toInt v.toInt wf.toInt al).handle = some h)
    (post : FullPost E Lb ok place err f level v wf al.live m
      (writeOpen (some F) level.toInt v.toInt wf.toInt al) p m') :
    ∃ L w, p = handlePtr L ∧ WriteRep E Lb L f h w m' ∧ L.verbosity = v ∧
      (∀ b ∈ blocks L, m.size ≤ b) ∧
      ∃ n m₁ m₂, ok m₁ 5104 = true ∧ ok m₂ 55768 = true ∧ Made m' n (place m₁ 5104) 5104 ∧
        Made m' (n + 1) (place m₂ 55768) 55768 ∧ Blank m' (n + 2) ∧ Blank m' (n + 3) ∧
        Blank m' (n + 4) ∧ ∀ b ∈ blocks L, b ∈ [n, n + 1, n + 2, n + 3, n + 4] := by
  obtain ⟨r, m₁, run, hr, C⟩ := BZ2_bzWriteOpen.checked hc hs pre
  obtain ⟨hold, hcl⟩ := pre.file
  -- the call is one that succeeds
  have hb : BZ2_bzWriteOpen.badParams f level v wf = false := by
    by_contra hb
    rw [Bool.not_eq_false] at hb
    rw [BZ2_bzWriteOpen.writeOpen_param hb (hc.holds_usable hold hcl).2] at ho
    cases ho
  have hF : F.ferror = false := by
    by_contra hF
    rw [Bool.not_eq_false] at hF
    rw [BZ2_bzWriteOpen.writeOpen_good hb, hF] at ho
    cases ho
  have r0 : r = 0 := by
    by_contra hne
    rw [hr.mp hne] at hF
    cases hF
  have pend' : BZ2_bzWriteOpen.Pending al
      (BZ2_bzWriteOpen.firstFailure ok place err f level m₁) := by
    unfold BZ2_bzWriteOpen.mallocFailure at pend
    rw [run] at pend
    exact pend
  have fails {x : Nat} (hx : x < 5)
      (e : BZ2_bzWriteOpen.firstFailure ok place err f level m₁ = some x) : False := by
    rw [e] at pend'
    obtain ⟨a', -, e'⟩ := BZ2_bzWriteOpen.writeOpen_fails hb hF hx pend'
    rw [e'] at ho
    cases ho
  have hk : ok m₁ 5104 = true := by
    by_contra hk
    rw [Bool.not_eq_true] at hk
    exact fails (by decide) (x := 0) (by simp [BZ2_bzWriteOpen.firstFailure, hk])
  have hall : (attempts ok place err f level m₁).state.target.isSome = true ∧
      (attempts ok place err f level m₁).complete = true := by
    by_contra hn
    obtain ⟨x, hx, e⟩ := (BZ2_bzWriteOpen.firstFailure_init (err := err) (f := f) (level := level)
      (place := place) hk).2 hn
    exact fails hx e
  -- the memory it leaves
  have ex := post.memory
  simp only [ExactMemory, hb, Bool.false_eq_true, ↓reduceIte] at ex
  obtain ⟨r', m₁', run', ex⟩ := ex
  rw [run] at run'
  cases run'
  simp only [r0, hk, hall, and_self, ↓reduceIte] at ex
  obtain ⟨z, k2, d, b1, b2, b3⟩ := fresh_new hall.1 hall.2
  set m0 := Callbacks.installed noCallbacks (atInit place err f m₁) (strmAt m₁.size) with hm0
  have s0 : m0.size = m₁.size + 1 := by
    rw [hm0, size_installed]
    unfold atInit BZ2_bzWriteOpen.filled
    dsimp only
    simp only [size_write]
    cases err <;> simp [BZ2_bzWriteOpen.setErr, size_write]
  have n0 : Made m0 m₁.size (place m₁ 5104) 5104 := by
    have h1 : Made (m₁.push (heapObj 5104 (place m₁ 5104))) m₁.size (place m₁ 5104) 5104 :=
      ⟨_, Array.getElem?_push_size, rfl, rfl, by simp [heapObj]⟩
    have h2 : Made (BZ2_bzWriteOpen.setErr err 0 (m₁.push (heapObj 5104 (place m₁ 5104)))) m₁.size
        (place m₁ 5104) 5104 := by
      cases err with
      | none => exact h1
      | some a => exact h1.write _ _ _
    rw [hm0]
    unfold Callbacks.installed Callbacks.withAlloc atInit BZ2_bzWriteOpen.filled
    simp only [noCallbacks, Option.isNone_none, ↓reduceIte]
    repeat apply Made.write
    exact h2
  have n1 := n0.keep (fresh_old (ok := ok) (place := place) (level := level) (m0 := m0)
    (s := strmAt m₁.size) (b := m₁.size) (by omega))
  have hz : (attempts ok place err f level m₁).state.target = some ⟨m0.size, 0⟩ := z
  rw [mem_some hz] at ex
  have made {b k : Nat} {a : Option Nat} (q : Made ((attempts ok place err f level m₁).ftab.linked
      ⟨m0.size, 0⟩ 40) b a k) : Made m' b a k := by
    rw [ex]
    unfold opened
    exact ((q.initialized _ _ _ _ _ _).write _ _ _).write _ _ _
  have blank {b : Nat} (hb : m0.size < b) (q : Blank ((attempts ok place err f level m₁).ftab.linked
      ⟨m0.size, 0⟩ 40) b) : Blank m' b := by
    refine q.keep ?_
    rw [ex]
    unfold opened
    rw [get?_write_ne (by simp only; omega), get?_write_ne (by simp only; omega),
      initialized_ne (by simp only; omega),
      filled_ne (by simp only [strmAt]; omega) (by simp only; omega)]
  have M0 := made n1
  have M1 := made d
  have B1 := blank (by omega) b1
  have B2 := blank (by omega) b2
  have B3 := blank (by omega) b3
  rw [s0] at M1 B1 B2 B3
  -- what the handle owns
  obtain ⟨own, res, -, all⟩ := post.post.result
  rw [ho] at res
  obtain ⟨L, w, e1, e2, e3, rep, e4⟩ := res
  subst e2
  have sz := C.step.size_le
  have mem {b : Nat} (hb : m₁.size ≤ b) {o : Obj} (h1 : m'[b]? = some o) (h2 : o.live = true) :
      b ∈ blocks L := by
    rcases all b o (by omega) h1 h2 with h | ⟨r', m₂, h, lt⟩
    · exact h
    · rw [run] at h
      cases h
      omega
  have memM {b k : Nat} {a : Option Nat} (hb : m₁.size ≤ b) (q : Made m' b a k) : b ∈ blocks L := by
    obtain ⟨o, h1, h2, -⟩ := q
    exact mem hb h1 h2
  have memB {b : Nat} (hb : m₁.size ≤ b) (q : Blank m' b) : b ∈ blocks L := by
    obtain ⟨k, a, h1⟩ := q
    exact mem hb h1 rfl
  refine ⟨L, w, e1, rep, e4, e3, m₁.size, m₁, m0, hk, k2, M0, M1, B1, B2, B3, ?_⟩
  have sub : [m₁.size, m₁.size + 1, m₁.size + 2, m₁.size + 3, m₁.size + 4] ⊆ blocks L := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact memM (by omega) M0
    · exact memM (by omega) M1
    · exact memB (by omega) B1
    · exact memB (by omega) B2
    · exact memB (by omega) B3
  have nd : [m₁.size, m₁.size + 1, m₁.size + 2, m₁.size + 3, m₁.size + 4].Nodup := by
    simp
  have perm := (List.subperm_of_subset nd sub).perm_of_length_le (by simp [blocks])
  exact fun b hb => perm.mem_iff.mpr hb

/-- `able_open`'s `valid` holds for a `malloc` that checks C's guarantees (`Placement.valid`), as
`Libc`'s does. -/
theorem valid_heap {base : Nat} {at' : Mem → Nat → Nat} (m₁ : Mem) (k : Nat)
    (hk : Placement.valid base m₁ k (at' m₁ k) = true) :
    ∃ ad, some (at' m₁ k) = some ad ∧ 0 < ad ∧ ad + k < 2 ^ 64 := by
  simp only [Placement.valid, Bool.and_eq_true, decide_eq_true_eq] at hk
  exact ⟨_, rfl, hk.1.1.1, hk.1.2⟩

/-- **A handle from `BZ2_bzWriteOpen` can be written to.** `m` is the memory before that call, `m'`
the one after it, and `pre`, `pend` and `post` are what its `Spec` asks and gives. -/
theorem able_open (hc : BZ2_bzWriteOpen.Callees E Lb) (hs : StackRoom E m 0)
    (pre : BZ2_bzWriteOpen.Pre E Lb m err f (some F) t)
    (pend : BZ2_bzWriteOpen.Pending al (BZ2_bzWriteOpen.mallocFailure E ok place err f level m))
    (ho : (writeOpen (some F) level.toInt v.toInt wf.toInt al).handle = some h)
    (post : FullPost E Lb ok place err f level v wf al.live m
      (writeOpen (some F) level.toInt v.toInt wf.toInt al) p m')
    (quiet : v.toInt < 2)
    (valid : ∀ m₁ k, ok m₁ k = true → ∃ ad, place m₁ k = some ad ∧ 0 < ad ∧ ad + k < 2 ^ 64)
    {kg : Nat} {obg : Obj} (hg : E.glob "blocksort.c:incs" = .mem kg 0) (hk : m[kg]? = some obg)
    (alive : obg.live = true) (size : 56 ≤ obg.bytes.size)
    (table : ∀ k < 14, readBytes obg.bytes (4 * k) 4 = encode 32 (BitVec.ofNat 32 gaps[k]!))
    (herr : ∀ e, err = some e → e.block ≠ kg) :
    ∃ L w, p = handlePtr L ∧ WriteRep E Lb L f h w m' ∧ Able E L w m' ∧
      Placed L.stream.block m' := by
  obtain ⟨L, w, e, rep, vb, new, n, m₁, m₂, k1, k2, M0, M1, B1, B2, B3, five⟩ :=
    owns hc hs pre pend ho post
  have lt := Stdio.lt_size hk
  obtain ⟨g, hg1, hg2⟩ := incs_global
  have own := hc.own_globals pre.ready g hg1 (by rw [hg2]; exact hg)
  obtain ⟨o', ho', sh, -⟩ := post.post.step.keeps kg 0 obg hk (own 0)
  have same : ∀ i, o'.bytes[i]? = obg.bytes[i]? := fun i => by
    obtain ⟨o₂, h2, -, hb⟩ := post.post.step.keeps kg i obg hk (own i)
    rw [ho'] at h2
    cases h2
    exact hb fun ⟨a, ha, hb, _⟩ => herr a ha hb.symm
  have bytes : o'.bytes = obg.bytes := Array.ext_getElem? same
  -- which of the five blocks are the `bzFile`, the state and `ftab`
  obtain ⟨os, ob, rp⟩ := rep.rep
  have hstream : L.stream.block = n ∨ L.stream.block = n + 1 := by
    have hm := five _ (show L.stream.block ∈ blocks L by simp [blocks])
    have no : ¬ Blank m' L.stream.block := fun q => by
      have hf := rep.fields.bufN
      obtain ⟨-, o, h1, -⟩ := rep.fields.region
      simp only [field, h1, Option.map_some, Option.some.injEq] at hf
      exact q.no_field h1 hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm | hm | hm
    · exact .inl hm
    · exact .inr hm
    all_goals exact absurd (by rw [hm]; assumption) no
  have hstate : L.state.block = n ∨ L.state.block = n + 1 := by
    have hm := five _ (show L.state.block ∈ blocks L by simp [blocks])
    have no : ¬ Blank m' L.state.block := fun q => q.no_field rp.state rp.nblock
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm | hm | hm
    · exact .inl hm
    · exact .inr hm
    all_goals exact absurd (by rw [hm]; assumption) no
  have hftab : Blank m' L.ftab.block := by
    have hm := five _ (show L.ftab.block ∈ blocks L by simp [blocks])
    have dist := rep.distinct
    simp only [BZ2_bzWriteOpen.objects, blocks, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, List.nodup_nil, not_or, and_true, not_false_eq_true] at dist
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm | hm | hm
    · omega
    · omega
    all_goals rw [hm]; assumption
  refine ⟨L, w, e, rep, ⟨by rw [vb]; exact quiet, runs_open ho rep.strm, fun o hx x => ?_,
    kg, o', hg, ho', sh.live.trans alive, by rw [bytes]; exact size, by rw [bytes]; exact table,
    fun hb => absurd (new kg hb) (by omega)⟩, ?_⟩
  · rw [hftab.byte hx x]
    exact fun h => nomatch h
  · have put {b k : Nat} {q : Mem} (hq : ok q k = true) (M : Made m' b (place q k) k) :
        Placed b m' := by
      obtain ⟨x, h1, -, h2, h3⟩ := M
      obtain ⟨ad, h4, h5, h6⟩ := valid _ _ hq
      exact ⟨x, ad, h1, h2.trans h4, h5, by rw [h3]; exact h6⟩
    rcases hstream with hn | hn <;> rw [hn]
    · exact put k1 M0
    · exact put k2 M1

end

end Bzip2.Bridge.Fn.BZ2_bzWrite
