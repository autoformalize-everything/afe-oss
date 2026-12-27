import fn.BZ2_bzBuffToBuffDecompress.InitialHandle
import fn.BZ2_bzBuffToBuffDecompress.Input
import fn.BZ2_bzDecompress.HeapArrays

/-!
# The memory at the wrapper's decompression call

`callMem` is the memory in which `BZ2_bzDecompress` is called (`bzlib.c:1330`): the caller's
objects, then the function's own `bz_stream` (object `m.size`), then the `DState` that
`BZ2_bzDecompressInit` allocated (object `m.size + 1`). `callMem_reached` says so, and that the
stack has 16 bytes left, and that `malloc`'s contract still applies.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_decompress (Frame Reg At Disj putList_keep initWrites enc32_length
  encodePtr_length)
open Bzip2.Bridge.Fn.BZ2_bzDecompressInit (Address Allocation)

/-- The outcome of the allocation of the `DState` (`bzlib.c:508`), at address `x`. -/
def stateAllocation (E : Env) (m : Mem) (x : Nat) : Allocation :=
  allocation (callbacks.installed (cleared (m.push (stream E m)) ⟨m.size, 0⟩) ⟨m.size, 0⟩)
    64144 x {}

/-- The memory that `BZ2_bzDecompressInit` leaves (`bzlib.c:1322`). -/
def initMem (E : Env) (m : Mem) (x : Nat) (v : BitVec 32) (small : Bool) : Mem :=
  BZ2_bzDecompressInit.resultMemory (stateAllocation E m x) ⟨m.size, 0⟩ v
    (some (BZ2_bzDecompressInit.initialState small))

/-- The memory of the decompression call (`bzlib.c:1330`). -/
def callMem (E : Env) (m : Mem) (x : Nat) (v : BitVec 32) (small : Bool) (dest source : Ptr)
    (sourceLen room : BitVec 32) : Mem :=
  windows (initMem E m x v small) ⟨m.size, 0⟩ dest source sourceLen room

theorem installed_size (E : Env) (m : Mem) :
    (callbacks.installed (cleared (m.push (stream E m)) ⟨m.size, 0⟩) ⟨m.size, 0⟩).size =
      m.size + 1 := by
  simp [callbacks, BZ2_bzDecompressInit.Callbacks.installed,
    BZ2_bzDecompressInit.Callbacks.withAlloc, BZ2_bzDecompressInit.write, cleared]

theorem stateAllocation_target (E : Env) (m : Mem) (x : Nat) :
    (stateAllocation E m x).target = some ⟨m.size + 1, 0⟩ := by
  simp only [stateAllocation, allocation, installed_size]

/-- The initializer's writes are stores into the objects there are. -/
theorem initialized_frame (m : Mem) (s d : Address) (v : BitVec 32) (small : Bool) :
    Frame (fun _ _ => True) m
      (BZ2_bzDecompressInit.initialized m s d v (BZ2_bzDecompressInit.initialState small)) := by
  rw [BZ2_decompress.initialized_eq]
  generalize BZ2_decompress.initWrites s d v small = l
  induction l generalizing m with
  | nil => exact Frame.refl _ m
  | cons p l ih =>
    exact ((BZ2_decompress.frame_put m p.1 p.2.1 p.2.2).mono fun _ _ _ => trivial).trans (ih _)

/-- The three null callbacks are stores (`bzlib.c:1319-1321`). -/
theorem cleared_frame (m : Mem) (s : Address) : Frame (fun _ _ => True) m (cleared m s) := by
  unfold cleared
  exact ((write_frame m s 56 _).trans (write_frame _ s 64 _)).trans (write_frame _ s 72 _)

/-- So is the initializer's choice of callbacks (`bzlib.c:505-506`). -/
theorem installed_frame (m : Mem) (s : Address) :
    Frame (fun _ _ => True) m (callbacks.installed m s) :=
  (write_frame m s 56 _).trans (write_frame _ s 64 _)

/-- What the function has made of the caller's memory `m` by its decompression call. -/
structure Reached (E : Env) (m mc : Mem) : Prop where
  size : mc.size = m.size + 2
  caller : ∀ b, b < m.size → mc[b]? = m[b]?
  stream : ∃ obj, mc[m.size]? = some obj ∧ obj.kind = .stack
  state : BZ2_bzDecompress.HeapObject mc (m.size + 1) 0 64144
  room : StackRoom E mc 16
  later : Later m mc

/-- **The memory at the call**, for any windows. -/
theorem callMem_reached (E : Env) (m : Mem) (hs : StackRoom E m 112) (x : Nat) (v : BitVec 32)
    (small : Bool) (dest source : Ptr) (sourceLen room : BitVec 32) :
    Reached E m (callMem E m x v small dest source sourceLen room) := by
  let s : Address := ⟨m.size, 0⟩
  let m1 := m.push (stream E m)
  let m2 := callbacks.installed (cleared m1 s) s
  let m3 := m2.push (block 64144 x)
  have F1 : Frame (fun _ _ => True) m1 m2 := (cleared_frame m1 s).trans (installed_frame _ s)
  have F2 : Frame (fun _ _ => True) m3 (callMem E m x v small dest source sourceLen room) := by
    have e : initMem E m x v small =
        BZ2_bzDecompressInit.initialized m3 s ⟨m.size + 1, 0⟩ v
          (BZ2_bzDecompressInit.initialState small) := by
      unfold initMem BZ2_bzDecompressInit.resultMemory
      rw [stateAllocation_target]
      rfl
    unfold callMem
    rw [e]
    exact (initialized_frame m3 s _ v small).trans
      ((windows_frame _ s dest source sourceLen room).mono fun _ _ _ => trivial)
  have z1 : m1.size = m.size + 1 := Array.size_push ..
  have z2 : m2.size = m.size + 1 := F1.size.trans z1
  have z3 : m3.size = m.size + 2 := by simp only [m3, Array.size_push, z2]
  have later1 : Later m m1 :=
    (Later.refl m).push (stream E m) (by omega) (by simp [stream, maxBlock])
  have later3 : Later m m3 :=
    (later1.frame F1).push (block 64144 x) (by omega) (by simp [block, maxBlock])
  have room1 : StackRoom E m1 16 := by
    unfold StackRoom at hs ⊢
    rw [Mem.stackUse_push_stack m (stream E m) rfl rfl]
    have : Mem.reserve (stream E m).bytes.size = 96 := by simp [stream, Mem.reserve]
    omega
  have same3 : Mem.Same m2 m3 := by
    refine ⟨by omega, fun b => ?_⟩
    rw [Mem.stackSize_push]
    split
    · rename_i e
      rw [ite_eq_right (by simp [block]), e, Mem.stackSize_of_ge (le_refl _)]
    · rfl
  refine
    { size := F2.size.trans z3
      caller := fun b hb => windows_get_caller E m b x {} v _ dest source sourceLen room hb
      stream := ?_
      state := ?_
      room := F2.stackRoom ((F1.stackRoom room1).of_same same3)
      later := later3.frame F2 }
  · have h1 : m1[m.size]? = some (stream E m) := Array.getElem?_push_size
    obtain ⟨o2, h2, _, _, k2, _⟩ := F1.obj _ _ h1
    have h3 : m3[m.size]? = some o2 := by
      simp only [m3]
      rw [Array.getElem?_push, ite_eq_right (by omega), h2]
    obtain ⟨o4, h4, _, _, k4, _⟩ := F2.obj _ _ h3
    exact ⟨o4, h4, (k4.trans k2).trans rfl⟩
  · have h3 : m3[m.size + 1]? = some (block 64144 x) := by
      simp only [m3]
      rw [← z2]
      exact Array.getElem?_push_size
    obtain ⟨o4, h4, l4, w4, k4, s4, _⟩ := F2.obj _ _ h3
    exact ⟨rfl, o4, h4, l4.trans rfl, w4.trans rfl, k4.trans rfl,
      by rw [s4]; simp [block]⟩

theorem initMem_eq (E : Env) (m : Mem) (x : Nat) (v : BitVec 32) (small : Bool) :
    initMem E m x v small =
      BZ2_bzDecompressInit.initialized (stateAllocation E m x).memory ⟨m.size, 0⟩ ⟨m.size + 1, 0⟩ v
        (BZ2_bzDecompressInit.initialState small) := by
  unfold initMem BZ2_bzDecompressInit.resultMemory
  rw [stateAllocation_target]

/-- The stream, in the memory that the initializer leaves. -/
theorem initMem_region (E : Env) (m : Mem) (x : Nat) (v : BitVec 32) (small : Bool)
    (hr : (stateAllocation E m x).Room ⟨m.size, 0⟩) :
    BZ2_bzDecompressInit.Region (initMem E m x v small) ⟨m.size, 0⟩ 80 := by
  obtain ⟨al, o, h⟩ := (hr _ (stateAllocation_target E m x)).1
  rw [initMem_eq]
  exact ⟨al, (initialized_frame _ _ _ v small).reg ⟨o, h⟩⟩

/-- The four windows of the call, in the stream (`bzlib.c:1325-1328`). -/
theorem windows_at {m : Mem} {s : Address} (h : Reg m s.block s.offset 80) (dest source : Ptr)
    (sourceLen room : BitVec 32) :
    let mc := windows m s dest source sourceLen room
    At mc s.block s.offset (encodePtr source) ∧ At mc s.block (s.offset + 24) (encodePtr dest) ∧
      At mc s.block (s.offset + 8) (encode 32 sourceLen) ∧
      At mc s.block (s.offset + 32) (encode 32 room) := by
  have put : ∀ (m' : Mem) (i : Nat) (bs : List Byte), Reg m' s.block s.offset 80 →
      i + bs.length ≤ 80 → At (BZ2_bzDecompressInit.write m' s i bs) s.block (s.offset + i) bs :=
    fun m' i bs hr hi => by
      rw [BZ2_decompress.write_eq_putBytes]
      exact BZ2_decompress.at_put (hr.sub (n' := bs.length) (by omega) (by omega)) (le_refl _)
  have keep : ∀ (m' : Mem) (i j : Nat) (bs cs : List Byte), At m' s.block (s.offset + j) cs →
      i + bs.length ≤ j ∨ j + cs.length ≤ i →
      At (BZ2_bzDecompressInit.write m' s i bs) s.block (s.offset + j) cs :=
    fun m' i j bs cs ha hd => by
      rw [BZ2_decompress.write_eq_putBytes]
      refine (BZ2_decompress.frame_put m' s.block (s.offset + i) bs).at_ ha fun k k1 k2 c => ?_
      have := c.2
      omega
  have reg : ∀ (m' : Mem) (i : Nat) (bs : List Byte), Reg m' s.block s.offset 80 →
      Reg (BZ2_bzDecompressInit.write m' s i bs) s.block s.offset 80 :=
    fun m' i bs hr => (write_frame m' s i bs).reg hr
  have h1 := reg m 0 (encodePtr source) h
  have h2 := reg _ 24 (encodePtr dest) h1
  have h3 := reg _ 8 (encode 32 sourceLen) h2
  have a1 := put m 0 (encodePtr source) h (by rw [encodePtr_length]; omega)
  have a2 := put _ 24 (encodePtr dest) h1 (by rw [encodePtr_length]; omega)
  have a3 := put _ 8 (encode 32 sourceLen) h2 (by rw [enc32_length]; omega)
  have a4 := put _ 32 (encode 32 room) h3 (by rw [enc32_length]; omega)
  have l := encodePtr_length
  have n := fun v : BitVec 32 => enc32_length v
  refine ⟨?_, ?_, ?_, a4⟩
  · exact keep _ 32 0 _ _ (keep _ 8 0 _ _ (keep _ 24 0 _ _ a1 (Or.inr (by rw [l]; omega)))
      (Or.inr (by rw [l]))) (Or.inr (by rw [l]; omega))
  · exact keep _ 32 24 _ _ (keep _ 8 24 _ _ a2 (Or.inl (by rw [n]; omega)))
      (Or.inr (by rw [l]))
  · exact keep _ 32 8 _ _ a3 (Or.inr (by rw [n]; omega))

/-- `bzfree` is the last callback that the initializer installs (`bzlib.c:506`). -/
theorem installed_free {m : Mem} {b : Nat} (h : Reg m b 0 80) :
    At (callbacks.installed m ⟨b, 0⟩) b 64 (encodePtr (.fn "default_bzfree")) := by
  show At (BZ2_bzDecompressInit.write (BZ2_bzDecompressInit.write m ⟨b, 0⟩ 56
    (encodePtr (.fn "default_bzalloc"))) ⟨b, 0⟩ 64 (encodePtr (.fn "default_bzfree"))) b 64 _
  have h1 := (write_frame m ⟨b, 0⟩ 56 (encodePtr (.fn "default_bzalloc"))).reg h
  rw [BZ2_decompress.write_eq_putBytes _ _ 64]
  exact BZ2_decompress.at_put (n := 8) (h1.sub (by omega) (by simp)) (by rw [encodePtr_length])

theorem at_push {m : Mem} {b o : Nat} {bs : List Byte} (x : Obj) (h : At m b o bs) :
    At (m.push x) b o bs := by
  obtain ⟨y, hy, r⟩ := h
  have := (Array.getElem?_eq_some_iff.mp hy).1
  exact ⟨y, by rw [Array.getElem?_push, ite_eq_right (by omega), hy], r⟩

/-- The stream's `bzfree` and `opaque` at the call: what `BZ2_bzDecompressInit` installed for the
null `bzfree` (`bzlib.c:506`), and the null `opaque` (`bzlib.c:1321`). -/
theorem callMem_slots (E : Env) (m : Mem) (x : Nat) (v : BitVec 32) (small : Bool)
    (dest source : Ptr) (sourceLen room : BitVec 32) :
    let mc := callMem E m x v small dest source sourceLen room
    At mc m.size 64 (encodePtr (.fn "default_bzfree")) ∧ At mc m.size 72 (encodePtr .null) := by
  let s : Address := ⟨m.size, 0⟩
  have l := encodePtr_length
  -- in the allocator's memory
  have a72 : At (stateAllocation E m x).memory m.size 72 (encodePtr .null) := by
    let L : BZ2_decompress.Layout :=
      { db := 0, d := 0, sb := m.size, s := 0, ib := 0, io := 0, inputStart := 0,
        initialNext := [], pb := 0, tb := 0, t := 0, lb := 0, l := 0,
        allocName := "default_bzalloc", context := .null, heap := fun _ _ => False,
        owns := fun _ _ _ _ _ => True }
    have := (allocation_fields E m x {} L rfl rfl rfl rfl).context
    have e : L.s + 72 = 72 := Nat.zero_add _
    rw [e] at this
    exact this
  have a64 : At (stateAllocation E m x).memory m.size 64 (encodePtr (.fn "default_bzfree")) :=
    at_push _ (installed_free (stack_stream_pre E m).region.2)
  have keep : ∀ (f : Nat) (p : Ptr), f = 64 ∨ f = 72 →
      At (stateAllocation E m x).memory m.size f (encodePtr p) →
      At (callMem E m x v small dest source sourceLen room) m.size f (encodePtr p) := by
    intro f p hf ha
    unfold callMem
    refine (windows_frame _ s dest source sourceLen room).at_ ?_ fun k k1 k2 w => ?_
    · rw [initMem_eq, BZ2_decompress.initialized_eq]
      refine putList_keep _ ha fun q c => ?_
      simp only [initWrites, List.mem_cons, List.not_mem_nil, or_false] at c
      rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl
      all_goals
        simp only [Disj, encodePtr_length, enc32_length]
        omega
    · unfold WindowWrites BZ2_decompress.Bytes at w
      simp only [s] at w
      rw [l] at k2
      omega
  exact ⟨keep 64 _ (Or.inl rfl) a64, keep 72 _ (Or.inr rfl) a72⟩

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress
