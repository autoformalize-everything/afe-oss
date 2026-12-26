import fn.BZ2_bzDecompressInit.Memory
import fn.BZ2_compressBlock.State
import fn.init_RL.Spec
import fn.prepare_new_block.Spec

/-!
# Reading fields back after the initializer's stores

`BZ2_bzDecompressInit.Memory` has the stream's and state's field stores (`write`) and pointer reads
(`readPtr`). The compressor's representation (`BZ2_compressBlock.Rep`) also speaks of the integer
fields, as bytes. `field` is a field's bytes, and this module reads them back after a store at
another address, at the same one, and after `init_RL` and `prepare_new_block`, whose memories
their contracts give as whole objects.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzCompressInit

open Bzip2.Bridge
open BZ2_bzDecompressInit (Address Region readPtr write)

/-- The bytes of an `n`-byte field of the structure at `a`. -/
def field (m : Mem) (a : Address) (i n : Nat) : Option (List Byte) :=
  m[a.block]?.map fun o => readBytes o.bytes (a.offset + i) n

/-- Two address ranges that share no byte. -/
def Separate (a : Address) (n : Nat) (b : Address) (k : Nat) : Prop :=
  a.block ≠ b.block ∨ a.offset + n ≤ b.offset ∨ b.offset + k ≤ a.offset

theorem decodePtr_eq {bs : List Byte} {p : Ptr} (h : decodePtr bs = some p) : bs = encodePtr p := by
  unfold decodePtr at h
  split at h
  · split at h
    · rename_i he
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
      cases h
      rfl
    · cases h
  · cases h

theorem readPtr_field {m : Mem} {a : Address} {i : Nat} {p : Ptr} :
    readPtr m a i = some p ↔ field m a i 8 = some (encodePtr p) := by
  unfold readPtr field
  cases m[a.block]? with
  | none => simp
  | some o =>
    simp only [Option.bind_some, Option.map_some, Option.some.injEq]
    exact ⟨decodePtr_eq, fun h => by rw [h, bsW.decodePtr_encodePtr]⟩

theorem get?_write_same {m : Mem} {a : Address} {o : Obj} (h : m[a.block]? = some o)
    (i : Nat) (bs : List Byte) :
    (write m a i bs)[a.block]? = some { o with bytes := writeBytes o.bytes (a.offset + i) bs } := by
  simp [write, Array.getElem?_modify, h]

theorem get?_write_ne {m : Mem} {a : Address} {b : Nat} (h : a.block ≠ b)
    (i : Nat) (bs : List Byte) : (write m a i bs)[b]? = m[b]? := by
  simp [write, Array.getElem?_modify, h]

/-- A store changes no field outside its range, in the same structure or another. -/
theorem field_write_other {m : Mem} {a b : Address} {n i j k : Nat} {bs : List Byte}
    (h : Region m a n) (hi : i + k ≤ n)
    (hd : b.block ≠ a.block ∨ b.offset + j + bs.length ≤ a.offset + i ∨
      a.offset + i + k ≤ b.offset + j) :
    field (write m b j bs) a i k = field m a i k := by
  obtain ⟨_, o, ho, _, _, hs⟩ := h
  by_cases hb : b.block = a.block
  · have hw := get?_write_same (a := b) (hb ▸ ho) j bs
    rw [hb] at hw
    simp only [field, hw, ho, Option.map_some, Option.some.injEq]
    apply bsW.readBytes_congr _ _ _ _ (by rw [bsW.writeBytes_size]; omega) (by omega)
    intro x hx
    rw [bsW.writeBytes_get! _ _ _ _ (by omega), ite_neg (by omega)]
  · simp only [field, get?_write_ne hb]

theorem field_write_same {m : Mem} {a : Address} {n i : Nat} {bs : List Byte}
    (h : Region m a n) (hi : i + bs.length ≤ n) :
    field (write m a i bs) a i bs.length = some bs := by
  obtain ⟨_, o, ho, _, _, hs⟩ := h
  simp only [field, get?_write_same ho, Option.map_some, Option.some.injEq]
  rw [bsW.readBytes_eq _ _ _ (by rw [bsW.writeBytes_size]; omega)]
  apply List.ext_getElem (by simp)
  intro x hx hx'
  simp only [List.getElem_map, List.getElem_range]
  rw [bsW.writeBytes_get! _ _ _ _ (by omega), ite_pos (by omega),
    Nat.add_sub_cancel_left, getElem!_pos bs x hx']

theorem field_write_int {m : Mem} {a : Address} {n i : Nat} (h : Region m a n) (hi : i + 4 ≤ n)
    (v : BitVec 32) : field (write m a i (encode 32 v)) a i 4 = some (encode 32 v) := by
  simpa only [bsW.encode32_length] using
    field_write_same (bs := encode 32 v) h (by rw [bsW.encode32_length]; exact hi)

theorem encodePtr_length (p : Ptr) : (encodePtr p).length = 8 := by simp [encodePtr]

theorem field_write_ptr {m : Mem} {a : Address} {n i : Nat} (h : Region m a n) (hi : i + 8 ≤ n)
    (p : Ptr) : field (write m a i (encodePtr p)) a i 8 = some (encodePtr p) := by
  simpa only [encodePtr_length] using
    field_write_same (bs := encodePtr p) h (by rw [encodePtr_length]; exact hi)

theorem readPtr_write_apart {m : Mem} {a b : Address} {n i j : Nat} {bs : List Byte} {p : Ptr}
    (h : Region m a n) (hi : i + 8 ≤ n)
    (hd : b.block ≠ a.block ∨ b.offset + j + bs.length ≤ a.offset + i ∨
      a.offset + i + 8 ≤ b.offset + j)
    (hp : readPtr m a i = some p) : readPtr (write m b j bs) a i = some p := by
  rw [readPtr_field] at hp ⊢
  rw [field_write_other h hi hd, hp]

/-- The memory `init_RL`'s contract gives is two field stores. -/
theorem init_RL_after {m : Mem} {d : Address} {o : Obj} (h : m[d.block]? = some o) :
    init_RL.after m d.block d.offset o =
      write (write m d 92 (encode 32 (256 : BitVec 32))) d 96 (encode 32 (0 : BitVec 32)) := by
  have hl := bsW.lt_size_of_get? h
  have ho : m[d.block] = o := by simpa [hl] using h
  apply Array.ext
  · simp [init_RL.after, write]
  · intro i h1 h2
    simp only [init_RL.after, write, Array.set!, Array.getElem_modify,
      Array.getElem_setIfInBounds (show i < m.size by simpa [write] using h2)]
    by_cases hi : d.block = i
    · subst hi
      simp [ho, init_RL.newBytes]
    · simp [hi]

end Bzip2.Bridge.Fn.BZ2_bzCompressInit
