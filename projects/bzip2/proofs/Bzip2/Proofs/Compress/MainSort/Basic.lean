import Batteries.Tactic.OpenPrivate
import Bzip2.Oracle.Compress.MainSort
import Bzip2.Proofs.Bwt.Prefixes
import Bzip2.Proofs.Compress.MainSort.Model

/-!
# The main sort: what the parts are proved to do

The oracle's main sort (`MainSort.sort?`, a port of `mainSort`, `blocksort.c:751-1011`) sorts the
rotations of a block of 10000 bytes or more by their first two bytes (a radix sort), then bucket
by bucket: it sorts the buckets of rotations that begin with the same two bytes `[ss, j]` with a
three-way quicksort and a Shell sort (`blocksort.c:484-717`), and makes the order of the rotations
that begin with `[ss, ss]`, and of the buckets `[t, ss]`, by scanning the sorted big bucket `ss`
(`blocksort.c:918-935`). This module has the notions the proofs of the parts share and, as
`Prop`s, what each part is to be proved to do, each in a module of its own: `GtSound` is
`MainSort.Gt.gt_sound`, `RadixSpec` is `MainSort.Radix.radix_spec`, `OrderSpec` is
`MainSort.Order.order_spec`, `Step3Spec` is `MainSort.Quadrant.step3_spec`, `ScanSpec` is
`MainSort.ListScan.scan_spec`, `Step2Spec` is `MainSort.Step2.step2_spec`, `SimpleSortSpec`
is `MainSort.Shell.simpleSort_spec` and `QuickSortSpec` is `MainSort.Quick.quickSort_spec`.
`MainSort.Sort.mainSortSorts_of_parts` puts the parts together: from `QuickSortSpec` and
`Step2Spec` the main sort sorts the rotations (`Exact.MainSortSorts`).

* `byte`, `rot`, `key2`: the byte at a place read cyclically, the rotation that starts at a place
  (the first `w.size` bytes from there, as numbers: what the specification orders), and its
  bucket, the first two bytes as `byte * 256 + byte`.
* `SortedIn w p a b`: the rotations the places `a ≤ r < b` of `p` hold are in order.
* `Ext w block`, `QuadOk w quadrant`: what the sort's working copies of the block (with its
  first 34 bytes after the end, `blocksort.c:795-796`) and of the quadrant values
  (`blocksort.c:957-985`) must be for the comparison `gt` (`mainGtU`, `blocksort.c:347-469`) to be
  right: the quadrant values of two places with the same byte, if different, order the rotations
  that start there.
* `Agree w p a b d`: the rotations at the places `a ≤ r < b` agree on the first `d` bytes, the
  precondition of sorting them from the depth `d` (`blocksort.c:484`, `blocksort.c:620`).
* `Counts w count`, `KeySorted w p`: what the radix pass leaves, the first place of each
  two-byte bucket and the rotation map listing every start once in the order of the buckets.
* `OrderPerm order`: the order of the big buckets lists each byte once.
* `GtSound`, `SimpleSortSpec`, `QuickSortSpec`, `RadixSpec`, `OrderSpec`, `Step2Spec`,
  `Step3Spec`: the parts. `GtSound` says that `gt` (a comparison of the rotations that starts
  `d` bytes in) is right whatever its work budget, `SimpleSortSpec` and `QuickSortSpec` that
  sorting a range of equal-prefix rotations leaves them in order if the budget is not used up,
  and leaves the other places alone in any case; `Step2Spec` that the scan of a big bucket
  orders the bucket and the small buckets `[t, ss]` of the bucket's second byte, and
  `Step3Spec` that the quadrant values it then sets keep `QuadOk`.
-/

namespace Bzip2.Proofs.Compress.MainSort.Basic

open Bzip2.Proofs.Bwt.Prefixes
open private gt simpleSort quickSort from Bzip2.Oracle.Compress.MainSort

/-- The byte of the block at `x`, read cyclically, as a number. -/
def byte (w : ByteArray) (x : Nat) : Nat := (w.get! (x % w.size)).toNat

/-- The rotation of the block that starts at `x`, as numbers: the `w.size` bytes from `x` on,
read cyclically. -/
def rot (w : ByteArray) (x : Nat) : List Nat := pre w w.size x

/-- The two-byte bucket of the rotation at `x`: its first two bytes as `byte * 256 + byte`
(`blocksort.c:772-792`). -/
def key2 (w : ByteArray) (x : Nat) : Nat := byte w x * 256 + byte w (x + 1)

/-- The places `a ≤ r < b` of `p` hold rotations in order. -/
def SortedIn (w : ByteArray) (p : Array Nat) (a b : Nat) : Prop :=
  ∀ r s, a ≤ r → r ≤ s → s < b → rot w p[r]! ≤ rot w p[s]!

/-- `block` is the block `w` with its first 34 bytes copied after the end, which the sort
reads (`blocksort.c:795-796`). -/
def Ext (w block : ByteArray) : Prop :=
  block.size = w.size + 34 ∧ ∀ i, i < w.size + 34 → block.get! i = w.get! (i % w.size)

/-- The quadrant values `q` are what `gt` may rely on (`blocksort.c:957-985`): there is one for
each of the `w.size + 34` places, the 34 after the end are copies of the first 34
(`blocksort.c:797`, `blocksort.c:1000-1001`), and of two places of the block with the same byte,
the one with the smaller quadrant value starts the smaller rotation. -/
def QuadOk (w : ByteArray) (q : Array Nat) : Prop :=
  q.size = w.size + 34 ∧ (∀ a, a < 34 → q[a + w.size]! = q[a]!) ∧
    ∀ u v, u < w.size → v < w.size → byte w u = byte w v → q[u]! < q[v]! → rot w u ≤ rot w v

/-- The entries of `p` at the places `a ≤ r < b` are starts of rotations, and the rotations
agree on the first `d` bytes. -/
def Agree (w : ByteArray) (p : Array Nat) (a b d : Nat) : Prop :=
  (∀ r, a ≤ r → r < b → p[r]! < w.size) ∧
    ∀ r s, a ≤ r → r < b → a ≤ s → s < b → pre w d p[r]! = pre w d p[s]!

/-- `count` is the table the radix pass leaves: `count[b]`, for `b ≤ 65536`, is the number of
rotations in a bucket below `b`, which is the first place of the bucket `b`
(`blocksort.c:833`). -/
def Counts (w : ByteArray) (count : Array Nat) : Prop :=
  count.size = 65537 ∧
    ∀ b, b ≤ 65536 → count[b]! = (List.range w.size).countP fun x => decide (key2 w x < b)

/-- `p` lists every start of a rotation once, in the order of their two-byte buckets. -/
def KeySorted (w : ByteArray) (p : Array Nat) : Prop :=
  p.size = w.size ∧ p.toList.Perm (List.range w.size) ∧
    ∀ r s, r ≤ s → s < w.size → key2 w p[r]! ≤ key2 w p[s]!

/-- The order of the big buckets lists every byte once. -/
def OrderPerm (order : Array Nat) : Prop :=
  order.size = 256 ∧ order.toList.Perm (List.range 256)

/-- `gt`, which compares the rotations that start at `x + d` and `y + d` (`mainGtU`,
`blocksort.c:347-469`), is right for the rotations at `x` and `y` if they agree on the first
`d ≤ 15` bytes and the quadrant values are `QuadOk`: it says "greater" only if the rotation
at `x` is not below the one at `y`, "not greater" only if it is not above, and it only ever
lowers the budget. -/
def GtSound : Prop :=
  ∀ (w block : ByteArray) (quadrant : Array Nat) (x y d : Nat) (budget : Int),
    10000 ≤ w.size → Ext w block → QuadOk w quadrant → x < w.size → y < w.size → d ≤ 15 →
    pre w d x = pre w d y →
    ((gt block quadrant w.size (x + d) (y + d) budget).1 = true → rot w y ≤ rot w x) ∧
      ((gt block quadrant w.size (x + d) (y + d) budget).1 = false → rot w x ≤ rot w y) ∧
      (gt block quadrant w.size (x + d) (y + d) budget).2 ≤ budget

/-- `mainSimpleSort` (`blocksort.c:484-555`) on the places `lo ≤ r ≤ hi`, from the depth `d`:
it rearranges those places only, and if the budget is not used up they are in order. The
rotation map has at most 900000 places, which keeps the gap `incs[hp]` it picks
(`blocksort.c:500-502`, `blocksort.c:479-482`) inside the table of 14. -/
def SimpleSortSpec : Prop :=
  ∀ (w block : ByteArray) (quadrant p : Array Nat) (lo hi d : Nat) (budget : Int),
    10000 ≤ w.size → Ext w block → QuadOk w quadrant → d ≤ 15 → lo ≤ hi → hi < p.size →
    p.size ≤ 900000 → Agree w p lo (hi + 1) d →
    let r := simpleSort p block quadrant w.size lo hi d budget
    r.1.size = p.size ∧ r.1.Perm p ∧ (∀ x, (x < lo ∨ hi < x) → r.1[x]! = p[x]!) ∧
      r.2 ≤ budget ∧ (0 ≤ r.2 → SortedIn w r.1 lo (hi + 1))

/-- `mainQSort3` (`blocksort.c:620-717`) on the places `lo ≤ r ≤ hi`, from the depth `d`: it
rearranges those places only, and if the budget is not used up they are in order. -/
def QuickSortSpec : Prop :=
  ∀ (w block : ByteArray) (quadrant p : Array Nat) (lo hi d : Nat) (budget : Int),
    10000 ≤ w.size → Ext w block → QuadOk w quadrant → d ≤ 15 → lo ≤ hi → hi < p.size →
    p.size ≤ 900000 → Agree w p lo (hi + 1) d →
    let r := quickSort p block quadrant w.size lo hi d budget
    r.1.size = p.size ∧ r.1.Perm p ∧ (∀ x, (x < lo ∨ hi < x) → r.1[x]! = p[x]!) ∧
      r.2 ≤ budget ∧ (0 ≤ r.2 → SortedIn w r.1 lo (hi + 1))

/-- The radix pass leaves `Counts` and `KeySorted` (`blocksort.c:769-830`), for every nonempty
block. -/
def RadixSpec : Prop :=
  ∀ w : ByteArray, 0 < w.size →
    Counts w (Model.counts w) ∧ KeySorted w (Model.radixed w)

/-- The order of the big buckets (`blocksort.c:837-860`) lists every byte once, whatever the
counts are: a Shell sort only rearranges. -/
def OrderSpec : Prop :=
  ∀ count : Array Nat, OrderPerm (Model.runOrder count)

/-- Step 2 for the big bucket `ss` (`blocksort.c:918-935`), for a nonempty block. Before it the
rotation map is `KeySorted`, the big buckets that are done are in order, and the small buckets
`[ss, j]`, `j ≠ ss`, are in order; the big bucket `ss` is not done. Afterwards the rotation map is
`KeySorted`, the big bucket `ss` and every small bucket `[c, ss]` are in order, and the places
outside the small buckets `[c, ss]` of the big buckets not done are as they were. -/
def Step2Spec : Prop :=
  ∀ (w : ByteArray) (count p : Array Nat) (bigDone : Array Bool) (ss : Nat), 0 < w.size →
    Counts w count → KeySorted w p → ss < 256 → bigDone.size = 256 → bigDone[ss]! = false →
    (∀ c, c < 256 → bigDone[c]! = true → SortedIn w p count[c * 256]! count[(c + 1) * 256]!) →
    (∀ j, j < 256 → j ≠ ss → SortedIn w p count[ss * 256 + j]! count[ss * 256 + j + 1]!) →
    let p' := Model.step2 w w.size count bigDone ss p
    KeySorted w p' ∧ SortedIn w p' count[ss * 256]! count[(ss + 1) * 256]! ∧
      (∀ c, c < 256 → SortedIn w p' count[c * 256 + ss]! count[c * 256 + ss + 1]!) ∧
      ∀ r, r < w.size →
        (∀ c, c < 256 → bigDone[c]! = false →
          ¬ (count[c * 256 + ss]! ≤ r ∧ r < count[c * 256 + ss + 1]!)) → p'[r]! = p[r]!

/-- Step 3 for the big bucket `ss` (`blocksort.c:987-1004`) keeps the quadrant values `QuadOk`,
if the big bucket is in order. -/
def Step3Spec : Prop :=
  ∀ (w : ByteArray) (count p quadrant : Array Nat) (ss : Nat),
    10000 ≤ w.size → Counts w count → KeySorted w p → ss < 256 → QuadOk w quadrant →
    SortedIn w p count[ss * 256]! count[(ss + 1) * 256]! →
    QuadOk w (Model.step3 count p quadrant w.size ss)

/-! ### The scan of a big bucket, as lists

`Model.fwdScan` and `Model.bwdScan` (`blocksort.c:923-934`) read the places of a big bucket in
turn, and write the rotation before the one read to the next free place of its small bucket
`[c, ss]`; for `c = ss` that is a place of the bucket being read, which the scan reaches later. The
lists below say this without arrays: `stream` is what the places read hold, the rotations that were
there followed by the ones the scan wrote there, `out c` what was written to the bucket `[c, ss]`
for `c ≠ ss`, and `t` how many places were read. `pred` is the rotation before (`(a + n - 1) % n`),
`col a` the byte of `pred a` (the `c1` of C), `done c` says the big bucket of `c` is done and not
written to, and `ss` is the bucket being scanned. -/

/-- The state of a scan: what the places read hold, what was written to each small bucket
`[c, ss]`, and how many places were read. -/
structure ScanState where
  /-- The places of the big bucket, in the order they are read. -/
  stream : List Nat
  /-- What was written to the small bucket `[c, ss]`, for `c ≠ ss`, in the order written. -/
  out : Nat → List Nat
  /-- How many places of `stream` were read. -/
  t : Nat

/-- One step of a scan (`blocksort.c:923-928`): read the entry at `stream[t]`; if the big bucket
of `col` of it is done, nothing is written; if `col` of it is `ss`, the rotation before it is
appended to the stream; else it is appended to the out list of `col`. -/
inductive ScanStep (pred col : Nat → Nat) (done : Nat → Bool) (ss : Nat) :
    ScanState → ScanState → Prop
  /-- the big bucket of the byte is done -/
  | skip (S : List Nat) (o : Nat → List Nat) (t : Nat) (ht : t < S.length)
      (hd : done (col S[t]!) = true) : ScanStep pred col done ss ⟨S, o, t⟩ ⟨S, o, t + 1⟩
  /-- the rotation before goes to the small bucket `[ss, ss]`, which is part of the stream -/
  | self (S : List Nat) (o : Nat → List Nat) (t : Nat) (ht : t < S.length)
      (hd : done (col S[t]!) = false) (hc : col S[t]! = ss) :
      ScanStep pred col done ss ⟨S, o, t⟩ ⟨S ++ [pred S[t]!], o, t + 1⟩
  /-- the rotation before goes to the small bucket `[c, ss]`, `c ≠ ss` -/
  | other (S : List Nat) (o : Nat → List Nat) (t : Nat) (ht : t < S.length)
      (hd : done (col S[t]!) = false) (hc : col S[t]! ≠ ss) :
      ScanStep pred col done ss ⟨S, o, t⟩
        ⟨S, Function.update o (col S[t]!) (o (col S[t]!) ++ [pred S[t]!]), t + 1⟩

/-- What is proved of every state a scan reaches from the entries `L0` that were in the stream
at the start, when `R` is a total preorder and the scan is monotone: `R a b` and the same byte
before them give `R (pred a) (pred b)`, and `R l (pred a)` for the entries `l` of `L0` and the
entries `a` whose `pred a` goes to the stream. The stream and every out list are in order `R`;
the stream is `L0` followed by `pred` of the entries of `stream.take t` that were put in the stream,
and an out list is the `pred` of the entries read that were put in it; the stream has no entry
twice; and every property that `L0` has and `pred` keeps for the entries that go to the stream is
had by the whole stream. -/
def ScanSpec : Prop :=
  ∀ (pred col : Nat → Nat) (done : Nat → Bool) (ss : Nat) (R : Nat → Nat → Prop)
    (Elem : Nat → Prop) (L0 : List Nat),
    (∀ a b c, R a b → R b c → R a c) → (∀ a b, R a b ∨ R b a) →
    (∀ a b, Elem a → Elem b → R a b → col a = col b → R (pred a) (pred b)) →
    (∀ a, Elem a → col a = ss → Elem (pred a)) → (∀ l ∈ L0, Elem l) →
    L0.Pairwise R → (∀ l ∈ L0, ∀ a, Elem a → col a = ss → R l (pred a)) →
    L0.Nodup → (∀ a b, Elem a → Elem b → pred a = pred b → a = b) →
    (∀ l ∈ L0, ∀ a, Elem a → col a = ss → pred a ≠ l) →
    ∀ st, Relation.ReflTransGen (ScanStep pred col done ss) ⟨L0, fun _ => [], 0⟩ st →
      st.t ≤ st.stream.length ∧ st.stream.Pairwise R ∧ (∀ a ∈ st.stream, Elem a) ∧
      st.stream.Nodup ∧
      st.stream = L0 ++ (st.stream.take st.t).filterMap
        (fun a => if done (col a) = false ∧ col a = ss then some (pred a) else none) ∧
      (∀ c, c ≠ ss → st.out c = (st.stream.take st.t).filterMap
        (fun a => if done (col a) = false ∧ col a = c then some (pred a) else none)) ∧
      (∀ c, (st.out c).Pairwise R) ∧
      ∀ P : Nat → Prop, (∀ l ∈ L0, P l) → (∀ a, Elem a → P a → col a = ss → P (pred a)) →
        ∀ a ∈ st.stream, P a

end Bzip2.Proofs.Compress.MainSort.Basic
