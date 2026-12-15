import Bzip2LeanMLIR.Dialect

/-!
# `BZ2_hbAssignCodes` as an `SScf` program (hand transcription: trusted)

`upstream/huffman.c:152-166`:
```c
void BZ2_hbAssignCodes ( Int32 *code, UChar *length, Int32 minLen, Int32 maxLen, Int32 alphaSize )
{  Int32 n, vec, i;
   vec = 0;
   for (n = minLen; n <= maxLen; n++) {
      for (i = 0; i < alphaSize; i++)
         if (length[i] == n) { code[i] = vec; vec++; };
      vec <<= 1; } }
```
Clang 23's IR (`ir/hb_assign_codes.O0.ll`: `-O0 -Xclang -disable-O0-optnone`, then
`opt -passes=mem2reg,instnamer,simplifycfg`) is 8 basic blocks with two loops and phis. Lean-MLIR
cannot hold that: a `Com` is one straight-line block whose operations may have regions, and its
MLIR parser reads single-block regions only. So the IR is raised by hand to structured control
flow, the shape `mlir-opt --lift-cf-to-scf` would give, keeping every instruction of the loop
bodies:

* the loops become `scf.for` with an `index` induction variable and a precomputed trip count:
  `for (n = minLen; n <= maxLen; n++)` runs `(maxLen + 1 - minLen).toNat` times from `minLen`, and
  `for (i = 0; i < alphaSize; i++)` runs `alphaSize.toNat` times from 0. This replaces
  `icmp sle`/`icmp slt` and the counters' `add nsw`; it is faithful when the counters do not
  overflow, which holds here since `maxLen < 2^31 - 1`;
* the IR's `%n.0`/`%i.0` (i32) are `arith.index_cast` of the induction variable;
* `br i1 %cmp4, label %if.then, label %for.inc` and the phi `%vec.2` become `scf.if` returning
  `vec`;
* `getelementptr inbounds i8, ptr %length, i64 %idxprom` is `ptr.add %length, %idxprom`, and
  `getelementptr inbounds i32, ptr %code, i64 %idxprom6` is `ptr.add %code, (mul %idxprom6, 4)`
  (SLLVM pointers are byte offsets and have no `inbounds`; out-of-bounds accesses are still UB at
  the load or store);
* SLLVM regions are isolated from above, so each loop carries the pointers and `n` it needs as
  extra iteration values (`forN`, `ifN`: patch `0003`).

Variables are typed de Bruijn indices; each binding's comment shows the context after it,
most recent first.
-/

namespace Bzip2LeanMLIR.HbAssignCodes

open LeanMLIR ScfFunctor

/-- The function's arguments: `code`, `length`, `minLen`, `maxLen`, `alphaSize`. -/
abbrev Γargs : Ctxt SScf.Ty := ⟨[.ptr, .ptr, SLLVM.Ty.bitvec 32, SLLVM.Ty.bitvec 32, SLLVM.Ty.bitvec 32]⟩

/-- What the loops carry. Outer: `code`, `length`, the inner trip count, `vec`. -/
abbrev outerTys : List SScf.Ty := [.ptr, .ptr, .nat, SLLVM.Ty.bitvec 32]
/-- Inner: `code`, `length`, `n` (i32), `vec`. -/
abbrev innerTys : List SScf.Ty := [.ptr, .ptr, SLLVM.Ty.bitvec 32, SLLVM.Ty.bitvec 32]
/-- Into the `if`: `code`, `%idxprom` (i64), `vec`. -/
abbrev ifTys : List SScf.Ty := [.ptr, SLLVM.Ty.bitvec 64, SLLVM.Ty.bitvec 32]

/-- `if.then`: `code[i] = vec; vec++`. Context `[code, idx, vec]`. -/
def thenBody : Com SScf ⟨ifTys⟩ .impure [SLLVM.Ty.bitvec 32] :=
  /- four = -/ Com.var (op (b (SLLVM.Op.const 64 4)) .nil) <|                         -- four code idx vec
  /- off = -/ Com.var (op (b (SLLVM.Op.mul 64)) (.cons ⟨2, rfl⟩ (.cons ⟨0, rfl⟩ .nil))) <|  -- off four code idx vec
  /- p = -/ Com.var (op (b .ptradd) (.cons ⟨2, rfl⟩ (.cons ⟨0, rfl⟩ .nil))) <|   -- p off four code idx vec
  Com.var (op (b (.store 32)) (.cons ⟨0, rfl⟩ (.cons ⟨5, rfl⟩ .nil))) <|        -- (unchanged)
  /- one = -/ Com.var (op (b (SLLVM.Op.const 32 1)) .nil) <|                          -- one p off four code idx vec
  /- inc = -/ Com.var (op (b (SLLVM.Op.add 32 ⟨true, false⟩)) (.cons ⟨6, rfl⟩ (.cons ⟨0, rfl⟩ .nil))) <|
  Com.rets (.cons ⟨0, rfl⟩ .nil)

/-- `for.inc` reached from `for.body3`: `vec` unchanged. -/
def elseBody : Com SScf ⟨ifTys⟩ .impure [SLLVM.Ty.bitvec 32] :=
  Com.rets (.cons ⟨2, rfl⟩ .nil)

/-- The inner loop's body, `for.body3` to `for.inc`. Context `[i, code, length, n, vec]`. -/
def innerBody : Com SScf ⟨.int :: innerTys⟩ .impure innerTys :=
  /- i32 = -/ Com.var (op (b (.ofIndex 32)) (.cons ⟨0, rfl⟩ .nil)) <|         -- i32 i code length n vec
  /- idx = -/ Com.var (op (b (SLLVM.Op.sext 32 64)) (.cons ⟨0, rfl⟩ .nil)) <|         -- idx i32 i code length n vec
  /- p = -/ Com.var (op (b .ptradd) (.cons ⟨4, rfl⟩ (.cons ⟨0, rfl⟩ .nil))) <|  -- p idx i32 i code length n vec
  /- l = -/ Com.var (op (b (.load 8)) (.cons ⟨0, rfl⟩ .nil)) <|               -- l p idx i32 i code length n vec
  /- conv = -/ Com.var (op (b (SLLVM.Op.zext 8 32)) (.cons ⟨0, rfl⟩ .nil)) <|         -- conv l p idx i32 i code length n vec
  /- cmp = -/ Com.var (op (b (SLLVM.Op.icmp .eq 32)) (.cons ⟨0, rfl⟩ (.cons ⟨8, rfl⟩ .nil))) <|
  -- cmp conv l p idx i32 i code length n vec
  /- c = -/ Com.var (op (b .toBool) (.cons ⟨0, rfl⟩ .nil)) <|
  -- c cmp conv l p idx i32 i code length n vec
  /- vec' = -/ Com.var (op (ifN ifTys [SLLVM.Ty.bitvec 32])
      (.cons ⟨0, rfl⟩ (.cons ⟨8, rfl⟩ (.cons ⟨5, rfl⟩ (.cons ⟨11, rfl⟩ .nil))))
      (.cons thenBody (.cons elseBody .nil))) <|
  -- vec' c cmp conv l p idx i32 i code length n vec
  Com.rets (.cons ⟨9, rfl⟩ (.cons ⟨10, rfl⟩ (.cons ⟨11, rfl⟩ (.cons ⟨0, rfl⟩ .nil))))

/-- The outer loop's body: the inner loop, then `vec <<= 1`. Context `[n, code, length, nIn, vec]`. -/
def outerBody : Com SScf ⟨.int :: outerTys⟩ .impure outerTys :=
  /- n32 = -/ Com.var (op (b (.ofIndex 32)) (.cons ⟨0, rfl⟩ .nil)) <|         -- n32 n code length nIn vec
  /- z = -/ Com.var (op (b (.constIndex 0)) .nil) <|                          -- z n32 n code length nIn vec
  /- s = -/ Com.var (op (b (.constIndex 1)) .nil) <|                          -- s z n32 n code length nIn vec
  /- r = -/ Com.var (op (forN innerTys)
      (.cons ⟨1, rfl⟩ (.cons ⟨0, rfl⟩ (.cons ⟨6, rfl⟩
        (.cons ⟨4, rfl⟩ (.cons ⟨5, rfl⟩ (.cons ⟨2, rfl⟩ (.cons ⟨7, rfl⟩ .nil)))))))
      (.cons innerBody .nil)) <|
  -- rcode rlength rn rvec s z n32 n code length nIn vec
  /- one = -/ Com.var (op (b (SLLVM.Op.const 32 1)) .nil) <|
  /- shl = -/ Com.var (op (b (SLLVM.Op.shl 32)) (.cons ⟨4, rfl⟩ (.cons ⟨0, rfl⟩ .nil))) <|
  -- shl one rcode rlength rn rvec s z n32 n code length nIn vec
  Com.rets (.cons ⟨10, rfl⟩ (.cons ⟨11, rfl⟩ (.cons ⟨12, rfl⟩ (.cons ⟨0, rfl⟩ .nil))))

/-- `BZ2_hbAssignCodes`. Context `[code, length, minLen, maxLen, alphaSize]`; returns nothing. -/
def hbAssignCodes : Com SScf Γargs .impure [] :=
  /- vec0 = -/ Com.var (op (b (SLLVM.Op.const 32 0)) .nil) <|                         -- vec0 code length minLen maxLen alphaSize
  /- lo = -/ Com.var (op (b (.toIndex 32)) (.cons ⟨3, rfl⟩ .nil)) <|          -- lo vec0 code length minLen maxLen alphaSize
  /- mx = -/ Com.var (op (b (.toIndex 32)) (.cons ⟨5, rfl⟩ .nil)) <|          -- mx lo vec0 code ...
  /- one = -/ Com.var (op (b (.constIndex 1)) .nil) <|                        -- one mx lo vec0 code ...
  /- hi = -/ Com.var (op (b .addIndex) (.cons ⟨1, rfl⟩ (.cons ⟨0, rfl⟩ .nil))) <|  -- hi one mx lo vec0 code ...
  /- nOut = -/ Com.var (op (b .tripCount) (.cons ⟨3, rfl⟩ (.cons ⟨0, rfl⟩ .nil))) <|
  -- nOut hi one mx lo vec0 code length minLen maxLen alphaSize
  /- a = -/ Com.var (op (b (.toIndex 32)) (.cons ⟨10, rfl⟩ .nil)) <|
  /- z = -/ Com.var (op (b (.constIndex 0)) .nil) <|
  /- nIn = -/ Com.var (op (b .tripCount) (.cons ⟨0, rfl⟩ (.cons ⟨1, rfl⟩ .nil))) <|
  -- nIn z a nOut hi one mx lo vec0 code length minLen maxLen alphaSize
  /- r = -/ Com.var (op (forN outerTys)
      (.cons ⟨7, rfl⟩ (.cons ⟨5, rfl⟩ (.cons ⟨3, rfl⟩
        (.cons ⟨9, rfl⟩ (.cons ⟨10, rfl⟩ (.cons ⟨0, rfl⟩ (.cons ⟨8, rfl⟩ .nil)))))))
      (.cons outerBody .nil)) <|
  Com.rets .nil

end Bzip2LeanMLIR.HbAssignCodes
