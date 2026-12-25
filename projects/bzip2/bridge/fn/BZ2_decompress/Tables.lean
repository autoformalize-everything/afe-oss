import fn.BZ2_decompress.TablesStraight
import fn.BZ2_decompress.TablesMapping2
import fn.BZ2_decompress.TablesSelector

/-!
# `BZ2_decompress`: the symbol map, the selectors and the Huffman tables

`ArmSpec` (`State.lean`) for the labels of `decompress.c:266-335`:

| label | theorem | proved in |
|---|---|---|
| `mapping1` | `armSpec_mapping1` | `StateMapping1.lean` |
| `mapping2` | `Mapping2.armSpec_mapping2` | `TablesMapping2.lean` |
| `selector1` | `Straight.armSpec_selector1` | `TablesStraight.lean` |
| `selector2` | `Straight.armSpec_selector2` | `TablesStraight.lean` |
| `selector3` | `Selector3.armSpec_selector3` | `TablesSelector.lean` |
| `coding1` | `Straight.armSpec_coding1` | `TablesStraight.lean` |
| `coding2` | `armSpec_coding2` | `StateCoding2.lean` |
| `coding3` | `Straight.armSpec_coding3` | `TablesStraight.lean` |

What runs between labels is inside the arm that reaches it: `makeMaps_d` in `mapping2`,
`selectorsDone` in `selector3` (`TablesSelectorMtf.lean`), and `BZ2_hbCreateDecodeTables`, `mtfa`,
`mtfbase`, `unzftab` and the head of the first `GET_MTF_VAL` (`decompress.c:338-379`) in
`coding2`.
-/
