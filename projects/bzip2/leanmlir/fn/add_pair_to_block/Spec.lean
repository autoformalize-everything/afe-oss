import add_pair_to_block.Refines
import add_pair_to_block.EndToEnd

/-!
# `add_pair_to_block`: the theorems for callers

A caller's L3 proof (`AGENTS.md`: `import <g>.Spec`) steps over its `.call "add_pair_to_block"`
node, which its `env` binds to `fn.callee (env X)`, that is to `sem X`, with:
* `add_pair_to_block_refines` (L2, `Refines.lean`): the `EState`'s fields (`Fields`) go from the
  Oracle state `S` to `addPairToBlock S`, the block's bytes from `block[S.block.size]` are
  `addPairToBlock S`'s, and nothing else changes;
* `add_pair_to_block_spec` (L4, `EndToEnd.lean`): the same, and what it means in the Spec's terms
  (`Spec.Rle1.pair`, `Spec.Crc.crcUpdate`).

The callers are `flush_RL` (`bzlib.c:254`) and the macro `ADD_CHAR_TO_BLOCK` (`bzlib.c:277-278`),
which call only when `state_in_ch < 256`. Both theorems also need `BZ2_crc32Table` to hold the
Oracle's `Crc.table` (`hTab`): the importer sees the table only as an external global
(`ir.ll`), and the track has no model of global initializers.
-/
