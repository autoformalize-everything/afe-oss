import Lean
import Bzip2.Bridge.Closed

/-! Audit the closed library facts proved so far. -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let theorems := [
    `Bzip2.Bridge.Closed.decoder_tables,
    `Bzip2.Bridge.Closed.incs_table,
    `Bzip2.Bridge.Closed.compressor_crc,
    `Bzip2.Bridge.Closed.initial_decoder_tables,
    `Bzip2.Bridge.Closed.decoder_api,
    `Bzip2.Bridge.Closed.decompress_closed,
    `Bzip2.Bridge.Closed.decompress_closed_ok,
    `Bzip2.Bridge.Closed.decompress_closed_from,
    `Bzip2.Bridge.Closed.decompress_closed_from_reuse_live,
    `Bzip2.Bridge.Closed.guarded_decoder_heap,
    `Bzip2.Bridge.Closed.guarded_decoder_heap_reuse_live,
    `Bzip2.Bridge.Closed.guarded_compressor_heap,
    `Bzip2.Bridge.Closed.guarded_compressor_heap_reuse,
    `Bzip2.Bridge.Closed.compressor_api,
    `Bzip2.Bridge.Closed.compress_closed,
    `Bzip2.Bridge.Closed.compress_closed_reuse,
    `Bzip2.Bridge.Closed.compress_roundtrip_stream,
    `Bzip2.Bridge.Closed.roundtrip_closed,
    `Bzip2.Bridge.Closed.roundtrip_closed_ok,
    `Bzip2.Bridge.Closed.compress_post_untouched,
    `Bzip2.Bridge.Closed.compress_post_untouched_at,
    `Bzip2.Bridge.Closed.compress_post_untouched_reg,
    `Bzip2.Bridge.Closed.compress_post_untouched_usable,
    `Bzip2.Bridge.Closed.compress_post_old_top,
    `Bzip2.Bridge.Closed.compress_post_old_addr,
    `Bzip2.Bridge.Closed.compress_post_old_below,
    `Bzip2.Bridge.Closed.compress_post_below_of_new,
    `Bzip2.Bridge.Closed.compress_done_initial_objects_below,
    `Bzip2.Bridge.Closed.valid_compression_nonempty,
    `Bzip2.Bridge.Closed.valid_compression_size_pos,
    `Bzip2.Bridge.Closed.compress_global_unchanged,
    `Bzip2.Bridge.Closed.compress_post_source,
    `Bzip2.Bridge.Closed.compress_post_decoder_source,
    `Bzip2.Bridge.Closed.decoder_inputs_of_compress,
    `Bzip2.Bridge.Closed.compress_post_decoder_targets,
    `Bzip2.Bridge.Closed.stdio_base_facts,
    `Bzip2.Bridge.Closed.sample_inputs,
    `Bzip2.Bridge.Closed.sample_stack,
    `Bzip2.Bridge.Closed.sample_room,
    `Bzip2.Bridge.Closed.sample_closed_premises,
    `Bzip2.Bridge.Closed.round_handoff,
    `Bzip2.Bridge.Closed.round_premises,
    `Bzip2.Bridge.Closed.round_ok_premises
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in theorems do
    let info ← getConstInfo thm
    unless info.isTheorem do
      throwError "{thm} must be a theorem"
    let axioms ← liftCoreM (Lean.collectAxioms thm)
    IO.println s!"{thm} axioms: {axioms.toList}"
    let extra := axioms.filter (fun ax => !allowed.contains ax)
    unless extra.isEmpty do
      logError m!"{thm} depends on unexpected axioms: {extra.toList}"
