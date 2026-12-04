/-!
# PNG: proofs

Each result is its own module under `Png.Proofs`, importing the spec, decoder and oracle modules
it is about; Lake builds them all. This file lists none of them and is not edited by tasks
(`tools/check-sources.sh` rejects it). The targets:

* the decoder meets the spec, for every `Quirks`: `Decoder.decode q x = .ok y ↔ Spec.Decodes q x y`
* the strict and libpng quirks differ only where `docs/DEVIATIONS.md` says (each field's witness)
* the oracle, libpng's mirror, agrees with the decoder under `Quirks.libpng`, part by part where
  a whole proof is out of reach; what is not proved is fuzzed

No `sorry`, `admit` or new `axiom` anywhere (`tools/check-sources.sh`).
-/
