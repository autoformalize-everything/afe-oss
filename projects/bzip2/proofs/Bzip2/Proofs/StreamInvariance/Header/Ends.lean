import Bzip2.Proofs.StreamInvariance.Header.Step
import Bzip2.Oracle.Decompress.Stream

/-!
# Stream invariance: the arms that read the two ends of a stream (STUB)

STUB: statements only, owned by the fork that proves them. The statements are final:
`stream_header` is the stream header (`decompress.c:197-209`), `trailer` the end-of-stream magic
and the stored combined CRC (`decompress.c:588-612`).
-/

namespace Bzip2.Proofs.StreamInvariance.Header.Ends

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Stream.Decompress
  Bzip2.Oracle.Stream.Decompress.Machine Bzip2.Proofs.StreamInvariance.Machine

/-- The arms from `.magic1` to `.blkhdr1` read the stream header as `readHeader` does
(`decompress.c:197-209`). -/
theorem stream_header (r : BitReader) (m₀ m₁ : State) (hR : Reads m₀ r)
    (hs : Steps .magic1 m₀ .blkhdr1 m₁) :
    ∃ (level : Nat) (r₁ : BitReader),
      Bzip2.Oracle.Decompress.Stream.readHeader r = .ok (level, r₁) ∧ Reads m₁ r₁ ∧
      m₁.blockSize100k = level ∧ 1 ≤ level ∧ level ≤ 9 := by
  sorry

/-- The arms from `.blkhdr1` through the end-of-stream magic and the stored combined CRC read
what `blocks` reads at the end of a stream (`decompress.c:588-612`). -/
theorem trailer (r : BitReader) (m₀ m₁ m₂ : State) (hR : Reads m₀ r)
    (hs : Steps .blkhdr1 m₀ .ccrc4 m₁) (hh : Halts .ccrc4 m₁ .streamEnd m₂) :
    ∃ (r₁ r₂ r₃ : BitReader) (stored : UInt32), r.readByte = .ok (0x17, r₁) ∧
      Bzip2.Oracle.Decompress.Stream.expectBytes Bzip2.Oracle.Decompress.Stream.endMagic r₁ =
        .ok r₂ ∧
      r₂.readBits 32 = .ok (stored, r₃) ∧ m₂.storedCombinedCRC = stored ∧ Reads m₂ r₃ := by
  sorry

end Bzip2.Proofs.StreamInvariance.Header.Ends
