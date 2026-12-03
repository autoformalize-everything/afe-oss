/-!
# Oracle: the stream VM's fingerprint hash

The `crc=` field of the stream VM's fingerprint lines (`fuzz/VM_FORMAT.md`, "Fingerprints") is
CRC-32 as IEEE 802.3 defines it: reflected, polynomial `0xEDB88320` in its reflected form, the
register starting at `0xFFFFFFFF` and the result xored with `0xFFFFFFFF`. That is `crc32_of` in
`fuzz/stream_vm.c`, and not bzip2's block CRC (`Bzip2.Oracle.Crc`), which runs MSB first.

The register is kept open (`update`) so that a buffer that only grows can be hashed as it grows,
and closed (`finalise`) for printing; `ofBytes` hashes a whole buffer.
-/

namespace Bzip2.Oracle.StreamVM.Crc32

/-- The reflected IEEE 802.3 polynomial. -/
def poly : UInt32 := 0xEDB88320

/-- Entry `i` of the table: eight LSB-first division steps of `i`. -/
def entry (i : UInt32) : UInt32 := Id.run do
  let mut c := i
  for _ in [0:8] do
    c := if c &&& 1 == 1 then poly ^^^ (c >>> 1) else c >>> 1
  return c

/-- The byte-at-a-time table, `crc_table` in `fuzz/stream_vm.c`. -/
def table : Array UInt32 := Array.ofFn (n := 256) fun i => entry i.val.toUInt32

/-- The register before any byte. -/
def init : UInt32 := 0xFFFFFFFF

/-- The open register `c` after the bytes of `data` from index `start` on. -/
def update (c : UInt32) (data : ByteArray) (start : Nat := 0) : UInt32 := Id.run do
  let mut c := c
  for i in [start:data.size] do
    c := table[((c ^^^ data[i]!.toUInt32) &&& 0xFF).toNat]! ^^^ (c >>> 8)
  return c

/-- The hash of an open register: the final xor. -/
def finalise (c : UInt32) : UInt32 := c ^^^ 0xFFFFFFFF

/-- The CRC-32 of all of `data`. -/
def ofBytes (data : ByteArray) : UInt32 := finalise (update init data)

end Bzip2.Oracle.StreamVM.Crc32
