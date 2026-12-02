"""Writing stream VM programs (fuzz/VM_FORMAT.md) from Python: seeds and tests."""

MAGIC = b"BZ2VM\x01\x00"
NOPS = 12
ALL = 0xE0  # a size byte of class 7: everything available


def size(n: int) -> int:
    """A size byte for at most n (VM_FORMAT.md, "Sizes"): exact below 32 and where n is a value
    of classes 1-3, else the largest value of the class n falls in that is not above n (and
    280 for 281..511). Class 4 (powers of two) and 5 are written by hand."""
    if n < 32:
        return n
    if n <= 280:
        return 0x20 | min(31, (n - 32) // 8)
    if n <= 4480:
        return 0x40 | min(31, (n - 512) // 128) if n >= 512 else 0x20 | 31
    return 0x60 | min(31, (n - 4096) // 2048)


class Prog:
    def __init__(self, header: bool = True):
        self.b = bytearray(MAGIC + NOPS.to_bytes(2, "little") if header else b"")

    def _op(self, *xs: int) -> "Prog":
        self.b += bytes(xs)
        return self

    def plain_bytes(self, data: bytes) -> "Prog":
        assert len(data) <= 255
        self.b += bytes([0, len(data)]) + data
        return self

    def plain_run(self, byte: int, sz: int) -> "Prog": return self._op(1, byte, sz)
    def c_init(self, level: int, wf: int = 0) -> "Prog": return self._op(2, level, wf)
    def c_step(self, action: str, i: int = ALL, o: int = ALL) -> "Prog":
        return self._op(3, {"run": 0, "flush": 1, "finish": 2, "bad": 3}[action], i, o)
    def c_end(self) -> "Prog": return self._op(4)
    def d_init(self, src: str = "comp") -> "Prog": return self._op(5, {"comp": 0, "raw": 1}[src])
    def d_step(self, i: int = ALL, o: int = ALL) -> "Prog": return self._op(6, i, o)
    def d_end(self) -> "Prog": return self._op(7)

    def raw_bytes(self, data: bytes) -> "Prog":
        assert len(data) <= 255
        self.b += bytes([8, len(data)]) + data
        return self

    def flip(self, target: str, pos: int, xor: int) -> "Prog":
        return self._op(9, {"comp": 0, "raw": 1}[target], pos & 255, pos >> 8, xor)

    def oom(self, lane: str, n: int) -> "Prog": return self._op(10, {"c": 0, "d0": 1, "d1": 2}[lane], n)
    def plain_noise(self, seed: int, mask: int, sz: int) -> "Prog": return self._op(11, seed, mask, sz)

    def compress_all(self, level: int = 9, wf: int = 0) -> "Prog":
        return self.c_init(level, wf).c_step("finish").c_end()

    def bytes(self) -> bytes:
        return bytes(self.b)
