#!/usr/bin/env python3
"""Runs the programs of checks/oracle/vm.lean through fuzz/vm/vm.c and compares what libpng did with
what the check says.

    python3 projects/libpng/fuzz/vm/vmcheck.py

checks/oracle/vm.lean has `#guard`s that run a program on the oracle and expect a list of events:
`done` (the 2x2 image, `[feedAll]`, a byte at a time, in two pieces), `plain` and `handled` (the 3x3
Adam7 image without and with SETINTERLACE), `[error "Not a PNG file"]`, and no events for a program
that feeds 10 bytes. The traces in those `#guard`s "were measured on libpng 1.6.59". This script
makes each of those programs and datastreams (fuzz/vm/vmprog.py), runs the harness on it
(fuzz/build/push_vm_diff, which build.sh builds) twice, and checks that

  * the harness does not abort: libpng's trace is the oracle's (push_vm_diff compares them), and
  * with `AFE_FUZZ_DUMP` set, when the harness writes libpng's trace and compares nothing, that
    trace is the bytes of the events the check expects, written as `encodeTrace` writes them
    (fuzz/vm/vm.h, "The trace"): the events are read from checks/oracle/vm.lean, and the encoder
    here is tried on the check's own `doneTrace` and `encodeTrace` examples first.

Prints one line for each program and `vmcheck: ok` at the end; exits 1 if any differs. Python 3
standard library only.
"""

from __future__ import annotations

import os
import re
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import vmprog  # noqa: E402

HARNESS = vmprog.FUZZ / "build" / "push_vm_diff"
Event = tuple


def parse_events(name: str) -> list[Event]:
    """The events of `def NAME : List Event := [...]` in checks/oracle/vm.lean, as tuples."""
    text = vmprog.VM_LEAN.read_text(encoding="utf-8")
    m = re.search(r"def\s+" + name + r"\s*:\s*List Event\s*:=\s*(\[.*?\])\s*\n\s*\n", text, re.S)
    if m is None:
        raise SystemExit(f"vmcheck: no `def {name} : List Event` in {vmprog.VM_LEAN}")
    events: list[Event] = []
    for e in re.finditer(r"Event\.(\w+)((?:(?!Event\.).)*)", m.group(1), re.S):
        kind, rest = e.group(1), e.group(2).strip().rstrip(",]").strip()
        if kind == "info":
            events.append(("info", *map(int, rest.split())))
        elif kind == "row":
            r = re.fullmatch(r"(\d+) (\d+) (?:none|\(some #\[([^\]]*)\]\))", rest)
            if r is None:
                raise SystemExit(f"vmcheck: cannot read `Event.row {rest}` in {name}")
            data = None if "none" in rest else bytes(int(v) for v in re.findall(r"\d+", r[3] or ""))
            events.append(("row", int(r[1]), int(r[2]), data))
        elif kind == "finish":
            if rest != "#[] none":
                raise SystemExit(f"vmcheck: cannot read `Event.finish {rest}` in {name}")
            events.append(("finish", [], None))
        else:
            raise SystemExit(f"vmcheck: cannot read `Event.{kind}` in {name}")
    return events


def encode(events: list[Event]) -> bytes:
    """Png.Oracle.Vm.encodeTrace: info 01 w h depth color interlace; row 02 row pass, then 00 or 01
    and the length and the bytes of the row; finish 03 count, the palette, 00 or 01 and the tRNS
    bytes; warning 04 and error 05, then the length (16 bits) and the text."""
    out = bytearray()
    for e in events:
        if e[0] == "info":
            out += bytes([1]) + struct.pack(">II", e[1], e[2]) + bytes(e[3:6])
        elif e[0] == "row":
            out += bytes([2]) + struct.pack(">IB", e[1], e[2])
            out += b"\x00" if e[3] is None else b"\x01" + struct.pack(">I", len(e[3])) + e[3]
        elif e[0] == "finish":
            out += bytes([3]) + struct.pack(">I", len(e[1])) + b"".join(bytes(c) for c in e[1])
            out += b"\x00" if e[2] is None else b"\x01" + struct.pack(">I", len(e[2])) + e[2]
        else:
            tag = {"warning": 4, "error": 5}[e[0]]
            out += bytes([tag]) + struct.pack(">H", len(e[1])) + e[1].encode("utf-8")
    return bytes(out)


def encoder_problems() -> list[str]:
    """The encoder against the bytes the `#guard`s of checks/oracle/vm.lean give for `encodeTrace`."""
    problems = []
    done_trace = bytes(vmprog.lean_list("doneTrace"))
    if encode(parse_events("done")) != done_trace:
        problems.append("`done` does not encode as `doneTrace`")
    if encode([("warning", "x"), ("error", "yz")]) != bytes([4, 0, 1, 120, 5, 0, 2, 121, 122]):
        problems.append("a warning and an error do not encode as in the guard")
    if encode([("row", 3, 5, None)]) != bytes([2, 0, 0, 0, 3, 5, 0]):
        problems.append("a row without data does not encode as in the guard")
    if encode([("finish", [(1, 2, 3)], b"\x07")]) != \
            bytes([3, 0, 0, 0, 1, 1, 2, 3, 1, 0, 0, 0, 1, 7]):
        problems.append("the end event with a palette does not encode as in the guard")
    return problems


def cases() -> list[tuple[str, bytes, bytes, list[Event]]]:
    """(description, program, datastream, expected events) for each `#guard` that runs a program."""
    base, interlaced = bytes(vmprog.lean_list("baseList")), bytes(vmprog.lean_list("interlacedList"))
    done, plain, handled = (parse_events(n) for n in ("done", "plain", "handled"))
    v = vmprog
    return [
        ("run stored [feedAll] base", v.program(v.feedall()), base, done),
        ("run stored (chunked 1 74) base", v.program(*v.chunked(1, 74)), base, done),
        ("run stored [feed 10, feed 1000] base",
         v.program(v.feed(10), v.feed(1000)), base, done),
        ("run stored [feed 10] base", v.program(v.feed(10)), base, []),
        ("run stored [feedAll] interlaced", v.program(v.feedall()), interlaced, plain),
        ("run stored (chunked 1 83) interlaced",
         v.program(*v.chunked(1, 83)), interlaced, plain),
        ("run stored [setInterlace true, feedAll] interlaced",
         v.program(v.setinterlace(), v.feedall()), interlaced, handled),
        ("run stored (setInterlace true :: chunked 3 83) interlaced",
         v.program(v.setinterlace(), *v.chunked(3, 83)), interlaced, handled),
        ("run stored [feedAll] \"hello wo\"",
         v.program(v.feedall()), b"hello wo", [("error", "Not a PNG file")]),
    ]


def main() -> int:
    if not HARNESS.exists():
        print(f"vmcheck: {HARNESS} does not exist: run projects/libpng/fuzz/build.sh")
        return 1
    problems = encoder_problems()
    with tempfile.TemporaryDirectory() as tmp:
        for name, prog, stream, events in cases():
            path, dump = Path(tmp) / "input.bin", Path(tmp) / "trace.bin"
            path.write_bytes(vmprog.harness_input(prog, stream))
            dump.unlink(missing_ok=True)
            compared = subprocess.run([str(HARNESS), "-runs=0", str(path)], capture_output=True,
                                      text=True, timeout=120)
            dumped = subprocess.run([str(HARNESS), "-runs=0", str(path)], capture_output=True,
                                    text=True, timeout=120,
                                    env=dict(os.environ, AFE_FUZZ_DUMP=str(dump)))
            got = dump.read_bytes() if dump.exists() else None
            want = encode(events)
            if compared.returncode != 0:
                status = (f"the harness found the traces differ (exit {compared.returncode}): "
                          f"{compared.stderr.strip().splitlines()[-1:]}")
            elif dumped.returncode != 0:
                status = f"the harness exited {dumped.returncode} when it dumped the trace"
            elif got != want:
                status = f"libpng's trace is {got!r}, the check's is {want!r}"
            else:
                status = ""
            print(f"vmcheck: {'ok  ' if not status else 'FAIL'} {name}: "
                  f"{len(want)} bytes of trace{': ' + status if status else ''}")
            if status:
                problems.append(f"{name}: {status}")
    for p in problems:
        print(f"vmcheck: {p}")
    print(f"vmcheck: {'ok' if not problems else f'{len(problems)} problem(s)'}")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
