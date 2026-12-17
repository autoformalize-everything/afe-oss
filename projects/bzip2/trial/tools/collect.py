#!/usr/bin/env python3
"""Build the trial's metrics: one row per track and function (trial/README.md, "What is measured").

    python3 projects/bzip2/trial/tools/collect.py                 # metrics.csv and summary.md
    python3 projects/bzip2/trial/tools/collect.py --measure vst/BZ2_hbAssignCodes
    python3 projects/bzip2/trial/tools/collect.py --measure all   # every function with a results record

Sources:
- `targets.tsv` and `tracks.toml` in this directory;
- each track's results records, `<track>/results/<f>.toml` (CONTRACT.md section 4);
- the lines under each function's directory (`fn_dir` in tracks.toml). Files whose first lines say
  they are generated are counted apart;
- the fleet's event logs. Each task `bzip2/verify/<track>/<f>` contributes its attempts, agent time,
  turns, tokens, cost, tool calls and verify runs;
- the fleet's per-attempt log directories, which hold the transcripts. Only their names are
  listed;
- `measurements.jsonl`: one line per measured cold `check-task.sh` run. `--measure` appends to it,
  running the check in the track's image under `/usr/bin/time -v` with a 12 GB memory cap.

Standard library only.
"""

from __future__ import annotations

import argparse
import csv
import json
import os
import re
import shlex
import subprocess
import sys
import time
import tomllib
from collections import Counter, defaultdict
from pathlib import Path

TRIAL = Path(__file__).resolve().parent.parent
PROJECT = TRIAL.parent  # projects/bzip2
REPO = PROJECT.parent.parent
FLEET_HOME = Path(os.environ.get("AFE_FLEET_HOME")
                  or Path(os.environ.get("XDG_DATA_HOME") or Path.home() / ".local/share") / "afe-fleet")
TASK_PREFIX = "bzip2/verify/"
LEVELS = ["L0", "L1", "L2", "L3", "L4"]
GENERATED = re.compile(r"generated|do not edit|DO NOT EDIT", re.IGNORECASE)

COLUMNS = [
    "track", "function", "milestone", "c_lines",
    "level", "blocked", "theorems", "preconditions", "uses",
    "work_attempts", "work_successes", "work_partials", "work_failures", "review_attempts", "review_changes",
    "agent_hours", "turns", "tokens_input", "tokens_output", "tokens_cache_read", "tokens_cache_write",
    "cost_usd", "tool_calls", "tool_errors", "verify_runs", "verify_failures",
    "first_claim", "first_success", "hours_to_first_success",
    "proof_lines", "generated_lines", "proof_to_c",
    "check_wall_s", "check_cpu_s", "check_peak_rss_mb", "measured_at",
    "log_dirs",
]


def task_slug(task: str) -> str:
    """afe_fleet.worker.slug: the task's name as a directory under the fleet's logs."""
    return re.sub(r"[^A-Za-z0-9._-]+", "_", task)


def iso(t: float | None) -> str:
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(t)) if t else ""


def load_targets() -> list[dict]:
    with open(TRIAL / "targets.tsv", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def load_tracks() -> dict[str, dict]:
    return tomllib.loads((TRIAL / "tracks.toml").read_text())["track"]


def load_result(track: dict, fn: str) -> dict | None:
    p = PROJECT / track["dir"] / "results" / f"{fn}.toml"
    if not p.is_file():
        return None
    try:
        return tomllib.loads(p.read_text())
    except tomllib.TOMLDecodeError as e:
        return {"level": "", "blocked": f"results record does not parse: {e}"}


def count_lines(track: dict, fn: str) -> tuple[int, int]:
    """(hand-written, generated) non-blank lines under the function's directory."""
    d = PROJECT / track["fn_dir"].format(f=fn)
    own = gen = 0
    if not d.is_dir():
        return 0, 0
    for p in sorted(d.rglob("*")):
        if not p.is_file() or p.suffix not in track["sources"]:
            continue
        try:
            text = p.read_text(errors="replace")
        except OSError:
            continue
        n = sum(1 for line in text.splitlines() if line.strip())
        if GENERATED.search("\n".join(text.splitlines()[:5])):
            gen += n
        else:
            own += n
    return own, gen


class TaskStats:
    def __init__(self) -> None:
        self.outcomes: dict[str, Counter] = defaultdict(Counter)  # kind -> outcome -> n
        self.agent_s = 0.0
        self.turns = 0
        self.tokens: Counter = Counter()
        self.cost = 0.0
        self.tools = 0
        self.tool_errors = 0
        self.verify = Counter()
        self.first_claim: float | None = None
        self.first_success: float | None = None


def read_events(directory: Path) -> dict[str, TaskStats]:
    """Per task under TASK_PREFIX, from every *.jsonl event log of the fleet."""
    stats: dict[str, TaskStats] = defaultdict(TaskStats)
    open_spans: dict[tuple, float] = {}
    for path in sorted(directory.glob("*.jsonl")):
        with path.open(errors="replace") as f:
            for line in f:
                if TASK_PREFIX not in line:
                    continue
                try:
                    r = json.loads(line)
                except json.JSONDecodeError:
                    continue
                task = r.get("task")
                if not isinstance(task, str) or not task.startswith(TASK_PREFIX):
                    continue
                s, ph, span, t = stats[task], r.get("ph"), r.get("span"), r.get("t")
                key = (r.get("w"), task, r.get("epoch"), r.get("kind"), span)
                if ph == "B":
                    open_spans[key] = t
                    if span == "attempt" and (s.first_claim is None or t < s.first_claim):
                        s.first_claim = t
                    if span == "tool":
                        s.tools += 1
                    continue
                if ph != "E":
                    continue
                began = open_spans.pop(key, None)
                if span == "agent" and began is not None:
                    s.agent_s += t - began
                elif span == "turn":
                    s.turns += 1
                    for k, v in (r.get("tokens") or {}).items():
                        if isinstance(v, int):
                            s.tokens[k] += v
                    if isinstance(r.get("cost"), (int, float)):
                        s.cost += r["cost"]
                elif span == "tool" and r.get("error"):
                    s.tool_errors += 1
                elif span == "verify":
                    s.verify["ok" if r.get("ok") else "failed"] += 1
                elif span == "attempt":
                    kind, outcome = r.get("kind") or "?", r.get("outcome") or "?"
                    s.outcomes[kind][outcome] += 1
                    if kind == "work" and outcome == "success" and (s.first_success is None or t < s.first_success):
                        s.first_success = t
    return stats


def read_measurements() -> dict[tuple[str, str], dict]:
    """The latest measurement per (track, function)."""
    p = TRIAL / "measurements.jsonl"
    latest: dict[tuple[str, str], dict] = {}
    if p.is_file():
        for line in p.read_text().splitlines():
            try:
                m = json.loads(line)
            except json.JSONDecodeError:
                continue
            latest[(m.get("track"), m.get("function"))] = m
    return latest


_TIME_FIELDS = {
    "Elapsed (wall clock) time (h:mm:ss or m:ss)": "wall",
    "User time (seconds)": "user",
    "System time (seconds)": "sys",
    "Maximum resident set size (kbytes)": "rss_kb",
}


def parse_time_v(text: str) -> dict:
    out = {}
    for line in text.splitlines():
        k, _, v = line.strip().rpartition(": ")
        if k in _TIME_FIELDS:
            name = _TIME_FIELDS[k]
            if name == "wall":
                secs = 0.0
                for part in v.split(":"):
                    secs = secs * 60 + float(part)
                out[name] = secs
            else:
                out[name] = float(v)
    return out


def measure(track_name: str, track: dict, fn: str) -> dict:
    """One cold check of `fn` in the track's image, as the fleet's container runtime runs it: the
    repository mounted at its own path, the caller's uid, the track's prepare first."""
    prepare = shlex.join(track["prepare"])
    script = (f"{prepare} >/dev/null && " if prepare else "") + \
        f"/usr/bin/time -v -o /tmp/time.txt projects/bzip2/{track['dir']}/check-task.sh {fn} > /tmp/out.txt 2>&1; " \
        "rc=$?; cat /tmp/time.txt; echo '--- output'; tail -n 40 /tmp/out.txt; exit $rc"
    argv = ["docker", "run", "--rm", "--memory=12g", "--memory-swap=12g", "--cpus=8",
            "-u", f"{os.getuid()}:{os.getgid()}", "-e", "HOME=/tmp",
            "-v", f"{REPO}:{REPO}", "-w", str(REPO), track["image"], "sh", "-c", script]
    started = time.time()
    p = subprocess.run(argv, capture_output=True, text=True, check=False)
    t = parse_time_v(p.stdout)
    return {
        "track": track_name, "function": fn, "at": iso(started), "ok": p.returncode == 0,
        "image": track["image"], "wall_s": t.get("wall"), "cpu_s": (t.get("user") or 0) + (t.get("sys") or 0),
        "peak_rss_mb": round(t["rss_kb"] / 1024, 1) if "rss_kb" in t else None,
        "output_tail": p.stdout.split("--- output", 1)[-1][-2000:] if p.returncode else "",
    }


def rows(targets, tracks, stats, measured, logs_dir: Path) -> list[dict]:
    out = []
    for name, track in tracks.items():
        for tgt in targets:
            fn = tgt["function"]
            task = f"{TASK_PREFIX}{name}/{fn}"
            res = load_result(track, fn) or {}
            s = stats.get(task) or TaskStats()
            own, gen = count_lines(track, fn)
            c_lines = int(tgt["lines"])
            m = measured.get((name, fn), {})
            work, review = s.outcomes.get("work", Counter()), s.outcomes.get("review", Counter())
            logs = sorted(p.name for p in (logs_dir / task_slug(task)).glob("*")) if logs_dir.is_dir() else []
            out.append({
                "track": name, "function": fn, "milestone": tgt["milestone"], "c_lines": c_lines,
                "level": res.get("level", ""), "blocked": res.get("blocked", ""),
                "theorems": len(res.get("theorems", [])), "preconditions": len(res.get("preconditions", [])),
                "uses": " ".join(res.get("uses", [])),
                "work_attempts": sum(work.values()), "work_successes": work["success"],
                "work_partials": work["partial"],
                "work_failures": sum(n for o, n in work.items() if o not in ("success", "partial")),
                "review_attempts": sum(review.values()), "review_changes": review["changes"],
                "agent_hours": round(s.agent_s / 3600, 3), "turns": s.turns,
                "tokens_input": s.tokens["input"], "tokens_output": s.tokens["output"],
                "tokens_cache_read": s.tokens["cache_read"], "tokens_cache_write": s.tokens["cache_write"],
                "cost_usd": round(s.cost, 2), "tool_calls": s.tools, "tool_errors": s.tool_errors,
                "verify_runs": sum(s.verify.values()), "verify_failures": s.verify["failed"],
                "first_claim": iso(s.first_claim), "first_success": iso(s.first_success),
                "hours_to_first_success": round((s.first_success - s.first_claim) / 3600, 2)
                if s.first_claim and s.first_success else "",
                "proof_lines": own, "generated_lines": gen,
                "proof_to_c": round(own / c_lines, 2) if c_lines else "",
                "check_wall_s": m.get("wall_s", ""), "check_cpu_s": m.get("cpu_s", ""),
                "check_peak_rss_mb": m.get("peak_rss_mb", ""), "measured_at": m.get("at", ""),
                "log_dirs": " ".join(logs),
            })
    return out


def summary(table: list[dict], tracks) -> str:
    lines = ["# Trial metrics: summary", "", f"Generated by `tools/collect.py` at {iso(time.time())}.", "",
             "| Track | " + " | ".join(LEVELS) + " | blocked | none | agent h | tokens out | cost $ | work attempts |",
             "|---|" + "---|" * (len(LEVELS) + 6)]
    for name in tracks:
        rs = [r for r in table if r["track"] == name]
        lv = Counter(r["level"] for r in rs)
        lines.append("| " + " | ".join([
            name, *(str(lv[x]) for x in LEVELS), str(sum(1 for r in rs if r["blocked"])),
            str(lv[""]), f"{sum(r['agent_hours'] for r in rs):.1f}",
            f"{sum(r['tokens_output'] for r in rs):,}", f"{sum(r['cost_usd'] for r in rs):.0f}",
            str(sum(r["work_attempts"] for r in rs))]) + " |")
    lines += ["", ("Levels count each function at the highest level its results record claims; "
                   "`none` has no record yet. `blocked` counts records with a blocker.")]
    return "\n".join(lines) + "\n"


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--events", type=Path, default=FLEET_HOME / "fleets/afe/events")
    ap.add_argument("--logs", type=Path, default=FLEET_HOME / "fleets/afe/logs")
    ap.add_argument("--measure", nargs="*", metavar="TRACK/FUNCTION",
                    help="measure cold checks first: TRACK/FUNCTION, TRACK (all its records) or all")
    ap.add_argument("--out", type=Path, default=TRIAL / "metrics.csv")
    ap.add_argument("--summary", type=Path, default=TRIAL / "summary.md")
    args = ap.parse_args(argv)

    targets, tracks = load_targets(), load_tracks()
    names = {t["function"] for t in targets}
    if args.measure is not None:
        todo = []
        for sel in args.measure or ["all"]:
            tr, _, fn = sel.partition("/")
            for name in (tracks if tr == "all" else [tr]):
                if name not in tracks:
                    ap.error(f"no track {name!r}")
                fns = [fn] if fn else [t["function"] for t in targets if load_result(tracks[name], t["function"])]
                for f in fns:
                    if f not in names:
                        ap.error(f"no function {f!r}")
                    todo.append((name, f))
        with (TRIAL / "measurements.jsonl").open("a") as out:
            for name, fn in todo:
                m = measure(name, tracks[name], fn)
                out.write(json.dumps(m) + "\n")
                out.flush()
                print(f"{name}/{fn}: {'ok' if m['ok'] else 'FAILED'} {m['wall_s']} s wall, "
                      f"{m['cpu_s']} s CPU, {m['peak_rss_mb']} MB peak", file=sys.stderr)

    stats = read_events(args.events) if args.events.is_dir() else {}
    table = rows(targets, tracks, stats, read_measurements(), args.logs)
    with args.out.open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=COLUMNS)
        w.writeheader()
        w.writerows(table)
    args.summary.write_text(summary(table, tracks))
    print(f"{len(table)} rows to {args.out}; summary in {args.summary}", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
