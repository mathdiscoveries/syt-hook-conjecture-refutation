#!/usr/bin/env python3
"""Deterministic live replay runner for archived clean-room C certificates.

Compiles the archived C checkers (ck_enum.c, ck_top.c, ck_lift.c, ck_tworow.c)
and executes the finite verification checks, stripping only volatile wall/CPU
timing suffixes so live replay stdout is byte-deterministic.

Each mode replays the checks that its `trust-boundary.json` entry names in
`discharged_hypothesis` and `acceptance_predicate`. What a mode asserts on
the live output differs (a failed assertion exits non-zero):

- `enum_n12_14`, `lift_k5_k6` and `tworow_k2_k8` assert their acceptance
  predicate and end with one `accept ...` line naming what was asserted.
  `lift_k5_k6` asserts that the lifted and the exhaustive counts at k = 5,
  n = 14 are equal; the two counts (30 classes, 62 tableaux in the archived
  output) are printed in that line and are not asserted as numbers.
- `enum_n11` asserts nothing: it prints the enumeration, to be compared
  with the archived output `replay_enum_n11.out`. It ends without an
  `accept ...` line, and its exit status alone certifies no predicate.
- `top_all` asserts that every reported `equal=` count is 0 and that every
  size printed something. It prints the number of sizes run (73, fixed by
  its ranges) and the number of reports (169 in the archived output) and
  does not assert the number of reports. It ends without an `accept ...`
  line.
"""
from __future__ import annotations

import argparse
import os
import pathlib
import re
import shutil
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
CPU_RE = re.compile(r"\s*cpu=[0-9.]+s?\b")


def _clean_stdout(text: str) -> str:
    lines = [CPU_RE.sub("", ln).rstrip() for ln in text.splitlines()]
    return "\n".join(lines) + ("\n" if lines else "")


def _run_capture(args: list[str]) -> str:
    proc = subprocess.run(args, check=True, capture_output=True, text=True)
    return _clean_stdout(proc.stdout)


def _compile(src_name: str, bin_path: pathlib.Path) -> None:
    bin_path.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(
        ["cc", "-O2", str(HERE / src_name), "-o", str(bin_path)],
        check=True,
        capture_output=True,
        text=True,
    )


FIELD_RE = re.compile(r"(\w+)=(\d+)")


def _fields(line: str) -> dict[str, int]:
    """The `name=<integer>` fields of one report line (first one wins)."""
    out: dict[str, int] = {}
    for m in FIELD_RE.finditer(line):
        out.setdefault(m.group(1), int(m.group(2)))
    return out


def _line_for(text: str, head: str) -> dict[str, int]:
    """Fields of the unique line starting with `head` (e.g. 'k=4 n=13 ')."""
    hits = [ln for ln in text.splitlines() if ln.startswith(head)]
    assert len(hits) == 1, f"expected one line {head!r}, found {len(hits)}"
    return _fields(hits[0])


def run_mode(mode: str, workdir: pathlib.Path) -> int:
    build_dir = workdir / f".cert-replay-{mode}-{os.getpid()}"
    build_dir.mkdir(parents=True, exist_ok=True)
    try:
        if mode == "enum_n11":
            exe = build_dir / "ck_enum"
            _compile("ck_enum.c", exe)
            prefix = str(build_dir / "e11")
            out = _run_capture([
                str(exe), "11", prefix,
                "1:1:8", "2:1:8", "3:1:8", "4:1:7", "5:1:6",
                "6:1:5", "7:1:4", "8:1:3", "9:1:2", "10:1:1",
            ])
            sys.stdout.write(out)
            return 0

        if mode == "enum_n12_14":
            exe = build_dir / "ck_enum"
            _compile("ck_enum.c", exe)
            prefix = str(build_dir / "e13")
            out = _run_capture([
                str(exe), "13", prefix,
                "4:8:8", "5:7:8", "6:6:7", "7:5:6",
                "8:4:5", "9:3:4", "10:2:3", "11:1:2", "12:1:1",
            ])
            sys.stdout.write(out)
            # n = 14 (2,390,480 tableaux) for k = 4..8, as in enum_n14.log;
            # k = 2, 3 at n = 14 would need bit rows over YT(12), YT(11).
            out14 = _run_capture([
                str(exe), "14", str(build_dir / "e14"),
                "6:8:8", "7:7:7", "8:6:6", "9:5:5", "10:4:4",
            ])
            sys.stdout.write(out14)
            both = out + out14
            for n in (13, 14):
                f = _line_for(both, f"k=4 n={n} ")
                assert f["classes_ge2"] == 0, f"M_4 not injective at n={n}"
            assert _line_for(both, "k=4 n=14 ")["tableaux"] == 2390480
            sizes = [(k, n) for n in (12, 13) for k in range(1, 9)]
            sizes += [(k, 14) for k in range(4, 9)]
            for k, n in sizes:
                f = _line_for(both, f"k={k} n={n} ")
                if k <= 6:
                    assert f["groups_ge2"] == 0, f"mM_{k} groups at n={n}"
                assert f["exact_mismatch"] == 0, f"mismatch at ({k}, {n})"
            sys.stdout.write(
                "accept enum_n12_14: classes_ge2=0 at (4, 13) and (4, 14); "
                "groups_ge2=0 for mM_k at 1 <= k <= 6, n = 12, 13 and "
                "4 <= k <= 6, n = 14; exact_mismatch=0 at all "
                f"{len(sizes)} sizes\n")
            return 0

        if mode == "top_all":
            exe = build_dir / "ck_top"
            _compile("ck_top.c", exe)
            chunks = []
            ranges = [(3, 11, 15), (4, 13, 24), (5, 14, 35), (6, 15, 48)]
            for k, n_lo, n_hi in ranges:
                for n in range(n_lo, n_hi + 1):
                    chunks.append(_run_capture([str(exe), "s", str(k), str(n)]))
            full = "".join(chunks)
            eq_hits = [int(m.group(1)) for m in re.finditer(r"\bequal=(\d+)", full)]
            assert eq_hits and all(v == 0 for v in eq_hits), "nonzero equal in top_all"
            assert all(c.strip() for c in chunks), "a size printed nothing"
            sys.stdout.write(full)
            shown = ", ".join(f"k={k} n={a}..{b}" for k, a, b in ranges)
            sys.stdout.write(f"top_all_sizes={len(chunks)} ({shown})\n")
            sys.stdout.write(f"top_all_sizes_checked={len(eq_hits)} top_all_equal_ge_N=0\n")
            return 0

        if mode == "lift_k5_k6":
            exe_e = build_dir / "ck_enum"
            exe_l = build_dir / "ck_lift"
            _compile("ck_enum.c", exe_e)
            _compile("ck_lift.c", exe_l)
            # k = 5: exhaustive classes at n = 13, lifted 13 -> 14 -> 15
            # (run_final.log), checked at n = 14 against the exhaustive count.
            prefix5 = str(build_dir / "e13")
            out_5 = _run_capture([str(exe_e), "13", prefix5, "8:5:5"])
            sys.stdout.write(out_5)
            lifts = []
            prev = f"{prefix5}_k5_n13.txt"
            for n in (14, 15):
                nxt = str(build_dir / f"k5_n{n}.txt")
                lifts.append(_run_capture([str(exe_l), "l", "5", str(n), prev, nxt]))
                sys.stdout.write(lifts[-1])
                prev = nxt
            # k = 6: exhaustive classes at n = 14, lifted 14 -> ... -> 18
            prefix = str(build_dir / "e14")
            out_e = _run_capture([str(exe_e), "14", prefix, "9:5:5", "8:6:6"])
            sys.stdout.write(out_e)
            prev = f"{prefix}_k6_n14.txt"
            for n in (15, 16, 17, 18):
                nxt = str(build_dir / f"k6_n{n}.txt")
                lifts.append(_run_capture([str(exe_l), "l", "6", str(n), prev, nxt]))
                sys.stdout.write(lifts[-1])
                prev = nxt
            text = "".join(lifts)
            l14 = _line_for(text, "lift k=5 n=14 ")
            e14 = _line_for(out_e, "k=5 n=14 ")
            assert (l14["classes_ge2"], l14["tableaux_in_classes"]) == (
                e14["classes_ge2"], e14["tableaux_in_classes"]), "k=5 lift != enum"
            assert _line_for(text, "lift k=5 n=15 ")["classes_ge2"] == 0
            assert _line_for(text, "lift k=6 n=18 ")["classes_ge2"] == 0
            for n in (15, 16, 17):
                f = _line_for(text, f"lift k=6 n={n} ")
                assert f["pairs_with_equal_multisets"] == 0, f"mM_6 at n={n}"
            sys.stdout.write(
                "accept lift_k5_k6: lift k=5 n=14 classes match the exhaustive "
                f"k=5 n=14 count ({l14['classes_ge2']} classes, "
                f"{l14['tableaux_in_classes']} tableaux); classes_ge2=0 at "
                "(5, 15) and (6, 18); pairs_with_equal_multisets=0 at "
                "(6, 15..17)\n")
            return 0

        if mode == "tworow_k2_k8":
            exe = build_dir / "ck_tworow"
            exe_l = build_dir / "ck_lift"
            _compile("ck_tworow.c", exe)
            _compile("ck_lift.c", exe_l)
            # Exact classes of YT_2(n) under M_k from below each threshold
            # N_2(k) up to it (run_tworow1.log, run_tworow2.log).
            ranges = {2: (5, 8), 3: (7, 11), 4: (9, 13), 5: (12, 15),
                      6: (14, 18), 7: (17, 22), 8: (20, 23)}
            thresholds = {2: 8, 3: 11, 4: 13, 5: 15, 6: 18, 7: 21, 8: 24}
            cls = {}
            text = ""
            for k, (lo, hi) in ranges.items():
                for n in range(lo, hi + 1):
                    cls[k, n] = str(build_dir / f"tw_k{k}_n{n}.txt")
                    text += _run_capture([str(exe), str(k), str(n), cls[k, n]])
            hfile = str(build_dir / "tw_k8_n24.hash")
            out_f = str(build_dir / "tw_k8_n24.txt")
            for part in range(4):
                text += _run_capture(
                    [str(exe), "8", "24", out_f, "4", str(part), hfile])
            # Lifts from the two-row classes at N_2(k) - 1 (run_tworow3.log).
            for k in (7, 8, 6, 5):
                n = thresholds[k]
                text += _run_capture([str(exe_l), "l", str(k), str(n),
                                      cls[k, n - 1],
                                      str(build_dir / f"lift_k{k}_n{n}.txt")])
            sys.stdout.write(text)
            for k, (lo, hi) in ranges.items():
                for n in range(lo, hi + 1):
                    f = _line_for(text, f"k={k} n={n} two-row ")
                    below = n < thresholds[k]
                    assert (f["classes_ge2"] > 0) == below, f"N_2({k}) at n={n}"
            last = _line_for(text, "k=8 n=24 two-row ")
            assert last["tableaux"] == 2704156
            assert last["groups_with_equal_combined_values"] == 0
            for k in (7, 8, 6, 5):
                f = _line_for(text, f"lift k={k} n={thresholds[k]} ")
                assert f["classes_ge2"] == 0, f"lift k={k}"
            shown = ", ".join(f"N_2({k})={n}" for k, n in thresholds.items())
            sys.stdout.write(
                f"accept tworow_k2_k8: {shown}: classes_ge2>0 at every n from "
                "the start of each range to N_2(k) - 1 and classes_ge2=0 at "
                "N_2(k) for k = 2..7 (and k=7 n=22); "
                "groups_with_equal_combined_values=0 at (8, 24); lift "
                "classes_ge2=0 at (5, 15), (6, 18), (7, 21), (8, 24)\n")
            return 0

        raise ValueError(f"Unknown mode: {mode}")
    finally:
        shutil.rmtree(build_dir, ignore_errors=True)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Replay archived clean-room C certificates deterministically."
    )
    parser.add_argument(
        "-m", "--mode",
        required=True,
        choices=["enum_n11", "enum_n12_14", "top_all", "lift_k5_k6", "tworow_k2_k8"],
        help="Certificate suite to compile and replay.",
    )
    parser.add_argument(
        "-w", "--workdir",
        default=str(HERE),
        help="Working directory for temporary build outputs (default: certificates/).",
    )
    ns = parser.parse_args(argv)
    return run_mode(ns.mode, pathlib.Path(ns.workdir))


if __name__ == "__main__":
    sys.exit(main())
