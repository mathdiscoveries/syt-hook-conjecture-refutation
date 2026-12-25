# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/certificates/ck_enum.c` | ck_enum.c : the checker's exhaustive computation of the classes of YT(n) under M_k (sets, compared exactly) and under mM_k (multisets; an exact 128-bit weighted sum per tableau, and exact count vectors for the groups with equal sums). | Sections 4, 6 | not run for this page; used by `certificates/replay_cert.py` |
| `paper/certificates/ck_lift.c` | ck_lift.c : the checker's own program for Lemma 5(c) (lifting) and for exact sets and multisets of k-minors of listed tableaux. | Sections 4, 6 | not run for this page; used by `certificates/replay_cert.py` |
| `paper/certificates/ck_top.c` | ck_top.c : the checker's own top-part search for track 7-SYT. | Sections 4, 6 | not run for this page; used by `certificates/replay_cert.py` |
| `paper/certificates/ck_tworow.c` | ck_tworow.c : the checker's exhaustive classes of the tableaux with at most two rows under M_K (Theorem 8 of the attack unit's report). | Sections 4, 6 | not run for this page; used by `certificates/replay_cert.py` |
| `paper/certificates/deck_minimal.py` | Exhaustively find the least length S(k) at which two distinct binary words share a k-deck (the number of occurrences of every length-k subsequence). | not named in the text | not run for this page |
| `paper/certificates/replay_cert.py` | Deterministic live replay runner for archived clean-room C certificates. | not named in the text | not run for this page; used by `certificates/replay_enum_n11.py`, `certificates/replay_enum_n12_14.py`, `certificates/replay_lift_k5_k6.py`, `certificates/replay_top_all.py`, `certificates/replay_tworow_k2_k8.py` |
| `paper/certificates/replay_enum_n11.py` | Entry point for the enum_n11 clean-room C certificate replay. | Section 6 | not run for this page |
| `paper/certificates/replay_enum_n12_14.py` | Entry point for the enum_n12_14 clean-room C certificate replay. | Section 6 | not run for this page |
| `paper/certificates/replay_lift_k5_k6.py` | Entry point for the lift_k5_k6 clean-room C certificate replay. | Section 6 | not run for this page |
| `paper/certificates/replay_top_all.py` | Entry point for the top_all clean-room C certificate replay. | Section 6 | not run for this page |
| `paper/certificates/replay_tworow_k2_k8.py` | Entry point for the tworow_k2_k8 clean-room C certificate replay. | Section 6 | not run for this page |
| `paper/compute.py` | Hermetic exact-arithmetic verifier for syt-hook-conjecture-refutation. | Sections 1, 3, 4, 6 | 1 s |
| `paper/figures/make_hero_graphic.py` | Generate Page-1 dedicated 1:1 print-scale wide hero graphic (figures/hero_graphic.png). | not named in the text | 2 s |
| `paper/figures/make_threshold_landscape.py` | Generate Section 4 empirical & collision landscape figure (figures/threshold_landscape.png). | not named in the text | 4 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

| Statement | Proof | Program |
| --- | --- | --- |
| Thm. 7: Exact set-minor thresholds N(4) = 13 and N(5) = 15 | by the program, not in Lean | `paper/certificates/replay_enum_n12_14.py`, not run for this page; `certificates/replay_enum_n12_14.out` is what it printed in an earlier run, `paper/certificates/replay_top_all.py`, not run for this page; `certificates/replay_top_all.out` is what it printed in an earlier run, `paper/certificates/replay_lift_k5_k6.py`, not run for this page; `certificates/replay_lift_k5_k6.out` is what it printed in an earlier run |
| Thm. 8: Exact set-minor threshold N(6) = 18 | by the program, not in Lean | `paper/certificates/replay_enum_n12_14.py`, not run for this page; `certificates/replay_enum_n12_14.out` is what it printed in an earlier run, `paper/certificates/replay_top_all.py`, not run for this page; `certificates/replay_top_all.out` is what it printed in an earlier run, `paper/certificates/replay_lift_k5_k6.py`, not run for this page; `certificates/replay_lift_k5_k6.out` is what it printed in an earlier run |
| Thm. 9: For 2 <= k <= 6 and n >= 2, mM_k is injective on YT(n) if and only if n >= k + 4 | by the program, not in Lean | `paper/certificates/replay_enum_n11.py`, not run for this page; `certificates/replay_enum_n11.out` is what it printed in an earlier run, `paper/certificates/replay_enum_n12_14.py`, not run for this page; `certificates/replay_enum_n12_14.out` is what it printed in an earlier run, `paper/certificates/replay_lift_k5_k6.py`, not run for this page; `certificates/replay_lift_k5_k6.out` is what it printed in an earlier run |
| Thm. 11: Exact two-row thresholds N_2(2) = 8, N_2(3) = 11, N_2(4) = 13, and N_2(k) = 3k for k = 5, 6, 7, 8 | by the program, not in Lean | `paper/certificates/replay_tworow_k2_k8.py`, not run for this page; `certificates/replay_tworow_k2_k8.out` is what it printed in an earlier run |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
These records are from earlier runs that were not repeated for this page: `certificates/ck_famlift.out`, `certificates/cmp_classes.out`, `certificates/cmp_top.out`, `certificates/replay_enum_n12_14.out`, `certificates/replay_lift_k5_k6.out`, `certificates/replay_top_all.out`, `certificates/replay_tworow_k2_k8.out`.
They need Python 3 and matplotlib.
The programs in C need a C compiler.

`figures/make_threshold_landscape.py` looks for the Lean files in a folder `lean`. Before you start it, run `ln -s .. lean` in `paper/`.

## What was run again, and what was not

On 25 December 2026, on a Linux machine:

- `compute.py` and the five programs `replay_enum_n11.py`, `replay_enum_n12_14.py`, `replay_top_all.py`, `replay_lift_k5_k6.py` and `replay_tworow_k2_k8.py` in `certificates/` ran in full and gave the recorded numbers again. They compile and run the four C programs beside them. The thresholds that are not proved in Lean rest on these programs.
- `certificates/deck_minimal.py -k 1 2 3 4 5` gives `deck_minimal.out` again. Without `-k` it covers 3, 4 and 5 only.
- The older logs in `certificates/` that no program here writes were not made again.

These files belong to the edition 2026-12-21-v10 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `dbac5333b869b8bffdba476fa9364f74de9e59916a1468003ea6319f25515ddd`; of this copy: `20f1d23ba17de123d198c12ba43824de14b886537b0134cc89c579ab0ef26a26`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
- `trust-boundary.json`: internal keys are left out and files are named as they lie in this folder; the checksums inside it are those of the originals. SHA-256 of the original: `8ff4deb514fbbc818d0f6322ff89c7f8bf8448ce8440c118a74b487c0735fb63`; of this copy: `19c7e40d0a5c4754ba7ef7a08d401dd823c7cd47c8f5c488dae3939c2dca0016`.
