# Refutation of Erickson et al. (JCTA 2025) SYT Reconstruction Conjecture 7.2 for Every k >= 8, General Lower Bound N(k) >= 3k, and Pure-Kernel Lifting Framework

Pure core Lean 4 (zero Mathlib imports, Lean `v4.35.0`) formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes ([ORCID](https://orcid.org/0000-0001-6221-9014))
- **Companion page:** https://mathdiscoveries.org/results/syt-hook-conjecture-refutation
- **Repository:** https://github.com/mathdiscoveries/syt-hook-conjecture-refutation
- **License:** Apache-2.0

## Scope and Coverage

- **Main results:** 8 of 13 in Lean (62%, plus 8 supporting lemmas = 16 compared Lean theorems covering 16 of 21 all proved claims in the companion preprint; zero Mathlib imports, zero `sorry`, zero `native_decide`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only) · 5 by Lean lifting/lower-bound lemmas plus independent computational certificates.
- **Formalized in this Lean 4 package (`Challenge.lean` / `Solution.lean`, 16 compared theorems):**
  1. `theorem5_refute_conjecture_7_2`: refutes Conjecture 7.2 of Erickson et al. (*J. Combin. Theory Ser. A* 209, 2025) for every integer `k >= 8` under both the sequence-counted multiset map `mM_k` and the `k`-subset multiset map, via the explicit 12-entry hook pair (`1 2 3 6 10 11 / 4 / 5 / 7 / 8 / 9 / 12` and `1 5 6 8 12 / 2 / 3 / 4 / 7 / 9 / 10 / 11`) with exact subset multiplicities `{17, 42, 43, 66, 75, 79, 84, 89}` (sum `495`) and sequence multiplicities `8!` times those values (sum `19,958,400`), right-padded by every suffix `s in {R, C}^{k-8}`.
  2. `theorem6_no_additive_multiset_bound`: proves via Thue–Morse words `(A_j, B_j)` that no constant additive bound `n >= k + c` guarantees injectivity of `mM_k` for all `k` (`k >= 2^s - s` fails on `YT(k + s)` for every `s >= 2`), plus sharper OEIS A335892 hook witnesses for `YT(k + 5)` (`k >= 11`) and `YT(k + 6)` (`k >= 24`).
  3. `theorem4_general_lower_bound`: proves the universal two-row lower bound `N(k) >= N_2(k) >= 3k` for every `k >= 2` via the explicit block-word family of size `3k - 1` with exact `k`-minor set cardinality `(k + 4)(k - 1) / 2`.
  4. `theorem8ab_two_row_propagation`: proves two-row injectivity propagation from any `n_0 >= 3k - 1` to all `n >= n_0`, together with the `n <= 3k - 1` non-injectivity bound.
  5. `theorem1_k3_sharpness_and_n14_triple`: proves `M_3` non-injectivity for `2 <= n <= 10` (with 22 common `3`-minors at `n = 10`), proves that `((4, 4, 3, 2), (2, 3), (3, 2))` (0-based) is the unique ambiguous triple for `k = 3` and `n >= 11`, and separates all 22 depth-4 top-part branches at `n = 14` inside the pure Lean kernel.
  6. `theorem2_k4_lower_bound`: proves `M_4` non-injectivity for `2 <= n <= 12` via an explicit 12-entry two-row pair sharing 51 distinct `4`-minors.
  7. `lemma8_hook_minor_multiset` and `lemma10_kdeck_hook_bridge`: exact hook minor multiset formula `k! * F_x(u)` / `F_x(u)` and the binary `s`-deck to hook-minor multiset bridge.
  8. Eight supporting lemmas (`lemma1_largest_entry`, `lemma2_monotone_in_k`, `lemma3_minor_shapes`, `lemma4_ambiguous_triples`, `lemma5_step_and_lifting`, `lemma6_top_part_invariance`, `lemma7_two_row_deletion`, `lemma9_padding`), adapting Lemma 3.4 of Erickson et al. (2025) and Corollary 3.4 / Lemmas 3.5–3.6 of Monks (2009).
- **Certificate-assisted in the companion preprint (not formalized in this audited Lean package):** the 5 remaining main results — exact thresholds `N(3) = 11`, `N(4) = 13`, `N(5) = 15`, `N(6) = 18`, small-`k` multiset sharpness for `2 <= k <= 6`, and two-row thresholds `N_2(2..8)` — combine the Lean-proved lifting lemmas with archived independent finite computations. The Draft 3 companion bundle also includes an uncounted pure-kernel supplement (`lean-extra/`, proving `N_2(2) = 8`, `N_2(3) = 11`, and finite-base reductions) outside the audited `SytHookConjectureRefutation` library; it is intentionally excluded from this 16-theorem Palomar comparison and from the counted coverage above.
- **Open:** exact thresholds `N(k)` for `k >= 7` (Erickson et al. Conjecture 7.1: `N(k) <= k^2 + 2k`, open for `k >= 7`; companion-paper Conjecture 12: `N(k) = 3k` for `k >= 5`) and Conjecture 7.2 at `k = 7` on `15 <= n < N(7)`.
- **Packaging note:** Every module listed in the companion paper's `trust-boundary.json` `closure_hashes` (`SytHookConjectureRefutation.lean`, `Defs.lean`, `Basic.lean`, `Hooks.lean`, `TwoRow.lean`, and `TopPart.lean`) is present here under the same paths, alongside the verification and sanity modules `Verify.lean` and `Sanity.lean`. To match Palomar's `Challenge.lean` / `Solution.lean` comparator layout (`comparator.json`), the 16 frozen statements from `Spec.lean` appear verbatim in `Challenge.lean`, while the library modules export `*_impl` implementations delegated by `Solution.lean`; contents differ from the hashed files only by the `_impl` renames, Apache-2.0 license-line wording, and docstring wording, with zero change to any mathematical definition, statement, or proof.

## Build and Verification

```bash
lake build
lake env lean SytHookConjectureRefutation/Verify.lean
lake env lean SytHookConjectureRefutation/Sanity.lean
lake comparator --inadvisably-no-sandbox --config comparator.json
```

## Provenance and Review Status

Generated and checked by AI research agents built and directed by Tyler B. Hughes. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review will be performed on submission through the Palomar pipeline.
