# Refutation of Erickson et al. (JCTA 2025) SYT Reconstruction Conjecture 7.2 for Every k >= 8, General Lower Bound N(k) >= 3k, and Exact Thresholds N(2)..N(4), mM_2..mM_4, and N_2(2)..N_2(6)

Pure core Lean 4 (zero Mathlib imports, Lean `v4.35.0`) formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes ([ORCID](https://orcid.org/0000-0001-6221-9014))
- **Companion page:** https://mathdiscoveries.org/results/syt-hook-conjecture-refutation
- **Repository:** https://github.com/mathdiscoveries/syt-hook-conjecture-refutation
- **License:** Apache-2.0

## Scope and Coverage

- **Main results:** 9 of 13 unconditionally in pure core Lean 4 (69%, plus 8 supporting lemmas = 17 of 21 all proved claims completely in Lean; 21 compared Lean theorems, 564 audited pure-kernel declarations across 60 modules; zero Mathlib imports, zero `sorry`, zero `native_decide`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only) · 4 remaining certificate-assisted main results now partially proved unconditionally in Lean (`N(4) = 13`, `mM_2..mM_4` + all `2 <= k <= 6` multiset lower bounds, `N_2(2)..N_2(6)`) with atomic pure-kernel reductions above the remaining external-compute-scale bases (`N(5) = 15`, `N(6) = 18`, `mM_5`/`mM_6` intermediate checks, `N_2(7) = 21`, `N_2(8) = 24`).
- **Formalized in this Lean 4 package (`Challenge.lean` / `Solution.lean`, 21 compared theorems):**
  1. `theorem5_refute_conjecture_7_2`: refutes Conjecture 7.2 of Erickson et al. (*J. Combin. Theory Ser. A* 209, 2025) for every integer `k >= 8` under both the sequence-counted multiset map `mM_k` and the `k`-subset multiset map, via the explicit 12-entry hook pair (`1 2 3 6 10 11 / 4 / 5 / 7 / 8 / 9 / 12` and `1 5 6 8 12 / 2 / 3 / 4 / 7 / 9 / 10 / 11`) with exact subset multiplicities `{17, 42, 43, 66, 75, 79, 84, 89}` (sum `495`) and sequence multiplicities `8!` times those values (sum `19,958,400`), right-padded by every suffix `s in {R, C}^{k-8}`.
  2. `theorem6_no_additive_multiset_bound`: proves via Thue–Morse words `(A_j, B_j)` that no constant additive bound `n >= k + c` guarantees injectivity of `mM_k` for all `k` (`k >= 2^s - s` fails on `YT(k + s)` for every `s >= 2`), plus sharper OEIS A335892 hook witnesses for `YT(k + 5)` (`k >= 11`) and `YT(k + 6)` (`k >= 24`).
  3. `theorem4_general_lower_bound`: proves the universal two-row lower bound `N(k) >= N_2(k) >= 3k` for every `k >= 2` via the explicit block-word family of size `3k - 1` with exact `k`-minor set cardinality `(k + 4)(k - 1) / 2`.
  4. `theorem8ab_two_row_propagation`: proves two-row injectivity propagation from any `n_0 >= 3k - 1` to all `n >= n_0`, together with the `n <= 3k - 1` non-injectivity bound.
  5. `theorem1_k3_sharpness_and_n14_triple`: proves `M_3` non-injectivity for `2 <= n <= 10` (with 22 common `3`-minors at `n = 10`), proves that `((4, 4, 3, 2), (2, 3), (3, 2))` (0-based) is the unique ambiguous triple for `k = 3` and `n >= 11`, and separates all 22 depth-4 top-part branches at `n = 14` inside the pure Lean kernel.
  6. `theorem2_k4_lower_bound`: proves `M_4` non-injectivity for `2 <= n <= 12` via an explicit 12-entry two-row pair sharing 51 distinct `4`-minors.
  7. `theorem_k2_threshold`, `theorem_k3_threshold` (full Theorem 5), and `theorem_k4_threshold` (`k = 4` half of Theorem 7): unconditionally prove exact set-minor thresholds `N(2) = 8`, `N(3) = 11` (all 35,696 tableaux of `YT(11)`), and `N(4) = 13` (all 568,504 tableaux of `YT(13)` plus all 23 `k = 4` ambiguous triples for `10 <= n <= 23`) inside pure core Lean 4.
  8. `theorem_multiset_k2_to_k4_and_all_lower_bounds` (Theorem 9 core): proves sharp non-injectivity of `mM_k` for all `2 <= k <= 6` and `2 <= n <= k + 3`, and exact thresholds `mM_2` (`n >= 6`), `mM_3` (`n >= 7`), and `mM_4` (`n >= 8`).
  9. `theorem_tworow_thresholds_k2_to_k6` (Theorem 11 core): proves exact two-row set-minor thresholds `N_2(2) = 8`, `N_2(3) = 11`, `N_2(4) = 13`, `N_2(5) = 15`, and `N_2(6) = 18` (48,620 ballot words).
  10. `lemma8_hook_minor_multiset` and `lemma10_kdeck_hook_bridge`: exact hook minor multiset formula `k! * F_x(u)` / `F_x(u)` and the binary `s`-deck to hook-minor multiset bridge.
  11. Eight supporting lemmas (`lemma1_largest_entry`, `lemma2_monotone_in_k`, `lemma3_minor_shapes`, `lemma4_ambiguous_triples`, `lemma5_step_and_lifting`, `lemma6_top_part_invariance`, `lemma7_two_row_deletion`, `lemma9_padding`), adapting Lemma 3.4 of Erickson et al. (2025) and Corollary 3.4 / Lemmas 3.5–3.6 of Monks (2009).
- **Certificate-assisted in the companion preprint (with atomic pure-kernel reductions in `MaxLeanThresholds.lean`):** the 4 remaining partially certificate-assisted main results reduce inside pure core Lean 4 with zero unformalized proof glue to the large-state-space finite bases discharged by archived C and Python certificates: `N(5) = 15` (`YT(14)` has 2,390,480 tableaux), `N(6) = 18`, intermediate multiset checks for `mM_5` (`9 <= n <= 14`) and `mM_6` (`10 <= n <= 17`), and two-row bases `N_2(7) = 21` (352,716 words) and `N_2(8) = 24` (2,704,156 words).
- **Open:** exact thresholds `N(k)` for `k >= 7` (Erickson et al. Conjecture 7.1: `N(k) <= k^2 + 2k`, open for `k >= 7`; companion-paper Conjecture 12: `N(k) = 3k` for `k >= 5`) and Conjecture 7.2 at `k = 7` on `15 <= n < N(7)`.
- **Packaging note:** Every original base module (`Defs.lean`, `Basic.lean`, `Hooks.lean`, `TwoRow.lean`, `TopPart.lean`) and all 54 `MaxLean*.lean` modules are present here. To match Palomar's `Challenge.lean` / `Solution.lean` comparator layout (`comparator.json`), all 21 compared theorem statements appear verbatim in `Challenge.lean` and are delegated in `Solution.lean` (with the 16 original library implementations suffixed `*_impl`).

## Build and Verification

```bash
lake build
lake env lean SytHookConjectureRefutation/Verify.lean
lake env lean SytHookConjectureRefutation/Sanity.lean
lake comparator --inadvisably-no-sandbox --config comparator.json
```

## Prior Work and Antecedents

- **William Q. Erickson, Daniel Herden, Jonathan Meddaugh, Mark R. Sepanski, et al.**, *"Young tableau reconstruction via minors"* (`doi:10.1016/j.jcta.2024.105950`) — J. Combin. Theory Ser. A 209 (2025), 105950 (arXiv:2307.13161). Defines jeu de taquin deletion and sequence-counted multisets mM_k(T) (Section 2, Theorem 4.1), solves k = 2 with sharp bound N(2) = 8 (Theorem 6.1), proves the largest-entry minor-set...
- **Maria Monks**, *"The solution to the partition reconstruction problem"* (`doi:10.1016/j.jcta.2007.12.012`) — J. Combin. Theory Ser. A 116 (2009), no. 1, 76-91 (Zbl 1228.05047). Poses the SYT set-reconstruction problem (Subsection 4.3) and proves the partition ambiguity criterion and k^2 + 2k - 1 bound (Corollary 3.4, Lemmas 3.5-3.6) adapted and proved in...
- **B. Manvel, A. Meyerowitz, A. Schwenk, K. Smith, and P. Stockmeyer**, *"Reconstruction of sequences"* (`doi:10.1016/0012-365X(91)90026-X`) — Discrete Math. 94 (1991), no. 3, 209-219 (read in full from the Elsevier open-archive copy, 11 pp.). Lemma 5 (p. 213) and Example 3 (p. 214) establish the binary Thue-Morse doubling construction giving S(k) <= 2^k, and Example 4(b)-(d) (p. 214) give...
- **Jonas Golm, Mina Nahvi, Ryan Gabrys, and Olgica Milenkovic**, *"The gapped k-deck problem"* (`https://arxiv.org/abs/2201.12671`) — arXiv:2201.12671v2 (also in Proc. IEEE ISIT 2022, 49-54; read in full from arXiv:2201.12671v2). Lemma 1 (crediting Manvel et al., Discrete Math. 94, 1991, listed separately above as independently-proves) gives the binary doubling identity adapted and...
- **Alan J. Cain and Erkko Lehtonen**, *"Reconstructing Young tableaux"* (`doi:10.1016/j.jcta.2021.105578`) — J. Combin. Theory Ser. A 187 (2022), 105578 (arXiv:2101.11995). Solves k = 1 with sharp bound N(1) = 5 (Theorem 3.7, Corollary 4.1) and poses Open Problem 5.1 for k >= 2 sets and multisets; read in full from arXiv:2101.11995.
- **Johan Chrisnata, Han Mao Kiah, Sankeerth Rao, Alexander Vardy, et al.**, *"On the number of distinct k-decks: enumeration and bounds"* (`doi:10.1109/ISCIT.2019.8905191`) — Proc. 19th Int. Symp. Commun. Inf. Technol. (ISCIT), IEEE, 2019, 519-524 (read in full from NSF public-access copy). Proves S(6) = 30 computationally (Theorem 7) and cites Manvel et al. Example 4 for S(6) <= 30 (Theorem 3); Theorem 3 (S(6) <= 30) is...
- **OEIS Foundation Inc.**, *"OEIS A335892: Smallest value of N such that two distinct binary words of length N share the same n-deck"* (`https://oeis.org/A335892`) — Provides minimal equal-s-deck binary word pairs for s = 4 (length 12), s = 5 (length 16), and s = 6 (length 30) verified directly inside the Lean 4 kernel in theorem5_refute_conjecture_7_2 and theorem6_no_additive_multiset_bound; read in full.

## Provenance and Review Status

Generated and checked by AI research agents built and directed by Tyler B. Hughes. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review will be performed on submission through the Palomar pipeline.
