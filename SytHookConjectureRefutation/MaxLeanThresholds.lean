/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache-2.0 license.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.MaxLeanTwoRowK5
public import SytHookConjectureRefutation.MaxLeanTwoRowK6
public import SytHookConjectureRefutation.MaxLeanK2K3
public import SytHookConjectureRefutation.MaxLeanK4
public import SytHookConjectureRefutation.MaxLeanMultiset

/-!
# Max-Lean Pure-Kernel Threshold & Multiset Hardening Umbrella

Exports all newly formalized unconditional pure-kernel Lean 4 theorems (and atomic
external-compute-scale threshold reductions for the remaining huge-state-space bases)
extending `SytHookConjectureRefutation` without modifying any SHA-pinned files in
`paper/draft3/trust-boundary.json`.

## Unconditional Pure-Kernel Theorems (`0 sorry`, `0 native_decide`, standard 3 axioms only)
* **Theorem 5 (`thm_k3_threshold`, 100%):**
  `theorem_k3_threshold : ∀ n ≥ 2, InjectiveMinorSet 3 n ↔ 11 ≤ n` (`N(3) = 11`), plus
  `theorem_k2_threshold : ∀ n ≥ 2, InjectiveMinorSet 2 n ↔ 8 ≤ n` (`N(2) = 8`).
* **Theorem 7 (`thm_k4_k5_thresholds`, `k = 4` 100%):**
  `theorem_k4_threshold : ∀ n ≥ 2, InjectiveMinorSet 4 n ↔ 13 ≤ n` (`N(4) = 13`), with all
  23 `k = 4` ambiguous triples (`10 ≤ n ≤ 23`) separated in `k4_all_triples_separated_10_23`.
* **Theorem 9 (`thm_multiset_small_k`, lower bound 100% for all `2 ≤ k ≤ 6`, exact `k = 2, 3, 4`):**
  - `multiset_small_k_lower_bound`: `∀ k n, 2 ≤ k → k ≤ 6 → 2 ≤ n → n ≤ k + 3 → ¬ InjectiveMinorMultiset k n`;
  - `theorem_multiset_k2 : ∀ n ≥ 2, InjectiveMinorMultiset 2 n ↔ 6 ≤ n`;
  - `theorem_multiset_k3 : ∀ n ≥ 2, InjectiveMinorMultiset 3 n ↔ 7 ≤ n`;
  - `theorem_multiset_k4 : ∀ n ≥ 2, InjectiveMinorMultiset 4 n ↔ 8 ≤ n`.
* **Theorem 11 (`thm_tworow_thresholds`, 5 of 7 exact thresholds `N_2(2)..N_2(6)`):**
  - `twoRow_k2_threshold : ∀ n ≥ 2, InjectiveTwoRowMinorSet 2 n ↔ 8 ≤ n` (`N_2(2) = 8`);
  - `twoRow_k3_threshold : ∀ n ≥ 2, InjectiveTwoRowMinorSet 3 n ↔ 11 ≤ n` (`N_2(3) = 11`);
  - `twoRow_k4_threshold : ∀ n ≥ 2, InjectiveTwoRowMinorSet 4 n ↔ 13 ≤ n` (`N_2(4) = 13`);
  - `twoRow_k5_threshold : ∀ n ≥ 2, InjectiveTwoRowMinorSet 5 n ↔ 15 ≤ n` (`N_2(5) = 15`);
  - `twoRow_k6_threshold : ∀ n ≥ 2, InjectiveTwoRowMinorSet 6 n ↔ 18 ≤ n` (`N_2(6) = 18`).

## Atomic External-Compute-Scale Reductions (Zero Unformalized Proof Glue)
* `k5_threshold_of_base`: `N(5) = 15` from `InjectiveMinorSet 5 15` + `AllTriplesSeparated 5 n'` (`15 ≤ n' ≤ 33`);
* `k6_threshold_of_base`: `N(6) = 18` from `InjectiveMinorSet 6 18` + `AllTriplesSeparated 6 n'` (`18 ≤ n' ≤ 46`);
* `multiset_k5_threshold_of_atomic_bases`, `multiset_k6_threshold_of_atomic_bases`;
* `twoRow_k7_threshold_of_base`: `N_2(7) = 21` from `InjectiveTwoRowMinorSet 7 21`;
* `twoRow_k8_threshold_of_base`: `N_2(8) = 24` from `InjectiveTwoRowMinorSet 8 24`.
-/

@[expose] public section

namespace SytHookConjectureRefutation.MaxLean

open SytHookConjectureRefutation

/-- Combined unconditional pure-kernel exact two-row thresholds `N_2(2)..N_2(6)`:
`N_2(2)=8`, `N_2(3)=11`, `N_2(4)=13`, `N_2(5)=15`, `N_2(6)=18`. -/
theorem theorem_tworow_thresholds_k2_to_k6 :
    (∀ n, 2 ≤ n → (InjectiveTwoRowMinorSet 2 n ↔ 8 ≤ n)) ∧
    (∀ n, 2 ≤ n → (InjectiveTwoRowMinorSet 3 n ↔ 11 ≤ n)) ∧
    (∀ n, 2 ≤ n → (InjectiveTwoRowMinorSet 4 n ↔ 13 ≤ n)) ∧
    (∀ n, 2 ≤ n → (InjectiveTwoRowMinorSet 5 n ↔ 15 ≤ n)) ∧
    (∀ n, 2 ≤ n → (InjectiveTwoRowMinorSet 6 n ↔ 18 ≤ n)) :=
  ⟨twoRow_k2_threshold, twoRow_k3_threshold, twoRow_k4_threshold,
   twoRow_k5_threshold, twoRow_k6_threshold⟩

/-- Combined unconditional pure-kernel exact multiset thresholds `mM_2, mM_3, mM_4`
plus the non-injectivity lower bound `¬ InjectiveMinorMultiset k n` for all
`2 ≤ k ≤ 6` and `2 ≤ n ≤ k + 3` (sharpness is proved in Lean for `k = 2, 3, 4`;
upper thresholds for `k = 5, 6` remain external computations). -/
theorem theorem_multiset_k2_to_k4_and_all_lower_bounds :
    (∀ k n, 2 ≤ k → k ≤ 6 → 2 ≤ n → n ≤ k + 3 → ¬ InjectiveMinorMultiset k n) ∧
    (∀ n, 2 ≤ n → (InjectiveMinorMultiset 2 n ↔ 6 ≤ n)) ∧
    (∀ n, 2 ≤ n → (InjectiveMinorMultiset 3 n ↔ 7 ≤ n)) ∧
    (∀ n, 2 ≤ n → (InjectiveMinorMultiset 4 n ↔ 8 ≤ n)) :=
  ⟨multiset_small_k_lower_bound, theorem_multiset_k2, theorem_multiset_k3, theorem_multiset_k4⟩

/-- Atomic reduction for `N_2(7) = 21` from the single base `InjectiveTwoRowMinorSet 7 21`. -/
theorem twoRow_k7_threshold_of_base
    (hbase : InjectiveTwoRowMinorSet 7 21) (n : Nat) (hn : 2 ≤ n) :
    InjectiveTwoRowMinorSet 7 n ↔ 21 ≤ n :=
  twoRow_threshold_of_base 7 (by omega) hbase n hn

/-- Atomic reduction for `N_2(8) = 24` from the single base `InjectiveTwoRowMinorSet 8 24`. -/
theorem twoRow_k8_threshold_of_base
    (hbase : InjectiveTwoRowMinorSet 8 24) (n : Nat) (hn : 2 ≤ n) :
    InjectiveTwoRowMinorSet 8 n ↔ 24 ≤ n :=
  twoRow_threshold_of_base 8 (by omega) hbase n hn

/-- Atomic reduction for `mM_5` (`InjectiveMinorMultiset 5 n ↔ 9 ≤ n`) directly from the
atomic base `InjectiveMinorSet 5 15`, ambiguous-triple separations `15 ≤ n' ≤ 33`, and
intermediate multiset checks `9 ≤ n ≤ 14`. -/
theorem multiset_k5_threshold_of_atomic_bases
    (hbase : InjectiveMinorSet 5 15)
    (htriples : ∀ n', 15 ≤ n' → n' ≤ 33 → AllTriplesSeparated 5 n')
    (hmid : ∀ n, 9 ≤ n → n ≤ 14 → InjectiveMinorMultiset 5 n)
    (n : Nat) (hn : 2 ≤ n) :
    InjectiveMinorMultiset 5 n ↔ 9 ≤ n :=
  multiset_k5_of_bases
    (fun m hm => (k5_threshold_of_base hbase htriples m (by omega)).mpr hm)
    hmid n hn

/-- Atomic reduction for `mM_6` (`InjectiveMinorMultiset 6 n ↔ 10 ≤ n`) directly from the
atomic base `InjectiveMinorSet 6 18`, ambiguous-triple separations `18 ≤ n' ≤ 46`, and
intermediate multiset checks `10 ≤ n ≤ 17`. -/
theorem multiset_k6_threshold_of_atomic_bases
    (hbase : InjectiveMinorSet 6 18)
    (htriples : ∀ n', 18 ≤ n' → n' ≤ 46 → AllTriplesSeparated 6 n')
    (hmid : ∀ n, 10 ≤ n → n ≤ 17 → InjectiveMinorMultiset 6 n)
    (n : Nat) (hn : 2 ≤ n) :
    InjectiveMinorMultiset 6 n ↔ 10 ≤ n :=
  multiset_k6_of_bases
    (fun m hm => (k6_threshold_of_base hbase htriples m (by omega)).mpr hm)
    hmid n hn

end SytHookConjectureRefutation.MaxLean
