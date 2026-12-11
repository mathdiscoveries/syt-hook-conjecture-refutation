/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache-2.0 license.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.MaxLeanMultisetK2K3
public import SytHookConjectureRefutation.MaxLeanMultisetK4A
public import SytHookConjectureRefutation.MaxLeanMultisetK4B
public import SytHookConjectureRefutation.MaxLeanK4

/-!
# Sharpness of arXiv:2307.13161v1 Conjecture 7.2 (`mM_k`) for Small `k` (Theorem 9) in Pure-Kernel Lean 4

Unconditionally proves in pure core Lean 4 (zero Mathlib, zero `sorry`, zero `native_decide`,
standard axioms `propext`, `Classical.choice`, `Quot.sound` only):
* `multiset_small_k_lower_bound`: for EVERY `2 ≤ k ≤ 6` and `2 ≤ n ≤ k + 3`,
  `¬ InjectiveMinorMultiset k n`;
* `theorem_multiset_k2`: `∀ n ≥ 2, InjectiveMinorMultiset 2 n ↔ 6 ≤ n`;
* `theorem_multiset_k3`: `∀ n ≥ 2, InjectiveMinorMultiset 3 n ↔ 7 ≤ n`;
* `theorem_multiset_k4`: `∀ n ≥ 2, InjectiveMinorMultiset 4 n ↔ 8 ≤ n`;
* Clean atomic reductions `multiset_k5_of_bases` and `multiset_k6_of_bases`.
-/

@[expose] public section

namespace SytHookConjectureRefutation.MaxLean

open SytHookConjectureRefutation

theorem multiset_k4_n8 : InjectiveMinorMultiset 4 8 :=
  injectiveMinorMultiset_of_checkWord 4 ms_k4_n8_m0 [ms_k4_n8_m4, ms_k4_n8_m3, ms_k4_n8_m2, ms_k4_n8_m1] k4_cover_8 ms_k4_n8_ok
theorem multiset_k4_n9 : InjectiveMinorMultiset 4 9 :=
  injectiveMinorMultiset_of_checkWord 5 ms_k4_n9_m0 [ms_k4_n9_m4, ms_k4_n9_m3, ms_k4_n9_m2, ms_k4_n9_m1] k4_cover_9 ms_k4_n9_ok
theorem multiset_k4_n10 : InjectiveMinorMultiset 4 10 :=
  injectiveMinorMultiset_of_checkWord 6 ms_k4_n10_m0 [ms_k4_n10_m4, ms_k4_n10_m3, ms_k4_n10_m2, ms_k4_n10_m1] k4_cover_10 ms_k4_n10_ok
theorem multiset_k4_n11 : InjectiveMinorMultiset 4 11 :=
  injectiveMinorMultiset_of_checkWord 7 ms_k4_n11_m0 [ms_k4_n11_m4, ms_k4_n11_m3, ms_k4_n11_m2, ms_k4_n11_m1] k4_cover_11 ms_k4_n11_ok
theorem multiset_k4_n12 : InjectiveMinorMultiset 4 12 :=
  injectiveMinorMultiset_of_checkWord 8 ms_k4_n12_m0 [ms_k4_n12_m4, ms_k4_n12_m3, ms_k4_n12_m2, ms_k4_n12_m1] k4_cover_12 ms_k4_n12_ok

/-- Unconditional pure-kernel sharpness of arXiv:2307.13161v1 Conjecture 7.2 for `k = 4`: `mM_4` is injective iff `n ≥ 8`. -/
theorem theorem_multiset_k4 (n : Nat) (hn : 2 ≤ n) :
    InjectiveMinorMultiset 4 n ↔ 8 ≤ n := by
  constructor
  · intro hinj
    by_cases h : 8 ≤ n
    · exact h
    · exact False.elim (multiset_small_k_lower_bound 4 n (by omega) (by omega) hn (by omega) hinj)
  · intro h8
    by_cases h13 : 13 ≤ n
    · exact injectiveMinorMultiset_of_injectiveMinorSet ((theorem_k4_threshold n hn).mpr h13)
    · have hcases : n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exact multiset_k4_n8
      · exact multiset_k4_n9
      · exact multiset_k4_n10
      · exact multiset_k4_n11
      · exact multiset_k4_n12

/-- Atomic reduction for `mM_5` (`InjectiveMinorMultiset 5 n ↔ 9 ≤ n`). -/
theorem multiset_k5_of_bases
    (hset : ∀ n, 15 ≤ n → InjectiveMinorSet 5 n)
    (hmid : ∀ n, 9 ≤ n → n ≤ 14 → InjectiveMinorMultiset 5 n)
    (n : Nat) (hn : 2 ≤ n) :
    InjectiveMinorMultiset 5 n ↔ 9 ≤ n := by
  constructor
  · intro hinj
    by_cases h : 9 ≤ n
    · exact h
    · exact False.elim (multiset_small_k_lower_bound 5 n (by omega) (by omega) hn (by omega) hinj)
  · intro h9
    by_cases h15 : 15 ≤ n
    · exact injectiveMinorMultiset_of_injectiveMinorSet (hset n h15)
    · exact hmid n h9 (by omega)

/-- Atomic reduction for `mM_6` (`InjectiveMinorMultiset 6 n ↔ 10 ≤ n`). -/
theorem multiset_k6_of_bases
    (hset : ∀ n, 18 ≤ n → InjectiveMinorSet 6 n)
    (hmid : ∀ n, 10 ≤ n → n ≤ 17 → InjectiveMinorMultiset 6 n)
    (n : Nat) (hn : 2 ≤ n) :
    InjectiveMinorMultiset 6 n ↔ 10 ≤ n := by
  constructor
  · intro hinj
    by_cases h : 10 ≤ n
    · exact h
    · exact False.elim (multiset_small_k_lower_bound 6 n (by omega) (by omega) hn (by omega) hinj)
  · intro h10
    by_cases h18 : 18 ≤ n
    · exact injectiveMinorMultiset_of_injectiveMinorSet (hset n h18)
    · exact hmid n h10 (by omega)

end SytHookConjectureRefutation.MaxLean
