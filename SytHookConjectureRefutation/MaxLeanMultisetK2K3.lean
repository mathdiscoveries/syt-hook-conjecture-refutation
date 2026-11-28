/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache-2.0 license.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.MaxLeanSYTMasked
public import SytHookConjectureRefutation.MaxLeanK2K3

@[expose] public section

namespace SytHookConjectureRefutation.MaxLean

open SytHookConjectureRefutation

theorem multiset_not_inj_k2_n5 : ¬ InjectiveMinorMultiset 2 5 :=
  not_injectiveMinorMultiset_of_pair 3 2
    [[1, 2, 5], [3, 4]] [[1, 3, 5], [2, 4]] (by decide +kernel)

theorem multiset_not_inj_k3_n6 : ¬ InjectiveMinorMultiset 3 6 :=
  not_injectiveMinorMultiset_of_pair 3 3
    [[1, 2, 3], [4, 5, 6]] [[1, 2, 5], [3, 4, 6]] (by decide +kernel)

theorem multiset_not_inj_k4_n7 : ¬ InjectiveMinorMultiset 4 7 :=
  not_injectiveMinorMultiset_of_pair 3 4
    [[1, 2, 3, 4, 7], [5], [6]] [[1, 4, 5, 6], [2], [3], [7]] (by decide +kernel)

/-- Complete unconditional lower bound of Theorem 9: for all `2 ≤ k ≤ 6` and `2 ≤ n ≤ k + 3`,
the `k`-minor multiset map `mM_k` is NOT injective on `YT(n)`. -/
theorem multiset_small_k_lower_bound (k n : Nat) (hk2 : 2 ≤ k) (hk6 : k ≤ 6)
    (hn2 : 2 ≤ n) (hn : n ≤ k + 3) :
    ¬ InjectiveMinorMultiset k n := by
  by_cases hle2 : n ≤ k + 2
  · exact theorem6_no_additive_multiset_bound_impl.2.1 2 k n (by omega) (by omega) hn2 hle2
  · have hneq : n = k + 3 := by omega
    subst hneq
    by_cases hk5 : 5 ≤ k
    · exact theorem6_no_additive_multiset_bound_impl.2.1 3 k (k + 3) (by omega) (by omega) hn2 (Nat.le_refl _)
    · have hkcases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hkcases with rfl | rfl | rfl
      · exact multiset_not_inj_k2_n5
      · exact multiset_not_inj_k3_n6
      · exact multiset_not_inj_k4_n7

def ms_k2_n6_m0 : SMask :=
  let s0_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.leaf, SMask.leaf]), s0_0]), (SMask.node [s0_0, SMask.empty, (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])])])])

def ms_k2_n6_m1 : SMask :=
  let s1_0 := (SMask.node [SMask.empty, SMask.leaf])
  let s1_1 := (SMask.node [SMask.leaf, SMask.leaf])
  let s1_2 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf])
  let s1_3 := (SMask.node [SMask.empty, SMask.leaf, SMask.empty, SMask.leaf])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [s1_0, s1_1]), (SMask.node [s1_1, s1_2, s1_0])]), (SMask.node [(SMask.node [s1_0, s1_2, s1_3]), SMask.empty, (SMask.node [s1_3, SMask.empty, SMask.empty, (SMask.node [SMask.leaf])])])])])

def ms_k2_n6_m2 : SMask :=
  let s2_0 := (SMask.node [SMask.empty, SMask.leaf])
  let s2_1 := (SMask.node [SMask.empty, SMask.empty, SMask.leaf])
  let s2_2 := (SMask.node [s2_0, SMask.empty, s2_1])
  (SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [(SMask.node [s2_0, (SMask.node [SMask.leaf, SMask.leaf])]), s2_2, (SMask.node [SMask.empty, s2_1])])]), (SMask.node [(SMask.node [(SMask.node [SMask.empty, s2_0]), s2_2, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.leaf, SMask.leaf]), SMask.empty, s2_0])])])])])

theorem ms_k2_n6_ok : checkMaskedMultisetInjective 4 ms_k2_n6_m0 [ms_k2_n6_m2, ms_k2_n6_m1] (sytTrieCollidingClasses 4 2) = true := by
  decide +kernel

def ms_k2_n7_m0 : SMask :=
  let s0_0 := (SMask.node [(SMask.node [SMask.leaf, SMask.leaf]), (SMask.node [SMask.leaf, SMask.empty, SMask.leaf]), (SMask.node [SMask.empty, SMask.leaf, SMask.empty, SMask.leaf])])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.leaf])]), s0_0]), (SMask.node [s0_0, SMask.empty, (SMask.node [(SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.leaf])])])])])

def ms_k2_n7_m1 : SMask :=
  let s1_0 := (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.leaf])]), (SMask.node [(SMask.node [SMask.leaf, SMask.leaf]), SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.leaf, SMask.leaf])]), (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.leaf])])])
  (SMask.node [(SMask.node [(SMask.node [SMask.empty, s1_0]), (SMask.node [s1_0])])])

def ms_k2_n7_m2 : SMask :=
  let s2_0 := (SMask.node [SMask.empty, (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.leaf])]), SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.leaf])])])])
  (SMask.node [(SMask.node [(SMask.node [SMask.empty, s2_0]), (SMask.node [s2_0])])])

theorem ms_k2_n7_ok : checkMaskedMultisetInjective 5 ms_k2_n7_m0 [ms_k2_n7_m2, ms_k2_n7_m1] (sytTrieCollidingClasses 5 2) = true := by
  decide +kernel

def ms_k3_n7_m0 : SMask :=
  let s0_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.leaf, SMask.leaf]), s0_0]), (SMask.node [s0_0, SMask.empty, (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])])])])

def ms_k3_n7_m1 : SMask :=
  let s1_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s1_1 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s1_2 := (SMask.node [s1_0, (SMask.node [SMask.leaf, SMask.empty, SMask.leaf]), s1_1])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.leaf, SMask.leaf]), s1_0]), s1_2]), (SMask.node [s1_2, SMask.empty, (SMask.node [s1_1, SMask.empty, SMask.empty, (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])])])])])

def ms_k3_n7_m2 : SMask :=
  let s2_0 := (SMask.node [SMask.leaf, SMask.leaf])
  let s2_1 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s2_2 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s2_3 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.leaf])
  let s2_4 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s2_5 := (SMask.node [(SMask.node [s2_1, s2_1, s2_2]), (SMask.node [s2_1, SMask.empty, s2_3]), (SMask.node [s2_2, s2_3, SMask.empty, s2_4])])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [s2_0, s2_1]), (SMask.node [s2_1, s2_1, s2_0])]), s2_5]), (SMask.node [s2_5, SMask.empty, (SMask.node [(SMask.node [(SMask.node [SMask.empty, SMask.leaf, SMask.empty, SMask.leaf]), s2_3, SMask.empty, s2_4]), SMask.empty, SMask.empty, (SMask.node [s2_4, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])])])])])])

def ms_k3_n7_m3 : SMask :=
  let s3_0 := (SMask.node [SMask.leaf, SMask.leaf])
  let s3_1 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s3_2 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf])
  let s3_3 := (SMask.node [SMask.empty, SMask.leaf, SMask.leaf])
  let s3_4 := (SMask.node [s3_1, s3_2, s3_1])
  let s3_5 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.leaf])
  let s3_6 := (SMask.node [(SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf]), s3_5, SMask.empty, s3_0])
  let s3_7 := (SMask.node [SMask.empty, SMask.leaf, SMask.leaf, SMask.leaf])
  let s3_8 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s3_9 := (SMask.node [(SMask.node [s3_3, s3_2, s3_1]), SMask.empty, (SMask.node [s3_7, SMask.empty, s3_8, s3_2])])
  let s3_10 := (SMask.node [SMask.empty, SMask.leaf, SMask.empty, SMask.leaf])
  let s3_11 := (SMask.node [s3_10, s3_5, SMask.empty, (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])])
  let s3_12 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.empty, SMask.leaf])
  let s3_13 := (SMask.node [s3_7, SMask.empty, s3_8, s3_12])
  let s3_14 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s3_15 := (SMask.node [SMask.empty, SMask.empty, SMask.leaf, SMask.empty, SMask.leaf])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [(SMask.node [SMask.leaf]), s3_0])]), (SMask.node [(SMask.node [s3_1, s3_0, (SMask.node [SMask.leaf])]), (SMask.node [s3_1, (SMask.node [SMask.leaf]), s3_2]), (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.leaf])])])]), (SMask.node [(SMask.node [(SMask.node [s3_3, s3_1, s3_0]), s3_4, s3_6]), s3_9, (SMask.node [s3_11, s3_13, SMask.empty, (SMask.node [s3_14, s3_15])])])]), (SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, s3_0, (SMask.node [SMask.leaf])]), s3_4, s3_6]), s3_9, (SMask.node [s3_11, s3_13, SMask.empty, (SMask.node [(SMask.node [SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf]), s3_12, SMask.empty, SMask.empty, s3_0])])]), SMask.empty, (SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.leaf])]), (SMask.node [s3_10, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.leaf]), s3_12]), SMask.empty, (SMask.node [s3_14, s3_15, SMask.empty, SMask.empty, (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])])]), SMask.empty, SMask.empty, (SMask.node [(SMask.node [SMask.empty, s3_15, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])])])])])])])

theorem ms_k3_n7_ok : checkMaskedMultisetInjective 4 ms_k3_n7_m0 [ms_k3_n7_m3, ms_k3_n7_m2, ms_k3_n7_m1] (sytTrieCollidingClasses 4 3) = true := by
  decide +kernel

def ms_k3_n8_m0 : SMask :=
  let s0_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s0_1 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s0_2 := (SMask.node [s0_0, (SMask.node [SMask.leaf, SMask.empty, SMask.leaf]), s0_1])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.leaf, SMask.leaf]), s0_0]), s0_2]), (SMask.node [s0_2, SMask.empty, (SMask.node [s0_1, SMask.empty, SMask.empty, (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])])])])])

def ms_k3_n8_m1 : SMask :=
  let s1_0 := (SMask.node [SMask.leaf, SMask.leaf])
  let s1_1 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s1_2 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s1_3 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.leaf])
  let s1_4 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s1_5 := (SMask.node [(SMask.node [s1_1, s1_1, s1_2]), (SMask.node [s1_1, SMask.empty, s1_3]), (SMask.node [s1_2, s1_3, SMask.empty, s1_4])])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [s1_0, s1_0]), (SMask.node [s1_1, s1_1, s1_0])]), s1_5]), (SMask.node [s1_5, SMask.empty, (SMask.node [(SMask.node [(SMask.node [SMask.empty, SMask.leaf, SMask.empty, SMask.leaf]), s1_3, SMask.empty, s1_4]), SMask.empty, SMask.empty, (SMask.node [(SMask.node [SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf]), SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])])])])])])

def ms_k3_n8_m2 : SMask :=
  let s2_0 := (SMask.node [SMask.leaf, SMask.leaf])
  let s2_1 := (SMask.node [SMask.empty, s2_0])
  let s2_2 := (SMask.node [s2_0, s2_0])
  let s2_3 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf])
  let s2_4 := (SMask.node [SMask.empty, SMask.leaf, SMask.leaf])
  let s2_5 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s2_6 := (SMask.node [s2_5, s2_3, s2_5])
  let s2_7 := (SMask.node [SMask.empty, SMask.leaf])
  let s2_8 := (SMask.node [s2_7, s2_5])
  let s2_9 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.leaf])
  let s2_10 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s2_11 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.empty, SMask.leaf])
  let s2_12 := (SMask.node [(SMask.node [s2_5, s2_3, s2_9]), SMask.empty, (SMask.node [s2_9, SMask.empty, s2_10, s2_11])])
  let s2_13 := (SMask.node [SMask.empty, SMask.leaf, SMask.leaf, SMask.leaf])
  let s2_14 := (SMask.node [SMask.empty, s2_13, SMask.empty, s2_7])
  let s2_15 := (SMask.node [s2_13, SMask.empty, s2_10, s2_11])
  let s2_16 := (SMask.node [SMask.empty, SMask.empty, SMask.leaf, SMask.empty, SMask.leaf])
  let s2_17 := (SMask.node [SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s2_18 := (SMask.node [SMask.empty, s2_16, SMask.empty, SMask.empty, s2_17])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [s2_1, s2_2]), (SMask.node [s2_2, (SMask.node [s2_0, s2_3, s2_4]), (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.leaf])])])]), (SMask.node [(SMask.node [s2_2, s2_6, s2_8]), s2_12, (SMask.node [s2_14, s2_15, SMask.empty, (SMask.node [SMask.empty, s2_16])])])]), (SMask.node [(SMask.node [(SMask.node [s2_1, s2_6, s2_8]), s2_12, (SMask.node [s2_14, s2_15, SMask.empty, s2_18])]), SMask.empty, (SMask.node [(SMask.node [(SMask.node [SMask.empty, s2_7]), (SMask.node [s2_4, SMask.empty, s2_10, s2_16]), SMask.empty, s2_18]), SMask.empty, SMask.empty, (SMask.node [s2_18, SMask.empty, SMask.empty, SMask.empty, (SMask.node [s2_17])])])])])])

def ms_k3_n8_m3 : SMask :=
  let s3_0 := (SMask.node [SMask.leaf, SMask.leaf])
  let s3_1 := (SMask.node [SMask.empty, s3_0])
  let s3_2 := (SMask.node [SMask.empty, SMask.leaf])
  let s3_3 := (SMask.node [SMask.empty, s3_2])
  let s3_4 := (SMask.node [SMask.empty, SMask.empty, SMask.leaf])
  let s3_5 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s3_6 := (SMask.node [SMask.empty, SMask.leaf, SMask.leaf])
  let s3_7 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s3_8 := (SMask.node [SMask.empty, SMask.leaf, SMask.empty, SMask.leaf])
  let s3_9 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.leaf, SMask.leaf])
  let s3_10 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.leaf, SMask.leaf])
  let s3_11 := (SMask.node [SMask.empty, SMask.empty, s3_10])
  let s3_12 := (SMask.node [SMask.empty, s3_4])
  let s3_13 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf])
  let s3_14 := (SMask.node [SMask.empty, SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s3_15 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s3_16 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, (SMask.node [(SMask.node [SMask.leaf]), (SMask.node [SMask.leaf])])])]), (SMask.node [(SMask.node [s3_1, (SMask.node [s3_0, (SMask.node [SMask.leaf])])]), (SMask.node [(SMask.node [(SMask.node [SMask.leaf]), s3_0]), (SMask.node [(SMask.node [SMask.leaf])])])])]), (SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.leaf])]), (SMask.node [s3_0, s3_0])]), (SMask.node [(SMask.node [s3_2, s3_0]), (SMask.node [s3_2])]), (SMask.node [s3_3, (SMask.node [s3_2, s3_4, s3_2])])]), (SMask.node [(SMask.node [s3_1, (SMask.node [s3_5, SMask.empty, (SMask.node [SMask.leaf])]), (SMask.node [s3_6, (SMask.node [SMask.leaf]), (SMask.node [SMask.leaf])])]), SMask.empty, (SMask.node [(SMask.node [SMask.empty, s3_7, s3_8, s3_6]), SMask.empty, (SMask.node [s3_8, SMask.empty, SMask.empty, s3_9]), s3_11])]), (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s3_2, s3_4]), SMask.empty, s3_12]), (SMask.node [(SMask.node [SMask.empty, SMask.empty, s3_2]), SMask.empty, (SMask.node [s3_2, SMask.empty, SMask.empty, s3_7]), s3_11])])])]), (SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [s3_1, (SMask.node [s3_2, SMask.empty, s3_4]), s3_12]), (SMask.node [s3_3, (SMask.node [s3_2, s3_4])])]), (SMask.node [(SMask.node [s3_1, (SMask.node [s3_5, SMask.empty, s3_13]), (SMask.node [s3_6, s3_13, (SMask.node [SMask.leaf])])]), SMask.empty, (SMask.node [(SMask.node [SMask.empty, s3_7, s3_7, s3_6]), SMask.empty, (SMask.node [s3_7, SMask.empty, SMask.empty, s3_9]), s3_11])]), (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, s3_4, s3_2, s3_4]), SMask.empty, s3_12]), (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_7]), (SMask.node [SMask.empty, SMask.empty, s3_10, SMask.empty, s3_4])]), SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s3_10, SMask.empty, s3_14]), SMask.empty, SMask.empty, (SMask.node [SMask.empty, s3_15])])])]), SMask.empty, (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_16]), (SMask.node [SMask.empty, SMask.empty, s3_10, SMask.empty, s3_15])]), SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s3_16, SMask.empty, s3_14]), SMask.empty, SMask.empty, (SMask.node [SMask.empty, s3_14])])]), SMask.empty, SMask.empty, (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s3_16, SMask.empty, s3_15])])])])])])])

theorem ms_k3_n8_ok : checkMaskedMultisetInjective 5 ms_k3_n8_m0 [ms_k3_n8_m3, ms_k3_n8_m2, ms_k3_n8_m1] c3N8Classes = true := by
  decide +kernel

def ms_k3_n9_m0 : SMask :=
  let s0_0 := (SMask.node [SMask.leaf, SMask.leaf])
  let s0_1 := (SMask.node [s0_0, s0_0])
  let s0_2 := (SMask.node [SMask.empty, SMask.empty, SMask.leaf, SMask.leaf])
  let s0_3 := (SMask.node [SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s0_4 := (SMask.node [SMask.empty, s0_2, SMask.empty, s0_3])
  let s0_5 := (SMask.node [s0_1, (SMask.node [s0_0, SMask.empty, s0_2]), s0_4])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, SMask.leaf]), s0_0]), s0_1]), s0_5]), (SMask.node [s0_5, SMask.empty, (SMask.node [s0_4, SMask.empty, SMask.empty, (SMask.node [s0_3, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.leaf])])])])])])

def ms_k3_n9_m1 : SMask :=
  let s1_0 := (SMask.node [SMask.empty, SMask.leaf])
  let s1_1 := (SMask.node [SMask.leaf, SMask.leaf])
  let s1_2 := (SMask.node [s1_0, s1_1])
  let s1_3 := (SMask.node [s1_0])
  let s1_4 := (SMask.node [s1_1, (SMask.node [SMask.leaf])])
  let s1_5 := (SMask.node [SMask.empty, SMask.empty, SMask.leaf, SMask.empty, SMask.leaf])
  let s1_6 := (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.leaf]), s1_5])
  let s1_7 := (SMask.node [SMask.empty, s1_5, SMask.empty, SMask.empty, s1_0])
  let s1_8 := (SMask.node [(SMask.node [s1_2, s1_4]), (SMask.node [s1_4, SMask.empty, s1_6]), (SMask.node [SMask.empty, s1_6, SMask.empty, s1_7])])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, s1_0]), s1_2]), (SMask.node [s1_2, s1_3])]), s1_8]), (SMask.node [s1_8, SMask.empty, (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.leaf])]), SMask.empty, s1_7]), SMask.empty, SMask.empty, (SMask.node [s1_7, SMask.empty, SMask.empty, SMask.empty, s1_3])])])])])

def ms_k3_n9_m2 : SMask :=
  let s2_0 := (SMask.node [SMask.empty, SMask.leaf])
  let s2_1 := (SMask.node [SMask.empty, s2_0])
  let s2_2 := (SMask.node [s2_0])
  let s2_3 := (SMask.node [SMask.leaf, SMask.leaf])
  let s2_4 := (SMask.node [s2_0, s2_3])
  let s2_5 := (SMask.node [s2_4, s2_2])
  let s2_6 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.leaf, SMask.leaf])
  let s2_7 := (SMask.node [SMask.empty, SMask.empty, SMask.leaf])
  let s2_8 := (SMask.node [(SMask.node [(SMask.node [s2_0, (SMask.node [SMask.leaf])]), (SMask.node [s2_3])]), SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s2_6]), (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf]), SMask.empty, s2_7])])])
  let s2_9 := (SMask.node [SMask.empty, SMask.empty, s2_6, SMask.empty, s2_7])
  let s2_10 := (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.leaf])]), s2_9])
  let s2_11 := (SMask.node [SMask.empty, s2_7])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [s2_1, s2_2])])]), (SMask.node [(SMask.node [(SMask.node [s2_1, s2_4]), s2_5]), s2_8, (SMask.node [SMask.empty, s2_10])])]), (SMask.node [(SMask.node [(SMask.node [SMask.empty, s2_5]), s2_8, (SMask.node [SMask.empty, s2_10, SMask.empty, (SMask.node [SMask.empty, s2_9, SMask.empty, SMask.empty, s2_11])])]), SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s2_7]), SMask.empty, SMask.empty, s2_11])])])])])])

def ms_k3_n9_m3 : SMask :=
  let s3_0 := (SMask.node [SMask.empty, SMask.leaf])
  let s3_1 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s3_2 := (SMask.node [(SMask.node [SMask.empty, (SMask.node [(SMask.node [s3_0, (SMask.node [SMask.leaf])])])]), SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf]), s3_1])])])])
  (SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [(SMask.node [SMask.empty, s3_0]), (SMask.node [s3_0])])])]), s3_2])]), (SMask.node [(SMask.node [SMask.empty, s3_2, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_1]), SMask.empty, (SMask.node [SMask.empty, SMask.empty, s3_1])])])])])])])])

theorem ms_k3_n9_ok : checkMaskedMultisetInjective 6 ms_k3_n9_m0 [ms_k3_n9_m3, ms_k3_n9_m2, ms_k3_n9_m1] c3N9Classes = true := by
  decide +kernel

def ms_k3_n10_m0 : SMask :=
  let s0_0 := (SMask.node [(SMask.node [SMask.leaf, SMask.leaf]), (SMask.node [SMask.leaf])])
  let s0_1 := (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.leaf]), (SMask.node [SMask.empty, SMask.empty, SMask.leaf, SMask.empty, SMask.leaf])])
  let s0_2 := (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf]), SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])])
  let s0_3 := (SMask.node [(SMask.node [s0_0, s0_0]), (SMask.node [s0_0, SMask.empty, s0_1]), (SMask.node [SMask.empty, s0_1, SMask.empty, s0_2])])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.leaf])])]), (SMask.node [s0_0])]), s0_3]), (SMask.node [s0_3, SMask.empty, (SMask.node [(SMask.node [SMask.empty, SMask.empty, SMask.empty, s0_2]), SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [(SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])])])])])])])

def ms_k3_n10_m1 : SMask :=
  let s1_0 := (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.leaf])])])
  let s1_1 := (SMask.node [SMask.leaf, SMask.leaf])
  let s1_2 := (SMask.node [s1_1, (SMask.node [SMask.leaf])])
  let s1_3 := (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf]), SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])])
  let s1_4 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])])])
  let s1_5 := (SMask.node [(SMask.node [s1_0, (SMask.node [s1_2])]), (SMask.node [(SMask.node [s1_2, (SMask.node [s1_1])]), SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.leaf, SMask.leaf])]), s1_3])]), (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s1_3]), SMask.empty, s1_4])])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [s1_0])]), s1_5]), (SMask.node [s1_5, SMask.empty, (SMask.node [(SMask.node [SMask.empty, SMask.empty, SMask.empty, s1_4])])])])])

def ms_k3_n10_m2 : SMask :=
  let s2_0 := (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.leaf])])])
  let s2_1 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])])])
  let s2_2 := (SMask.node [(SMask.node [SMask.empty, (SMask.node [s2_0])]), (SMask.node [(SMask.node [s2_0, (SMask.node [(SMask.node [(SMask.node [SMask.leaf, SMask.leaf]), (SMask.node [SMask.leaf])])])]), SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf]), (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.leaf, SMask.empty, SMask.leaf])])]), s2_1])]), (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s2_1])])])
  (SMask.node [(SMask.node [(SMask.node [SMask.empty, s2_2]), (SMask.node [s2_2])])])

def ms_k3_n10_m3 : SMask :=
  let s3_0 := (SMask.node [SMask.empty, (SMask.node [(SMask.node [SMask.empty, (SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.leaf])])])])]), SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])])])])])])])
  (SMask.node [(SMask.node [(SMask.node [SMask.empty, s3_0]), (SMask.node [s3_0])])])

theorem ms_k3_n10_ok : checkMaskedMultisetInjective 7 ms_k3_n10_m0 [ms_k3_n10_m3, ms_k3_n10_m2, ms_k3_n10_m1] c3N10Classes = true := by
  decide +kernel

theorem multiset_k2_n6 : InjectiveMinorMultiset 2 6 :=
  injectiveMinorMultiset_of_checkMasked 4 ms_k2_n6_m0 [ms_k2_n6_m2, ms_k2_n6_m1] k2_cover_6 ms_k2_n6_ok
theorem multiset_k2_n7 : InjectiveMinorMultiset 2 7 :=
  injectiveMinorMultiset_of_checkMasked 5 ms_k2_n7_m0 [ms_k2_n7_m2, ms_k2_n7_m1] k2_cover_7 ms_k2_n7_ok

theorem theorem_multiset_k2 (n : Nat) (hn : 2 ≤ n) :
    InjectiveMinorMultiset 2 n ↔ 6 ≤ n := by
  constructor
  · intro hinj
    by_cases h : 6 ≤ n
    · exact h
    · exact False.elim (multiset_small_k_lower_bound 2 n (by omega) (by omega) hn (by omega) hinj)
  · intro h6
    by_cases h8 : 8 ≤ n
    · exact injectiveMinorMultiset_of_injectiveMinorSet ((theorem_k2_threshold n hn).mpr h8)
    · have hcases : n = 6 ∨ n = 7 := by omega
      rcases hcases with rfl | rfl
      · exact multiset_k2_n6
      · exact multiset_k2_n7

theorem multiset_k3_n7 : InjectiveMinorMultiset 3 7 :=
  injectiveMinorMultiset_of_checkMasked 4 ms_k3_n7_m0 [ms_k3_n7_m3, ms_k3_n7_m2, ms_k3_n7_m1] k3_cover_7 ms_k3_n7_ok
theorem multiset_k3_n8 : InjectiveMinorMultiset 3 8 :=
  injectiveMinorMultiset_of_checkMasked 5 ms_k3_n8_m0 [ms_k3_n8_m3, ms_k3_n8_m2, ms_k3_n8_m1] k3_cover_8 ms_k3_n8_ok
theorem multiset_k3_n9 : InjectiveMinorMultiset 3 9 :=
  injectiveMinorMultiset_of_checkMasked 6 ms_k3_n9_m0 [ms_k3_n9_m3, ms_k3_n9_m2, ms_k3_n9_m1] k3_cover_9 ms_k3_n9_ok
theorem multiset_k3_n10 : InjectiveMinorMultiset 3 10 :=
  injectiveMinorMultiset_of_checkMasked 7 ms_k3_n10_m0 [ms_k3_n10_m3, ms_k3_n10_m2, ms_k3_n10_m1] k3_cover_10 ms_k3_n10_ok

theorem theorem_multiset_k3 (n : Nat) (hn : 2 ≤ n) :
    InjectiveMinorMultiset 3 n ↔ 7 ≤ n := by
  constructor
  · intro hinj
    by_cases h : 7 ≤ n
    · exact h
    · exact False.elim (multiset_small_k_lower_bound 3 n (by omega) (by omega) hn (by omega) hinj)
  · intro h7
    by_cases h11 : 11 ≤ n
    · exact injectiveMinorMultiset_of_injectiveMinorSet ((theorem_k3_threshold n hn).mpr h11)
    · have hcases : n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · exact multiset_k3_n7
      · exact multiset_k3_n8
      · exact multiset_k3_n9
      · exact multiset_k3_n10

end SytHookConjectureRefutation.MaxLean
