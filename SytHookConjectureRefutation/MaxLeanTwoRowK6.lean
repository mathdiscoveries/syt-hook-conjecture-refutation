/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache-2.0 license.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.MaxLeanTwoRowK6Triples
public import SytHookConjectureRefutation.MaxLeanTwoRowK6N14
public import SytHookConjectureRefutation.MaxLeanTwoRowK6N15
public import SytHookConjectureRefutation.MaxLeanTwoRowK6N16
public import SytHookConjectureRefutation.MaxLeanTwoRowK6N17
public import SytHookConjectureRefutation.MaxLeanTwoRowK6N18

/-!
# Unconditional Pure-Kernel Two-Row Threshold `N_2(6) = 18`

Assembles the successive kernel-checked masked sparse `LTrie` cover refinements across
`n = 14, 15, 16, 17, 18` (starting from `tr6N14_cover` and lifting each collision cover from
`n - 1` to `n` via `twoRowCover_lift_twoRow`, with the `n = 16, 17, 18` checker modules
explicitly consuming the preceding cover to reach an empty cover at `n = 18`) and the two-row
ambiguous-triple separations into the unconditional pure-kernel theorem
`twoRow_k6_threshold : ∀ n, 2 ≤ n → (InjectiveTwoRowMinorSet 6 n ↔ 18 ≤ n)`.
-/

@[expose] public section

namespace SytHookConjectureRefutation.MaxLean

open SytHookConjectureRefutation

theorem tr6N15_cover : TwoRowCover 6 15 tr6N15MaskedCover :=
  twoRowCover_of_checkMasked 15 tr6N15_m0
    [tr6N15_m6, tr6N15_m5, tr6N15_m4, tr6N15_m3, tr6N15_m2, tr6N15_m1]
    (twoRowCover_lift_twoRow (by decide) (by decide) tr6N14_cover allTwoRowShapeTriples_k6_n15)
    tr6N15_masked_check

theorem tr6N16_cover : TwoRowCover 6 16 tr6N16MaskedCover :=
  twoRowCover_of_checkMasked 16 tr6N16_m0
    [tr6N16_m6, tr6N16_m5, tr6N16_m4, tr6N16_m3, tr6N16_m2, tr6N16_m1]
    (twoRowCover_lift_twoRow (by decide) (by decide) tr6N15_cover allTwoRowShapeTriples_k6_n16)
    tr6N16_masked_check

theorem tr6N17_cover : TwoRowCover 6 17 tr6N17MaskedCover :=
  twoRowCover_of_checkMasked 17 tr6N17_m0
    [tr6N17_m6, tr6N17_m5, tr6N17_m4, tr6N17_m3, tr6N17_m2, tr6N17_m1]
    (twoRowCover_lift_twoRow (by decide) (by decide) tr6N16_cover allTwoRowShapeTriples_k6_n17)
    tr6N17_masked_check

theorem tr6N18_cover : TwoRowCover 6 18 [] :=
  twoRowCover_of_checkMasked 18 tr6N18_m0
    [tr6N18_m6, tr6N18_m5, tr6N18_m4, tr6N18_m3, tr6N18_m2, tr6N18_m1]
    (twoRowCover_lift_twoRow (by decide) (by decide) tr6N17_cover allTwoRowShapeTriples_k6_n18)
    tr6N18_masked_check

/-- Unconditional pure-kernel base injectivity for two-row `k = 6` at `n = 18`. -/
theorem twoRow_k6_injective_18 : InjectiveTwoRowMinorSet 6 18 :=
  injectiveTwoRow_of_empty_cover tr6N18_cover

/-- Unconditional pure-kernel exact two-row threshold `N_2(6) = 18`
(part of Theorem 11 / `thm_tworow_thresholds`). -/
theorem twoRow_k6_threshold (n : Nat) (hn : 2 ≤ n) :
    InjectiveTwoRowMinorSet 6 n ↔ 18 ≤ n :=
  twoRow_threshold_of_base 6 (by omega) twoRow_k6_injective_18 n hn

end SytHookConjectureRefutation.MaxLean
