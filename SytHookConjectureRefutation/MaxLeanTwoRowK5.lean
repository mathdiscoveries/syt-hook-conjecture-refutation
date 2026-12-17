/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache-2.0 license.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.MaxLeanTwoRowEngine
import SytHookConjectureRefutation.MaxLeanMultiset -- build-order serialization (prevents runner OOM)

/-!
# Exact Two-Row Threshold `N_2(5) = 15` (Pure-Kernel `LTrie` DP)

Unconditionally proves `InjectiveTwoRowMinorSet 5 15` (all 6,435 ballot words) and
`∀ n ≥ 2, InjectiveTwoRowMinorSet 5 n ↔ 15 ≤ n` in pure core Lean 4 (zero Mathlib,
zero `sorry`, zero `native_decide`, standard axioms only).
-/

@[expose] public section

namespace SytHookConjectureRefutation.MaxLean

open SytHookConjectureRefutation

theorem checkTwoRow_k5_n15 : checkTwoRowInjective 10 5 = true := by decide +kernel

/-- Exact two-row injectivity base `M_5` on `YT_2(15)` (6,435 ballot words, pure kernel). -/
theorem twoRow_k5_injective_15 : InjectiveTwoRowMinorSet 5 15 :=
  twoRow_injective_of_ltrie 10 5 checkTwoRow_k5_n15

/-- Exact two-row threshold `N_2(5) = 15` (pure kernel, unconditional). -/
theorem twoRow_k5_threshold (n : Nat) (hn : 2 ≤ n) :
    InjectiveTwoRowMinorSet 5 n ↔ 15 ≤ n :=
  twoRow_threshold_of_base 5 (by omega) twoRow_k5_injective_15 n hn

end SytHookConjectureRefutation.MaxLean
