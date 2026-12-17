/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache-2.0 license.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.MaxLeanTwoRowK6Data
import SytHookConjectureRefutation.MaxLeanTwoRowK6TriplesC -- build-order serialization to cap CI peak RSS

@[expose] public section

namespace SytHookConjectureRefutation.MaxLean

open SytHookConjectureRefutation

theorem tr6N14_check : checkDenseTwoRowCover 8 6 tr6N14Cover = true := by decide +kernel

theorem tr6N14_cover : TwoRowCover 6 14 tr6N14Cover :=
  twoRowCover_of_checkDense 8 6 tr6N14Cover tr6N14_check

end SytHookConjectureRefutation.MaxLean
