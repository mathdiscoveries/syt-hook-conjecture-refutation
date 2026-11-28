/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache-2.0 license.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.MaxLeanK4TriplesA
public import SytHookConjectureRefutation.MaxLeanK4TriplesB
public import SytHookConjectureRefutation.MaxLeanK4TriplesC
import SytHookConjectureRefutation.MaxLeanK4N13 -- build-order serialization (prevents runner OOM)

@[expose] public section

namespace SytHookConjectureRefutation.MaxLean

/-- Every `k = 4` ambiguous triple at sizes `10 ≤ n ≤ 23` is separated by Lemma 6 (`TopTree`). -/
theorem k4_all_triples_separated_10_23 (n' : Nat) (hlo : 9 ≤ n') (hhi : n' ≤ 22) :
    AllTriplesSeparated 4 n' := by
  have hcases : n' = 9 ∨ n' = 10 ∨ n' = 11 ∨ n' = 12 ∨ n' = 13 ∨ n' = 14 ∨ n' = 15 ∨ n' = 16 ∨ n' = 17 ∨ n' = 18 ∨ n' = 19 ∨ n' = 20 ∨ n' = 21 ∨ n' = 22 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact allTriplesSeparated_k4_n10
  · exact allTriplesSeparated_k4_n11
  · exact allTriplesSeparated_k4_n12
  · exact allTriplesSeparated_k4_n13
  · exact allTriplesSeparated_k4_n14
  · exact allTriplesSeparated_k4_n15
  · exact allTriplesSeparated_k4_n16
  · exact allTriplesSeparated_k4_n17
  · exact allTriplesSeparated_k4_n18
  · exact allTriplesSeparated_k4_n19
  · exact allTriplesSeparated_k4_n20
  · exact allTriplesSeparated_k4_n21
  · exact allTriplesSeparated_k4_n22
  · exact allTriplesSeparated_k4_n23

end SytHookConjectureRefutation.MaxLean
