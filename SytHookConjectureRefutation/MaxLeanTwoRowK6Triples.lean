/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache-2.0 license.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.MaxLeanTwoRowK6TriplesA
public import SytHookConjectureRefutation.MaxLeanTwoRowK6TriplesB
public import SytHookConjectureRefutation.MaxLeanTwoRowK6TriplesC
import SytHookConjectureRefutation.MaxLeanTwoRowK6N18 -- build-order serialization (prevents runner OOM)

/-!
# Direct Pure-Kernel Two-Row Ambiguous-Triple Separation for `k = 6` (`n = 15, 16, 17, 18`)

Assembles the zero-sort `BMask` sibling separations of all 4 genuine two-row `k = 6` ambiguous
shapes `(10,4), (9,5), (10,5), (11,5)`.
-/

@[expose] public section

namespace SytHookConjectureRefutation.MaxLean

open SytHookConjectureRefutation

theorem allTwoRowShapeTriples_k6_n15 : AllTwoRowShapeTriplesSeparated 6 14 := by
  intro mu r₁ c₁ r₂ c₂ S hamb hr1 hr2 hmu2 hS hshS
  rcases twoRowAmbigTriple_shape_bounds (by omega) (by omega) hr1 hr2 hmu2 hamb with
    ⟨a, b, hab, hlt, h1, h2, hmu, h01⟩
  have hcases : (a = 10 ∧ b = 4) ∨ (a = 9 ∧ b = 5) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hmu_eq : mu = [10, 4] := by rcases hmu with ⟨h0, _⟩ | ⟨_, hm⟩; omega; exact hm
    subst hmu_eq
    have hsep := twoRowShape_separated_of_checkMasked 10 4 tr6Trip_10_4_m0
      [tr6Trip_10_4_m6, tr6Trip_10_4_m5, tr6Trip_10_4_m4, tr6Trip_10_4_m3, tr6Trip_10_4_m2, tr6Trip_10_4_m1]
      (by omega) tr6_sep_10_4_ok S hS hshS
    rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hsep
    · intro heq; exact hsep (fun U => (heq U).symm)
  · have hmu_eq : mu = [9, 5] := by rcases hmu with ⟨h0, _⟩ | ⟨_, hm⟩; omega; exact hm
    subst hmu_eq
    have hsep := twoRowShape_separated_of_checkMasked 9 5 tr6Trip_9_5_m0
      [tr6Trip_9_5_m6, tr6Trip_9_5_m5, tr6Trip_9_5_m4, tr6Trip_9_5_m3, tr6Trip_9_5_m2, tr6Trip_9_5_m1]
      (by omega) tr6_sep_9_5_ok S hS hshS
    rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hsep
    · intro heq; exact hsep (fun U => (heq U).symm)

theorem allTwoRowShapeTriples_k6_n16 : AllTwoRowShapeTriplesSeparated 6 15 := by
  intro mu r₁ c₁ r₂ c₂ S hamb hr1 hr2 hmu2 hS hshS
  rcases twoRowAmbigTriple_shape_bounds (by omega) (by omega) hr1 hr2 hmu2 hamb with
    ⟨a, b, hab, hlt, h1, h2, hmu, h01⟩
  have ha : a = 10 := by omega
  have hb : b = 5 := by omega
  subst ha; subst hb
  have hmu_eq : mu = [10, 5] := by rcases hmu with ⟨h0, _⟩ | ⟨_, hm⟩; omega; exact hm
  subst hmu_eq
  have hsep := twoRowShape_separated_of_checkMasked 10 5 tr6Trip_10_5_m0
    [tr6Trip_10_5_m6, tr6Trip_10_5_m5, tr6Trip_10_5_m4, tr6Trip_10_5_m3, tr6Trip_10_5_m2, tr6Trip_10_5_m1]
    (by omega) tr6_sep_10_5_ok S hS hshS
  rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hsep
  · intro heq; exact hsep (fun U => (heq U).symm)

theorem allTwoRowShapeTriples_k6_n17 : AllTwoRowShapeTriplesSeparated 6 16 := by
  intro mu r₁ c₁ r₂ c₂ S hamb hr1 hr2 hmu2 hS hshS
  rcases twoRowAmbigTriple_shape_bounds (by omega) (by omega) hr1 hr2 hmu2 hamb with
    ⟨a, b, hab, hlt, h1, h2, hmu, h01⟩
  have ha : a = 11 := by omega
  have hb : b = 5 := by omega
  subst ha; subst hb
  have hmu_eq : mu = [11, 5] := by rcases hmu with ⟨h0, _⟩ | ⟨_, hm⟩; omega; exact hm
  subst hmu_eq
  have hsep := twoRowShape_separated_of_checkMasked 11 5 tr6Trip_11_5_m0
    [tr6Trip_11_5_m6, tr6Trip_11_5_m5, tr6Trip_11_5_m4, tr6Trip_11_5_m3, tr6Trip_11_5_m2, tr6Trip_11_5_m1]
    (by omega) tr6_sep_11_5_ok S hS hshS
  rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hsep
  · intro heq; exact hsep (fun U => (heq U).symm)

theorem allTwoRowShapeTriples_k6_n18 : AllTwoRowShapeTriplesSeparated 6 17 := by
  intro mu r₁ c₁ r₂ c₂ S hamb hr1 hr2 hmu2 _ _
  rcases twoRowAmbigTriple_shape_bounds (by omega) (by omega) hr1 hr2 hmu2 hamb with
    ⟨a, b, hab, hlt, h1, h2, _, _⟩
  omega

end SytHookConjectureRefutation.MaxLean
