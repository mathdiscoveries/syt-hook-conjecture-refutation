/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache-2.0 license.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.MaxLeanK4Triples
public import SytHookConjectureRefutation.MaxLeanK4N8
public import SytHookConjectureRefutation.MaxLeanK4N13
public import SytHookConjectureRefutation.MaxLeanK4N9_0
public import SytHookConjectureRefutation.MaxLeanK4N9_1
public import SytHookConjectureRefutation.MaxLeanK4N9_2
public import SytHookConjectureRefutation.MaxLeanK4N9_3
public import SytHookConjectureRefutation.MaxLeanK4N10_0
public import SytHookConjectureRefutation.MaxLeanK4N10_1
public import SytHookConjectureRefutation.MaxLeanK4N10_2
public import SytHookConjectureRefutation.MaxLeanK4N10_3
public import SytHookConjectureRefutation.MaxLeanK4N10_4
public import SytHookConjectureRefutation.MaxLeanK4N10_5
public import SytHookConjectureRefutation.MaxLeanK4N11_0
public import SytHookConjectureRefutation.MaxLeanK4N11_1
public import SytHookConjectureRefutation.MaxLeanK4N11_2
public import SytHookConjectureRefutation.MaxLeanK4N11_3
public import SytHookConjectureRefutation.MaxLeanK4N12_0
public import SytHookConjectureRefutation.MaxLeanK4N12_1

/-!
# Unconditional Pure-Kernel Exact Threshold `N(4) = 13` (`k = 4` Half of Theorem 7)

Assembles the successive kernel-checked masked `SYTTrie` cover refinements across `n = 9..13`
(lifting each collision cover from `n - 1` to `n` via `collidingCover_lift`, with disjoint
slice shards checked at each fixed size) and all 23 `k = 4` `TopTree` ambiguous-triple
separations (`10 ≤ n ≤ 23`) into the unconditional pure-kernel theorem
`theorem_k4_threshold : ∀ n ≥ 2, InjectiveMinorSet 4 n ↔ 13 ≤ n`.
-/

@[expose] public section

namespace SytHookConjectureRefutation.MaxLean

open SytHookConjectureRefutation

private theorem list_drop_take_append {α : Type} :
    ∀ (L : List α) (a b : Nat), (L.drop a).take b ++ L.drop (a + b) = L.drop a
  | L, 0, b => by simp [List.take_append_drop]
  | [], _ + 1, _ => by simp
  | _ :: xs, a + 1, b => by
      simpa [Nat.succ_add] using list_drop_take_append xs a b

set_option maxRecDepth 20000 in
theorem k4N9Cand_split : k4N9Cand = ((k4N9Cand.drop 0).take 6) ++ ((k4N9Cand.drop 6).take 3) ++ ((k4N9Cand.drop 9).take 5) ++ ((k4N9Cand.drop 14).take 3) := by
  have hlen : k4N9Cand.drop 17 = [] := by decide +kernel
  have h3 := list_drop_take_append k4N9Cand 14 3
  have h2 := list_drop_take_append k4N9Cand 9 5
  have h1 := list_drop_take_append k4N9Cand 6 3
  have h0 := list_drop_take_append k4N9Cand 0 6
  simp only [List.drop_zero] at h0
  simp only [List.drop_zero, List.append_assoc]
  rw [show 14 + 3 = 17 from rfl, hlen, List.append_nil] at h3
  rw [show 9 + 5 = 14 from rfl] at h2
  rw [show 6 + 3 = 9 from rfl] at h1
  rw [show 0 + 6 = 6 from rfl] at h0
  rw [h3, h2, h1, h0]

theorem k4N9Out_join : k4N9Out_0 ++ k4N9Out_1 ++ k4N9Out_2 ++ k4N9Out_3 = k4N9Cover := by decide +kernel
theorem k4_cover_9 : CollidingCover 4 9 k4N9Cover := by
  have hcand : CollidingCover 4 9 k4N9Cand := by
    have h := collidingCover_partitionByDk (by omega) (collidingCover_allSYT 4 9)
    simpa [k4N9Cand] using h
  rw [k4N9Cand_split] at hcand
  rw [← k4N9Out_join]
  exact collidingCover_of_classRefines hcand (((classRefines_append k4N9_0_refines k4N9_1_refines) |> (fun h => classRefines_append h k4N9_2_refines)) |> (fun h => classRefines_append h k4N9_3_refines))

set_option maxRecDepth 20000 in
theorem k4N10Cand_split : k4N10Cand = ((k4N10Cand.drop 0).take 162) ++ ((k4N10Cand.drop 162).take 217) ++ ((k4N10Cand.drop 379).take 191) ++ ((k4N10Cand.drop 570).take 181) ++ ((k4N10Cand.drop 751).take 170) ++ ((k4N10Cand.drop 921).take 136) := by
  have hlen : k4N10Cand.drop 1057 = [] := by decide +kernel
  have h5 := list_drop_take_append k4N10Cand 921 136
  have h4 := list_drop_take_append k4N10Cand 751 170
  have h3 := list_drop_take_append k4N10Cand 570 181
  have h2 := list_drop_take_append k4N10Cand 379 191
  have h1 := list_drop_take_append k4N10Cand 162 217
  have h0 := list_drop_take_append k4N10Cand 0 162
  simp only [List.drop_zero] at h0
  simp only [List.drop_zero, List.append_assoc]
  rw [show 921 + 136 = 1057 from rfl, hlen, List.append_nil] at h5
  rw [show 751 + 170 = 921 from rfl] at h4
  rw [show 570 + 181 = 751 from rfl] at h3
  rw [show 379 + 191 = 570 from rfl] at h2
  rw [show 162 + 217 = 379 from rfl] at h1
  rw [show 0 + 162 = 162 from rfl] at h0
  rw [h5, h4, h3, h2, h1, h0]

theorem k4N10Out_join : k4N10Out_0 ++ k4N10Out_1 ++ k4N10Out_2 ++ k4N10Out_3 ++ k4N10Out_4 ++ k4N10Out_5 = k4N10Cover := by decide +kernel
theorem k4_cover_10 : CollidingCover 4 10 k4N10Cover := by
  have hcand : CollidingCover 4 10 k4N10Cand := collidingCover_partitionCoverByDk (collidingCover_lift (by omega) (by omega) k4_cover_9 allTriplesSeparated_k4_n10) (by omega)
  rw [k4N10Cand_split] at hcand
  rw [← k4N10Out_join]
  exact collidingCover_of_classRefines hcand (classRefines_append (classRefines_append (classRefines_append (classRefines_append (classRefines_append k4N10_0_refines k4N10_1_refines) k4N10_2_refines) k4N10_3_refines) k4N10_4_refines) k4N10_5_refines)

theorem k4N11Cand_split : k4N11Cand = ((k4N11Cand.drop 0).take 63) ++ ((k4N11Cand.drop 63).take 72) ++ ((k4N11Cand.drop 135).take 88) ++ ((k4N11Cand.drop 223).take 45) := by
  have hlen : k4N11Cand.drop 268 = [] := by decide +kernel
  have h3 := list_drop_take_append k4N11Cand 223 45
  have h2 := list_drop_take_append k4N11Cand 135 88
  have h1 := list_drop_take_append k4N11Cand 63 72
  have h0 := list_drop_take_append k4N11Cand 0 63
  simp only [List.drop_zero] at h0
  simp only [List.drop_zero, List.append_assoc]
  rw [show 223 + 45 = 268 from rfl, hlen, List.append_nil] at h3
  rw [show 135 + 88 = 223 from rfl] at h2
  rw [show 63 + 72 = 135 from rfl] at h1
  rw [show 0 + 63 = 63 from rfl] at h0
  rw [h3, h2, h1, h0]

theorem k4N11Out_join : k4N11Out_0 ++ k4N11Out_1 ++ k4N11Out_2 ++ k4N11Out_3 = k4N11Cover := by decide +kernel
theorem k4_cover_11 : CollidingCover 4 11 k4N11Cover := by
  have hcand : CollidingCover 4 11 k4N11Cand := collidingCover_partitionCoverByDk (collidingCover_lift (by omega) (by omega) k4_cover_10 allTriplesSeparated_k4_n11) (by omega)
  rw [k4N11Cand_split] at hcand
  rw [← k4N11Out_join]
  exact collidingCover_of_classRefines hcand (classRefines_append (classRefines_append (classRefines_append k4N11_0_refines k4N11_1_refines) k4N11_2_refines) k4N11_3_refines)

theorem k4N12Cand_split : k4N12Cand = ((k4N12Cand.drop 0).take 55) ++ ((k4N12Cand.drop 55).take 55) := by
  have hlen : k4N12Cand.drop 110 = [] := by decide +kernel
  have h1 := list_drop_take_append k4N12Cand 55 55
  have h0 := list_drop_take_append k4N12Cand 0 55
  simp only [List.drop_zero] at h0 ⊢
  rw [show 55 + 55 = 110 from rfl, hlen, List.append_nil] at h1
  rw [show 0 + 55 = 55 from rfl] at h0
  rw [h1, h0]

theorem k4N12Out_join : k4N12Out_0 ++ k4N12Out_1 = k4N12Cover := by decide +kernel
theorem k4_cover_12 : CollidingCover 4 12 k4N12Cover := by
  have hcand : CollidingCover 4 12 k4N12Cand := collidingCover_partitionCoverByDk (collidingCover_lift (by omega) (by omega) k4_cover_11 allTriplesSeparated_k4_n12) (by omega)
  rw [k4N12Cand_split] at hcand
  rw [← k4N12Out_join]
  exact collidingCover_of_classRefines hcand (classRefines_append k4N12_0_refines k4N12_1_refines)

theorem k4_cover_13 : CollidingCover 4 13 [] :=
  collidingCover_of_classRefines
    (collidingCover_partitionCoverByDk
      (collidingCover_lift (by omega) (by omega) k4_cover_12 allTriplesSeparated_k4_n13)
      (by omega))
    k4N13_refines

/-- Unconditional pure-kernel base `M_4` injectivity on `YT(13)` (all 13-cell SYTs). -/
theorem k4_injective_13 : InjectiveMinorSet 4 13 :=
  injectiveMinorSet_of_empty_cover k4_cover_13

/-- Unconditional pure-kernel exact threshold `N(4) = 13`
(`k = 4` half of Theorem 7 / `thm_k4_k5_thresholds`). -/
theorem theorem_k4_threshold (n : Nat) (hn : 2 ≤ n) :
    InjectiveMinorSet 4 n ↔ 13 ≤ n :=
  k4_threshold_of_base k4_injective_13
    (fun n' _ h2 => k4_all_triples_separated_10_23 n' (by omega) h2) n hn

end SytHookConjectureRefutation.MaxLean
