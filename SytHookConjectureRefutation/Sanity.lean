/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation
public import SytHookConjectureRefutation.MaxLeanThresholds

/-!
# Definition Sanity and Hypothesis-Satisfiability Witnesses for `SytHookConjectureRefutation`

Every test is a named `theorem` referencing the frozen `SytHookConjectureRefutation.Defs`
and `Challenge.lean` definitions, proved in pure core Lean 4 (zero `sorry`, zero
`native_decide`, standard axioms only):

* Hypothesis-satisfiability witnesses for all 10 quantified theorems in `Challenge.lean`
  (`lemma2_monotone_in_k`, `lemma3_minor_shapes`, `lemma4_ambiguous_triples`,
  `lemma6_top_part_invariance`, `lemma7_two_row_deletion`, `lemma8_hook_minor_multiset`,
  `lemma9_padding`, `MaxLean.theorem_k2_threshold`, `MaxLean.theorem_k3_threshold`,
  `MaxLean.theorem_k4_threshold`); the remaining 11 theorems in `Challenge.lean` are closed propositions with 0 binders.
* Affirmative and negative definition calibration tests covering every core definition on
  the Trusted Definition Surface, including the classic Cain–Lehtonen (`k = 1, n = 4`)
  pair.
-/

@[expose] public section

namespace SytHookConjectureRefutationSanity

open SytHookConjectureRefutation

/-! ### Helper small tableaux and SYT verification proofs -/

def tab4A : Tableau := [[1, 2], [3, 4]]
def tab4B : Tableau := [[1, 3], [2, 4]]
def tabBadShape : Tableau := [[1], [2, 3]]
def tabBadOrder : Tableau := [[1, 3], [2, 1]]

private theorem entryAt_tab4A (r c e : Nat) (h : entryAt tab4A r c = some e) :
    (r = 0 ∧ c = 0 ∧ e = 1) ∨ (r = 0 ∧ c = 1 ∧ e = 2) ∨
    (r = 1 ∧ c = 0 ∧ e = 3) ∨ (r = 1 ∧ c = 1 ∧ e = 4) := by
  rcases r with _ | _ | r
  · rcases c with _ | _ | c
    · simp [tab4A, entryAt, listGetOpt] at h; exact Or.inl ⟨rfl, rfl, h.symm⟩
    · simp [tab4A, entryAt, listGetOpt] at h; exact Or.inr (Or.inl ⟨rfl, rfl, h.symm⟩)
    · simp [tab4A, entryAt, listGetOpt] at h
  · rcases c with _ | _ | c
    · simp [tab4A, entryAt, listGetOpt] at h; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h.symm⟩))
    · simp [tab4A, entryAt, listGetOpt] at h; exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, h.symm⟩))
    · simp [tab4A, entryAt, listGetOpt] at h
  · simp [tab4A, entryAt, listGetOpt] at h

private theorem entryAt_tab4B (r c e : Nat) (h : entryAt tab4B r c = some e) :
    (r = 0 ∧ c = 0 ∧ e = 1) ∨ (r = 0 ∧ c = 1 ∧ e = 3) ∨
    (r = 1 ∧ c = 0 ∧ e = 2) ∨ (r = 1 ∧ c = 1 ∧ e = 4) := by
  rcases r with _ | _ | r
  · rcases c with _ | _ | c
    · simp [tab4B, entryAt, listGetOpt] at h; exact Or.inl ⟨rfl, rfl, h.symm⟩
    · simp [tab4B, entryAt, listGetOpt] at h; exact Or.inr (Or.inl ⟨rfl, rfl, h.symm⟩)
    · simp [tab4B, entryAt, listGetOpt] at h
  · rcases c with _ | _ | c
    · simp [tab4B, entryAt, listGetOpt] at h; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h.symm⟩))
    · simp [tab4B, entryAt, listGetOpt] at h; exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, h.symm⟩))
    · simp [tab4B, entryAt, listGetOpt] at h
  · simp [tab4B, entryAt, listGetOpt] at h

private theorem isSYT_tab4A : IsSYT 4 tab4A := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [tab4A, shape, IsYoungDiagram]
  · intro r c e h
    rcases entryAt_tab4A r c e h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega
  · intro m hm1 hm4
    have hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases hm with rfl | rfl | rfl | rfl
    · refine ⟨0, 0, rfl, fun r' c' h' => ?_⟩
      rcases entryAt_tab4A r' c' 1 h' with ⟨hr, hc, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> first | exact ⟨hr, hc⟩ | omega
    · refine ⟨0, 1, rfl, fun r' c' h' => ?_⟩
      rcases entryAt_tab4A r' c' 2 h' with ⟨_, _, h⟩ | ⟨hr, hc, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> first | exact ⟨hr, hc⟩ | omega
    · refine ⟨1, 0, rfl, fun r' c' h' => ?_⟩
      rcases entryAt_tab4A r' c' 3 h' with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨hr, hc, _⟩ | ⟨_, _, h⟩ <;> first | exact ⟨hr, hc⟩ | omega
    · refine ⟨1, 1, rfl, fun r' c' h' => ?_⟩
      rcases entryAt_tab4A r' c' 4 h' with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨hr, hc, _⟩ <;> first | exact ⟨hr, hc⟩ | omega
  · intro r c e₁ e₂ h1 h2
    rcases entryAt_tab4A r c e₁ h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases entryAt_tab4A _ _ e₂ h2 with ⟨hA, hB, rfl⟩ | ⟨hA, hB, rfl⟩ | ⟨hA, hB, rfl⟩ | ⟨hA, hB, rfl⟩ <;> omega
  · intro r c e₁ e₂ h1 h2
    rcases entryAt_tab4A r c e₁ h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases entryAt_tab4A _ _ e₂ h2 with ⟨hA, hB, rfl⟩ | ⟨hA, hB, rfl⟩ | ⟨hA, hB, rfl⟩ | ⟨hA, hB, rfl⟩ <;> omega

private theorem isSYT_tab4B : IsSYT 4 tab4B := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [tab4B, shape, IsYoungDiagram]
  · intro r c e h
    rcases entryAt_tab4B r c e h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega
  · intro m hm1 hm4
    have hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases hm with rfl | rfl | rfl | rfl
    · refine ⟨0, 0, rfl, fun r' c' h' => ?_⟩
      rcases entryAt_tab4B r' c' 1 h' with ⟨hr, hc, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> first | exact ⟨hr, hc⟩ | omega
    · refine ⟨1, 0, rfl, fun r' c' h' => ?_⟩
      rcases entryAt_tab4B r' c' 2 h' with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨hr, hc, _⟩ | ⟨_, _, h⟩ <;> first | exact ⟨hr, hc⟩ | omega
    · refine ⟨0, 1, rfl, fun r' c' h' => ?_⟩
      rcases entryAt_tab4B r' c' 3 h' with ⟨_, _, h⟩ | ⟨hr, hc, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> first | exact ⟨hr, hc⟩ | omega
    · refine ⟨1, 1, rfl, fun r' c' h' => ?_⟩
      rcases entryAt_tab4B r' c' 4 h' with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨hr, hc, _⟩ <;> first | exact ⟨hr, hc⟩ | omega
  · intro r c e₁ e₂ h1 h2
    rcases entryAt_tab4B r c e₁ h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases entryAt_tab4B _ _ e₂ h2 with ⟨hA, hB, rfl⟩ | ⟨hA, hB, rfl⟩ | ⟨hA, hB, rfl⟩ | ⟨hA, hB, rfl⟩ <;> omega
  · intro r c e₁ e₂ h1 h2
    rcases entryAt_tab4B r c e₁ h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases entryAt_tab4B _ _ e₂ h2 with ⟨hA, hB, rfl⟩ | ⟨hA, hB, rfl⟩ | ⟨hA, hB, rfl⟩ | ⟨hA, hB, rfl⟩ <;> omega

/-! ### Hypothesis-satisfiability witnesses for the 7 base quantified theorems in `Challenge.lean` -/

theorem lemma2_monotone_in_k_nonvacuous :
    ∃ (j k n : Nat) (T T' : Tableau)
      (_ : 1 ≤ j) (_ : j ≤ k) (_ : k < n) (_ : IsSYT n T) (_ : IsSYT n T'), True :=
  ⟨1, 2, 4, tab4A, tab4B, by omega, by omega, by omega, isSYT_tab4A, isSYT_tab4B, trivial⟩

theorem lemma3_minor_shapes_nonvacuous :
    ∃ (k n : Nat) (T : Tableau) (_ : k < n) (_ : IsSYT n T) (_nu : List Nat), True :=
  ⟨1, 4, tab4A, by omega, isSYT_tab4A, [2, 1], trivial⟩

theorem lemma4_ambiguous_triples_nonvacuous :
    ∃ (k n : Nat) (mu : List Nat) (r₁ c₁ r₂ c₂ : Nat)
      (_ : 1 ≤ k) (_ : k < n) (_ : diagramSize mu + 1 = n)
      (_ : IsAddableCell mu r₁ c₁) (_ : IsAddableCell mu r₂ c₂)
      (_ : r₁ ≠ r₂ ∨ c₁ ≠ c₂), True := by
  refine ⟨2, 7, [3, 2, 1], 1, 2, 2, 1, by omega, by omega, rfl, ?_, ?_, Or.inl (by omega), trivial⟩
  · refine ⟨by simp [IsYoungDiagram], rfl, fun r' hr' => ?_⟩
    have : r' = 0 := by omega
    subst this; decide
  · refine ⟨by simp [IsYoungDiagram], rfl, fun r' hr' => ?_⟩
    have : r' = 1 := by omega
    subst this; decide

theorem lemma6_top_part_invariance_nonvacuous :
    ∃ (u m k n : Nat) (T : Tableau)
      (_ : 1 ≤ m) (_ : 1 ≤ k) (_ : u + m + k = n) (_ : IsSYT n T), True :=
  ⟨2, 1, 1, 4, tab4A, by omega, by omega, rfl, isSYT_tab4A, trivial⟩

theorem lemma7_two_row_deletion_nonvacuous :
    ∃ (w : List RowDir) (_ : IsBallot w), True :=
  ⟨[RowDir.T, RowDir.T, RowDir.B, RowDir.B], by simp [IsBallot, IsBallotFrom], trivial⟩

theorem lemma8_hook_minor_multiset_nonvacuous :
    ∃ (x : List HookDir) (k : Nat) (_ : 1 ≤ k) (_ : k ≤ x.length), True :=
  ⟨hookWordK8A, 8, by omega, by decide, trivial⟩

theorem lemma9_padding_nonvacuous :
    ∃ (w w' _s : List HookDir) (_ : w.length = w'.length), True :=
  ⟨[HookDir.R], [HookDir.R], [HookDir.C], rfl, trivial⟩

/-! ### Affirmative and negative calibration tests on the Trusted Definition Surface -/

-- 1. IsYoungDiagram
theorem sanity_IsYoungDiagram_pos : IsYoungDiagram [4, 4, 3, 2] := by
  simp [IsYoungDiagram]
theorem sanity_IsYoungDiagram_neg : ¬ IsYoungDiagram [1, 2] := by
  simp [IsYoungDiagram]

-- 2. IsSYT
theorem sanity_IsSYT_pos : IsSYT 4 tab4A := isSYT_tab4A
theorem sanity_IsSYT_neg_shape : ¬ IsSYT 3 tabBadShape := by
  intro h
  have hd := h.1
  simp [tabBadShape, shape, IsYoungDiagram] at hd
theorem sanity_IsSYT_neg_order : ¬ IsSYT 4 tabBadOrder := by
  intro h
  have hcol := h.2.2.2.2 0 1 3 1 rfl rfl
  omega

-- 3. deleteEntry & removeMax (Cain–Lehtonen n = 4 pair: [[1,2],[3,4]] ~ [[1,3],[2,4]])
theorem sanity_deleteEntry_tab4A_1 : deleteEntry tab4A 1 = [[1, 3], [2]] := rfl
theorem sanity_deleteEntry_tab4A_4 : deleteEntry tab4A 4 = removeMax 4 tab4A := rfl
theorem sanity_deleteEntry_neg : deleteEntry tab4A 1 ≠ [[1, 2], [3]] := by decide

-- 4. EqualMinorSets (k = 1, n = 4: tab4A and tab4B share the exact same 1-minors)
theorem sanity_tab4A_tab4B_equal_M1 : EqualMinorSets 1 tab4A tab4B := by
  intro U
  constructor <;> intro h
  · cases h with
    | succ m hm1 hmn h0 =>
      cases h0
      have hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by
        change m ≤ 4 at hmn; omega
      rcases hm with rfl | rfl | rfl | rfl
      · exact IsKMinor.succ 3 (by omega) (by decide) (by change IsKMinor 0 [[1, 3], [2]] [[1, 3], [2]]; exact IsKMinor.zero _)
      · exact IsKMinor.succ 3 (by omega) (by decide) (by change IsKMinor 0 [[1, 3], [2]] [[1, 3], [2]]; exact IsKMinor.zero _)
      · exact IsKMinor.succ 1 (by omega) (by decide) (by change IsKMinor 0 [[1, 2], [3]] [[1, 2], [3]]; exact IsKMinor.zero _)
      · exact IsKMinor.succ 1 (by omega) (by decide) (by change IsKMinor 0 [[1, 2], [3]] [[1, 2], [3]]; exact IsKMinor.zero _)
  · cases h with
    | succ m hm1 hmn h0 =>
      cases h0
      have hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by
        change m ≤ 4 at hmn; omega
      rcases hm with rfl | rfl | rfl | rfl
      · exact IsKMinor.succ 3 (by omega) (by decide) (by change IsKMinor 0 [[1, 2], [3]] [[1, 2], [3]]; exact IsKMinor.zero _)
      · exact IsKMinor.succ 3 (by omega) (by decide) (by change IsKMinor 0 [[1, 2], [3]] [[1, 2], [3]]; exact IsKMinor.zero _)
      · exact IsKMinor.succ 1 (by omega) (by decide) (by change IsKMinor 0 [[1, 3], [2]] [[1, 3], [2]]; exact IsKMinor.zero _)
      · exact IsKMinor.succ 1 (by omega) (by decide) (by change IsKMinor 0 [[1, 3], [2]] [[1, 3], [2]]; exact IsKMinor.zero _)

-- 5. minorCount calibration on tab4A and tab4B (both have 2 copies of [[1,3],[2]] and 2 of [[1,2],[3]])
theorem sanity_minorCount_tab4A_132 : minorCount 1 tab4A [[1, 3], [2]] = 2 := rfl
theorem sanity_minorCount_tab4B_132 : minorCount 1 tab4B [[1, 3], [2]] = 2 := rfl
theorem sanity_minorCount_neg : minorCount 1 tab4A [[1, 2, 3]] ≠ 1 := by decide

-- 6. Not injective at k = 1, n = 4 (negative test for InjectiveMinorSet)
theorem sanity_not_injective_M1_4 : ¬ InjectiveMinorSet 1 4 := by
  intro hinj
  have heq := hinj tab4A tab4B isSYT_tab4A isSYT_tab4B sanity_tab4A_tab4B_equal_M1
  exact (by decide : tab4A ≠ tab4B) heq

-- 7. Hook tableaux, subseqCount, weightedFirstSum (Theorem 5 12-entry pair)
theorem sanity_hookK8_matches_word :
    hookTableau hookWordK8A = hookK8TableauA ∧ hookTableau hookWordK8B = hookK8TableauB :=
  ⟨rfl, rfl⟩

theorem sanity_hookK8_F_values :
    weightedFirstSum hookWordK8A [HookDir.R] = 27 ∧
    weightedFirstSum hookWordK8B [HookDir.R] = 27 ∧
    weightedFirstSum hookWordK8A [HookDir.R, HookDir.R, HookDir.R] = 17 ∧
    weightedFirstSum hookWordK8B [HookDir.R, HookDir.R, HookDir.R] = 17 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem sanity_hookK8_F_diff_len4 :
    weightedFirstSum hookWordK8A [HookDir.R, HookDir.R, HookDir.R, HookDir.R] ≠
    weightedFirstSum hookWordK8B [HookDir.R, HookDir.R, HookDir.R, HookDir.R] := by
  decide

-- 8. Thue–Morse words
theorem sanity_thueMorse_len_diff :
    (thueMorseA 3).length = 8 ∧ thueMorseA 3 ≠ thueMorseB 3 :=
  ⟨rfl, by decide⟩

-- 9. Ballot words & block words
theorem sanity_ballot_pos :
    ballotTableau [RowDir.T, RowDir.T, RowDir.B, RowDir.B] = tab4A ∧
    ballotDelete [RowDir.T, RowDir.T, RowDir.B, RowDir.B] 0 = [RowDir.T, RowDir.B, RowDir.T] :=
  ⟨rfl, rfl⟩

theorem sanity_ballot_neg : ¬ IsBallot [RowDir.T, RowDir.B, RowDir.B] := by
  simp [IsBallot, IsBallotFrom]

theorem sanity_IsBallot_pos : IsBallot [RowDir.T, RowDir.B] := by
  simp [IsBallot, IsBallotFrom]

-- 10. TopPart operator & rectSize
theorem sanity_rectSize_pos : rectSize 2 3 = 12 := rfl
theorem sanity_rectSize_neg : rectSize 2 3 ≠ 10 := by decide
theorem sanity_topPart_pos :
    topPartFrom 2 2 tab4A = { lam := [2, 2], marked := [(1, 0), (1, 1)] } := rfl
theorem sanity_topPart_neg :
    topPartFrom 2 2 tab4A ≠ { lam := [2, 2], marked := [(0, 0), (0, 1)] } := by
  intro h; injection h with _ hm; cases hm

-- 11. Complete affirmative & negative calibration for all remaining Spec definitions
theorem sanity_listGetOpt_neg : listGetOpt [10, 20] 1 ≠ some 10 := by decide
theorem sanity_listSet_pos : listSet [10, 20] 1 99 = [10, 99] := rfl
theorem sanity_listSet_neg : listSet [10, 20] 1 99 ≠ [10, 20] := by decide
theorem sanity_listDropLast_pos : listDropLast [1, 2, 3] = [1, 2] := rfl
theorem sanity_listDropLast_neg : listDropLast [1, 2, 3] ≠ [1, 2, 3] := by decide
theorem sanity_eraseAt_pos : eraseAt [1, 2, 3] 1 = [1, 3] := rfl
theorem sanity_eraseAt_neg : eraseAt [1, 2, 3] 1 ≠ [1, 2] := by decide
theorem sanity_shape_neg : shape tab4A ≠ [3, 1] := by decide
theorem sanity_shapeRowLen_pos : shapeRowLen [4, 3, 1] 1 = 3 := rfl
theorem sanity_shapeRowLen_neg : shapeRowLen [4, 3, 1] 1 ≠ 4 := by decide
theorem sanity_diagramSize_pos : diagramSize [4, 3, 1] = 8 := rfl
theorem sanity_diagramSize_neg : diagramSize [4, 3, 1] ≠ 7 := by decide
theorem sanity_totalCells_pos : totalCells tab4A = 4 := rfl
theorem sanity_totalCells_neg : totalCells tab4A ≠ 3 := by decide
theorem sanity_entryAt_neg : entryAt tab4A 0 1 ≠ some 3 := by decide
theorem sanity_findInRow_pos : findInRow 2 0 [1, 2, 3] = some 1 := rfl
theorem sanity_findInRow_neg : findInRow 2 0 [1, 2, 3] ≠ none := by decide
theorem sanity_findEntryAux_pos : findEntryAux 3 0 tab4A = some (1, 0) := rfl
theorem sanity_findEntryAux_neg : findEntryAux 3 0 tab4A ≠ none := by decide
theorem sanity_findEntry_pos : findEntry tab4A 4 = some (1, 1) := rfl
theorem sanity_findEntry_neg : findEntry tab4A 9 ≠ some (0, 0) := by decide
theorem sanity_setCell_pos : setCell tab4A 0 0 9 = [[9, 2], [3, 4]] := rfl
theorem sanity_setCell_neg : setCell tab4A 0 0 9 ≠ tab4A := by decide
theorem sanity_removeRowLast_pos : removeRowLast tab4A 1 = [[1, 2], [3]] := rfl
theorem sanity_removeRowLast_neg : removeRowLast tab4A 1 ≠ tab4A := by decide
theorem sanity_slideLoop_pos : slideLoop 4 tab4A 0 0 = [[2, 4], [3]] := rfl
theorem sanity_slideLoop_neg : slideLoop 4 tab4A 0 0 ≠ tab4A := by decide
theorem sanity_decIfGt_pos : decIfGt 2 4 = 3 := rfl
theorem sanity_decIfGt_neg : decIfGt 2 4 ≠ 4 := by decide
theorem sanity_removeMax_neg : removeMax 4 tab4A ≠ tab4A := by decide
theorem sanity_prefixTableau_pos : prefixTableau 3 tab4A = [[1, 2], [3]] := rfl
theorem sanity_prefixTableau_neg : prefixTableau 3 tab4A ≠ tab4A := by decide
theorem sanity_addCellToRow_pos : addCellToRow [[1, 2], [3]] 1 4 = tab4A := rfl
theorem sanity_addCellToRow_neg : addCellToRow [[1, 2], [3]] 1 4 ≠ tab4B := by decide
theorem sanity_addCellToDiagram_pos : addCellToDiagram [2, 1] 1 = [2, 2] := rfl
theorem sanity_addCellToDiagram_neg : addCellToDiagram [2, 1] 1 ≠ [3, 1] := by decide
theorem sanity_sumRange_pos : sumRange 1 3 (fun i => i) = 6 := rfl
theorem sanity_sumRange_neg : sumRange 1 3 (fun i => i) ≠ 5 := by decide

theorem sanity_IsKMinor_pos : IsKMinor 1 tab4A [[1, 3], [2]] :=
  IsKMinor.succ 1 (by omega) (by decide) (by change IsKMinor 0 [[1, 3], [2]] [[1, 3], [2]]; exact IsKMinor.zero _)

theorem sanity_IsKMinor_neg : ¬ IsKMinor 1 tab4A [[1, 2, 3]] := by
  intro h
  cases h with
  | succ m hm1 hmn h0 =>
      have hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by change m ≤ 4 at hmn; omega
      rcases hm with rfl | rfl | rfl | rfl <;> cases h0

theorem sanity_EqualMinorSets_neg : ¬ EqualMinorSets 1 tab4A [[1, 2, 3, 4]] := by
  intro h
  have h1 : IsKMinor 1 [[1, 2, 3, 4]] [[1, 2, 3]] :=
    IsKMinor.succ 4 (by omega) (by decide) (by change IsKMinor 0 [[1, 2, 3]] [[1, 2, 3]]; exact IsKMinor.zero _)
  exact sanity_IsKMinor_neg ((h [[1, 2, 3]]).mpr h1)

theorem sanity_EqualMinorMultisets_pos : EqualMinorMultisets 1 tab4A tab4B := by
  intro U
  change (if [[1, 3], [2]] = U then 1 else 0) + ((if [[1, 3], [2]] = U then 1 else 0) +
    ((if [[1, 2], [3]] = U then 1 else 0) + ((if [[1, 2], [3]] = U then 1 else 0) + 0))) =
    (if [[1, 2], [3]] = U then 1 else 0) + ((if [[1, 2], [3]] = U then 1 else 0) +
    ((if [[1, 3], [2]] = U then 1 else 0) + ((if [[1, 3], [2]] = U then 1 else 0) + 0)))
  by_cases h1 : [[1, 3], [2]] = U <;> by_cases h2 : [[1, 2], [3]] = U <;> simp [h1, h2]

theorem sanity_EqualMinorMultisets_neg : ¬ EqualMinorMultisets 1 tab4A [[1, 2, 3, 4]] := by
  intro h
  have h0 := h [[1, 2, 3]]
  have hne : minorCount 1 tab4A [[1, 2, 3]] ≠ minorCount 1 [[1, 2, 3, 4]] [[1, 2, 3]] := by decide
  exact hne h0

theorem sanity_subsetMinorCountAux_pos : subsetMinorCountAux 1 4 tab4A [[1, 3], [2]] = 2 := rfl
theorem sanity_subsetMinorCountAux_neg : subsetMinorCountAux 1 4 tab4A [[1, 3], [2]] ≠ 1 := by decide
theorem sanity_subsetMinorCount_pos : subsetMinorCount 1 tab4A [[1, 3], [2]] = 2 := rfl
theorem sanity_subsetMinorCount_neg : subsetMinorCount 1 tab4A [[1, 3], [2]] ≠ 1 := by decide

theorem sanity_EqualSubsetMultisets_pos : EqualSubsetMultisets 1 tab4A tab4B := by
  intro U
  change 0 + (if [[1, 3], [2]] = U then 1 else 0) + (if [[1, 3], [2]] = U then 1 else 0) +
    (if [[1, 2], [3]] = U then 1 else 0) + (if [[1, 2], [3]] = U then 1 else 0) =
    0 + (if [[1, 2], [3]] = U then 1 else 0) + (if [[1, 2], [3]] = U then 1 else 0) +
    (if [[1, 3], [2]] = U then 1 else 0) + (if [[1, 3], [2]] = U then 1 else 0)
  by_cases h1 : [[1, 3], [2]] = U <;> by_cases h2 : [[1, 2], [3]] = U <;> simp [h1, h2]

theorem sanity_EqualSubsetMultisets_neg : ¬ EqualSubsetMultisets 1 tab4A [[1, 2, 3, 4]] := by
  intro h
  have h0 := h [[1, 2, 3]]
  have hne : subsetMinorCount 1 tab4A [[1, 2, 3]] ≠ subsetMinorCount 1 [[1, 2, 3, 4]] [[1, 2, 3]] := by decide
  exact hne h0

private theorem isSYT_1_unique {T : Tableau} (hT : IsSYT 1 T) : T = [[1]] := by
  rcases hT.2.2.1 1 (Nat.le_refl 1) (Nat.le_refl 1) with ⟨r, c, hg, _⟩
  cases T with
  | nil => simp [entryAt, listGetOpt] at hg
  | cons row0 rest =>
      cases row0 with
      | nil =>
          have hp := hT.1
          cases rest <;> simp [shape, IsYoungDiagram] at hp
      | cons a0 row0' =>
          have hget0 : entryAt ((a0 :: row0') :: rest) 0 0 = some a0 := rfl
          have hb0 := hT.2.1 0 0 a0 hget0
          have ha0 : a0 = 1 := by omega
          subst ha0
          have hrow0' : row0' = [] := by
            cases row0' with
            | nil => rfl
            | cons b _ =>
                have hgt := hT.2.2.2.1 0 0 1 b rfl rfl
                have hb := hT.2.1 0 1 b rfl; omega
          subst hrow0'
          have hrest : rest = [] := by
            cases rest with
            | nil => rfl
            | cons row1 rest' =>
                cases row1 with
                | nil =>
                    have hp := hT.1
                    cases rest' <;> simp [shape, IsYoungDiagram] at hp
                | cons b _ =>
                    have hgt := hT.2.2.2.2 0 0 1 b rfl rfl
                    have hb := hT.2.1 1 0 b rfl; omega
          subst hrest; rfl

theorem sanity_InjectiveMinorSet_pos : InjectiveMinorSet 1 1 := by
  intro T T' hT hT' _
  rw [isSYT_1_unique hT, isSYT_1_unique hT']

theorem sanity_InjectiveMinorMultiset_pos : InjectiveMinorMultiset 1 1 := by
  intro T T' hT hT' _
  rw [isSYT_1_unique hT, isSYT_1_unique hT']

theorem sanity_InjectiveMinorMultiset_neg : ¬ InjectiveMinorMultiset 1 4 := by
  intro h
  have heq := h tab4A tab4B isSYT_tab4A isSYT_tab4B sanity_EqualMinorMultisets_pos
  exact (by decide : tab4A ≠ tab4B) heq

theorem sanity_IsTwoRowSYT_pos : IsTwoRowSYT 4 tab4A := ⟨isSYT_tab4A, by decide⟩
theorem sanity_IsTwoRowSYT_neg : ¬ IsTwoRowSYT 4 [[1], [2], [3], [4]] := by
  intro h; have := h.2; simp at this

theorem sanity_InjectiveTwoRowMinorSet_pos : InjectiveTwoRowMinorSet 1 1 := by
  intro T T' hT hT' _
  rw [isSYT_1_unique hT.1, isSYT_1_unique hT'.1]

theorem sanity_InjectiveTwoRowMinorSet_neg : ¬ InjectiveTwoRowMinorSet 1 4 := by
  intro h
  have hB : IsTwoRowSYT 4 tab4B := ⟨isSYT_tab4B, by decide⟩
  have heq := h tab4A tab4B sanity_IsTwoRowSYT_pos hB sanity_tab4A_tab4B_equal_M1
  exact (by decide : tab4A ≠ tab4B) heq

theorem sanity_Subdiagram_pos : Subdiagram [1] [2] := by
  refine ⟨by simp [IsYoungDiagram], by simp [IsYoungDiagram], fun r => ?_⟩
  cases r with | zero => simp [shapeRowLen] | succ _ => simp [shapeRowLen]

theorem sanity_Subdiagram_neg : ¬ Subdiagram [2] [1] := by
  intro h; have := h.2.2 0; simp [shapeRowLen] at this

theorem sanity_InDiagramsAfterK_pos : InDiagramsAfterK 1 [2] [1] :=
  ⟨sanity_Subdiagram_pos, rfl⟩

theorem sanity_InDiagramsAfterK_neg : ¬ InDiagramsAfterK 1 [2] [2] := by
  intro h; have := h.2; simp [diagramSize] at this

theorem sanity_IsAddableCell_pos : IsAddableCell [1] 0 1 :=
  ⟨by simp [IsYoungDiagram], rfl, fun r' hr' => by omega⟩

theorem sanity_IsAddableCell_neg : ¬ IsAddableCell [2, 1] 1 0 := by
  intro h; have := h.2.1; simp [shapeRowLen] at this

theorem sanity_IsAmbiguousTriple_pos : IsAmbiguousTriple 1 2 [1] 0 1 1 0 := by
  have h1 : IsAddableCell [1] 0 1 := ⟨by simp [IsYoungDiagram], rfl, fun r' hr' => by omega⟩
  have h2 : IsAddableCell [1] 1 0 := ⟨by simp [IsYoungDiagram], rfl, fun r' hr' => by
    have : r' = 0 := by omega
    subst this; simp [shapeRowLen]⟩
  refine ⟨rfl, h1, h2, Or.inl (by omega), fun nu => ?_⟩
  have hnu1 : ∀ lam, InDiagramsAfterK 1 lam nu → diagramSize lam = 2 → nu = [1] := by
    intro lam hD hsz
    have hnsz : diagramSize nu = 1 := by have := hD.2; omega
    cases nu with
    | nil => simp [diagramSize] at hnsz
    | cons a rest =>
        cases rest with
        | nil => simp [diagramSize] at hnsz; subst hnsz; rfl
        | cons b tail =>
            have hp := hD.1.1
            have ha1 : 1 ≤ a := hp.1
            have hb1 : 1 ≤ b := by
              cases tail with
              | nil => exact hp.2.2
              | cons _ _ => exact hp.2.2.1
            simp [diagramSize] at hnsz; omega
  constructor <;> intro hD
  · have hnu := hnu1 _ hD rfl; subst hnu
    refine ⟨⟨by simp [IsYoungDiagram], by simp [IsYoungDiagram, addCellToDiagram], fun r => ?_⟩, rfl⟩
    cases r with | zero => simp [addCellToDiagram, shapeRowLen] | succ _ => simp [addCellToDiagram, shapeRowLen]
  · have hnu := hnu1 _ hD rfl; subst hnu
    exact sanity_InDiagramsAfterK_pos

theorem sanity_IsAmbiguousTriple_neg : ¬ IsAmbiguousTriple 1 3 [2] 0 2 1 0 := by
  intro h
  have hsub : InDiagramsAfterK 1 [2, 1] [1, 1] := by
    refine ⟨⟨by simp [IsYoungDiagram], by simp [IsYoungDiagram], fun r => ?_⟩, rfl⟩
    cases r with
    | zero => simp [shapeRowLen]
    | succ r' => cases r' with | zero => simp [shapeRowLen] | succ _ => simp [shapeRowLen]
  have hbad := (h.2.2.2.2 [1, 1]).mpr hsub
  have hrow1 := hbad.1.2.2 1
  simp [addCellToDiagram, shapeRowLen] at hrow1

theorem sanity_beqTopState_pos : beqTopState { lam := [2], marked := [(0, 1)] } { lam := [2], marked := [(0, 1)] } = true := rfl
theorem sanity_beqTopState_neg : beqTopState { lam := [2], marked := [(0, 1)] } { lam := [1, 1], marked := [(1, 0)] } ≠ true := by decide
theorem sanity_memTopState_pos : memTopState { lam := [2], marked := [] } [{ lam := [2], marked := [] }] = true := rfl
theorem sanity_memTopState_neg : memTopState { lam := [2], marked := [] } [] ≠ true := by decide
theorem sanity_collectMarkedCells_pos : collectMarkedCells tab4A 3 2 = [(1, 0), (1, 1)] := rfl
theorem sanity_collectMarkedCells_neg : collectMarkedCells tab4A 3 2 ≠ [] := by decide
theorem sanity_indexOfCell_pos : indexOfCell (1, 0) 0 [(1, 0), (1, 1)] = some 0 := rfl
theorem sanity_indexOfCell_neg : indexOfCell (0, 0) 0 [(1, 0), (1, 1)] ≠ some 0 := by decide
theorem sanity_replaceCell_pos : replaceCell (1, 0) (0, 0) [(1, 0), (1, 1)] = [(0, 0), (1, 1)] := rfl
theorem sanity_replaceCell_neg : replaceCell (1, 0) (0, 0) [(1, 0), (1, 1)] ≠ [(1, 0), (1, 1)] := by decide
theorem sanity_decDiagramRow_pos : decDiagramRow [2, 2] 1 = [2, 1] := rfl
theorem sanity_decDiagramRow_neg : decDiagramRow [2, 2] 1 ≠ [2, 2] := by decide
theorem sanity_topSlideLoop_pos : topSlideLoop 2 [2] [(0, 1)] 0 0 = { lam := [1], marked := [(0, 0)] } := rfl
theorem sanity_topSlideLoop_neg : topSlideLoop 2 [2] [(0, 1)] 0 0 ≠ { lam := [2], marked := [(0, 1)] } := by
  intro h; injection h with h1 _; cases h1
theorem sanity_memCell_pos : memCell (0, 1) [(0, 1)] = true := rfl
theorem sanity_memCell_neg : memCell (0, 0) [(0, 1)] ≠ true := by decide
theorem sanity_isUnmarkedCell_pos : isUnmarkedCell { lam := [2], marked := [(0, 1)] } 0 0 = true := rfl
theorem sanity_isUnmarkedCell_neg : isUnmarkedCell { lam := [2], marked := [(0, 1)] } 0 1 ≠ true := by decide
theorem sanity_isUnmarkedOC_pos : isUnmarkedOC { lam := [2], marked := [(0, 1)] } 0 0 = true := rfl
theorem sanity_isUnmarkedOC_neg : isUnmarkedOC { lam := [2], marked := [(0, 1)] } 0 1 ≠ true := by decide
theorem sanity_rowCells_pos : rowCells 0 0 2 = [(0, 0), (0, 1)] := rfl
theorem sanity_rowCells_neg : rowCells 0 0 2 ≠ [] := by decide
theorem sanity_diagramCellsAux_pos : diagramCellsAux 0 [2] = [(0, 0), (0, 1)] := rfl
theorem sanity_diagramCellsAux_neg : diagramCellsAux 0 [2] ≠ [] := by decide
theorem sanity_dedupTopStates_pos : dedupTopStates [{ lam := [1], marked := [] }, { lam := [1], marked := [] }] = [{ lam := [1], marked := [] }] := rfl
theorem sanity_dedupTopStates_neg : dedupTopStates [{ lam := [1], marked := [] }] ≠ [] := by decide
theorem sanity_markedDeletionSteps_pos : markedDeletionSteps { lam := [2], marked := [(0, 1)] } 0 [(0, 1)] = [{ lam := [1], marked := [] }] := rfl
theorem sanity_markedDeletionSteps_neg : markedDeletionSteps { lam := [2], marked := [(0, 1)] } 0 [(0, 1)] ≠ [] := by decide
theorem sanity_unmarkedOCSteps_pos : unmarkedOCSteps { lam := [2], marked := [(0, 1)] } [(0, 0), (0, 1)] = [{ lam := [1], marked := [(0, 0)] }] := rfl
theorem sanity_unmarkedOCSteps_neg : unmarkedOCSteps { lam := [2], marked := [(0, 1)] } [(0, 0), (0, 1)] ≠ [] := by decide
theorem sanity_topSteps1_pos : (topSteps1 { lam := [2], marked := [(0, 1)] }).length = 2 := rfl
theorem sanity_topSteps1_neg : topSteps1 { lam := [2], marked := [(0, 1)] } ≠ [] := by decide
theorem sanity_topStepsList_pos : topStepsList 0 [{ lam := [1], marked := [] }] = [{ lam := [1], marked := [] }] := rfl
theorem sanity_topStepsList_neg : topStepsList 0 [{ lam := [1], marked := [] }] ≠ [] := by decide
theorem sanity_cutTopState_pos : cutTopState 1 { lam := [2], marked := [(0, 0), (0, 1)] } = { lam := [2], marked := [(0, 1)] } := rfl
theorem sanity_cutTopState_neg : cutTopState 1 { lam := [2], marked := [(0, 0), (0, 1)] } ≠ { lam := [2], marked := [(0, 0)] } := by
  intro h; injection h with _ hm; cases hm
theorem sanity_topReachCutList_pos : topReachCutList 0 1 { lam := [2], marked := [(0, 1)] } = [{ lam := [2], marked := [(0, 1)] }] := rfl
theorem sanity_topReachCutList_neg : topReachCutList 0 1 { lam := [2], marked := [(0, 1)] } ≠ [] := by decide
theorem sanity_InTopQ_pos : InTopQ 0 1 { lam := [2], marked := [(0, 1)] } { lam := [2], marked := [(0, 1)] } := by
  simp [InTopQ, topReachCutList, topStepsList, dedupTopStates, memTopState, cutTopState]
theorem sanity_InTopQ_neg : ¬ InTopQ 0 1 { lam := [2], marked := [(0, 1)] } { lam := [1], marked := [] } := by
  simp [InTopQ, topReachCutList, topStepsList, dedupTopStates, memTopState, cutTopState]

theorem sanity_IsBallotFrom_neg : ¬ IsBallotFrom 0 0 [RowDir.B] := by simp [IsBallotFrom]
theorem sanity_ballotTableauAux_pos : ballotTableauAux 1 [] [] [RowDir.T] = [[1]] := rfl
theorem sanity_ballotTableauAux_neg : ballotTableauAux 1 [] [] [RowDir.T] ≠ [] := by decide
theorem sanity_ballotTableau_neg : ballotTableau [RowDir.T, RowDir.T] ≠ [[1], [2]] := by decide
theorem sanity_flipFirstNeg_pos : flipFirstNeg 0 0 [RowDir.B] = [RowDir.T] := rfl
theorem sanity_flipFirstNeg_neg : flipFirstNeg 0 0 [RowDir.B] ≠ [RowDir.B] := by decide
theorem sanity_ballotDelete_neg : ballotDelete [RowDir.T, RowDir.B] 0 ≠ [RowDir.B] := by decide
theorem sanity_blockWord_pos : blockWord 2 1 1 = [RowDir.T, RowDir.T, RowDir.B, RowDir.T] := rfl
theorem sanity_blockWord_neg : blockWord 2 1 1 ≠ [RowDir.T] := by decide
theorem sanity_InThm4Set_pos : InThm4Set 0 (ballotTableau (blockWord 3 0 0)) := Or.inl rfl
theorem sanity_InThm4Set_neg : ¬ InThm4Set 0 [] := by
  intro h
  rcases h with h0 | ⟨a, b, c, htab, hsum, _, _, _⟩
  · cases h0
  · have hlen : (blockWord a b c).length = 3 := by
      simp [blockWord]; omega
    cases hbw : blockWord a b c with
    | nil => rw [hbw] at hlen; simp at hlen
    | cons d ds =>
        rw [hbw] at htab
        have hne : ∀ next top bot ws, (top ≠ [] ∨ bot ≠ []) → ballotTableauAux next top bot ws ≠ [] := by
          intro next top bot ws
          induction ws generalizing next top bot with
          | nil =>
              intro hne'; simp only [ballotTableauAux]
              cases hbot : bot with
              | nil =>
                  cases htop : top with
                  | nil => simp [htop, hbot] at hne'
                  | cons _ _ => simp
              | cons _ _ => simp
          | cons d' ds' ih =>
              intro _; cases d'
              · exact ih _ _ _ (Or.inl (by simp))
              · exact ih _ _ _ (Or.inr (by simp))
        cases d
        · exact hne 2 [1] [] ds (Or.inl (by simp)) htab.symm
        · exact hne 2 [] [1] ds (Or.inr (by simp)) htab.symm

theorem sanity_HookDir_ctorIdx_pos : HookDir.ctorIdx HookDir.R = 0 := rfl
theorem sanity_HookDir_ctorIdx_neg : HookDir.ctorIdx HookDir.R ≠ 1 := by decide
theorem sanity_hookTableauAux_pos : hookTableauAux 2 [1] [] [HookDir.R] = [[1, 2]] := rfl
theorem sanity_hookTableauAux_neg : hookTableauAux 2 [1] [] [HookDir.R] ≠ [[1], [2]] := by decide
theorem sanity_hookTableau_neg : hookTableau [HookDir.R] ≠ [[1], [2]] := by decide
theorem sanity_natFact_pos : natFact 4 = 24 := rfl
theorem sanity_natFact_neg : natFact 4 ≠ 12 := by decide
theorem sanity_subseqCount_pos : subseqCount [HookDir.R, HookDir.C, HookDir.R] [HookDir.R] = 2 := rfl
theorem sanity_subseqCount_neg : subseqCount [HookDir.R, HookDir.C, HookDir.R] [HookDir.R] ≠ 1 := by decide
theorem sanity_weightedFirstSumAux_pos : weightedFirstSumAux 1 [HookDir.R, HookDir.C] [HookDir.R] = 1 := rfl
theorem sanity_weightedFirstSumAux_neg : weightedFirstSumAux 1 [HookDir.R, HookDir.C] [HookDir.R] ≠ 2 := by decide

theorem sanity_SameSDeck_pos : SameSDeck 1 [HookDir.R, HookDir.C] [HookDir.C, HookDir.R] := by
  refine ⟨rfl, fun u hu => ?_⟩
  cases u with
  | nil => simp at hu
  | cons a rest =>
      cases rest with
      | nil => cases a <;> rfl
      | cons _ _ => simp at hu

theorem sanity_SameSDeck_neg : ¬ SameSDeck 1 [HookDir.R] [HookDir.C] := by
  intro h
  have := h.2 [HookDir.R] rfl
  simp [subseqCount] at this

theorem sanity_thueMorsePair_pos : thueMorsePair 0 = ([HookDir.R], [HookDir.C]) := rfl
theorem sanity_thueMorsePair_neg : thueMorsePair 0 ≠ ([HookDir.C], [HookDir.R]) := by decide
theorem sanity_thueMorseA_neg : thueMorseA 1 ≠ [HookDir.C, HookDir.R] := by decide
theorem sanity_thueMorseB_neg : thueMorseB 1 ≠ [HookDir.R, HookDir.C] := by decide
theorem sanity_hookK8TableauA_neg : hookK8TableauA ≠ hookK8TableauB := by decide
theorem sanity_hookK8TableauB_neg : hookK8TableauB ≠ hookK8TableauA := by decide
theorem sanity_k3CounterTableauA_pos : k3CounterTableauA.length = 2 := rfl
theorem sanity_k3CounterTableauA_neg : k3CounterTableauA ≠ k3CounterTableauB := by decide
theorem sanity_k3CounterTableauB_pos : k3CounterTableauB.length = 2 := rfl
theorem sanity_k3CounterTableauB_neg : k3CounterTableauB ≠ k3CounterTableauA := by decide
theorem sanity_k4CounterTableauA_pos : k4CounterTableauA.length = 2 := rfl
theorem sanity_k4CounterTableauA_neg : k4CounterTableauA ≠ k4CounterTableauB := by decide
theorem sanity_k4CounterTableauB_pos : k4CounterTableauB.length = 2 := rfl
theorem sanity_k4CounterTableauB_neg : k4CounterTableauB ≠ k4CounterTableauA := by decide

theorem theorem_k2_threshold_nonvacuous : ∃ (n : Nat) (_ : 2 ≤ n), True :=
  ⟨2, Nat.le_refl 2, trivial⟩

theorem theorem_k3_threshold_nonvacuous : ∃ (n : Nat) (_ : 2 ≤ n), True :=
  ⟨2, Nat.le_refl 2, trivial⟩

theorem theorem_k4_threshold_nonvacuous : ∃ (n : Nat) (_ : 2 ≤ n), True :=
  ⟨2, Nat.le_refl 2, trivial⟩

theorem sanity_shape_pos : shape [[1, 2], [3]] = [2, 1] := rfl
theorem sanity_entryAt_pos : entryAt [[1, 2], [3]] 0 1 = some 2 := rfl
theorem sanity_listGetOpt_pos : listGetOpt [10, 20] 1 = some 20 := rfl
theorem sanity_IsBallotFrom_pos : IsBallotFrom 0 0 [RowDir.T, RowDir.B] := by
  simp [IsBallotFrom]

end SytHookConjectureRefutationSanity
