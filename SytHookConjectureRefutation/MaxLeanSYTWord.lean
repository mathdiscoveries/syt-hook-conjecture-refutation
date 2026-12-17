/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache-2.0 license.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.MaxLeanSYTMasked
import SytHookConjectureRefutation.MaxLeanK4Data -- build-order serialization (prevents runner OOM)

/-!
# Fast `O(n)` Word-Level Jeu de Taquin & Single-Pass Fused `SYTTrie` Engine

Computes jeu de taquin 1-deletions directly on Yamanouchi row words (`delWord`, `delWordSlide`)
in `O(n)` list operations without constructing intermediate `Tableau` values or running
`findEntry`/`slideLoop`/`sytWord`, and fuses closure verification directly into the nonzero
bitmask / positive-weight trie invariant (`buildSYTWordChain`, `buildMultisetWordChain`).

Pure core Lean 4 (zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only).
-/

@[expose] public section

namespace SytHookConjectureRefutation.MaxLean

open SytHookConjectureRefutation

/-! ### 1. Word-Level Jeu de Taquin Deletion (`delWord`, `delWordSlide`) -/

/-- Diagram obtained by appending a Yamanouchi suffix `rs` to starting diagram `lam`. -/
def wordShape (lam : List Nat) : List Nat → List Nat
  | [] => lam
  | r :: rs => wordShape (addCellToDiagram lam r) rs

/-- Suffix of word-level jeu de taquin deletion after deleting cell `(hr, hc)` from prefix
diagram `lam` (where `lam` already includes `(hr, hc)`). -/
def delWordSlide (lam : List Nat) (hr hc : Nat) : List Nat → List Nat
  | [] => []
  | r :: rs =>
      let c := shapeRowLen lam r
      let lam' := addCellToDiagram lam r
      if r == hr && c == hc + 1 then
        hr :: delWordSlide lam' hr c rs
      else if r == hr + 1 && c == hc then
        hr :: delWordSlide lam' r hc rs
      else
        r :: delWordSlide lam' hr hc rs

/-- Final outer-corner hole `(hr', hc')` vacated by `delWordSlide`. -/
def delWordSlideHole (lam : List Nat) (hr hc : Nat) : List Nat → Nat × Nat
  | [] => (hr, hc)
  | r :: rs =>
      let c := shapeRowLen lam r
      let lam' := addCellToDiagram lam r
      if r == hr && c == hc + 1 then delWordSlideHole lam' hr c rs
      else if r == hr + 1 && c == hc then delWordSlideHole lam' r hc rs
      else delWordSlideHole lam' hr hc rs

/-- Delete 0-based index `idx` (entry `idx + 1`) from Yamanouchi word `w`. -/
def delWordAux (lam : List Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | 0, r :: rs =>
      delWordSlide (addCellToDiagram lam r) r (shapeRowLen lam r) rs
  | idx + 1, r :: rs =>
      r :: delWordAux (addCellToDiagram lam r) idx rs

/-- Final outer-corner hole `(hr', hc')` vacated by `delWordAux`. -/
def delWordHoleAux (lam : List Nat) : Nat → List Nat → Nat × Nat
  | _, [] => (0, 0)
  | 0, r :: rs =>
      delWordSlideHole (addCellToDiagram lam r) r (shapeRowLen lam r) rs
  | idx + 1, r :: rs =>
      delWordHoleAux (addCellToDiagram lam r) idx rs

def delWord (w : List Nat) (idx : Nat) : List Nat :=
  delWordAux [] idx w

/-! ### 2. Soundness of `delWord` against `deleteEntry` via `lemma1_part_b` -/

theorem wordShape_append (lam xs ys : List Nat) :
    wordShape lam (xs ++ ys) = wordShape (wordShape lam xs) ys := by
  induction xs generalizing lam with
  | nil => rfl
  | cons r rs ih => simp only [List.cons_append, wordShape, ih]

theorem isAddableCell_row_le {lam : List Nat} {r c : Nat} (h : IsAddableCell lam r c) :
    r ≤ lam.length := by
  cases r with
  | zero => exact Nat.zero_le _
  | succ r' =>
      have hlt := h.2.2 r' rfl
      have hpos : 0 < shapeRowLen lam r' := by omega
      have hrl : ∀ (xs : List Nat) (k : Nat), 0 < shapeRowLen xs k → k < xs.length := by
        intro xs; induction xs with
        | nil => intro k hk; simp [shapeRowLen] at hk
        | cons a rest ih =>
            intro k hk; cases k with
            | zero => simp
            | succ k' => simp only [shapeRowLen] at hk; have := ih k' hk; simp; omega
      have := hrl lam r' hpos; omega

theorem wordShape_sytWord :
    ∀ (n : Nat) (T : Tableau), IsSYT n T → wordShape [] (sytWord n T) = shape T := by
  intro n; induction n with
  | zero =>
      intro T hT
      cases T with
      | nil => rfl
      | cons row rows =>
          cases row with
          | nil =>
              have := hT.1
              cases rows <;> simp [shape, IsYoungDiagram] at this
          | cons x _ =>
              have := hT.2.1 0 0 x rfl; omega
  | succ n' ih =>
      intro T hT
      rcases hT.2.2.1 (n' + 1) (by omega) (Nat.le_refl _) with ⟨r, c, hmax, _⟩
      rcases eq_addCellToRow_removeMax hT hmax with ⟨hadd, hEq⟩
      have hT0 := removeMax_isSYT hT
      have hsw : sytWord (n' + 1) T = sytWord n' (removeMax (n' + 1) T) ++ [r] := by
        conv => lhs; rw [hEq]
        exact sytWord_addCellToRow hT0 hadd
      rw [hsw, wordShape_append, ih _ hT0]
      simp only [wordShape]
      conv => rhs; rw [hEq]
      exact (shape_addCellToRow _ r (n' + 1) (by simpa [shape] using isAddableCell_row_le hadd)).symm

theorem delWordSlide_snoc (lam : List Nat) (hr hc : Nat) (xs : List Nat) (rMax : Nat) :
    let h0 := delWordSlideHole lam hr hc xs
    let cMax := shapeRowLen (wordShape lam xs) rMax
    delWordSlide lam hr hc (xs ++ [rMax]) =
      delWordSlide lam hr hc xs ++
        [if rMax == h0.1 && cMax == h0.2 + 1 then h0.1
         else if rMax == h0.1 + 1 && cMax == h0.2 then h0.1
         else rMax] ∧
    delWordSlideHole lam hr hc (xs ++ [rMax]) =
      if rMax == h0.1 && cMax == h0.2 + 1 then (h0.1, cMax)
      else if rMax == h0.1 + 1 && cMax == h0.2 then (rMax, h0.2)
      else h0 := by
  induction xs generalizing lam hr hc with
  | nil =>
      simp only [List.nil_append, delWordSlide, delWordSlideHole, wordShape]
      by_cases h1 : (rMax == hr && shapeRowLen lam rMax == hc + 1) = true
      · simp [h1]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (rMax == hr + 1 && shapeRowLen lam rMax == hc) = true <;> simp [h2]
  | cons r rs ih =>
      simp only [List.cons_append, delWordSlide, delWordSlideHole, wordShape]
      by_cases h1 : (r == hr && shapeRowLen lam r == hc + 1) = true
      · simp only [h1, ↓reduceIte]
        rcases ih (addCellToDiagram lam r) hr (shapeRowLen lam r) with ⟨hA, hB⟩
        exact ⟨by simp [hA], hB⟩
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (r == hr + 1 && shapeRowLen lam r == hc) = true
        · simp only [h2, ↓reduceIte]
          rcases ih (addCellToDiagram lam r) r hc with ⟨hA, hB⟩
          exact ⟨by simp [hA], hB⟩
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          rcases ih (addCellToDiagram lam r) hr hc with ⟨hA, hB⟩
          exact ⟨by simp [hA], hB⟩

theorem delWordAux_snoc (lam : List Nat) (idx : Nat) (xs : List Nat) (rMax : Nat)
    (hidx : idx < xs.length) :
    let h0 := delWordHoleAux lam idx xs
    let cMax := shapeRowLen (wordShape lam xs) rMax
    delWordAux lam idx (xs ++ [rMax]) =
      delWordAux lam idx xs ++
        [if rMax == h0.1 && cMax == h0.2 + 1 then h0.1
         else if rMax == h0.1 + 1 && cMax == h0.2 then h0.1
         else rMax] ∧
    delWordHoleAux lam idx (xs ++ [rMax]) =
      if rMax == h0.1 && cMax == h0.2 + 1 then (h0.1, cMax)
      else if rMax == h0.1 + 1 && cMax == h0.2 then (rMax, h0.2)
      else h0 := by
  induction xs generalizing lam idx with
  | nil => simp at hidx
  | cons r rs ih =>
      cases idx with
      | zero =>
          simp only [List.cons_append, delWordAux, delWordHoleAux, wordShape]
          exact delWordSlide_snoc (addCellToDiagram lam r) r (shapeRowLen lam r) rs rMax
      | succ idx' =>
          simp only [List.cons_append, delWordAux, delWordHoleAux, wordShape]
          rcases ih (addCellToDiagram lam r) idx' (by simp at hidx; omega) with ⟨hA, hB⟩
          exact ⟨by simp [hA], hB⟩

theorem delWordAux_snoc_last (lam : List Nat) (xs : List Nat) (rMax : Nat) :
    delWordAux lam xs.length (xs ++ [rMax]) = xs ∧
    delWordHoleAux lam xs.length (xs ++ [rMax]) = (rMax, shapeRowLen (wordShape lam xs) rMax) := by
  induction xs generalizing lam with
  | nil => simp [delWordAux, delWordHoleAux, delWordSlide, delWordSlideHole, wordShape]
  | cons r rs ih =>
      simp only [List.length_cons, List.cons_append, delWordAux, delWordHoleAux, wordShape]
      rcases ih (addCellToDiagram lam r) with ⟨hA, hB⟩
      exact ⟨by simp [hA], hB⟩

theorem delWord_sytWord_and_hole :
    ∀ (n : Nat) (T : Tableau) (idx : Nat),
      IsSYT (n + 1) T → idx ≤ n →
      delWord (sytWord (n + 1) T) idx = sytWord n (deleteEntry T (idx + 1)) ∧
      shapeRowLen (shape T) (delWordHoleAux [] idx (sytWord (n + 1) T)).1 =
        (delWordHoleAux [] idx (sytWord (n + 1) T)).2 + 1 ∧
      ∀ i, shapeRowLen (shape (deleteEntry T (idx + 1))) i =
        if i = (delWordHoleAux [] idx (sytWord (n + 1) T)).1
        then (delWordHoleAux [] idx (sytWord (n + 1) T)).2
        else shapeRowLen (shape T) i := by
  intro n; induction n with
  | zero =>
      intro T idx hT hidx
      have hi0 : idx = 0 := by omega
      subst hi0
      have hT1 := isSYT_one_unique hT
      subst hT1
      refine ⟨rfl, rfl, ?_⟩
      intro i; cases i <;> rfl
  | succ n' ih =>
      intro T idx hT hidx
      rcases hT.2.2.1 (n' + 2) (by omega) (Nat.le_refl _) with ⟨rMax, cMax, hmax, _⟩
      rcases eq_addCellToRow_removeMax hT hmax with ⟨haddMax, hEqT⟩
      let T0 := removeMax (n' + 2) T
      have hT0 : IsSYT (n' + 1) T0 := removeMax_isSYT hT
      have hswT : sytWord (n' + 2) T = sytWord (n' + 1) T0 ++ [rMax] := by
        conv => lhs; rw [hEqT]
        exact sytWord_addCellToRow hT0 haddMax
      have hshT_eq : shape T = addCellToDiagram (shape T0) rMax := by
        conv => lhs; rw [hEqT]
        exact shape_addCellToRow T0 rMax (n' + 2) (by simpa [shape, T0] using isAddableCell_row_le haddMax)
      have hshT : ∀ i, shapeRowLen (shape T) i =
          if i = rMax then cMax + 1 else shapeRowLen (shape T0) i := by
        intro i; rw [hshT_eq]; exact (addCellToDiagram_props haddMax).2.1 i
      have hws0 : wordShape [] (sytWord (n' + 1) T0) = shape T0 := wordShape_sytWord (n' + 1) T0 hT0
      have hcMax_eq : shapeRowLen (wordShape [] (sytWord (n' + 1) T0)) rMax = cMax := by
        rw [hws0]; exact haddMax.2.1.symm
      by_cases hlast : idx = n' + 1
      · subst hlast
        have hdelMax : deleteEntry T (n' + 2) = T0 :=
          deleteEntry_max_eq_removeMax (n := n' + 2) (by omega) hT
        have hsn := delWordAux_snoc_last [] (sytWord (n' + 1) T0) rMax
        rw [sytWord_length (n' + 1) T0] at hsn
        unfold delWord
        rw [hswT, hdelMax, hsn.1, hsn.2, hcMax_eq]
        refine ⟨rfl, ?_, ?_⟩
        · simpa using hshT rMax
        · intro i
          by_cases hi : i = rMax
          · subst hi; simp only [↓reduceIte]; exact haddMax.2.1.symm
          · simp [hi, hshT i]
      · have hidx_le : idx ≤ n' := by omega
        have hidx_lt : idx < (sytWord (n' + 1) T0).length := by rw [sytWord_length]; omega
        rcases ih T0 idx hT0 hidx_le with ⟨hihW, hihHr, hihSh⟩
        let U0 := deleteEntry T0 (idx + 1)
        let U := deleteEntry T (idx + 1)
        have hU_syt : IsSYT (n' + 1) U :=
          (deleteEntry_isSYT_and_shape hT (by omega) (by omega)).1
        have hU0_syt : IsSYT n' U0 :=
          (deleteEntry_isSYT_and_shape hT0 (by omega) (by omega)).1
        rcases lemma1_part_b (n' + 1) T (idx + 1) rMax cMax (by omega) hT hmax (by omega) (by omega) with
          ⟨hrmU, r', c', hmaxU, hpos⟩
        rcases eq_addCellToRow_removeMax hU_syt hmaxU with ⟨haddU_raw, hEqU_raw⟩
        have haddU : IsAddableCell (shape U0) r' c' := by rwa [hrmU] at haddU_raw
        have hEqU : U = addCellToRow U0 r' (n' + 1) := by rwa [hrmU] at hEqU_raw
        have hswU : sytWord (n' + 1) U = sytWord n' U0 ++ [r'] := by
          conv => lhs; rw [hEqU]
          exact sytWord_addCellToRow hU0_syt haddU
        have hshU_eq : shape U = addCellToDiagram (shape U0) r' := by
          conv => lhs; rw [hEqU]
          exact shape_addCellToRow U0 r' (n' + 1) (by simpa [shape] using isAddableCell_row_le haddU)
        have hshU : ∀ i, shapeRowLen (shape U) i =
            if i = r' then c' + 1 else shapeRowLen (shape U0) i := by
          intro i; rw [hshU_eq]; exact (addCellToDiagram_props haddU).2.1 i
        have hsn := delWordAux_snoc [] idx (sytWord (n' + 1) T0) rMax hidx_lt
        rw [hcMax_eq] at hsn
        rcases h0_eq : delWordHoleAux [] idx (sytWord (n' + 1) T0) with ⟨hr0, hc0⟩
        simp only [h0_eq] at hihHr hihSh hsn
        unfold delWord at hihW ⊢
        rw [hswT, hsn.1, hsn.2, hihW, hswU]
        have hc'_eq : c' = shapeRowLen (shape U0) r' := haddU.2.1
        have hcM_eq : cMax = shapeRowLen (shape T0) rMax := haddMax.2.1
        have hihSh' : ∀ i, shapeRowLen (shape U0) i =
            if i = hr0 then hc0 else shapeRowLen (shape T0) i := hihSh
        have haddMax_lt : ∀ p, rMax = p + 1 → cMax < shapeRowLen (shape T0) p :=
          fun p hp => haddMax.2.2 p hp.symm
        have haddU_lt : ∀ p, r' = p + 1 → c' < shapeRowLen (shape U0) p :=
          fun p hp => haddU.2.2 p hp.symm
        by_cases hA : rMax = hr0 ∧ cMax = hc0 + 1
        · rcases hA with ⟨hA1, hA2⟩
          have hcond1 : (rMax == hr0 && cMax == hc0 + 1) = true := by simp [hA1, hA2]
          simp only [hcond1, ↓reduceIte]
          have hr'_eq : r' = hr0 ∧ c' = hc0 := by
            rcases hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hsh' := hihSh' r'; rw [h1, hA1] at hsh'; simp only [↓reduceIte] at hsh'
              rw [h1, hA1] at hc'_eq; omega
            · exact ⟨by omega, by omega⟩
            · have hne : r' ≠ hr0 := by omega
              have hsh' := hihSh' r'; simp only [hne, ↓reduceIte] at hsh'
              have hlt := haddMax_lt r' (by omega)
              omega
          refine ⟨by rw [hr'_eq.1], by simp [hshT hr0, hA1], ?_⟩
          intro i
          rw [hshU i, hihSh' i, hshT i]
          by_cases hi : i = hr0
          · subst hi; simp [hr'_eq.1, hr'_eq.2, hA2]
          · have hir : i ≠ rMax := by omega
            simp [hi, hir, hr'_eq.1]
        · have hcond1 : (rMax == hr0 && cMax == hc0 + 1) = false := by
            by_cases h1 : rMax = hr0
            · have h2 : cMax ≠ hc0 + 1 := fun hc => hA ⟨h1, hc⟩
              simp [h1, h2]
            · simp [h1]
          simp only [hcond1, Bool.false_eq_true, ↓reduceIte]
          by_cases hB : rMax = hr0 + 1 ∧ cMax = hc0
          · rcases hB with ⟨hB1, hB2⟩
            have hcond2 : (rMax == hr0 + 1 && cMax == hc0) = true := by simp [hB1, hB2]
            simp only [hcond2, ↓reduceIte]
            have hr'_eq : r' = hr0 ∧ c' = hc0 := by
              rcases hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have hlt := haddU_lt hr0 (by omega)
                have hsh' := hihSh' hr0; simp only [↓reduceIte] at hsh'
                omega
              · have hne : r' ≠ hr0 := by omega
                have hsh' := hihSh' r'; simp only [hne, ↓reduceIte] at hsh'
                have hc' := hc'_eq
                rw [h1] at hsh' hc'; omega
              · exact ⟨by omega, by omega⟩
            refine ⟨by rw [hr'_eq.1], by simp [hshT rMax, hB2], ?_⟩
            intro i
            rw [hshU i, hihSh' i, hshT i]
            by_cases hir : i = rMax
            · have hne : rMax ≠ hr0 := by omega
              simp [hir, hne, hr'_eq.1, ← hcM_eq, hB2]
            · by_cases hih0 : i = hr0
              · subst hih0; simp [hir, hr'_eq.1, hr'_eq.2, hihHr]
              · simp [hir, hih0, hr'_eq.1]
          · have hcond2 : (rMax == hr0 + 1 && cMax == hc0) = false := by
              by_cases h1 : rMax = hr0 + 1
              · have h2 : cMax ≠ hc0 := fun hc => hB ⟨h1, hc⟩
                simp [h1, h2]
              · simp [h1]
            simp only [hcond2, Bool.false_eq_true, ↓reduceIte]
            have hr'_eq : r' = rMax ∧ c' = cMax := by
              rcases hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨h1, h2⟩
              · have hsh' := hihSh' r'
                have hc' := hc'_eq
                by_cases he : r' = hr0
                · simp only [he, ↓reduceIte] at hsh'
                  rw [he] at hc'
                  exact absurd ⟨by omega, by omega⟩ hA
                · simp only [he, ↓reduceIte] at hsh'
                  rw [h1] at hsh' hc'; omega
              · have hsh' := hihSh' r'
                have hc' := hc'_eq
                by_cases he : r' = hr0
                · simp only [he, ↓reduceIte] at hsh'
                  rw [he] at hc'
                  exact absurd ⟨by omega, by omega⟩ hB
                · simp only [he, ↓reduceIte] at hsh'
                  have hlt := haddMax_lt r' (by omega)
                  omega
            have hne_rh : hr0 ≠ rMax := by
              intro heq; apply hA; exact ⟨heq.symm, by rw [← heq] at hcM_eq; omega⟩
            refine ⟨by rw [hr'_eq.1], ?_, ?_⟩
            · rw [hshT hr0]; simp [hne_rh, hihHr]
            · intro i
              rw [hshU i, hihSh' i, hshT i]
              by_cases hir : i = rMax
              · simp [hir, hne_rh.symm, hr'_eq.1, hr'_eq.2]
              · by_cases hih0 : i = hr0
                · subst hih0; simp [hir, hr'_eq.1]
                · simp [hir, hih0, hr'_eq.1]

theorem delWord_sytWord {n : Nat} {T : Tableau} (hT : IsSYT (n + 1) T) {idx : Nat} (hidx : idx ≤ n) :
    delWord (sytWord (n + 1) T) idx = sytWord n (deleteEntry T (idx + 1)) :=
  (delWord_sytWord_and_hole n T idx hT hidx).1

/-! ### 3. Fused Trie Lookup (`getDelWordSlide`, `unionAllDelWord`, `sumAllDelWord`) -/

/-- Walk `tr` along `delWordSlide lam hr hc rs` with zero intermediate list allocation. -/
def getDelWordSlide (tr : SYTTrie) (lam : List Nat) (hr hc : Nat) : List Nat → Nat
  | [] => tr.get []
  | r :: rs =>
      let c := shapeRowLen lam r
      let lam' := addCellToDiagram lam r
      let (outR, hr', hc') :=
        if r == hr && c == hc + 1 then (hr, hr, c)
        else if r == hr + 1 && c == hc then (hr, r, hc)
        else (r, hr, hc)
      match tr with
      | .node cs =>
          match listGetOpt cs outR with
          | some sub => getDelWordSlide sub lam' hr' hc' rs
          | none => 0
      | _ => 0

theorem getDelWordSlide_eq (tr : SYTTrie) (lam : List Nat) (hr hc : Nat) (rs : List Nat) :
    getDelWordSlide tr lam hr hc rs = tr.get (delWordSlide lam hr hc rs) := by
  induction rs generalizing tr lam hr hc with
  | nil => rfl
  | cons r rest ih =>
      simp only [getDelWordSlide, delWordSlide]
      by_cases h1 : (r == hr && shapeRowLen lam r == hc + 1) = true
      · simp only [h1, ↓reduceIte]
        cases tr with
        | empty => rfl
        | leaf _ => rfl
        | node cs =>
            simp only [SYTTrie.get]
            cases listGetOpt cs hr with
            | none => rfl
            | some sub => exact ih sub _ hr (shapeRowLen lam r)
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (r == hr + 1 && shapeRowLen lam r == hc) = true
        · simp only [h2, ↓reduceIte]
          cases tr with
          | empty => rfl
          | leaf _ => rfl
          | node cs =>
              simp only [SYTTrie.get]
              cases listGetOpt cs hr with
              | none => rfl
              | some sub => exact ih sub _ r hc
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          cases tr with
          | empty => rfl
          | leaf _ => rfl
          | node cs =>
              simp only [SYTTrie.get]
              cases listGetOpt cs r with
              | none => rfl
              | some sub => exact ih sub _ hr hc

/-- Single-pass checked bitwise OR of `prev.get (delWordAux lam idx w)` over all `0 ≤ idx < w.length`;
returns `0` immediately if ANY 1-deletion lookup returns `0`. -/
def unionAllDelWord (prev : SYTTrie) (lam : List Nat) : List Nat → Nat
  | [] => 0
  | [_] => prev.get []
  | r :: rs =>
      let c := shapeRowLen lam r
      let lam' := addCellToDiagram lam r
      let v := getDelWordSlide prev lam' r c rs
      if v == 0 then 0
      else
        match prev with
        | .node cs =>
            match listGetOpt cs r with
            | some sub =>
                let rest := unionAllDelWord sub lam' rs
                if rest == 0 then 0 else v ||| rest
            | none => 0
        | _ => 0

theorem unionAllDelWord_spec :
    ∀ (w : List Nat) (prev : SYTTrie) (lam : List Nat),
      w ≠ [] →
      unionAllDelWord prev lam w ≠ 0 →
      (∀ idx, idx < w.length → prev.get (delWordAux lam idx w) ≠ 0) ∧
      (∀ b, Nat.testBit (unionAllDelWord prev lam w) b = true ↔
        ∃ idx, idx < w.length ∧ Nat.testBit (prev.get (delWordAux lam idx w)) b = true) := by
  intro w; induction w with
  | nil => intro _ _ hne; exact absurd rfl hne
  | cons r rs ih =>
      intro prev lam _ hnz
      cases rs with
      | nil =>
          simp only [unionAllDelWord] at hnz ⊢
          refine ⟨?_, ?_⟩
          · intro idx hi
            have hi0 : idx = 0 := by simp at hi; omega
            subst hi0; simpa [delWordAux, delWordSlide] using hnz
          · intro b; constructor
            · intro hb; exact ⟨0, by simp, by simpa [delWordAux, delWordSlide] using hb⟩
            · rintro ⟨idx, hi, hb⟩
              have hi0 : idx = 0 := by simp at hi; omega
              subst hi0; simpa [delWordAux, delWordSlide] using hb
      | cons r2 rest =>
          simp only [unionAllDelWord] at hnz ⊢
          let v := getDelWordSlide prev (addCellToDiagram lam r) r (shapeRowLen lam r) (r2 :: rest)
          have hv_eq : v = prev.get (delWordAux lam 0 (r :: r2 :: rest)) := by
            dsimp only [v, delWordAux]; exact getDelWordSlide_eq ..
          by_cases hv0 : v = 0
          · simp [v, hv0] at hnz
          · have hv_beq : (v == 0) = false := by simp [hv0]
            rw [show (getDelWordSlide prev (addCellToDiagram lam r) r (shapeRowLen lam r) (r2 :: rest) == 0) = false from hv_beq] at hnz ⊢
            simp only [Bool.false_eq_true, ↓reduceIte] at hnz ⊢
            cases prev with
            | empty => simp at hnz
            | leaf _ => simp at hnz
            | node cs =>
                cases hg : listGetOpt cs r with
                | none => simp [hg] at hnz
                | some sub =>
                    simp only [hg] at hnz ⊢
                    let res := unionAllDelWord sub (addCellToDiagram lam r) (r2 :: rest)
                    by_cases hres0 : res = 0
                    · simp [res, hres0] at hnz
                    · have hres_beq : (res == 0) = false := by simp [hres0]
                      rw [show (unionAllDelWord sub (addCellToDiagram lam r) (r2 :: rest) == 0) = false from hres_beq] at hnz ⊢
                      simp only [Bool.false_eq_true, ↓reduceIte] at hnz ⊢
                      rcases ih sub (addCellToDiagram lam r) (by simp) hres0 with ⟨ihNZ, ihBit⟩
                      refine ⟨?_, ?_⟩
                      · intro idx hi
                        cases idx with
                        | zero => rw [← hv_eq]; exact hv0
                        | succ idx' =>
                            simp only [delWordAux, SYTTrie.get, hg]
                            exact ihNZ idx' (by simp at hi; omega)
                      · intro b
                        rw [Nat.testBit_or, Bool.or_eq_true]
                        constructor
                        · intro hb
                          rcases hb with hb1 | hb2
                          · exact ⟨0, by simp, by rwa [← hv_eq]⟩
                          · rcases (ihBit b).mp hb2 with ⟨idx', hi', hbi⟩
                            exact ⟨idx' + 1, by simp at hi' ⊢; omega, by simpa [delWordAux, SYTTrie.get, hg] using hbi⟩
                        · rintro ⟨idx, hi, hb⟩
                          cases idx with
                          | zero => exact Or.inl (by change v.testBit b = true; rwa [hv_eq])
                          | succ idx' =>
                              apply Or.inr
                              exact (ihBit b).mpr ⟨idx', by simp at hi; omega,
                                by simpa [delWordAux, SYTTrie.get, hg] using hb⟩

/-- Single-pass checked sum of `prev.get (delWordAux lam idx w)` over all `0 ≤ idx < w.length`;
returns `0` immediately if ANY 1-deletion lookup returns `0`. -/
def sumAllDelWord (prev : SYTTrie) (lam : List Nat) : List Nat → Nat
  | [] => 0
  | [_] => prev.get []
  | r :: rs =>
      let c := shapeRowLen lam r
      let lam' := addCellToDiagram lam r
      let v := getDelWordSlide prev lam' r c rs
      if v == 0 then 0
      else
        match prev with
        | .node cs =>
            match listGetOpt cs r with
            | some sub =>
                let rest := sumAllDelWord sub lam' rs
                if rest == 0 then 0 else v + rest
            | none => 0
        | _ => 0

theorem sumRange_shift (start count : Nat) (f : Nat → Nat) :
    sumRange start count (fun i => f (i + 1)) = sumRange (start + 1) count f := by
  induction count generalizing start with
  | zero => rfl
  | succ c' ih => simp only [sumRange, ih]

theorem sumAllDelWord_spec :
    ∀ (w : List Nat) (prev : SYTTrie) (lam : List Nat),
      w ≠ [] →
      sumAllDelWord prev lam w ≠ 0 →
      (∀ idx, idx < w.length → prev.get (delWordAux lam idx w) ≠ 0) ∧
      sumAllDelWord prev lam w =
        sumRange 0 w.length (fun idx => prev.get (delWordAux lam idx w)) := by
  intro w; induction w with
  | nil => intro _ _ hne; exact absurd rfl hne
  | cons r rs ih =>
      intro prev lam _ hnz
      cases rs with
      | nil =>
          simp only [sumAllDelWord] at hnz ⊢
          refine ⟨?_, ?_⟩
          · intro idx hi
            have hi0 : idx = 0 := by simp at hi; omega
            subst hi0; simpa [delWordAux, delWordSlide] using hnz
          · simp [sumRange, delWordAux, delWordSlide]
      | cons r2 rest =>
          simp only [sumAllDelWord] at hnz ⊢
          let v := getDelWordSlide prev (addCellToDiagram lam r) r (shapeRowLen lam r) (r2 :: rest)
          have hv_eq : v = prev.get (delWordAux lam 0 (r :: r2 :: rest)) := by
            dsimp only [v, delWordAux]; exact getDelWordSlide_eq ..
          by_cases hv0 : v = 0
          · simp [v, hv0] at hnz
          · have hv_beq : (v == 0) = false := by simp [hv0]
            rw [show (getDelWordSlide prev (addCellToDiagram lam r) r (shapeRowLen lam r) (r2 :: rest) == 0) = false from hv_beq] at hnz ⊢
            simp only [Bool.false_eq_true, ↓reduceIte] at hnz ⊢
            cases prev with
            | empty => simp at hnz
            | leaf _ => simp at hnz
            | node cs =>
                cases hg : listGetOpt cs r with
                | none => simp [hg] at hnz
                | some sub =>
                    simp only [hg] at hnz ⊢
                    let res := sumAllDelWord sub (addCellToDiagram lam r) (r2 :: rest)
                    by_cases hres0 : res = 0
                    · simp [res, hres0] at hnz
                    · have hres_beq : (res == 0) = false := by simp [hres0]
                      rw [show (sumAllDelWord sub (addCellToDiagram lam r) (r2 :: rest) == 0) = false from hres_beq] at hnz ⊢
                      simp only [Bool.false_eq_true, ↓reduceIte] at hnz ⊢
                      rcases ih sub (addCellToDiagram lam r) (by simp) hres0 with ⟨ihNZ, ihSum⟩
                      refine ⟨?_, ?_⟩
                      · intro idx hi
                        cases idx with
                        | zero => rw [← hv_eq]; exact hv0
                        | succ idx' =>
                            simp only [delWordAux, SYTTrie.get, hg]
                            exact ihNZ idx' (by simp at hi; omega)
                      · rw [List.length_cons, sumRange, ← hv_eq, ihSum, ← sumRange_shift]
                        congr 1
                        apply sumRange_congr
                        intro i _ _
                        simp only [delWordAux, SYTTrie.get, hg]

/-! ### 4. Fused Single-Pass Bitmask Chain (`buildSYTWordChain`, `checkWordSYTRefine`) -/

theorem listGetOpt_mapSMaskIdx_none (f : Nat → SMask → SYTTrie) (cs : List SMask) :
    ∀ (r0 i : Nat), listGetOpt cs i = none → listGetOpt (mapSMaskIdx f r0 cs) i = none := by
  induction cs with
  | nil => intro _ _ _; rfl
  | cons _ rest ih =>
      intro r0 i hg
      cases i with
      | zero => simp [listGetOpt] at hg
      | succ i' => exact ih (r0 + 1) i' hg

def buildSYTNextWord (prev : SYTTrie) : Nat → List Nat → SMask → SYTTrie
  | _, _, .empty => .empty
  | 0, revW, .leaf => .leaf (unionAllDelWord prev [] revW.reverse)
  | d + 1, revW, .node cs =>
      .node (mapSMaskIdx (fun r m => buildSYTNextWord prev d (r :: revW) m) 0 cs)
  | _, _, _ => .empty

def buildSYTWordChain (n₀ : Nat) : SMask → List SMask → SYTTrie
  | m0, [] => (buildSYTBaseMasked n₀ m0 0).1
  | m0, m :: ms =>
      buildSYTNextWord (buildSYTWordChain n₀ m0 ms) (n₀ + ms.length + 1) [] m

theorem buildSYTNextWord_get_has (prev : SYTTrie) :
    ∀ (d : Nat) (revW : List Nat) (m : SMask) (suf : List Nat),
      suf.length = d →
      (m.has suf = true →
        (buildSYTNextWord prev d revW m).get suf =
          unionAllDelWord prev [] (revW.reverse ++ suf)) ∧
      (m.has suf = false →
        (buildSYTNextWord prev d revW m).get suf = 0) := by
  intro d; induction d with
  | zero =>
      intro revW m suf hl
      cases suf with
      | cons _ _ => simp at hl
      | nil =>
          cases m with
          | empty => simp [SMask.has, buildSYTNextWord, SYTTrie.get]
          | node _ => simp [SMask.has, buildSYTNextWord, SYTTrie.get]
          | leaf => simp [SMask.has, buildSYTNextWord, SYTTrie.get]
  | succ d' ih =>
      intro revW m suf hl
      cases suf with
      | nil => simp at hl
      | cons r rs =>
          cases m with
          | empty => simp [SMask.has, buildSYTNextWord, SYTTrie.get]
          | leaf => simp [SMask.has, buildSYTNextWord, SYTTrie.get]
          | node cs =>
              simp only [SMask.has, buildSYTNextWord, SYTTrie.get]
              cases hg : listGetOpt cs r with
              | none =>
                  have hmap := listGetOpt_mapSMaskIdx_none
                    (fun r' m' => buildSYTNextWord prev d' (r' :: revW) m') cs 0 r hg
                  rw [hmap]; simp
              | some sub =>
                  have hmap := listGetOpt_mapSMaskIdx
                    (fun r' m' => buildSYTNextWord prev d' (r' :: revW) m') cs 0 r sub hg
                  simp only [Nat.zero_add] at hmap
                  rw [hmap]; dsimp only
                  have hrec := ih (r :: revW) sub rs (by simp at hl; omega)
                  have hcat : (r :: revW).reverse ++ rs = revW.reverse ++ r :: rs := by
                    simp [List.append_assoc]
                  rw [hcat] at hrec
                  exact hrec

theorem buildSYTNextWord_get_ne_zero (prev : SYTTrie) (d : Nat) (revW : List Nat)
    (m : SMask) (suf : List Nat) (hl : suf.length = d)
    (hnz : (buildSYTNextWord prev d revW m).get suf ≠ 0) :
    m.has suf = true ∧
    (buildSYTNextWord prev d revW m).get suf = unionAllDelWord prev [] (revW.reverse ++ suf) := by
  have h := buildSYTNextWord_get_has prev d revW m suf hl
  cases hm : m.has suf with
  | false => exact absurd (h.2 hm) hnz
  | true => exact ⟨rfl, h.1 hm⟩

theorem buildSYTWordChain_spec (n₀ : Nat) (m0 : SMask) :
    ∀ (ms : List SMask) (T : Tableau),
      IsSYT (n₀ + ms.length) T →
      (buildSYTWordChain n₀ m0 ms).get (sytWord (n₀ + ms.length) T) ≠ 0 →
      ∀ b, Nat.testBit ((buildSYTWordChain n₀ m0 ms).get (sytWord (n₀ + ms.length) T)) b = true ↔
        ∃ U, IsKMinor ms.length T U ∧
          Nat.testBit ((buildSYTBaseMasked n₀ m0 0).1.get (sytWord n₀ U)) b = true := by
  intro ms; induction ms with
  | nil =>
      intro T _ _ b
      simp only [buildSYTWordChain, List.length_nil, Nat.add_zero]
      constructor
      · intro hb; exact ⟨T, IsKMinor.zero T, hb⟩
      · rintro ⟨U, hK, hb⟩; cases hK; exact hb
  | cons m rest ih =>
      intro T hT hnz b
      have hlen : n₀ + (m :: rest).length = n₀ + rest.length + 1 := by simp [Nat.add_assoc]
      have hT' : IsSYT (n₀ + rest.length + 1) T := by rwa [← hlen]
      simp only [buildSYTWordChain, List.length_cons] at hnz ⊢
      rw [show n₀ + (rest.length + 1) = n₀ + rest.length + 1 by omega] at hnz ⊢
      have hget := buildSYTNextWord_get_ne_zero (buildSYTWordChain n₀ m0 rest)
        (n₀ + rest.length + 1) [] m (sytWord (n₀ + rest.length + 1) T)
        (sytWord_length _ T) hnz
      simp only [List.reverse_nil, List.nil_append] at hget
      rw [hget.2] at hnz ⊢
      have hne_w : sytWord (n₀ + rest.length + 1) T ≠ [] := by
        intro hnil; have := sytWord_length (n₀ + rest.length + 1) T; rw [hnil] at this; simp at this
      rcases unionAllDelWord_spec _ _ [] hne_w hnz with ⟨hAllNZ, hBits⟩
      rw [hBits]
      constructor
      · rintro ⟨idx, hidx, hb⟩
        rw [sytWord_length] at hidx
        have hdw := delWord_sytWord hT' (by omega : idx ≤ n₀ + rest.length)
        unfold delWord at hdw
        rw [hdw] at hb
        have hnz1 : (buildSYTWordChain n₀ m0 rest).get (sytWord (n₀ + rest.length) (deleteEntry T (idx + 1))) ≠ 0 := by
          rw [← hdw]; exact hAllNZ idx (by rw [sytWord_length]; omega)
        have hU1 := (deleteEntry_isSYT_and_shape (m := idx + 1) hT' (by omega) (by omega)).1
        rcases (ih (deleteEntry T (idx + 1)) hU1 hnz1 b).mp hb with ⟨U, hKU, hbu⟩
        exact ⟨U, IsKMinor.succ (idx + 1) (by omega) (by rw [isSYT_totalCells hT']; omega) hKU, hbu⟩
      · rintro ⟨U, hK, hbu⟩
        cases hK with
        | succ m' hm1 hmn hKU =>
            rw [isSYT_totalCells hT'] at hmn
            have hidx_le : m' - 1 ≤ n₀ + rest.length := by omega
            have hm'_eq : (m' - 1) + 1 = m' := by omega
            have hdw := delWord_sytWord hT' hidx_le
            rw [hm'_eq] at hdw; unfold delWord at hdw
            have hnz1 : (buildSYTWordChain n₀ m0 rest).get (sytWord (n₀ + rest.length) (deleteEntry T m')) ≠ 0 := by
              rw [← hdw]; exact hAllNZ (m' - 1) (by rw [sytWord_length]; omega)
            have hU1 := (deleteEntry_isSYT_and_shape hT' hm1 hmn).1
            have hb1 := (ih (deleteEntry T m') hU1 hnz1 b).mpr ⟨U, hKU, hbu⟩
            exact ⟨m' - 1, by rw [sytWord_length]; omega, by rwa [hdw]⟩

theorem buildSYTWordChain_get_eq_of_equalMinorSets {n₀ : Nat} {m0 : SMask} {ms : List SMask}
    {T₁ T₂ : Tableau}
    (h1 : IsSYT (n₀ + ms.length) T₁) (h2 : IsSYT (n₀ + ms.length) T₂)
    (hnz1 : (buildSYTWordChain n₀ m0 ms).get (sytWord (n₀ + ms.length) T₁) ≠ 0)
    (hnz2 : (buildSYTWordChain n₀ m0 ms).get (sytWord (n₀ + ms.length) T₂) ≠ 0)
    (heq : EqualMinorSets ms.length T₁ T₂) :
    (buildSYTWordChain n₀ m0 ms).get (sytWord (n₀ + ms.length) T₁) =
    (buildSYTWordChain n₀ m0 ms).get (sytWord (n₀ + ms.length) T₂) := by
  apply Nat.eq_of_testBit_eq
  intro b
  apply Bool.eq_iff_iff.mpr
  rw [buildSYTWordChain_spec n₀ m0 ms T₁ h1 hnz1 b,
      buildSYTWordChain_spec n₀ m0 ms T₂ h2 hnz2 b]
  constructor
  · rintro ⟨U, hK, hb⟩; exact ⟨U, (heq U).mp hK, hb⟩
  · rintro ⟨U, hK, hb⟩; exact ⟨U, (heq U).mpr hK, hb⟩

theorem mem_collectSYTTriePairs_word (prev : SYTTrie) :
    ∀ (d curN : Nat) (S : Tableau) (revW : List Nat) (m : SMask) (suf : List Nat)
      (acc : List (Nat × Tableau)),
      m.has suf = true → suf.length = d →
      ((buildSYTNextWord prev d revW m).get suf, wordToSYT curN S suf) ∈
        collectSYTTriePairs d curN S (buildSYTNextWord prev d revW m) acc := by
  intro d; induction d with
  | zero =>
      intro curN S revW m suf acc hm hl
      cases suf with
      | cons _ _ => simp at hl
      | nil =>
          cases m with
          | empty => simp [SMask.has] at hm
          | node _ => simp [SMask.has] at hm
          | leaf => exact List.mem_cons_self ..
  | succ d' ih =>
      intro curN S revW m suf acc hm hl
      cases suf with
      | nil => simp at hl
      | cons r rs =>
          cases m with
          | empty => simp [SMask.has] at hm
          | leaf => simp [SMask.has] at hm
          | node cs =>
              simp only [SMask.has] at hm
              cases hg : listGetOpt cs r with
              | none => rw [hg] at hm; cases hm
              | some sub =>
                  rw [hg] at hm; dsimp only at hm
                  have hmap := listGetOpt_mapSMaskIdx
                    (fun r' m' => buildSYTNextWord prev d' (r' :: revW) m') cs 0 r sub hg
                  simp only [Nat.zero_add] at hmap
                  dsimp only [buildSYTNextWord, SYTTrie.get, collectSYTTriePairs, wordToSYT]
                  rw [hmap]; dsimp only
                  apply mem_collectSMaskChildren_get
                  · intro r' c a q hq
                    exact mem_collectSYTTriePairs_acc d' (curN + 1) (addCellToRow S r' (curN + 1)) c a q hq
                  · exact hmap
                  · intro a
                    simp only [Nat.zero_add]
                    exact ih (curN + 1) (addCellToRow S r (curN + 1)) (r :: revW) sub rs a hm (by simp at hl; omega)

/-- Single-pass word-level masked `ClassRefines` verifier (zero `checkSYTMaskChain`!). -/
def checkWordSYTRefine (n₀ : Nat) (m0 : SMask) (ms : List SMask)
    (C C_out : List (List Tableau)) : Bool :=
  let n := n₀ + ms.length
  let mTop := sytChainTop m0 ms
  let tr := buildSYTWordChain n₀ m0 ms
  let ps := collectSYTTriePairs n 0 [] tr []
  ps.all (fun p => p.1 != 0) &&
  C.all (fun cls => cls.all fun T => mTop.has (sytWord n T)) &&
  let sorted := sortKeyed ps
  isSortedKeyed sorted &&
  decide (groupRuns sorted = C_out)

theorem classRefines_of_checkWordSYT (n₀ : Nat) (m0 mTop : SMask) (ms : List SMask)
    {C C_out : List (List Tableau)}
    (hok : checkWordSYTRefine n₀ m0 (mTop :: ms) C C_out = true) :
    ClassRefines (mTop :: ms).length (n₀ + (mTop :: ms).length) C C_out := by
  simp only [checkWordSYTRefine, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hAllNZ, hcovMask⟩, hsorted, heq_out⟩
  intro cls hcls T₁ T₂ h1 h2 hne ht1 ht2 heq
  have hm1 : mTop.has (sytWord (n₀ + (mTop :: ms).length) T₁) = true := hcovMask cls hcls T₁ ht1
  have hm2 : mTop.has (sytWord (n₀ + (mTop :: ms).length) T₂) = true := hcovMask cls hcls T₂ ht2
  let tr := buildSYTWordChain n₀ m0 (mTop :: ms)
  have hlen_eq : n₀ + (mTop :: ms).length = n₀ + ms.length + 1 := by simp [Nat.add_assoc]
  have hmem1_raw : (tr.get (sytWord (n₀ + (mTop :: ms).length) T₁), T₁) ∈
      collectSYTTriePairs (n₀ + (mTop :: ms).length) 0 [] tr [] := by
    have h := mem_collectSYTTriePairs_word (buildSYTWordChain n₀ m0 ms)
      (n₀ + ms.length + 1) 0 [] [] mTop (sytWord (n₀ + ms.length + 1) T₁) []
      (by rwa [← hlen_eq]) (sytWord_length _ T₁)
    rw [wordToSYT_sytWord _ T₁ (by rwa [← hlen_eq])] at h
    dsimp only [tr, buildSYTWordChain]; rw [hlen_eq]; exact h
  have hmem2_raw : (tr.get (sytWord (n₀ + (mTop :: ms).length) T₂), T₂) ∈
      collectSYTTriePairs (n₀ + (mTop :: ms).length) 0 [] tr [] := by
    have h := mem_collectSYTTriePairs_word (buildSYTWordChain n₀ m0 ms)
      (n₀ + ms.length + 1) 0 [] [] mTop (sytWord (n₀ + ms.length + 1) T₂) []
      (by rwa [← hlen_eq]) (sytWord_length _ T₂)
    rw [wordToSYT_sytWord _ T₂ (by rwa [← hlen_eq])] at h
    dsimp only [tr, buildSYTWordChain]; rw [hlen_eq]; exact h
  have hnz1 : tr.get (sytWord (n₀ + (mTop :: ms).length) T₁) ≠ 0 := by
    have := hAllNZ _ hmem1_raw; simpa using this
  have hnz2 : tr.get (sytWord (n₀ + (mTop :: ms).length) T₂) ≠ 0 := by
    have := hAllNZ _ hmem2_raw; simpa using this
  have hget_eq : tr.get (sytWord (n₀ + (mTop :: ms).length) T₁) =
      tr.get (sytWord (n₀ + (mTop :: ms).length) T₂) :=
    buildSYTWordChain_get_eq_of_equalMinorSets h1 h2 hnz1 hnz2 heq
  let key := tr.get (sytWord (n₀ + (mTop :: ms).length) T₁)
  have hmem2_key : (key, T₂) ∈ collectSYTTriePairs (n₀ + (mTop :: ms).length) 0 [] tr [] := by
    dsimp only [key]; rwa [hget_eq]
  let sorted := sortKeyed (collectSYTTriePairs (n₀ + (mTop :: ms).length) 0 [] tr [])
  have hsorted' : isSortedKeyed sorted = true := hsorted
  have heq_out' : groupRuns sorted = C_out := heq_out
  have hm1s : (key, T₁) ∈ sorted := (mem_sortKeyed _ _).mpr hmem1_raw
  have hm2s : (key, T₂) ∈ sorted := (mem_sortKeyed _ _).mpr hmem2_key
  rw [← heq_out']
  cases hxs : sorted with
  | nil => rw [hxs] at hm1s; cases hm1s
  | cons p rest =>
      rcases p with ⟨k0, T0⟩
      rw [hxs] at hsorted' hm1s hm2s
      have hs' : isSortedKeyed ((k0, []) :: rest) = true := by
        cases rest with
        | nil => rfl
        | cons q qs =>
            simp only [isSortedKeyed, Bool.and_eq_true, decide_eq_true_eq] at hsorted' ⊢
            exact hsorted'
      simp only [groupRuns]
      apply groupRunsAux_cover rest k0 [T0] hs' hne
      · rcases List.mem_cons.mp hm1s with heq1 | hr1
        · injection heq1 with hk ht; subst hk; subst ht; exact Or.inl ⟨rfl, List.mem_cons_self ..⟩
        · exact Or.inr hr1
      · rcases List.mem_cons.mp hm2s with heq2 | hr2
        · injection heq2 with hk ht; subst hk; subst ht; exact Or.inl ⟨rfl, List.mem_cons_self ..⟩
        · exact Or.inr hr2

/-! ### 5. Fused Single-Pass Multiset Chain (`buildMultisetWordChain`, `checkWordMultisetInjective`) -/

def buildMultisetNextWord (prev : SYTTrie) : Nat → List Nat → SMask → SYTTrie
  | _, _, .empty => .empty
  | 0, revW, .leaf => .leaf (sumAllDelWord prev [] revW.reverse)
  | d + 1, revW, .node cs =>
      .node (mapSMaskIdx (fun r m => buildMultisetNextWord prev d (r :: revW) m) 0 cs)
  | _, _, _ => .empty

def buildMultisetWordChain (f : Tableau → Nat) (n₀ : Nat) : SMask → List SMask → SYTTrie
  | m0, [] => buildMultisetBaseMasked f n₀ 0 [] m0
  | m0, m :: ms =>
      buildMultisetNextWord (buildMultisetWordChain f n₀ m0 ms) (n₀ + ms.length + 1) [] m

theorem buildMultisetBaseMasked_get_ne_zero (f : Tableau → Nat) :
    ∀ (d curN : Nat) (S : Tableau) (m : SMask) (suf : List Nat),
      suf.length = d →
      (buildMultisetBaseMasked f d curN S m).get suf ≠ 0 →
      (buildMultisetBaseMasked f d curN S m).get suf = f (wordToSYT curN S suf) := by
  intro d; induction d with
  | zero =>
      intro curN S m suf hl hnz
      cases suf with
      | cons _ _ => simp at hl
      | nil =>
          cases m with
          | empty => simp [buildMultisetBaseMasked, SYTTrie.get] at hnz
          | node _ => simp [buildMultisetBaseMasked, SYTTrie.get] at hnz
          | leaf => rfl
  | succ d' ih =>
      intro curN S m suf hl hnz
      cases suf with
      | nil => simp at hl
      | cons r rs =>
          cases m with
          | empty => simp [buildMultisetBaseMasked, SYTTrie.get] at hnz
          | leaf => simp [buildMultisetBaseMasked, SYTTrie.get] at hnz
          | node cs =>
              simp only [buildMultisetBaseMasked, SYTTrie.get] at hnz ⊢
              cases hg : listGetOpt cs r with
              | none =>
                  have hmap := listGetOpt_mapSMaskIdx_none
                    (fun r' m' => buildMultisetBaseMasked f d' (curN + 1) (addCellToRow S r' (curN + 1)) m')
                    cs 0 r hg
                  rw [hmap] at hnz; simp at hnz
              | some sub =>
                  have hmap := listGetOpt_mapSMaskIdx
                    (fun r' m' => buildMultisetBaseMasked f d' (curN + 1) (addCellToRow S r' (curN + 1)) m')
                    cs 0 r sub hg
                  simp only [Nat.zero_add] at hmap
                  rw [hmap] at hnz ⊢; dsimp only at hnz ⊢
                  exact ih (curN + 1) (addCellToRow S r (curN + 1)) sub rs (by simp at hl; omega) hnz

theorem buildMultisetNextWord_get_ne_zero (prev : SYTTrie) :
    ∀ (d : Nat) (revW : List Nat) (m : SMask) (suf : List Nat),
      suf.length = d →
      (buildMultisetNextWord prev d revW m).get suf ≠ 0 →
      (buildMultisetNextWord prev d revW m).get suf = sumAllDelWord prev [] (revW.reverse ++ suf) := by
  intro d; induction d with
  | zero =>
      intro revW m suf hl hnz
      cases suf with
      | cons _ _ => simp at hl
      | nil =>
          cases m with
          | empty => simp [buildMultisetNextWord, SYTTrie.get] at hnz
          | node _ => simp [buildMultisetNextWord, SYTTrie.get] at hnz
          | leaf => simp [buildMultisetNextWord, SYTTrie.get]
  | succ d' ih =>
      intro revW m suf hl hnz
      cases suf with
      | nil => simp at hl
      | cons r rs =>
          cases m with
          | empty => simp [buildMultisetNextWord, SYTTrie.get] at hnz
          | leaf => simp [buildMultisetNextWord, SYTTrie.get] at hnz
          | node cs =>
              simp only [buildMultisetNextWord, SYTTrie.get] at hnz ⊢
              cases hg : listGetOpt cs r with
              | none =>
                  have hmap := listGetOpt_mapSMaskIdx_none
                    (fun r' m' => buildMultisetNextWord prev d' (r' :: revW) m') cs 0 r hg
                  rw [hmap] at hnz; simp at hnz
              | some sub =>
                  have hmap := listGetOpt_mapSMaskIdx
                    (fun r' m' => buildMultisetNextWord prev d' (r' :: revW) m') cs 0 r sub hg
                  simp only [Nat.zero_add] at hmap
                  rw [hmap] at hnz ⊢; dsimp only at hnz ⊢
                  have hrec := ih (r :: revW) sub rs (by simp at hl; omega) hnz
                  have hcat : (r :: revW).reverse ++ rs = revW.reverse ++ r :: rs := by
                    simp [List.append_assoc]
                  rwa [hcat] at hrec

theorem buildMultisetWordChain_spec (f : Tableau → Nat) (n₀ : Nat) (m0 : SMask) :
    ∀ (ms : List SMask) (T : Tableau),
      IsSYT (n₀ + ms.length) T →
      (buildMultisetWordChain f n₀ m0 ms).get (sytWord (n₀ + ms.length) T) ≠ 0 →
      (buildMultisetWordChain f n₀ m0 ms).get (sytWord (n₀ + ms.length) T) =
        weightedMinorSum f ms.length T := by
  intro ms; induction ms with
  | nil =>
      intro T hT hnz
      simp only [buildMultisetWordChain, List.length_nil, Nat.add_zero, weightedMinorSum] at hT hnz ⊢
      rw [buildMultisetBaseMasked_get_ne_zero f n₀ 0 [] m0 (sytWord n₀ T) (sytWord_length n₀ T) hnz,
          wordToSYT_sytWord n₀ T hT]
  | cons m rest ih =>
      intro T hT hnz
      have hlen : n₀ + (m :: rest).length = n₀ + rest.length + 1 := by simp [Nat.add_assoc]
      have hT' : IsSYT (n₀ + rest.length + 1) T := by rwa [← hlen]
      simp only [buildMultisetWordChain, List.length_cons] at hnz ⊢
      rw [show n₀ + (rest.length + 1) = n₀ + rest.length + 1 by omega] at hnz ⊢
      have hget := buildMultisetNextWord_get_ne_zero (buildMultisetWordChain f n₀ m0 rest)
        (n₀ + rest.length + 1) [] m (sytWord (n₀ + rest.length + 1) T)
        (sytWord_length _ T) hnz
      simp only [List.reverse_nil, List.nil_append] at hget
      rw [hget] at hnz ⊢
      have hne_w : sytWord (n₀ + rest.length + 1) T ≠ [] := by
        intro hnil; have := sytWord_length (n₀ + rest.length + 1) T; rw [hnil] at this; simp at this
      rcases sumAllDelWord_spec _ _ [] hne_w hnz with ⟨hAllNZ, hSum⟩
      rw [hSum, sytWord_length]
      unfold weightedMinorSum
      rw [isSYT_totalCells hT', ← sumRange_shift 0 (n₀ + rest.length + 1)]
      apply sumRange_congr
      intro idx _ hi2
      have hdw := delWord_sytWord hT' (by omega : idx ≤ n₀ + rest.length)
      unfold delWord at hdw
      have hnz1 : (buildMultisetWordChain f n₀ m0 rest).get
          (sytWord (n₀ + rest.length) (deleteEntry T (idx + 1))) ≠ 0 := by
        rw [← hdw]; exact hAllNZ idx (by rw [sytWord_length]; omega)
      rw [hdw]
      exact ih (deleteEntry T (idx + 1))
        (deleteEntry_isSYT_and_shape hT' (by omega) (by omega)).1 hnz1

/-- Single-pass word-level masked multiset injectivity checker over `CollidingCover k n C`. -/
def checkWordMultisetInjective (n₀ : Nat) (m0 : SMask) (ms : List SMask)
    (C : List (List Tableau)) : Bool :=
  let n := n₀ + ms.length
  let tr := buildMultisetWordChain (fun T => tabWeight n₀ T + 1) n₀ m0 ms
  C.all fun cls =>
    let pairs := cls.map fun T => (tr.get (sytWord n T), T)
    pairs.all (fun p => p.1 != 0) &&
    let scls := sortKeyed pairs
    isSortedKeyed scls && noDistinctSameKey scls

theorem injectiveMinorMultiset_of_checkWord (n₀ : Nat) (m0 : SMask) (ms : List SMask)
    {C : List (List Tableau)}
    (hC : CollidingCover ms.length (n₀ + ms.length) C)
    (hok : checkWordMultisetInjective n₀ m0 ms C = true) :
    InjectiveMinorMultiset ms.length (n₀ + ms.length) := by
  simp only [checkWordMultisetInjective, List.all_eq_true, Bool.and_eq_true] at hok
  intro T₁ T₂ h1 h2 heqM
  by_cases heqT : T₁ = T₂
  · exact heqT
  · exfalso
    have heqS := equalMinorSets_of_equalMinorMultisets heqM
    rcases hC T₁ T₂ h1 h2 heqT heqS with ⟨cls, hcls, ht1, ht2⟩
    rcases hok cls hcls with ⟨hAllNZ, hsorted, hnodup⟩
    let f := fun T => tabWeight n₀ T + 1
    let tr := buildMultisetWordChain f n₀ m0 ms
    have hnz1 : tr.get (sytWord (n₀ + ms.length) T₁) ≠ 0 := by
      have := hAllNZ _ (List.mem_map.mpr ⟨T₁, ht1, rfl⟩); simpa using this
    have hnz2 : tr.get (sytWord (n₀ + ms.length) T₂) ≠ 0 := by
      have := hAllNZ _ (List.mem_map.mpr ⟨T₂, ht2, rfl⟩); simpa using this
    have hv1 := buildMultisetWordChain_spec f n₀ m0 ms T₁ h1 hnz1
    have hv2 := buildMultisetWordChain_spec f n₀ m0 ms T₂ h2 hnz2
    have hveq : tr.get (sytWord (n₀ + ms.length) T₁) = tr.get (sytWord (n₀ + ms.length) T₂) := by
      dsimp only [tr]; rw [hv1, hv2]
      exact weightedMinorSum_eq_of_equalMinorMultisets f h1 h2 heqM
    let scls := sortKeyed (cls.map fun T => (tr.get (sytWord (n₀ + ms.length) T), T))
    have hs1 : (tr.get (sytWord (n₀ + ms.length) T₁), T₁) ∈ scls := by
      dsimp only [scls]; rw [mem_sortKeyed, List.mem_map]; exact ⟨T₁, ht1, rfl⟩
    have hs2 : (tr.get (sytWord (n₀ + ms.length) T₁), T₂) ∈ scls := by
      dsimp only [scls]; rw [mem_sortKeyed, List.mem_map]
      exact ⟨T₂, ht2, by dsimp only [tr]; rw [hveq]⟩
    exact heqT (noDistinctSameKey_sound scls hsorted hnodup _ T₁ T₂ hs1 hs2)

end SytHookConjectureRefutation.MaxLean
