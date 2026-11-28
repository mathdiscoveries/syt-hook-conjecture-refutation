/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache-2.0 license.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.MaxLeanTwoRowEngine
public import SytHookConjectureRefutation.MaxLeanTopEngine
import SytHookConjectureRefutation.MaxLeanTwoRowK5 -- build-order serialization (prevents runner OOM)

/-!
# Pure-Kernel Sparse `LTrie` Lifting Engine for Two-Row Thresholds (`N_2(6) = 18`, `N_2(7) = 21`, ...)

Extends `MaxLeanTwoRowEngine` with:
* `TwoRowCover k n C`: colliding-class cover over `YT_2(n)` ballot words;
* `twoRowCover_of_ltrie`: extracts exact colliding classes from dense `buildLayer n₀ k` in `O(N log N)`;
* `twoRowCover_lift`: lifts `TwoRowCover k n' C` to `n' + 1` via Lemma 5 and two-row `TopTree`
  ambiguous-triple separation (`AllTwoRowTriplesSeparated`);
* `twoRowCover_sparseRefine`: automatically builds the exact reachable subword tries above a
  dense base `buildLayer n₀ d` and refines a candidate word cover using exact `M_k` bitmasks.

Pure core Lean 4 (zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only).
-/

@[expose] public section

namespace SytHookConjectureRefutation.MaxLean

open SytHookConjectureRefutation

/-! ### 1. Two-Row Colliding Cover and Lifting -/

/-- `TwoRowCover k n C`: every colliding pair of distinct ballot words of length `n`
whose tableaux share `M_k` lies inside a single class `cls ∈ C`. -/
def TwoRowCover (k n : Nat) (C : List (List (List RowDir))) : Prop :=
  ∀ w₁ w₂ : List RowDir,
    IsBallot w₁ → IsBallot w₂ → w₁.length = n → w₂.length = n →
    w₁ ≠ w₂ → EqualMinorSets k (ballotTableau w₁) (ballotTableau w₂) →
    ∃ cls ∈ C, w₁ ∈ cls ∧ w₂ ∈ cls

/-- Two-row ambiguous-triple separation predicate at `(k, n' + 1)`. -/
def AllTwoRowTriplesSeparated (k n' : Nat) : Prop :=
  ∀ mu r₁ c₁ r₂ c₂ S,
    IsAmbiguousTriple k (n' + 1) mu r₁ c₁ r₂ c₂ →
    r₁ ≤ 1 → r₂ ≤ 1 →
    IsSYT n' S → shape S = mu →
    ¬ EqualMinorSets k (addCellToRow S r₁ (n' + 1)) (addCellToRow S r₂ (n' + 1))

theorem injectiveTwoRow_of_empty_cover {k n : Nat} (h : TwoRowCover k n []) :
    InjectiveTwoRowMinorSet k n := by
  intro T₁ T₂ h1 h2 heq
  obtain ⟨w₁, hb1, hl1, rfl⟩ := exists_ballot_of_twoRow n T₁ h1
  obtain ⟨w₂, hb2, hl2, rfl⟩ := exists_ballot_of_twoRow n T₂ h2
  by_cases hweq : w₁ = w₂
  · exact congrArg ballotTableau hweq
  · rcases h w₁ w₂ hb1 hb2 hl1 hl2 hweq heq with ⟨_, hm, _, _⟩
    cases hm

/-- All valid 1-letter ballot extensions of a ballot word `w`. -/
def extendWord (w : List RowDir) : List (List RowDir) :=
  if countDir RowDir.B w < countDir RowDir.T w then
    [w ++ [RowDir.T], w ++ [RowDir.B]]
  else
    [w ++ [RowDir.T]]

theorem ballot_dropLast_extend {n' : Nat} {w : List RowDir}
    (hb : IsBallot w) (hl : w.length = n' + 1) :
    ∃ p : List RowDir, IsBallot p ∧ p.length = n' ∧
      removeMax (n' + 1) (ballotTableau w) = ballotTableau p ∧
      w ∈ extendWord p := by
  have hne : w ≠ [] := by intro h; subst h; simp at hl
  have hrev := List.reverse_reverse w
  cases hr : w.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hr) hne
  | cons d rest =>
      have hw : w = rest.reverse ++ [d] := by
        rw [← hrev, hr]; simp
      have hplen : rest.reverse.length = n' := by
        rw [List.length_reverse]
        have := congrArg List.length hw; simp at this; omega
      have hbal_split := (isBallotFrom_append_iff 0 0 rest.reverse [d]).mp (hw ▸ hb)
      have hbp : IsBallot rest.reverse := hbal_split.1
      have hrm : removeMax (n' + 1) (ballotTableau w) = ballotTableau rest.reverse := by
        rw [hw, ← hplen]
        exact removeMax_ballot_dropLast rest.reverse d (hw ▸ hb)
      refine ⟨rest.reverse, hbp, hplen, hrm, ?_⟩
      rw [hw]
      unfold extendWord
      cases d with
      | T => split <;> simp
      | B =>
          have hlt : countDir RowDir.B rest.reverse < countDir RowDir.T rest.reverse := by
            have := hbal_split.2.1; simpa using this
          simp [hlt]

theorem twoRowCover_lift {k n' : Nat} {C : List (List (List RowDir))}
    (hk : 1 ≤ k) (hkn : k + 1 ≤ n')
    (hprev : TwoRowCover k n' C)
    (htriples : AllTwoRowTriplesSeparated k n') :
    TwoRowCover k (n' + 1) (C.map fun cls => cls.flatMap extendWord) := by
  intro w₁ w₂ hb1 hb2 hl1 hl2 hne heq
  have hT1 := ballotTableau_isTwoRowSYT w₁ hb1; rw [hl1] at hT1
  have hT2 := ballotTableau_isTwoRowSYT w₂ hb2; rw [hl2] at hT2
  have hTne : ballotTableau w₁ ≠ ballotTableau w₂ := fun h =>
    hne (ballotTableau_injective_of_isBallot hb1 hb2 h)
  have hdich := lemma5_step_and_lifting_impl.1 k n' (ballotTableau w₁) (ballotTableau w₂)
    hk hkn hT1.1 hT2.1 hTne heq
  rcases ballot_dropLast_extend hb1 hl1 with ⟨p₁, hbp1, hlp1, hrm1, hex1⟩
  rcases ballot_dropLast_extend hb2 hl2 with ⟨p₂, hbp2, hlp2, hrm2, hex2⟩
  rcases hdich.2 with hrm_ne | ⟨r₁, c₁, r₂, c₂, hS, hmax1, hmax2, hamb⟩
  · have hpne : p₁ ≠ p₂ := fun h => hrm_ne (by rw [hrm1, hrm2, h])
    have hpeq : EqualMinorSets k (ballotTableau p₁) (ballotTableau p₂) := by
      rw [← hrm1, ← hrm2]; exact hdich.1
    rcases hprev p₁ p₂ hbp1 hbp2 hlp1 hlp2 hpne hpeq with ⟨cls, hcls, hm1, hm2⟩
    refine ⟨cls.flatMap extendWord, List.mem_map.mpr ⟨cls, hcls, rfl⟩, ?_, ?_⟩
    · exact List.mem_flatMap.mpr ⟨p₁, hm1, hex1⟩
    · exact List.mem_flatMap.mpr ⟨p₂, hm2, hex2⟩
  · exfalso
    have hr1 : r₁ ≤ 1 := by
      have hlt := entryAt_lt_shapeRowLen hmax1
      have hlen : r₁ < (shape (ballotTableau w₁)).length := by
        by_cases h : r₁ < (shape (ballotTableau w₁)).length
        · exact h
        · have := (isYoungDiagram_zero_iff hT1.1.1 r₁).mpr (by omega); omega
      have := hT1.2; simp [shape] at hlen; omega
    have hr2 : r₂ ≤ 1 := by
      have hlt := entryAt_lt_shapeRowLen hmax2
      have hlen : r₂ < (shape (ballotTableau w₂)).length := by
        by_cases h : r₂ < (shape (ballotTableau w₂)).length
        · exact h
        · have := (isYoungDiagram_zero_iff hT2.1.1 r₂).mpr (by omega); omega
      have := hT2.2; simp [shape] at hlen; omega
    have he1 := (eq_addCellToRow_removeMax hT1.1 hmax1).2
    have he2 := (eq_addCellToRow_removeMax hT2.1 hmax2).2
    rw [← hS] at he2
    have hsep := htriples (shape (removeMax (n' + 1) (ballotTableau w₁))) r₁ c₁ r₂ c₂
      (removeMax (n' + 1) (ballotTableau w₁)) hamb hr1 hr2 (removeMax_isSYT hT1.1) rfl
    rw [← he1, ← he2] at hsep
    exact hsep heq

/-- Complete enumeration of ordered (`r₁ < r₂`) two-row ambiguous triples at `(k, n)`. -/
def allTwoRowAmbigTriples (k n : Nat) : List (List Nat × (Nat × Nat) × (Nat × Nat)) :=
  (allAmbigTriples k n).filter fun t => decide (t.2.1.1 ≤ 1 && t.2.2.1 ≤ 1)

theorem allTwoRowTriples_separated_of_certs {k n' : Nat} (hk : 1 ≤ k) (hkn : k ≤ n')
    (certs : List TripleCert)
    (hcov : certs.map Prod.fst = allTwoRowAmbigTriples k (n' + 1))
    (hok : certs.all (checkTripleCert k) = true) :
    AllTwoRowTriplesSeparated k n' := by
  have hord : ∀ mu r₁ c₁ r₂ c₂ S,
      r₁ < r₂ → r₁ ≤ 1 → r₂ ≤ 1 →
      IsAmbiguousTriple k (n' + 1) mu r₁ c₁ r₂ c₂ →
      IsSYT n' S → shape S = mu →
      ¬ EqualMinorSets k (addCellToRow S r₁ (n' + 1)) (addCellToRow S r₂ (n' + 1)) := by
    intro mu r₁ c₁ r₂ c₂ S hlt hr1 hr2 hamb hS hshS
    have hm0 := mem_allAmbigTriples_of_isAmbiguousTriple hk (by omega) hlt hamb
    have hmem : (mu, (r₁, c₁), (r₂, c₂)) ∈ allTwoRowAmbigTriples k (n' + 1) := by
      unfold allTwoRowAmbigTriples
      exact List.mem_filter.mpr ⟨hm0, by simp [hr1, hr2]⟩
    rw [← hcov, List.mem_map] at hmem
    rcases hmem with ⟨⟨key, tr⟩, hcm, hkey⟩
    dsimp only at hkey; subst hkey
    exact triple_separated_of_topTree hk hamb.2.1 hamb.2.2.1 tr
      (List.all_eq_true.mp hok _ hcm) S hS hshS
  intro mu r₁ c₁ r₂ c₂ S hamb hr1 hr2 hS hshS
  by_cases hlt : r₁ < r₂
  · exact hord mu r₁ c₁ r₂ c₂ S hlt hr1 hr2 hamb hS hshS
  · by_cases heq : r₁ = r₂
    · subst heq
      rcases hamb with ⟨_, ⟨_, hc1, _⟩, ⟨_, hc2, _⟩, hne, _⟩
      rcases hne with h | h
      · exact absurd rfl h
      · omega
    · have hamb_sym : IsAmbiguousTriple k (n' + 1) mu r₂ c₂ r₁ c₁ := by
        rcases hamb with ⟨hsz, h1, h2, hne, hD⟩
        exact ⟨hsz, h2, h1, hne.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm),
               fun nu => (hD nu).symm⟩
      intro heqM
      exact hord mu r₂ c₂ r₁ c₁ S (by omega) hr2 hr1 hamb_sym hS hshS (fun U => (heqM U).symm)

/-! ### 2. `O(N log N)` Keyed Sorting & Class Extraction for Ballot Words -/

def mergeWordKeyed : Nat → List (Nat × List RowDir) → List (Nat × List RowDir) → List (Nat × List RowDir)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
      if x.1 ≤ y.1 then x :: mergeWordKeyed fuel xs (y :: ys)
      else y :: mergeWordKeyed fuel (x :: xs) ys

def sortWordKeyedPairs : List (List (Nat × List RowDir)) → List (List (Nat × List RowDir))
  | [] => []
  | [x] => [x]
  | x :: y :: rest => mergeWordKeyed (x.length + y.length) x y :: sortWordKeyedPairs rest

def mergeSortWordKeyedAux : Nat → List (List (Nat × List RowDir)) → List (Nat × List RowDir)
  | 0, xs => xs.flatten
  | _ + 1, [] => []
  | _ + 1, [x] => x
  | fuel + 1, xs => mergeSortWordKeyedAux fuel (sortWordKeyedPairs xs)

def sortWordKeyed (xs : List (Nat × List RowDir)) : List (Nat × List RowDir) :=
  mergeSortWordKeyedAux 22 (xs.map fun x => [x])

def isSortedWordKeyed : List (Nat × List RowDir) → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x.1 ≤ y.1) && isSortedWordKeyed (y :: rest)

def groupWordRunsAux (curKey : Nat) (curGrp : List (List RowDir)) :
    List (Nat × List RowDir) → List (List (List RowDir))
  | [] => if 2 ≤ curGrp.length then [curGrp] else []
  | (k, w) :: rest =>
      if k = curKey then groupWordRunsAux curKey (w :: curGrp) rest
      else
        let tail := groupWordRunsAux k [w] rest
        if 2 ≤ curGrp.length then curGrp :: tail else tail

def groupWordRuns : List (Nat × List RowDir) → List (List (List RowDir))
  | [] => []
  | (k, w) :: rest => groupWordRunsAux k [w] rest

theorem mem_mergeWordKeyed (fuel : Nat) (xs ys : List (Nat × List RowDir)) (p : Nat × List RowDir) :
    p ∈ mergeWordKeyed fuel xs ys ↔ p ∈ xs ∨ p ∈ ys := by
  induction fuel generalizing xs ys with
  | zero => simp [mergeWordKeyed]
  | succ _ ih =>
      cases xs with
      | nil => simp [mergeWordKeyed]
      | cons x xs' =>
          cases ys with
          | nil => simp [mergeWordKeyed]
          | cons y ys' =>
              simp only [mergeWordKeyed]
              split
              · simp only [List.mem_cons, ih]
                exact ⟨fun h => h.elim (fun h1 => Or.inl (Or.inl h1))
                         (fun h2 => h2.elim (fun h3 => Or.inl (Or.inr h3)) Or.inr),
                       fun h => h.elim (fun h1 => h1.elim Or.inl (fun h2 => Or.inr (Or.inl h2)))
                         (fun h3 => Or.inr (Or.inr h3))⟩
              · simp only [List.mem_cons, ih]
                exact ⟨fun h => h.elim (fun h1 => Or.inr (Or.inl h1))
                         (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3))),
                       fun h => h.elim (fun h1 => Or.inr (Or.inl h1))
                         (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3)))⟩

theorem mem_flatten_sortWordKeyedPairs (xss : List (List (Nat × List RowDir))) (p : Nat × List RowDir) :
    p ∈ (sortWordKeyedPairs xss).flatten ↔ p ∈ xss.flatten := by
  match xss with
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest =>
      simp only [sortWordKeyedPairs, List.flatten_cons, List.mem_append, mem_mergeWordKeyed,
        mem_flatten_sortWordKeyedPairs rest p, or_assoc]

theorem mem_mergeSortWordKeyedAux (fuel : Nat) (xss : List (List (Nat × List RowDir)))
    (p : Nat × List RowDir) :
    p ∈ mergeSortWordKeyedAux fuel xss ↔ p ∈ xss.flatten := by
  induction fuel generalizing xss with
  | zero => rfl
  | succ _ ih =>
      cases xss with
      | nil => rfl
      | cons x rest =>
          cases rest with
          | nil => simp [mergeSortWordKeyedAux]
          | cons y rest' =>
              simp only [mergeSortWordKeyedAux]; rw [ih, mem_flatten_sortWordKeyedPairs]

theorem mem_sortWordKeyed (xs : List (Nat × List RowDir)) (p : Nat × List RowDir) :
    p ∈ sortWordKeyed xs ↔ p ∈ xs := by
  unfold sortWordKeyed; rw [mem_mergeSortWordKeyedAux]
  have hf : ∀ (l : List (Nat × List RowDir)), (l.map fun x => [x]).flatten = l := by
    intro l; induction l with | nil => rfl | cons a as ih => simp [ih]
  rw [hf]

theorem isSortedWordKeyed_head_le_all {x : Nat × List RowDir} {xs : List (Nat × List RowDir)}
    (h : isSortedWordKeyed (x :: xs) = true) :
    ∀ y ∈ xs, x.1 ≤ y.1 := by
  induction xs generalizing x with
  | nil => intro _ hm; cases hm
  | cons y ys ih =>
      simp only [isSortedWordKeyed, Bool.and_eq_true, decide_eq_true_eq] at h
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hm
      · exact h.1
      · exact Nat.le_trans h.1 (ih h.2 z hm)

theorem groupWordRunsAux_cover :
    ∀ (xs : List (Nat × List RowDir)) (curKey : Nat) (curGrp : List (List RowDir)),
      isSortedWordKeyed ((curKey, []) :: xs) = true →
      ∀ {k : Nat} {w₁ w₂ : List RowDir}, w₁ ≠ w₂ →
      ((k = curKey ∧ w₁ ∈ curGrp) ∨ (k, w₁) ∈ xs) →
      ((k = curKey ∧ w₂ ∈ curGrp) ∨ (k, w₂) ∈ xs) →
      ∃ cls ∈ groupWordRunsAux curKey curGrp xs, w₁ ∈ cls ∧ w₂ ∈ cls := by
  intro xs; induction xs with
  | nil =>
      intro curKey curGrp _ k w₁ w₂ hne h1 h2
      rcases h1 with ⟨_, hw1⟩ | hm
      · rcases h2 with ⟨_, hw2⟩ | hm
        · have hlen : 2 ≤ curGrp.length := by
            cases curGrp with
            | nil => cases hw1
            | cons a rest =>
                cases rest with
                | nil =>
                    simp only [List.mem_singleton] at hw1 hw2
                    exact absurd (hw1.trans hw2.symm) hne
                | cons _ _ => simp
          exact ⟨curGrp, by simp [groupWordRunsAux, hlen], hw1, hw2⟩
        · cases hm
      · cases hm
  | cons p rest ih =>
      intro curKey curGrp hsorted k w₁ w₂ hne h1 h2
      rcases p with ⟨k0, w0⟩
      simp only [isSortedWordKeyed, Bool.and_eq_true, decide_eq_true_eq] at hsorted
      have hrest_sorted : isSortedWordKeyed ((k0, []) :: rest) = true := by
        cases rest with
        | nil => rfl
        | cons q qs =>
            simp only [isSortedWordKeyed, Bool.and_eq_true, decide_eq_true_eq] at hsorted ⊢
            exact hsorted.2
      simp only [groupWordRunsAux]
      by_cases hkeq : k0 = curKey
      · subst hkeq; simp only [↓reduceIte]
        apply ih k0 (w0 :: curGrp) hrest_sorted hne
        · rcases h1 with ⟨hk, hm⟩ | hm
          · exact Or.inl ⟨hk, List.mem_cons_of_mem _ hm⟩
          · rcases List.mem_cons.mp hm with heq | hmr
            · injection heq with hk hw; subst hk; subst hw
              exact Or.inl ⟨rfl, List.mem_cons_self ..⟩
            · exact Or.inr hmr
        · rcases h2 with ⟨hk, hm⟩ | hm
          · exact Or.inl ⟨hk, List.mem_cons_of_mem _ hm⟩
          · rcases List.mem_cons.mp hm with heq | hmr
            · injection heq with hk hw; subst hk; subst hw
              exact Or.inl ⟨rfl, List.mem_cons_self ..⟩
            · exact Or.inr hmr
      · simp only [hkeq, ↓reduceIte]
        have hlt : curKey < k0 := by have := hsorted.1; omega
        by_cases hkcur : k = curKey
        · subst hkcur
          have hno_rest : ∀ w, (k, w) ∉ (k0, w0) :: rest := fun w hm => by
            rcases List.mem_cons.mp hm with heq | hmr
            · injection heq with hk _; exact hkeq hk.symm
            · have := isSortedWordKeyed_head_le_all hsorted.2 (k, w) hmr; dsimp only at this; omega
          rcases h1 with ⟨_, hw1⟩ | hm1
          · rcases h2 with ⟨_, hw2⟩ | hm2
            · have hlen : 2 ≤ curGrp.length := by
                cases curGrp with
                | nil => cases hw1
                | cons a rs =>
                    cases rs with
                    | nil =>
                        simp only [List.mem_singleton] at hw1 hw2
                        exact absurd (hw1.trans hw2.symm) hne
                    | cons _ _ => simp
              exact ⟨curGrp, by simp [hlen], hw1, hw2⟩
            · exact absurd hm2 (hno_rest w₂)
          · exact absurd hm1 (hno_rest w₁)
        · rcases h1 with ⟨hk, _⟩ | hm1
          · exact absurd hk hkcur
          · rcases h2 with ⟨hk, _⟩ | hm2
            · exact absurd hk hkcur
            · have hsub := ih k0 [w0] hrest_sorted hne
                (by
                  rcases List.mem_cons.mp hm1 with heq | hmr
                  · injection heq with hk hw; subst hk; subst hw
                    exact Or.inl ⟨rfl, List.mem_cons_self ..⟩
                  · exact Or.inr hmr)
                (by
                  rcases List.mem_cons.mp hm2 with heq | hmr
                  · injection heq with hk hw; subst hk; subst hw
                    exact Or.inl ⟨rfl, List.mem_cons_self ..⟩
                  · exact Or.inr hmr)
              rcases hsub with ⟨cls, hcls, hw1, hw2⟩
              refine ⟨cls, ?_, hw1, hw2⟩
              split
              · exact List.mem_cons_of_mem _ hcls
              · exact hcls

/-- Collect `(mask, word)` pairs from a dense ballot `LTrie`. -/
def collectTrieWords : LTrie → List RowDir → List (Nat × List RowDir) → List (Nat × List RowDir)
  | .empty, _, acc => acc
  | .leaf v, revW, acc => (v, revW.reverse) :: acc
  | .node lt lb, revW, acc =>
      collectTrieWords lt (RowDir.T :: revW) (collectTrieWords lb (RowDir.B :: revW) acc)

theorem collectTrieWords_eq_append (tr : LTrie) (revW : List RowDir) (acc : List (Nat × List RowDir)) :
    collectTrieWords tr revW acc = collectTrieWords tr revW [] ++ acc := by
  induction tr generalizing revW acc with
  | empty => rfl
  | leaf _ => rfl
  | node lt lb ih1 ih2 =>
      simp only [collectTrieWords]
      rw [ih1, ih2, ih1 (RowDir.T :: revW) (collectTrieWords lb (RowDir.B :: revW) []), List.append_assoc]

theorem mem_collectTrieWords_of_ballot {d t b : Nat} {tr : LTrie} (hs : HasBallotShape d t b tr)
    (revW w : List RowDir) (hb : IsBallotFrom t b w) (hl : w.length = d) :
    (tr.get w, revW.reverse ++ w) ∈ collectTrieWords tr revW [] := by
  induction d generalizing t b tr revW w with
  | zero =>
      cases tr with
      | empty => exact False.elim hs
      | node _ _ => exact False.elim hs
      | leaf v =>
          cases w with
          | nil => simp [collectTrieWords, LTrie.get]
          | cons _ _ => simp at hl
  | succ d' ih =>
      cases tr with
      | empty => exact False.elim hs
      | leaf _ => exact False.elim hs
      | node lt lb =>
          cases w with
          | nil => simp at hl
          | cons x ws =>
              simp only [collectTrieWords]
              rw [collectTrieWords_eq_append lt _ (collectTrieWords lb _ []), List.mem_append]
              cases x with
              | T =>
                  left
                  have h := ih hs.1 (RowDir.T :: revW) ws hb (by simp at hl; omega)
                  simpa [LTrie.get, List.append_assoc] using h
              | B =>
                  right
                  have hlt : b < t := hb.1
                  have hlb : HasBallotShape d' t (b + 1) lb := by
                    have h2 := hs.2; simp only [hlt, ↓reduceIte] at h2; exact h2
                  have h := ih hlb (RowDir.B :: revW) ws hb.2 (by simp at hl; omega)
                  simpa [LTrie.get, List.append_assoc] using h

def denseTwoRowSorted (n₀ k : Nat) : List (Nat × List RowDir) :=
  sortWordKeyed (collectTrieWords (buildLayer n₀ k) [] [])

def denseTwoRowClasses (n₀ k : Nat) : List (List (List RowDir)) :=
  groupWordRuns (denseTwoRowSorted n₀ k)

theorem twoRowCover_of_denseLTrie (n₀ k : Nat)
    (hsorted : isSortedWordKeyed (denseTwoRowSorted n₀ k) = true) :
    TwoRowCover k (n₀ + k) (denseTwoRowClasses n₀ k) := by
  intro w₁ w₂ hb1 hb2 hl1 hl2 hne heq
  let key := (buildLayer n₀ k).get w₁
  have hkey2 : (buildLayer n₀ k).get w₂ = key :=
    (buildLayer_get_eq_of_equalMinorSets hb1 hb2 hl1 hl2 heq).symm
  have hm1 : (key, w₁) ∈ denseTwoRowSorted n₀ k := by
    unfold denseTwoRowSorted; rw [mem_sortWordKeyed]
    simpa using mem_collectTrieWords_of_ballot (buildLayer_shape n₀ k) [] w₁ hb1 hl1
  have hm2 : (key, w₂) ∈ denseTwoRowSorted n₀ k := by
    unfold denseTwoRowSorted; rw [mem_sortWordKeyed]
    have h := mem_collectTrieWords_of_ballot (buildLayer_shape n₀ k) [] w₂ hb2 hl2
    rw [hkey2] at h; simpa using h
  unfold denseTwoRowClasses
  cases hxs : denseTwoRowSorted n₀ k with
  | nil => rw [hxs] at hm1; cases hm1
  | cons p rest =>
      rcases p with ⟨k0, w0⟩
      rw [hxs] at hsorted hm1 hm2
      have hs' : isSortedWordKeyed ((k0, []) :: rest) = true := by
        cases rest with
        | nil => rfl
        | cons q qs =>
            simp only [isSortedWordKeyed, Bool.and_eq_true, decide_eq_true_eq] at hsorted ⊢
            exact hsorted
      simp only [groupWordRuns]
      apply groupWordRunsAux_cover rest k0 [w0] hs' hne
      · rcases List.mem_cons.mp hm1 with heq1 | hr1
        · injection heq1 with hk hw; subst hk; subst hw; exact Or.inl ⟨rfl, List.mem_cons_self ..⟩
        · exact Or.inr hr1
      · rcases List.mem_cons.mp hm2 with heq2 | hr2
        · injection heq2 with hk hw; subst hk; subst hw; exact Or.inl ⟨rfl, List.mem_cons_self ..⟩
        · exact Or.inr hr2

/-! ### 3. Automatic Sparse `LTrie` Above a Dense Base Layer -/

/-- Insert `(w, v)` into an `LTrie` (path-creating, overwrites leaf value if present). -/
def LTrie.insert : List RowDir → Nat → LTrie → LTrie
  | [], v, _ => .leaf v
  | RowDir.T :: ws, v, .node lt lb => .node (lt.insert ws v) lb
  | RowDir.T :: ws, v, _ => .node (LTrie.empty.insert ws v) .empty
  | RowDir.B :: ws, v, .node lt lb => .node lt (lb.insert ws v)
  | RowDir.B :: ws, v, _ => .node .empty (LTrie.empty.insert ws v)

theorem ltrie_get_insert_self (w : List RowDir) (v : Nat) (tr : LTrie) :
    (tr.insert w v).get w = v := by
  induction w generalizing tr with
  | nil => rfl
  | cons d ws ih =>
      cases d <;> cases tr <;> simp [LTrie.insert, LTrie.get, ih]

theorem ltrie_get_insert_ne (w u : List RowDir) (v : Nat) (tr : LTrie)
    (hlen : u.length = w.length) (hne : u ≠ w) :
    (tr.insert w v).get u = tr.get u := by
  induction w generalizing u tr with
  | nil =>
      cases u with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at hlen
  | cons d ws ih =>
      cases u with
      | nil => simp at hlen
      | cons e us =>
          have hlen' : us.length = ws.length := by simp at hlen; omega
          have get_empty : ∀ (x : List RowDir), LTrie.empty.get x = 0 := by
            intro x; cases x with | nil => rfl | cons d _ => cases d <;> rfl
          cases d <;> cases e
          · have hne' : us ≠ ws := fun h => hne (congrArg (RowDir.T :: ·) h)
            cases tr with
            | empty =>
                simp only [LTrie.insert, LTrie.get, ih us LTrie.empty hlen' hne', get_empty]
            | leaf _ =>
                simp only [LTrie.insert, LTrie.get, ih us LTrie.empty hlen' hne', get_empty]
            | node lt lb =>
                simp only [LTrie.insert, LTrie.get, ih us lt hlen' hne']
          · cases tr <;> simp [LTrie.insert, LTrie.get, get_empty]
          · cases tr <;> simp [LTrie.insert, LTrie.get, get_empty]
          · have hne' : us ≠ ws := fun h => hne (congrArg (RowDir.B :: ·) h)
            cases tr with
            | empty =>
                simp only [LTrie.insert, LTrie.get, ih us LTrie.empty hlen' hne', get_empty]
            | leaf _ =>
                simp only [LTrie.insert, LTrie.get, ih us LTrie.empty hlen' hne', get_empty]
            | node lt lb =>
                simp only [LTrie.insert, LTrie.get, ih us lb hlen' hne']

/-- Simple run-start union of `prev.get (ballotDelete w i)` over all indices `i` of `w`
(works on ANY sparse `LTrie` `prev`, no `HasBallotShape` needed!). -/
def unionWordAux (prev : LTrie) (w : List RowDir) (prevB : Bool) :
    Nat → List RowDir → Nat → Nat
  | _, [], acc => acc
  | i, RowDir.B :: rest, acc =>
      let acc' := if prevB then acc else acc ||| prev.get (ballotDelete w i)
      unionWordAux prev w true (i + 1) rest acc'
  | i, RowDir.T :: rest, acc =>
      let acc' := if !prevB then acc else acc ||| prev.get (ballotDelete w i)
      unionWordAux prev w false (i + 1) rest acc'

def unionWord (prev : LTrie) (w : List RowDir) : Nat :=
  unionWordAux prev w true 0 w 0

theorem testBit_unionWordAux (prev : LTrie) (pref suf : List RowDir) (prevB : Bool)
    (acc bit : Nat) (hb : IsBallot (pref ++ suf))
    (hprevB :
      match pref.reverse with
      | [] => prevB = true
      | RowDir.B :: _ => prevB = true
      | RowDir.T :: _ => prevB = false)
    (hacc_prev :
      match pref.reverse with
      | [] => True
      | _ :: _ =>
          ((prev.get (ballotDelete (pref ++ suf) (pref.length - 1))).testBit bit = true →
            acc.testBit bit = true)) :
    (unionWordAux prev (pref ++ suf) prevB pref.length suf acc).testBit bit = true ↔
    acc.testBit bit = true ∨
      ∃ j, j < suf.length ∧
        (prev.get (ballotDelete (pref ++ suf) (pref.length + j))).testBit bit = true := by
  induction suf generalizing pref prevB acc with
  | nil => simp [unionWordAux]
  | cons d ws ih =>
      have hbal_split := (isBallotFrom_append_iff 0 0 pref (d :: ws)).mp hb
      cases d with
      | B =>
          let stepBit := if prevB then acc else acc ||| prev.get (ballotDelete (pref ++ RowDir.B :: ws) pref.length)
          have hstep : stepBit.testBit bit = true ↔
              acc.testBit bit = true ∨
                (prev.get (ballotDelete (pref ++ RowDir.B :: ws) pref.length)).testBit bit = true := by
            dsimp only [stepBit]
            cases hpb : prevB with
            | false => simp [Nat.testBit_or]
            | true =>
                simp only [↓reduceIte]
                constructor
                · exact Or.inl
                · rintro (h | h)
                  · exact h
                  · cases hrev : pref.reverse with
                    | nil =>
                        have hp0 : pref = [] := List.reverse_eq_nil_iff.mp hrev
                        subst hp0; have := hbal_split.2.1; simp [countDir] at this
                    | cons last rest =>
                        have hlastB : last = RowDir.B := by
                          rw [hrev] at hprevB; cases last with
                          | B => rfl | T => rw [hpb] at hprevB; cases hprevB
                        subst hlastB
                        have hps : pref = rest.reverse ++ [RowDir.B] := by
                          have := congrArg List.reverse hrev; simpa using this
                        rw [hrev] at hacc_prev; apply hacc_prev
                        have hadj := ballotDelete_adj_eq rest.reverse ws RowDir.B
                        have hlen_r : rest.reverse.length = pref.length - 1 := by rw [hps]; simp
                        have hcat : rest.reverse ++ RowDir.B :: RowDir.B :: ws = pref ++ RowDir.B :: ws := by
                          rw [hps, List.append_assoc]; rfl
                        rw [hcat, hlen_r] at hadj
                        have hpos : 1 ≤ pref.length := by rw [hps]; simp
                        rw [show pref.length - 1 + 1 = pref.length by omega] at hadj
                        rwa [← hadj]
          have hcat_ws : (pref ++ [RowDir.B]) ++ ws = pref ++ RowDir.B :: ws := by
            simp [List.append_assoc]
          have hih := ih (pref ++ [RowDir.B]) true stepBit (by rwa [hcat_ws]) (by simp)
            (by
              rw [List.reverse_append]; simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
              intro hdel; rw [hcat_ws] at hdel
              have hlen1 : (pref ++ [RowDir.B]).length - 1 = pref.length := by simp
              rw [hlen1] at hdel; exact hstep.mpr (Or.inr hdel))
          rw [hcat_ws] at hih
          have hlen_ext : (pref ++ [RowDir.B]).length = pref.length + 1 := by simp
          rw [hlen_ext] at hih
          simp only [unionWordAux]
          change (unionWordAux prev (pref ++ RowDir.B :: ws) true (pref.length + 1) ws stepBit).testBit bit = true ↔ _
          rw [hih, hstep]
          constructor
          · rintro ((ha | h0) | ⟨j, hj, hd⟩)
            · exact Or.inl ha
            · exact Or.inr ⟨0, by simp, by simpa using h0⟩
            · exact Or.inr ⟨j + 1, by simp at hj ⊢; omega,
                by simpa [show pref.length + (j + 1) = pref.length + 1 + j by omega] using hd⟩
          · rintro (ha | ⟨j, hj, hd⟩)
            · exact Or.inl (Or.inl ha)
            · cases j with
              | zero => exact Or.inl (Or.inr (by simpa using hd))
              | succ j' =>
                  exact Or.inr ⟨j', by simp at hj ⊢; omega,
                    by simpa [show pref.length + 1 + j' = pref.length + (j' + 1) by omega] using hd⟩
      | T =>
          let stepBit := if !prevB then acc else acc ||| prev.get (ballotDelete (pref ++ RowDir.T :: ws) pref.length)
          have hstep : stepBit.testBit bit = true ↔
              acc.testBit bit = true ∨
                (prev.get (ballotDelete (pref ++ RowDir.T :: ws) pref.length)).testBit bit = true := by
            dsimp only [stepBit]
            cases hpb : prevB with
            | true => simp [Nat.testBit_or]
            | false =>
                simp only [Bool.not_false, ↓reduceIte]
                constructor
                · exact Or.inl
                · rintro (h | h)
                  · exact h
                  · cases hrev : pref.reverse with
                    | nil => rw [hrev, hpb] at hprevB; cases hprevB
                    | cons last rest =>
                        have hlastT : last = RowDir.T := by
                          rw [hrev] at hprevB; cases last with
                          | T => rfl | B => rw [hpb] at hprevB; cases hprevB
                        subst hlastT
                        have hps : pref = rest.reverse ++ [RowDir.T] := by
                          have := congrArg List.reverse hrev; simpa using this
                        rw [hrev] at hacc_prev; apply hacc_prev
                        have hadj := ballotDelete_adj_eq rest.reverse ws RowDir.T
                        have hlen_r : rest.reverse.length = pref.length - 1 := by rw [hps]; simp
                        have hcat : rest.reverse ++ RowDir.T :: RowDir.T :: ws = pref ++ RowDir.T :: ws := by
                          rw [hps, List.append_assoc]; rfl
                        rw [hcat, hlen_r] at hadj
                        have hpos : 1 ≤ pref.length := by rw [hps]; simp
                        rw [show pref.length - 1 + 1 = pref.length by omega] at hadj
                        rwa [← hadj]
          have hcat_ws : (pref ++ [RowDir.T]) ++ ws = pref ++ RowDir.T :: ws := by
            simp [List.append_assoc]
          have hih := ih (pref ++ [RowDir.T]) false stepBit (by rwa [hcat_ws]) (by simp)
            (by
              rw [List.reverse_append]; simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
              intro hdel; rw [hcat_ws] at hdel
              have hlen1 : (pref ++ [RowDir.T]).length - 1 = pref.length := by simp
              rw [hlen1] at hdel; exact hstep.mpr (Or.inr hdel))
          rw [hcat_ws] at hih
          have hlen_ext : (pref ++ [RowDir.T]).length = pref.length + 1 := by simp
          rw [hlen_ext] at hih
          simp only [unionWordAux]
          change (unionWordAux prev (pref ++ RowDir.T :: ws) false (pref.length + 1) ws stepBit).testBit bit = true ↔ _
          rw [hih, hstep]
          constructor
          · rintro ((ha | h0) | ⟨j, hj, hd⟩)
            · exact Or.inl ha
            · exact Or.inr ⟨0, by simp, by simpa using h0⟩
            · exact Or.inr ⟨j + 1, by simp at hj ⊢; omega,
                by simpa [show pref.length + (j + 1) = pref.length + 1 + j by omega] using hd⟩
          · rintro (ha | ⟨j, hj, hd⟩)
            · exact Or.inl (Or.inl ha)
            · cases j with
              | zero => exact Or.inl (Or.inr (by simpa using hd))
              | succ j' =>
                  exact Or.inr ⟨j', by simp at hj ⊢; omega,
                    by simpa [show pref.length + 1 + j' = pref.length + (j' + 1) by omega] using hd⟩

theorem testBit_unionWord (prev : LTrie) (w : List RowDir) (bit : Nat) (hb : IsBallot w) :
    (unionWord prev w).testBit bit = true ↔
    ∃ i, i < w.length ∧ (prev.get (ballotDelete w i)).testBit bit = true := by
  have h := testBit_unionWordAux prev [] w true 0 bit (by simpa using hb) rfl trivial
  simpa [unionWord, Nat.zero_testBit] using h

/-- Collect all 1-deletions of `w` into a dedup `LTrie`. -/
def insertDelsOfWordAux (w : List RowDir) (prevB : Bool) : Nat → List RowDir → LTrie → LTrie
  | _, [], tr => tr
  | i, RowDir.B :: rest, tr =>
      let tr' := if prevB then tr else tr.insert (ballotDelete w i) 1
      insertDelsOfWordAux w true (i + 1) rest tr'
  | i, RowDir.T :: rest, tr =>
      let tr' := if !prevB then tr else tr.insert (ballotDelete w i) 1
      insertDelsOfWordAux w false (i + 1) rest tr'

def collectDelsTrie (words : List (List RowDir)) : LTrie :=
  words.foldl (fun tr w => insertDelsOfWordAux w true 0 w tr) .empty

def trieWordsAux : LTrie → List RowDir → List (List RowDir) → List (List RowDir)
  | .empty, _, acc => acc
  | .leaf _, revW, acc => revW.reverse :: acc
  | .node lt lb, revW, acc =>
      trieWordsAux lt (RowDir.T :: revW) (trieWordsAux lb (RowDir.B :: revW) acc)

def collectDelsWords (words : List (List RowDir)) : List (List RowDir) :=
  trieWordsAux (collectDelsTrie words) [] []

/-- Build a sparse `LTrie` evaluating `unionWord prev w` for every `w ∈ words`. -/
def buildSparseNext (prev : LTrie) (words : List (List RowDir)) : LTrie :=
  words.foldl (fun tr w => tr.insert w (unionWord prev w)) .empty

/-- Automatically build `r` sparse layers above dense `buildLayer n₀ d` to cover `words`
of length `n₀ + d + r`. -/
def buildSparseOverDense (n₀ d : Nat) : Nat → List (List RowDir) → LTrie
  | 0, _ => buildLayer n₀ d
  | r + 1, words =>
      let prevWords := collectDelsWords words
      let prevTrie := buildSparseOverDense n₀ d r prevWords
      buildSparseNext prevTrie words

theorem trieWordsAux_eq_append (tr : LTrie) (revW : List RowDir) (acc : List (List RowDir)) :
    trieWordsAux tr revW acc = trieWordsAux tr revW [] ++ acc := by
  induction tr generalizing revW acc with
  | empty => rfl
  | leaf _ => rfl
  | node lt lb ih1 ih2 =>
      simp only [trieWordsAux]
      rw [ih1, ih2, ih1 (RowDir.T :: revW) (trieWordsAux lb (RowDir.B :: revW) []), List.append_assoc]

theorem mem_trieWordsAux_of_get_eq_one (tr : LTrie) :
    ∀ (revW w : List RowDir), tr.get w = 1 → revW.reverse ++ w ∈ trieWordsAux tr revW [] := by
  induction tr with
  | empty => intro _ w h; cases w <;> simp [LTrie.get] at h
  | leaf v =>
      intro revW w h
      cases w with
      | nil => simp [trieWordsAux]
      | cons _ _ => simp [LTrie.get] at h
  | node lt lb ih1 ih2 =>
      intro revW w h
      cases w with
      | nil => simp [LTrie.get] at h
      | cons x ws =>
          simp only [trieWordsAux]
          rw [trieWordsAux_eq_append lt _ (trieWordsAux lb _ []), List.mem_append]
          cases x with
          | T => left; simpa [List.append_assoc] using ih1 (RowDir.T :: revW) ws h
          | B => right; simpa [List.append_assoc] using ih2 (RowDir.B :: revW) ws h

theorem ltrie_get_insert_mono (w u : List RowDir) (tr : LTrie)
    (hlen : u.length = w.length) (hget : tr.get u = 1) :
    (tr.insert w 1).get u = 1 := by
  by_cases h : u = w
  · subst h; exact ltrie_get_insert_self u 1 tr
  · rw [ltrie_get_insert_ne w u 1 tr hlen h]; exact hget

theorem insertDelsOfWordAux_spec (pref suf : List RowDir) (prevB : Bool) (tr : LTrie)
    (hb : IsBallot (pref ++ suf))
    (hprevB :
      match pref.reverse with
      | [] => prevB = true
      | RowDir.B :: _ => prevB = true
      | RowDir.T :: _ => prevB = false)
    (htr_prev :
      match pref.reverse with
      | [] => True
      | _ :: _ => tr.get (ballotDelete (pref ++ suf) (pref.length - 1)) = 1) :
    (∀ u, u.length + 1 = (pref ++ suf).length → tr.get u = 1 →
      (insertDelsOfWordAux (pref ++ suf) prevB pref.length suf tr).get u = 1) ∧
    (∀ j, j < suf.length →
      (insertDelsOfWordAux (pref ++ suf) prevB pref.length suf tr).get
        (ballotDelete (pref ++ suf) (pref.length + j)) = 1) := by
  induction suf generalizing pref prevB tr with
  | nil => exact ⟨fun _ _ h => h, fun _ hj => by simp at hj⟩
  | cons d ws ih =>
      have hbal_split := (isBallotFrom_append_iff 0 0 pref (d :: ws)).mp hb
      have hlen_del0 : (ballotDelete (pref ++ d :: ws) pref.length).length + 1 =
          (pref ++ d :: ws).length :=
        length_ballotDelete _ pref.length (by simp)
      cases d with
      | B =>
          let tr1 := if prevB then tr else tr.insert (ballotDelete (pref ++ RowDir.B :: ws) pref.length) 1
          have htr1_mono : ∀ u, u.length + 1 = (pref ++ RowDir.B :: ws).length →
              tr.get u = 1 → tr1.get u = 1 := by
            intro u hul hu; dsimp only [tr1]; cases prevB with
            | true => exact hu
            | false => exact ltrie_get_insert_mono _ u tr (by omega) hu
          have htr1_self : tr1.get (ballotDelete (pref ++ RowDir.B :: ws) pref.length) = 1 := by
            dsimp only [tr1]
            cases hpb : prevB with
            | false => exact ltrie_get_insert_self _ 1 tr
            | true =>
                cases hrev : pref.reverse with
                | nil =>
                    have hp0 : pref = [] := List.reverse_eq_nil_iff.mp hrev
                    subst hp0; have := hbal_split.2.1; simp [countDir] at this
                | cons last rest =>
                    have hlastB : last = RowDir.B := by
                      rw [hrev] at hprevB; cases last with
                      | B => rfl | T => rw [hpb] at hprevB; cases hprevB
                    subst hlastB
                    have hps : pref = rest.reverse ++ [RowDir.B] := by
                      have := congrArg List.reverse hrev; simpa using this
                    rw [hrev] at htr_prev
                    have hadj := ballotDelete_adj_eq rest.reverse ws RowDir.B
                    have hlen_r : rest.reverse.length = pref.length - 1 := by rw [hps]; simp
                    have hcat : rest.reverse ++ RowDir.B :: RowDir.B :: ws = pref ++ RowDir.B :: ws := by
                      rw [hps, List.append_assoc]; rfl
                    rw [hcat, hlen_r] at hadj
                    have hpos : 1 ≤ pref.length := by rw [hps]; simp
                    rw [show pref.length - 1 + 1 = pref.length by omega] at hadj
                    rwa [hadj]
          have hcat_ws : (pref ++ [RowDir.B]) ++ ws = pref ++ RowDir.B :: ws := by
            simp [List.append_assoc]
          have hih := ih (pref ++ [RowDir.B]) true tr1 (by rwa [hcat_ws]) (by simp)
            (by
              rw [List.reverse_append]; simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
              rw [hcat_ws, show (pref ++ [RowDir.B]).length - 1 = pref.length by simp]; exact htr1_self)
          rw [hcat_ws, show (pref ++ [RowDir.B]).length = pref.length + 1 by simp] at hih
          simp only [insertDelsOfWordAux]
          change (∀ u, u.length + 1 = (pref ++ RowDir.B :: ws).length → tr.get u = 1 →
            (insertDelsOfWordAux (pref ++ RowDir.B :: ws) true (pref.length + 1) ws tr1).get u = 1) ∧
            (∀ j, j < (RowDir.B :: ws).length →
              (insertDelsOfWordAux (pref ++ RowDir.B :: ws) true (pref.length + 1) ws tr1).get
                (ballotDelete (pref ++ RowDir.B :: ws) (pref.length + j)) = 1)
          refine ⟨fun u hul hu => hih.1 u hul (htr1_mono u hul hu), fun j hj => ?_⟩
          cases j with
          | zero => exact hih.1 _ hlen_del0 htr1_self
          | succ j' =>
              have h := hih.2 j' (by simp at hj; omega)
              rwa [show pref.length + (j' + 1) = pref.length + 1 + j' by omega]
      | T =>
          let tr1 := if !prevB then tr else tr.insert (ballotDelete (pref ++ RowDir.T :: ws) pref.length) 1
          have htr1_mono : ∀ u, u.length + 1 = (pref ++ RowDir.T :: ws).length →
              tr.get u = 1 → tr1.get u = 1 := by
            intro u hul hu; dsimp only [tr1]; cases prevB with
            | false => exact hu
            | true => exact ltrie_get_insert_mono _ u tr (by omega) hu
          have htr1_self : tr1.get (ballotDelete (pref ++ RowDir.T :: ws) pref.length) = 1 := by
            dsimp only [tr1]
            cases hpb : prevB with
            | true => exact ltrie_get_insert_self _ 1 tr
            | false =>
                cases hrev : pref.reverse with
                | nil => rw [hrev, hpb] at hprevB; cases hprevB
                | cons last rest =>
                    have hlastT : last = RowDir.T := by
                      rw [hrev] at hprevB; cases last with
                      | T => rfl | B => rw [hpb] at hprevB; cases hprevB
                    subst hlastT
                    have hps : pref = rest.reverse ++ [RowDir.T] := by
                      have := congrArg List.reverse hrev; simpa using this
                    rw [hrev] at htr_prev
                    have hadj := ballotDelete_adj_eq rest.reverse ws RowDir.T
                    have hlen_r : rest.reverse.length = pref.length - 1 := by rw [hps]; simp
                    have hcat : rest.reverse ++ RowDir.T :: RowDir.T :: ws = pref ++ RowDir.T :: ws := by
                      rw [hps, List.append_assoc]; rfl
                    rw [hcat, hlen_r] at hadj
                    have hpos : 1 ≤ pref.length := by rw [hps]; simp
                    rw [show pref.length - 1 + 1 = pref.length by omega] at hadj
                    rwa [hadj]
          have hcat_ws : (pref ++ [RowDir.T]) ++ ws = pref ++ RowDir.T :: ws := by
            simp [List.append_assoc]
          have hih := ih (pref ++ [RowDir.T]) false tr1 (by rwa [hcat_ws]) (by simp)
            (by
              rw [List.reverse_append]; simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
              rw [hcat_ws, show (pref ++ [RowDir.T]).length - 1 = pref.length by simp]; exact htr1_self)
          rw [hcat_ws, show (pref ++ [RowDir.T]).length = pref.length + 1 by simp] at hih
          simp only [insertDelsOfWordAux]
          change (∀ u, u.length + 1 = (pref ++ RowDir.T :: ws).length → tr.get u = 1 →
            (insertDelsOfWordAux (pref ++ RowDir.T :: ws) false (pref.length + 1) ws tr1).get u = 1) ∧
            (∀ j, j < (RowDir.T :: ws).length →
              (insertDelsOfWordAux (pref ++ RowDir.T :: ws) false (pref.length + 1) ws tr1).get
                (ballotDelete (pref ++ RowDir.T :: ws) (pref.length + j)) = 1)
          refine ⟨fun u hul hu => hih.1 u hul (htr1_mono u hul hu), fun j hj => ?_⟩
          cases j with
          | zero => exact hih.1 _ hlen_del0 htr1_self
          | succ j' =>
              have h := hih.2 j' (by simp at hj; omega)
              rwa [show pref.length + (j' + 1) = pref.length + 1 + j' by omega]

theorem mem_collectDelsWords {n : Nat} {words : List (List RowDir)}
    (hall : ∀ w ∈ words, IsBallot w ∧ w.length = n + 1)
    {w : List RowDir} (hw : w ∈ words) {i : Nat} (hi : i < w.length) :
    ballotDelete w i ∈ collectDelsWords words := by
  have hfold : ∀ (ws : List (List RowDir)) (tr : LTrie),
      (∀ x ∈ ws, IsBallot x ∧ x.length = n + 1) →
      (∀ u, u.length = n → tr.get u = 1 →
        (ws.foldl (fun t x => insertDelsOfWordAux x true 0 x t) tr).get u = 1) ∧
      (∀ x ∈ ws, ∀ j, j < x.length →
        (ws.foldl (fun t y => insertDelsOfWordAux y true 0 y t) tr).get (ballotDelete x j) = 1) := by
    intro ws; induction ws with
    | nil => intro tr _; exact ⟨fun _ _ h => h, fun _ hx => by cases hx⟩
    | cons x rest ih =>
        intro tr hws
        have hx := hws x (List.mem_cons_self ..)
        have hsp := insertDelsOfWordAux_spec [] x true tr (by simpa using hx.1) rfl trivial
        have hrec := ih (insertDelsOfWordAux x true 0 x tr)
          (fun y hy => hws y (List.mem_cons_of_mem _ hy))
        simp only [List.foldl_cons]
        refine ⟨fun u hul hu => hrec.1 u hul (hsp.1 u (by simp [hul, hx.2]) hu), fun y hy j hj => ?_⟩
        rcases List.mem_cons.mp hy with hyx | hrest
        · rw [hyx]
          have hdel_len : (ballotDelete x j).length = n := by
            have := length_ballotDelete x j (by rwa [← hyx]); omega
          exact hrec.1 (ballotDelete x j) hdel_len (by simpa using hsp.2 j (by rwa [← hyx]))
        · exact hrec.2 y hrest j hj
  have h1 := (hfold words .empty hall).2 w hw i hi
  unfold collectDelsWords collectDelsTrie
  simpa using mem_trieWordsAux_of_get_eq_one _ [] (ballotDelete w i) h1

theorem buildSparseNext_get {n : Nat} (prev : LTrie) (words : List (List RowDir))
    (hlen : ∀ w ∈ words, w.length = n) {w : List RowDir} (hw : w ∈ words) :
    (buildSparseNext prev words).get w = unionWord prev w := by
  have hfold : ∀ (ws : List (List RowDir)) (tr : LTrie),
      (∀ x ∈ ws, x.length = n) →
      (∀ x ∈ ws, (ws.foldl (fun t y => t.insert y (unionWord prev y)) tr).get x = unionWord prev x) ∧
      (∀ u, u.length = n → u ∉ ws →
        (ws.foldl (fun t y => t.insert y (unionWord prev y)) tr).get u = tr.get u) := by
    intro ws; induction ws with
    | nil => intro tr _; exact ⟨fun _ h => (by cases h), fun _ _ _ => rfl⟩
    | cons x rest ih =>
        intro tr hws
        have hrec := ih (tr.insert x (unionWord prev x))
          (fun y hy => hws y (List.mem_cons_of_mem _ hy))
        simp only [List.foldl_cons]
        refine ⟨fun y hy => ?_, fun u hul hunot => ?_⟩
        · rcases List.mem_cons.mp hy with hyx | hrest
          · rw [hyx]
            by_cases hxr : x ∈ rest
            · exact hrec.1 x hxr
            · rw [hrec.2 x (hws x (List.mem_cons_self ..)) hxr]
              exact ltrie_get_insert_self x (unionWord prev x) tr
          · exact hrec.1 y hrest
        · have hne : u ≠ x := fun h => hunot (h ▸ List.mem_cons_self ..)
          have hnr : u ∉ rest := fun h => hunot (List.mem_cons_of_mem _ h)
          rw [hrec.2 u hul hnr, ltrie_get_insert_ne x u _ tr (by rw [hul, hws x (List.mem_cons_self ..)]) hne]
  exact (hfold words .empty hlen).1 w hw

/-- Every word stored in an `LTrie` built by `insert _ 1` satisfies predicate `P`. -/
def AllLeavesSatisfy (P : List RowDir → Prop) : List RowDir → LTrie → Prop
  | _, .empty => True
  | revW, .leaf v => v = 1 ∧ P revW.reverse
  | revW, .node lt lb =>
      AllLeavesSatisfy P (RowDir.T :: revW) lt ∧ AllLeavesSatisfy P (RowDir.B :: revW) lb

theorem allLeavesSatisfy_insert {P : List RowDir → Prop} :
    ∀ (w revW : List RowDir) (tr : LTrie),
      AllLeavesSatisfy P revW tr → P (revW.reverse ++ w) →
      AllLeavesSatisfy P revW (tr.insert w 1) := by
  intro w; induction w with
  | nil =>
      intro revW tr _ hP
      exact ⟨rfl, by simpa using hP⟩
  | cons d ws ih =>
      intro revW tr hall hP
      have hcat : ∀ x, (x :: revW).reverse ++ ws = revW.reverse ++ x :: ws := by
        intro x; simp [List.append_assoc]
      cases d with
      | T =>
          cases tr with
          | empty =>
              refine ⟨ih (RowDir.T :: revW) .empty trivial (by rwa [hcat]), trivial⟩
          | leaf _ =>
              refine ⟨ih (RowDir.T :: revW) .empty trivial (by rwa [hcat]), trivial⟩
          | node lt lb =>
              exact ⟨ih (RowDir.T :: revW) lt hall.1 (by rwa [hcat]), hall.2⟩
      | B =>
          cases tr with
          | empty =>
              refine ⟨trivial, ih (RowDir.B :: revW) .empty trivial (by rwa [hcat])⟩
          | leaf _ =>
              refine ⟨trivial, ih (RowDir.B :: revW) .empty trivial (by rwa [hcat])⟩
          | node lt lb =>
              exact ⟨hall.1, ih (RowDir.B :: revW) lb hall.2 (by rwa [hcat])⟩

theorem allLeavesSatisfy_trieWords {P : List RowDir → Prop} :
    ∀ (tr : LTrie) (revW : List RowDir),
      AllLeavesSatisfy P revW tr →
      ∀ u ∈ trieWordsAux tr revW [], P u := by
  intro tr; induction tr with
  | empty => intro _ _ _ hm; cases hm
  | leaf _ =>
      intro revW hall u hm
      simp only [trieWordsAux, List.mem_singleton] at hm; subst hm; exact hall.2
  | node lt lb ih1 ih2 =>
      intro revW hall u hm
      simp only [trieWordsAux] at hm
      rw [trieWordsAux_eq_append lt _ (trieWordsAux lb _ []), List.mem_append] at hm
      rcases hm with h1 | h2
      · exact ih1 (RowDir.T :: revW) hall.1 u h1
      · exact ih2 (RowDir.B :: revW) hall.2 u h2

/-- Every word extracted from `collectDelsWords` is a ballot word of length `n` when inputs
are ballot words of length `n + 1`. -/
theorem collectDelsWords_valid {n : Nat} {words : List (List RowDir)}
    (hall : ∀ w ∈ words, IsBallot w ∧ w.length = n + 1) :
    ∀ u ∈ collectDelsWords words, IsBallot u ∧ u.length = n := by
  let P : List RowDir → Prop := fun u => IsBallot u ∧ u.length = n
  have hins : ∀ (w suf : List RowDir) (prevB : Bool) (i : Nat) (tr : LTrie),
      IsBallot w → w.length = n + 1 → i + suf.length = w.length →
      AllLeavesSatisfy P [] tr →
      AllLeavesSatisfy P [] (insertDelsOfWordAux w prevB i suf tr) := by
    intro w suf; induction suf with
    | nil => intro _ _ tr _ _ _ h; exact h
    | cons d rest ih =>
        intro prevB i tr hbw hlw hsum htr
        have hi : i < w.length := by simp at hsum; omega
        have hdelP : P (ballotDelete w i) :=
          ⟨((lemma7_two_row_deletion_impl w hbw).2 i hi).1,
           by have := length_ballotDelete w i hi; omega⟩
        cases d with
        | B =>
            simp only [insertDelsOfWordAux]
            apply ih true (i + 1) _ hbw hlw (by simp at hsum; omega)
            cases prevB with
            | true => exact htr
            | false => exact allLeavesSatisfy_insert (ballotDelete w i) [] tr htr (by simpa using hdelP)
        | T =>
            simp only [insertDelsOfWordAux]
            apply ih false (i + 1) _ hbw hlw (by simp at hsum; omega)
            cases prevB with
            | false => exact htr
            | true => exact allLeavesSatisfy_insert (ballotDelete w i) [] tr htr (by simpa using hdelP)
  have hfold : ∀ (ws : List (List RowDir)) (tr : LTrie),
      (∀ w ∈ ws, IsBallot w ∧ w.length = n + 1) →
      AllLeavesSatisfy P [] tr →
      AllLeavesSatisfy P [] (ws.foldl (fun t w => insertDelsOfWordAux w true 0 w t) tr) := by
    intro ws; induction ws with
    | nil => intro _ _ h; exact h
    | cons w rest ih =>
        intro tr hws htr
        have hw := hws w (List.mem_cons_self ..)
        exact ih _ (fun x hx => hws x (List.mem_cons_of_mem _ hx))
          (hins w w true 0 tr hw.1 hw.2 (by simp) htr)
  exact allLeavesSatisfy_trieWords (collectDelsTrie words) [] (hfold words .empty hall trivial)

/-- Core bitmask specification of `buildSparseOverDense n₀ d r words`. -/
theorem buildSparseOverDense_testBit_iff (n₀ d r : Nat) :
    ∀ (words : List (List RowDir)),
      (∀ w ∈ words, IsBallot w ∧ w.length = n₀ + d + r) →
      ∀ w ∈ words, ∀ j : Nat,
        (((buildSparseOverDense n₀ d r words).get w).testBit j = true ↔
         ∃ u, IsBallot u ∧ u.length = n₀ ∧ (buildBase n₀ 0 0 0).1.get u = 1 <<< j ∧
           IsWordKMinor (d + r) w u) := by
  induction r with
  | zero =>
      intro words hall w hw j
      rcases hall w hw with ⟨hbw, hlw⟩
      simp only [buildSparseOverDense, Nat.add_zero] at hlw ⊢
      exact buildLayer_testBit_iff n₀ d w j hbw hlw
  | succ r' ih =>
      intro words hall w hw j
      rcases hall w hw with ⟨hbw, hlw⟩
      simp only [buildSparseOverDense]
      rw [buildSparseNext_get _ words (fun x hx => (hall x hx).2) hw, testBit_unionWord _ w j hbw]
      have hprev_valid : ∀ x ∈ collectDelsWords words, IsBallot x ∧ x.length = n₀ + d + r' :=
        collectDelsWords_valid (n := n₀ + d + r') (fun x hx => ⟨(hall x hx).1, by have := (hall x hx).2; omega⟩)
      have hih := ih (collectDelsWords words) hprev_valid
      rw [show d + (r' + 1) = (d + r') + 1 by omega]
      constructor
      · rintro ⟨i, hi, hbit⟩
        have hdel_mem : ballotDelete w i ∈ collectDelsWords words :=
          mem_collectDelsWords (n := n₀ + d + r') (fun x hx => ⟨(hall x hx).1, by have := (hall x hx).2; omega⟩) hw hi
        rcases (hih (ballotDelete w i) hdel_mem j).mp hbit with ⟨u, hbu, hlu, hgu, hkm⟩
        exact ⟨u, hbu, hlu, hgu, IsWordKMinor.succ i hi hkm⟩
      · rintro ⟨u, hbu, hlu, hgu, hkm⟩
        cases hkm with
        | succ i hi hrest =>
            have hdel_mem : ballotDelete w i ∈ collectDelsWords words :=
              mem_collectDelsWords (n := n₀ + d + r') (fun x hx => ⟨(hall x hx).1, by have := (hall x hx).2; omega⟩) hw hi
            exact ⟨i, hi, (hih (ballotDelete w i) hdel_mem j).mpr ⟨u, hbu, hlu, hgu, hrest⟩⟩

/-- Refine a `TwoRowCover (d + r) (n₀ + d + r) C` using automatic sparse `LTrie` evaluation
above dense `buildLayer n₀ d`. -/
def sparseTwoRowSorted (n₀ d r : Nat) (C : List (List (List RowDir))) :
    List (Nat × List RowDir) :=
  let words := C.flatten
  let tr := buildSparseOverDense n₀ d r words
  sortWordKeyed (words.map fun w => (tr.get w, w))

def sparseTwoRowClasses (n₀ d r : Nat) (C : List (List (List RowDir))) :
    List (List (List RowDir)) :=
  groupWordRuns (sparseTwoRowSorted n₀ d r C)

def allValidBallotWords (n : Nat) (C : List (List (List RowDir))) : Bool :=
  C.all fun cls => cls.all fun w => isBallotFromBool 0 0 w && decide (w.length = n)

theorem twoRowCover_sparseRefine (n₀ d r : Nat) {C : List (List (List RowDir))}
    (hC : TwoRowCover (d + r) (n₀ + d + r) C)
    (hvalid : allValidBallotWords (n₀ + d + r) C = true)
    (hsorted : isSortedWordKeyed (sparseTwoRowSorted n₀ d r C) = true) :
    TwoRowCover (d + r) (n₀ + d + r) (sparseTwoRowClasses n₀ d r C) := by
  have hall : ∀ w ∈ C.flatten, IsBallot w ∧ w.length = n₀ + d + r := by
    intro w hw
    rcases List.mem_flatten.mp hw with ⟨cls, hcls, hwc⟩
    simp only [allValidBallotWords, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    have hv := hvalid cls hcls w hwc
    exact ⟨isBallotFrom_of_bool 0 0 w hv.1, hv.2⟩
  intro w₁ w₂ hb1 hb2 hl1 hl2 hne heq
  rcases hC w₁ w₂ hb1 hb2 hl1 hl2 hne heq with ⟨cls, hcls, hm1c, hm2c⟩
  have hm1f : w₁ ∈ C.flatten := List.mem_flatten.mpr ⟨cls, hcls, hm1c⟩
  have hm2f : w₂ ∈ C.flatten := List.mem_flatten.mpr ⟨cls, hcls, hm2c⟩
  let tr := buildSparseOverDense n₀ d r C.flatten
  have hget_eq : tr.get w₁ = tr.get w₂ := by
    have hw := wordMinor_iff_of_equalMinorSets hb1 hb2 heq
    apply Nat.eq_of_testBit_eq
    intro j
    have b1 := buildSparseOverDense_testBit_iff n₀ d r C.flatten hall w₁ hm1f j
    have b2 := buildSparseOverDense_testBit_iff n₀ d r C.flatten hall w₂ hm2f j
    cases h1j : (tr.get w₁).testBit j <;> cases h2j : (tr.get w₂).testBit j
    · rfl
    · rcases b2.mp h2j with ⟨u, hbu, hlu, hgu, hkm⟩
      have := b1.mpr ⟨u, hbu, hlu, hgu, (hw u).mpr hkm⟩; rw [h1j] at this; cases this
    · rcases b1.mp h1j with ⟨u, hbu, hlu, hgu, hkm⟩
      have := b2.mpr ⟨u, hbu, hlu, hgu, (hw u).mp hkm⟩; rw [h2j] at this; cases this
    · rfl
  let key := tr.get w₁
  have hm1 : (key, w₁) ∈ sparseTwoRowSorted n₀ d r C := by
    unfold sparseTwoRowSorted; rw [mem_sortWordKeyed, List.mem_map]
    exact ⟨w₁, hm1f, rfl⟩
  have hm2 : (key, w₂) ∈ sparseTwoRowSorted n₀ d r C := by
    unfold sparseTwoRowSorted; rw [mem_sortWordKeyed, List.mem_map]
    exact ⟨w₂, hm2f, by dsimp only [tr, key]; rw [hget_eq]⟩
  unfold sparseTwoRowClasses
  cases hxs : sparseTwoRowSorted n₀ d r C with
  | nil => rw [hxs] at hm1; cases hm1
  | cons p rest =>
      rcases p with ⟨k0, w0⟩
      rw [hxs] at hsorted hm1 hm2
      have hs' : isSortedWordKeyed ((k0, []) :: rest) = true := by
        cases rest with
        | nil => rfl
        | cons q qs =>
            simp only [isSortedWordKeyed, Bool.and_eq_true, decide_eq_true_eq] at hsorted ⊢
            exact hsorted
      simp only [groupWordRuns]
      apply groupWordRunsAux_cover rest k0 [w0] hs' hne
      · rcases List.mem_cons.mp hm1 with heq1 | hr1
        · injection heq1 with hk hw; subst hk; subst hw; exact Or.inl ⟨rfl, List.mem_cons_self ..⟩
        · exact Or.inr hr1
      · rcases List.mem_cons.mp hm2 with heq2 | hr2
        · injection heq2 with hk hw; subst hk; subst hw; exact Or.inl ⟨rfl, List.mem_cons_self ..⟩
        · exact Or.inr hr2

/-- Direct `TwoRowCover` transitivity via `C_1 = C_2` (enables sharding across independent modules!). -/
theorem twoRowCover_eq {k n : Nat} {C₁ C₂ : List (List (List RowDir))}
    (h : TwoRowCover k n C₁) (heq : C₁ = C₂) : TwoRowCover k n C₂ :=
  heq ▸ h

/-- Single-evaluation check for dense `LTrie`: builds `buildLayer n₀ k` ONCE, checks sort order
AND equality with concrete literal cover `C_out`. -/
def checkDenseTwoRowCover (n₀ k : Nat) (C_out : List (List (List RowDir))) : Bool :=
  let sorted := denseTwoRowSorted n₀ k
  isSortedWordKeyed sorted && decide (groupWordRuns sorted = C_out)

theorem twoRowCover_of_checkDense (n₀ k : Nat) (C_out : List (List (List RowDir)))
    (hok : checkDenseTwoRowCover n₀ k C_out = true) :
    TwoRowCover k (n₀ + k) C_out := by
  simp only [checkDenseTwoRowCover, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hcov := twoRowCover_of_denseLTrie n₀ k hok.1
  unfold denseTwoRowClasses at hcov
  rwa [hok.2] at hcov

/-- Single-evaluation check for sparse-over-dense `LTrie` refinement: builds `buildSparseOverDense`
ONCE, checks ballot validity, sort order, AND equality with concrete literal cover `C_out`. -/
def checkSparseRefineTwoRow (n₀ d r : Nat) (C C_out : List (List (List RowDir))) : Bool :=
  let sorted := sparseTwoRowSorted n₀ d r C
  allValidBallotWords (n₀ + d + r) C &&
  isSortedWordKeyed sorted &&
  decide (groupWordRuns sorted = C_out)

theorem twoRowCover_of_checkSparseRefine (n₀ d r : Nat) {C C_out : List (List (List RowDir))}
    (hC : TwoRowCover (d + r) (n₀ + d + r) C)
    (hok : checkSparseRefineTwoRow n₀ d r C C_out = true) :
    TwoRowCover (d + r) (n₀ + d + r) C_out := by
  simp only [checkSparseRefineTwoRow, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hcov := twoRowCover_sparseRefine n₀ d r hC hok.1.1 hok.1.2
  unfold sparseTwoRowClasses at hcov
  rwa [hok.2] at hcov

end SytHookConjectureRefutation.MaxLean
