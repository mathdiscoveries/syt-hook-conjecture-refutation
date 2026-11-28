/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache-2.0 license.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.MaxLeanTopEngine

/-!
# General Pure-Kernel SYT Engine: Complete Enumeration, Lifting, 2-Sided Pruning, `MinorDT`, and Reductions

Pure core Lean 4 (zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only):
* `allSYT` & `mem_allSYT_of_isSYT`: complete enumeration of `YT(n)`;
* `CollidingCover` & `collidingCover_lift`: size-by-size colliding-class invariant and lifting
  via Lemma 5 (`lemma5_step_and_lifting_impl`);
* `subdiagramsOfSize`: canonical `D_k(shape T)` partitioning via Lemma 3 (`lemma3_minor_shapes_impl`);
* `canReachCellBound` & `noKMinorPruned`: 2-sided cell-bound + `rem = 1` rectangle-restricted
  non-reachability checker proved unconditionally sound against `IsKMinor`;
* `MinorDT` & `collidingCover_of_minorDT`: certified decision-tree class refiner;
* `minorCount_pos_iff_isKMinor` & `equalMinorSets_of_equalMinorMultisets`: multiset-to-set bridge;
* Exact threshold reductions `k3_threshold_of_base`, `k4_threshold_of_base`,
  `k5_threshold_of_base`, `k6_threshold_of_base`.
-/

@[expose] public section

namespace SytHookConjectureRefutation.MaxLean

open SytHookConjectureRefutation

/-! ### 1. Complete Enumeration of `YT(n)` -/

theorem eq_nil_of_isSYT_zero' {T : Tableau} (hT : IsSYT 0 T) : T = [] := by
  have htc := isSYT_totalCells hT
  cases T with
  | nil => rfl
  | cons row rest =>
      exfalso
      have hY := hT.1
      have hpos : 1 ≤ row.length := by
        cases rest with
        | nil => simpa [shape, IsYoungDiagram] using hY
        | cons _ _ => simp only [shape, List.map_cons, IsYoungDiagram] at hY; exact hY.1
      simp only [totalCells, shape, List.map_cons, diagramSize] at htc
      omega

/-- All 1-cell extensions of `T` by entry `n` at valid addable rows of `shape T`. -/
def extendSYT (n : Nat) (T : Tableau) : List Tableau :=
  (addableCells (shape T)).map fun rc => addCellToRow T rc.1 n

/-- Complete enumeration of `YT(n)`. -/
def allSYT : Nat → List Tableau
  | 0 => [[]]
  | n + 1 => (allSYT n).flatMap (extendSYT (n + 1))

theorem mem_extendSYT_of_isSYT {n' : Nat} {T : Tableau} (hT : IsSYT (n' + 1) T) :
    T ∈ extendSYT (n' + 1) (removeMax (n' + 1) T) := by
  rcases hT.2.2.1 (n' + 1) (by omega) (Nat.le_refl _) with ⟨r, c, hget, _⟩
  rcases eq_addCellToRow_removeMax hT hget with ⟨hadd, hEq⟩
  simp only [extendSYT, List.mem_map]
  exact ⟨(r, c), mem_addableCells_of_isAddableCell hadd, hEq.symm⟩

theorem mem_allSYT_of_isSYT : ∀ (n : Nat) (T : Tableau), IsSYT n T → T ∈ allSYT n
  | 0, T, hT => by rw [eq_nil_of_isSYT_zero' hT]; exact List.mem_singleton.mpr rfl
  | n' + 1, T, hT => by
      simp only [allSYT, List.mem_flatMap]
      exact ⟨removeMax (n' + 1) T, mem_allSYT_of_isSYT n' _ (removeMax_isSYT hT),
             mem_extendSYT_of_isSYT hT⟩

/-! ### 2. `CollidingCover` Invariant and Size-by-Size Lifting -/

/-- `CollidingCover k n C`: every colliding pair of distinct `SYT n` with equal `M_k`
lies inside a single class `cls ∈ C`. -/
def CollidingCover (k n : Nat) (C : List (List Tableau)) : Prop :=
  ∀ T₁ T₂ : Tableau, IsSYT n T₁ → IsSYT n T₂ → T₁ ≠ T₂ → EqualMinorSets k T₁ T₂ →
    ∃ cls ∈ C, T₁ ∈ cls ∧ T₂ ∈ cls

/-- Universal ambiguous-triple separation predicate at `(k, n' + 1)`. -/
def AllTriplesSeparated (k n' : Nat) : Prop :=
  ∀ mu r₁ c₁ r₂ c₂ S,
    IsAmbiguousTriple k (n' + 1) mu r₁ c₁ r₂ c₂ →
    IsSYT n' S → shape S = mu →
    ¬ EqualMinorSets k (addCellToRow S r₁ (n' + 1)) (addCellToRow S r₂ (n' + 1))

theorem injectiveMinorSet_of_empty_cover {k n : Nat} (h : CollidingCover k n []) :
    InjectiveMinorSet k n := by
  intro T₁ T₂ h1 h2 heq
  by_cases hEq : T₁ = T₂
  · exact hEq
  · rcases h T₁ T₂ h1 h2 hEq heq with ⟨_, hmem, _, _⟩
    cases hmem

theorem collidingCover_allSYT (k n : Nat) : CollidingCover k n [allSYT n] := by
  intro T₁ T₂ h1 h2 _ _
  exact ⟨allSYT n, List.mem_singleton.mpr rfl,
    mem_allSYT_of_isSYT n T₁ h1, mem_allSYT_of_isSYT n T₂ h2⟩

theorem collidingCover_dropSingletons {k n : Nat} {C : List (List Tableau)}
    (h : CollidingCover k n C) :
    CollidingCover k n (C.filter fun cls => decide (2 ≤ cls.length)) := by
  intro T₁ T₂ h1 h2 hne heq
  rcases h T₁ T₂ h1 h2 hne heq with ⟨cls, hcls, ht1, ht2⟩
  refine ⟨cls, List.mem_filter.mpr ⟨hcls, decide_eq_true ?_⟩, ht1, ht2⟩
  cases cls with
  | nil => cases ht1
  | cons a rest =>
      cases rest with
      | nil =>
          simp only [List.mem_singleton] at ht1 ht2
          exact absurd (ht1.trans ht2.symm) hne
      | cons _ _ => simp

theorem collidingCover_refine {k n : Nat} {C : List (List Tableau)}
    (h : CollidingCover k n C) (f : List Tableau → List (List Tableau))
    (hf : ∀ cls ∈ C, ∀ T₁ T₂, IsSYT n T₁ → IsSYT n T₂ → T₁ ≠ T₂ → EqualMinorSets k T₁ T₂ →
      T₁ ∈ cls → T₂ ∈ cls → ∃ sub ∈ f cls, T₁ ∈ sub ∧ T₂ ∈ sub) :
    CollidingCover k n (C.flatMap f) := by
  intro T₁ T₂ h1 h2 hne heq
  rcases h T₁ T₂ h1 h2 hne heq with ⟨cls, hcls, ht1, ht2⟩
  rcases hf cls hcls T₁ T₂ h1 h2 hne heq ht1 ht2 with ⟨sub, hsub, hs1, hs2⟩
  exact ⟨sub, List.mem_flatMap.mpr ⟨cls, hcls, hsub⟩, hs1, hs2⟩

theorem collidingCover_of_subset {k n : Nat} {C C' : List (List Tableau)}
    (h : CollidingCover k n C)
    (hsub : ∀ cls ∈ C, ∃ cls' ∈ C', ∀ T ∈ cls, T ∈ cls') :
    CollidingCover k n C' := by
  intro T₁ T₂ h1 h2 hne heq
  rcases h T₁ T₂ h1 h2 hne heq with ⟨cls, hcls, ht1, ht2⟩
  rcases hsub cls hcls with ⟨cls', hcls', hin⟩
  exact ⟨cls', hcls', hin T₁ ht1, hin T₂ ht2⟩

/-- Lift a colliding cover from size `n'` to size `n' + 1` given separation of all
ambiguous triples at `(k, n' + 1)`. -/
theorem collidingCover_lift {k n' : Nat} {C : List (List Tableau)}
    (hk : 1 ≤ k) (hkn : k + 1 ≤ n')
    (hprev : CollidingCover k n' C)
    (htriples : AllTriplesSeparated k n') :
    CollidingCover k (n' + 1) (C.map fun cls => cls.flatMap (extendSYT (n' + 1))) := by
  intro T₁ T₂ h1 h2 hne heq
  have hdich := lemma5_step_and_lifting_impl.1 k n' T₁ T₂ hk hkn h1 h2 hne heq
  rcases hdich.2 with hrm_ne | ⟨r₁, c₁, r₂, c₂, hS, hmax1, hmax2, hamb⟩
  · rcases hprev (removeMax (n' + 1) T₁) (removeMax (n' + 1) T₂)
      (removeMax_isSYT h1) (removeMax_isSYT h2) hrm_ne hdich.1 with ⟨cls, hcls, hm1, hm2⟩
    refine ⟨cls.flatMap (extendSYT (n' + 1)), List.mem_map.mpr ⟨cls, hcls, rfl⟩, ?_, ?_⟩
    · exact List.mem_flatMap.mpr ⟨removeMax (n' + 1) T₁, hm1, mem_extendSYT_of_isSYT h1⟩
    · exact List.mem_flatMap.mpr ⟨removeMax (n' + 1) T₂, hm2, mem_extendSYT_of_isSYT h2⟩
  · exfalso
    have he1 := (eq_addCellToRow_removeMax h1 hmax1).2
    have he2 := (eq_addCellToRow_removeMax h2 hmax2).2
    rw [← hS] at he2
    have hsep := htriples (shape (removeMax (n' + 1) T₁)) r₁ c₁ r₂ c₂ (removeMax (n' + 1) T₁)
      hamb (removeMax_isSYT h1) rfl
    rw [← he1, ← he2] at hsep
    exact hsep heq

/-! ### 3. Free `D_k(shape T)` Partitioning (Lemma 3) -/

/-- Structurally recursive canonical enumerator of all subdiagrams `nu ⊆ lam` of size `m`
with `nu[0] ≤ maxPart`. -/
def subdiagsAux : Nat → Nat → List Nat → Nat → List (List Nat)
  | _, _, _, 0 => [[]]
  | 0, _, _, _ + 1 => []
  | _, _, [], _ + 1 => []
  | fuel + 1, maxPart, a :: rest, m + 1 =>
      (rangeDown (min maxPart (min a (m + 1)))).flatMap fun p =>
        (subdiagsAux fuel p rest (m + 1 - p)).map (p :: ·)

/-- Exact canonical list `D_k(lam)` when `m = diagramSize lam - k`. -/
def subdiagramsOfSize (m : Nat) (lam : List Nat) : List (List Nat) :=
  subdiagsAux m m lam m

theorem mem_subdiagsAux_iff :
    ∀ (fuel m maxPart : Nat) (lam nu : List Nat),
      m ≤ fuel →
      (nu ∈ subdiagsAux fuel maxPart lam m ↔
       IsYoungDiagram nu ∧ diagramSize nu = m ∧
         (∀ r, shapeRowLen nu r ≤ shapeRowLen lam r) ∧
         shapeRowLen nu 0 ≤ maxPart) := by
  intro fuel
  induction fuel with
  | zero =>
      intro m maxPart lam nu hmf
      have hm0 : m = 0 := by omega
      subst hm0
      simp only [subdiagsAux, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨trivial, rfl, fun _ => Nat.zero_le _, Nat.zero_le _⟩
      · rintro ⟨hyd, hsz, _, _⟩
        cases nu with
        | nil => rfl
        | cons a rest =>
            have hpos : 1 ≤ a := by
              cases rest with | nil => exact hyd | cons _ _ => exact hyd.1
            simp [diagramSize] at hsz; omega
  | succ fuel' ih =>
      intro m maxPart lam nu hmf
      cases m with
      | zero =>
          simp only [subdiagsAux, List.mem_singleton]
          constructor
          · rintro rfl; exact ⟨trivial, rfl, fun _ => Nat.zero_le _, Nat.zero_le _⟩
          · rintro ⟨hyd, hsz, _, _⟩
            cases nu with
            | nil => rfl
            | cons a rest =>
                have hpos : 1 ≤ a := by
                  cases rest with | nil => exact hyd | cons _ _ => exact hyd.1
                simp [diagramSize] at hsz; omega
      | succ m' =>
          cases lam with
          | nil =>
              simp only [subdiagsAux, List.not_mem_nil, false_iff]
              rintro ⟨hyd, hsz, hle, _⟩
              cases nu with
              | nil => simp [diagramSize] at hsz
              | cons a rest =>
                  have hpos : 1 ≤ a := by
                    cases rest with | nil => exact hyd | cons _ _ => exact hyd.1
                  have h0 := hle 0; simp [shapeRowLen] at h0; omega
          | cons a rest =>
              simp only [subdiagsAux, List.mem_flatMap, List.mem_map, mem_rangeDown_iff]
              constructor
              · rintro ⟨p, ⟨hp1, hphi⟩, nu', hnu', rfl⟩
                rcases (ih (m' + 1 - p) p rest nu' (by omega)).mp hnu' with
                  ⟨hyd', hsz', hle', h0'⟩
                refine ⟨?_, ?_, ?_, ?_⟩
                · cases nu' with
                  | nil => exact hp1
                  | cons b bs => exact ⟨hp1, by simpa [shapeRowLen] using h0', hyd'⟩
                · simp [diagramSize]; omega
                · intro r; cases r with
                  | zero => simp [shapeRowLen]; omega
                  | succ r' => exact hle' r'
                · simp [shapeRowLen]; omega
              · rintro ⟨hyd, hsz, hle, h0⟩
                cases nu with
                | nil => simp [diagramSize] at hsz
                | cons p nu' =>
                    have hp1 : 1 ≤ p := by
                      cases nu' with | nil => exact hyd | cons _ _ => exact hyd.1
                    have hpa : p ≤ a := by simpa [shapeRowLen] using hle 0
                    have hpm : p ≤ m' + 1 := by simp [diagramSize] at hsz; omega
                    have hpmp : p ≤ maxPart := by simpa [shapeRowLen] using h0
                    have hyd' : IsYoungDiagram nu' := by
                      cases nu' with | nil => trivial | cons _ _ => exact hyd.2.2
                    have h0' : shapeRowLen nu' 0 ≤ p := by
                      cases nu' with
                      | nil => simp [shapeRowLen]
                      | cons b _ => simpa [shapeRowLen] using hyd.2.1
                    refine ⟨p, ⟨hp1, by omega⟩, nu', ?_, rfl⟩
                    exact (ih (m' + 1 - p) p rest nu' (by omega)).mpr
                      ⟨hyd', by simp [diagramSize] at hsz; omega, fun r => hle (r + 1), h0'⟩

theorem subdiagsAux_eq_of_mem_iff :
    ∀ (fuel m mp₁ mp₂ : Nat) (lam₁ lam₂ : List Nat),
      m ≤ fuel →
      (∀ nu, nu ∈ subdiagsAux fuel mp₁ lam₁ m ↔ nu ∈ subdiagsAux fuel mp₂ lam₂ m) →
      subdiagsAux fuel mp₁ lam₁ m = subdiagsAux fuel mp₂ lam₂ m := by
  intro fuel
  induction fuel with
  | zero =>
      intro m mp₁ mp₂ lam₁ lam₂ hmf _
      have hm0 : m = 0 := by omega
      subst hm0; rfl
  | succ fuel' ih =>
      intro m mp₁ mp₂ lam₁ lam₂ hmf hiff
      cases m with
      | zero => rfl
      | succ m' =>
          have hflat_nil : ∀ hi (f : Nat → List (List Nat)),
              (∀ nu, nu ∉ (rangeDown hi).flatMap f) → (rangeDown hi).flatMap f = [] := by
            intro hi f hempty
            induction hi with
            | zero => rfl
            | succ h' ihh =>
                simp only [rangeDown, List.flatMap_cons]
                have h1 : f (h' + 1) = [] := by
                  cases hf : f (h' + 1) with
                  | nil => rfl
                  | cons x _ =>
                      exfalso; apply hempty x
                      rw [rangeDown, List.flatMap_cons, hf]; exact List.mem_cons_self ..
                rw [h1, List.nil_append]
                exact ihh (fun nu hm => hempty nu (by
                  rw [rangeDown, List.flatMap_cons]; exact List.mem_append_right _ hm))
          cases lam₁ with
          | nil =>
              cases lam₂ with
              | nil => rfl
              | cons a₂ rest₂ =>
                  simp only [subdiagsAux] at hiff ⊢
                  exact (hflat_nil _ _ (fun nu hm => by have := (hiff nu).mpr hm; simp at this)).symm
          | cons a₁ rest₁ =>
              cases lam₂ with
              | nil =>
                  simp only [subdiagsAux] at hiff ⊢
                  exact hflat_nil _ _ (fun nu hm => by have := (hiff nu).mp hm; simp at this)
              | cons a₂ rest₂ =>
                  let f₁ : Nat → List (List Nat) := fun p =>
                    (subdiagsAux fuel' p rest₁ (m' + 1 - p)).map (p :: ·)
                  let f₂ : Nat → List (List Nat) := fun p =>
                    (subdiagsAux fuel' p rest₂ (m' + 1 - p)).map (p :: ·)
                  let hi₁ := min mp₁ (min a₁ (m' + 1))
                  let hi₂ := min mp₂ (min a₂ (m' + 1))
                  have hmatch : ∀ p, 1 ≤ p →
                      (if p ≤ hi₁ then f₁ p else []) = (if p ≤ hi₂ then f₂ p else []) := by
                    intro p hp1
                    by_cases h1 : p ≤ hi₁ <;> by_cases h2 : p ≤ hi₂
                    · simp only [h1, h2, ↓reduceIte, f₁, f₂]
                      congr 1
                      apply ih (m' + 1 - p) p p rest₁ rest₂ (by omega)
                      intro nu'
                      have hmem := hiff (p :: nu')
                      simp only [subdiagsAux, List.mem_flatMap, List.mem_map, mem_rangeDown_iff] at hmem
                      constructor
                      · intro hnu'
                        rcases hmem.mp ⟨p, ⟨hp1, h1⟩, nu', hnu', rfl⟩ with ⟨q, _, nu'', hnu'', heq⟩
                        injection heq with hpq hrest; subst hpq; subst hrest; exact hnu''
                      · intro hnu'
                        rcases hmem.mpr ⟨p, ⟨hp1, h2⟩, nu', hnu', rfl⟩ with ⟨q, _, nu'', hnu'', heq⟩
                        injection heq with hpq hrest; subst hpq; subst hrest; exact hnu''
                    · simp only [h1, h2, ↓reduceIte, f₁]
                      cases hsub : subdiagsAux fuel' p rest₁ (m' + 1 - p) with
                      | nil => rfl
                      | cons nu' _ =>
                          exfalso
                          have hmem : p :: nu' ∈ subdiagsAux (fuel' + 1) mp₁ (a₁ :: rest₁) (m' + 1) := by
                            simp only [subdiagsAux, List.mem_flatMap, List.mem_map, mem_rangeDown_iff]
                            exact ⟨p, ⟨hp1, h1⟩, nu', by rw [hsub]; exact List.mem_cons_self .., rfl⟩
                          have hm2 := (hiff (p :: nu')).mp hmem
                          simp only [subdiagsAux, List.mem_flatMap, List.mem_map, mem_rangeDown_iff] at hm2
                          rcases hm2 with ⟨q, ⟨_, hq⟩, _, _, heq⟩
                          injection heq with hpq; subst hpq; exact h2 hq
                    · simp only [h1, h2, ↓reduceIte, f₂]
                      cases hsub : subdiagsAux fuel' p rest₂ (m' + 1 - p) with
                      | nil => rfl
                      | cons nu' _ =>
                          exfalso
                          have hmem : p :: nu' ∈ subdiagsAux (fuel' + 1) mp₂ (a₂ :: rest₂) (m' + 1) := by
                            simp only [subdiagsAux, List.mem_flatMap, List.mem_map, mem_rangeDown_iff]
                            exact ⟨p, ⟨hp1, h2⟩, nu', by rw [hsub]; exact List.mem_cons_self .., rfl⟩
                          have hm1 := (hiff (p :: nu')).mpr hmem
                          simp only [subdiagsAux, List.mem_flatMap, List.mem_map, mem_rangeDown_iff] at hm1
                          rcases hm1 with ⟨q, ⟨_, hq⟩, _, _, heq⟩
                          injection heq with hpq; subst hpq; exact h1 hq
                    · simp [h1, h2]
                  have hpad : ∀ (N hi : Nat) (f : Nat → List (List Nat)), hi ≤ N →
                      (rangeDown hi).flatMap f =
                      (rangeDown N).flatMap (fun p => if p ≤ hi then f p else []) := by
                    intro N; induction N with
                    | zero =>
                        intro hi f hle
                        have h0 : hi = 0 := by omega
                        subst h0; rfl
                    | succ N' ihN =>
                        intro hi f hle
                        by_cases hhi : hi = N' + 1
                        · subst hhi
                          simp only [rangeDown, List.flatMap_cons, Nat.le_refl, ↓reduceIte]
                          congr 1
                          rw [ihN N' f (Nat.le_refl _)]
                          suffices ∀ k (g₁ g₂ : Nat → List (List Nat)),
                              (∀ p, p ≤ k → g₁ p = g₂ p) →
                              (rangeDown k).flatMap g₁ = (rangeDown k).flatMap g₂ by
                            exact this N' _ _ (fun p hp => by simp [hp, show p ≤ N' + 1 by omega])
                          intro k g₁ g₂ hcg
                          induction k with
                          | zero => rfl
                          | succ k' ihk =>
                              simp only [rangeDown, List.flatMap_cons, hcg (k' + 1) (Nat.le_refl _),
                                ihk (fun p hp => hcg p (by omega))]
                        · simp only [rangeDown, List.flatMap_cons, show ¬ (N' + 1 ≤ hi) by omega,
                            ↓reduceIte, List.nil_append]
                          exact ihN hi f (by omega)
                  change (rangeDown hi₁).flatMap f₁ = (rangeDown hi₂).flatMap f₂
                  rw [hpad (m' + 1) hi₁ f₁ (by omega), hpad (m' + 1) hi₂ f₂ (by omega)]
                  suffices ∀ k (g₁ g₂ : Nat → List (List Nat)),
                      (∀ p, 1 ≤ p → p ≤ k → g₁ p = g₂ p) →
                      (rangeDown k).flatMap g₁ = (rangeDown k).flatMap g₂ by
                    exact this (m' + 1) _ _ (fun p hp1 _ => hmatch p hp1)
                  intro k g₁ g₂ hcg
                  induction k with
                  | zero => rfl
                  | succ k' ihk =>
                      simp only [rangeDown, List.flatMap_cons,
                        hcg (k' + 1) (by omega) (Nat.le_refl _),
                        ihk (fun p hp1 hpk => hcg p hp1 (by omega))]

theorem subdiagramsOfSize_eq_of_equalMinorSets {k n : Nat} {T₁ T₂ : Tableau}
    (hkn : k < n) (h1 : IsSYT n T₁) (h2 : IsSYT n T₂)
    (heq : EqualMinorSets k T₁ T₂) :
    subdiagramsOfSize (n - k) (shape T₁) = subdiagramsOfSize (n - k) (shape T₂) := by
  have htc1 : diagramSize (shape T₁) = n := isSYT_totalCells h1
  have htc2 : diagramSize (shape T₂) = n := isSYT_totalCells h2
  apply subdiagsAux_eq_of_mem_iff (n - k) (n - k) (n - k) (n - k) _ _ (Nat.le_refl _)
  intro nu
  rw [mem_subdiagsAux_iff _ _ _ _ _ (Nat.le_refl _), mem_subdiagsAux_iff _ _ _ _ _ (Nat.le_refl _)]
  have hin1 : InDiagramsAfterK k (shape T₁) nu ↔
      IsYoungDiagram nu ∧ diagramSize nu = n - k ∧
        (∀ r, shapeRowLen nu r ≤ shapeRowLen (shape T₁) r) ∧ shapeRowLen nu 0 ≤ n - k := by
    constructor
    · rintro ⟨⟨hyd, _, hle⟩, hsz⟩
      exact ⟨hyd, by omega, hle, by have := diagramSize_ge_row nu 0; omega⟩
    · rintro ⟨hyd, hsz, hle, _⟩
      exact ⟨⟨hyd, h1.1, hle⟩, by omega⟩
  have hin2 : InDiagramsAfterK k (shape T₂) nu ↔
      IsYoungDiagram nu ∧ diagramSize nu = n - k ∧
        (∀ r, shapeRowLen nu r ≤ shapeRowLen (shape T₂) r) ∧ shapeRowLen nu 0 ≤ n - k := by
    constructor
    · rintro ⟨⟨hyd, _, hle⟩, hsz⟩
      exact ⟨hyd, by omega, hle, by have := diagramSize_ge_row nu 0; omega⟩
    · rintro ⟨hyd, hsz, hle, _⟩
      exact ⟨⟨hyd, h2.1, hle⟩, by omega⟩
  rw [← hin1, ← hin2, ← lemma3_minor_shapes_impl k n T₁ hkn h1 nu,
      ← lemma3_minor_shapes_impl k n T₂ hkn h2 nu]
  exact ⟨fun ⟨U, hU, hs⟩ => ⟨U, (heq U).mp hU, hs⟩,
         fun ⟨U, hU, hs⟩ => ⟨U, (heq U).mpr hU, hs⟩⟩

/-- Bucket-group a list of tableaux by a computable key `f : Tableau → α`. -/
def insertBucket {α : Type} [BEq α] (key : α) (T : Tableau) :
    List (α × List Tableau) → List (α × List Tableau)
  | [] => [(key, [T])]
  | (k, ts) :: rest =>
      if k == key then (k, T :: ts) :: rest
      else (k, ts) :: insertBucket key T rest

def groupByKey {α : Type} [BEq α] (f : Tableau → α) :
    List Tableau → List (α × List Tableau)
  | [] => []
  | T :: ts => insertBucket (f T) T (groupByKey f ts)

def NoDupKeys {α : Type} : List (α × List Tableau) → Prop
  | [] => True
  | (k, _) :: rest => (∀ b ∈ rest, b.1 ≠ k) ∧ NoDupKeys rest

theorem insertBucket_props {α : Type} [BEq α] [LawfulBEq α] (key : α) (T : Tableau)
    (bs : List (α × List Tableau)) (hnd : NoDupKeys bs) :
    NoDupKeys (insertBucket key T bs) ∧
    (∃ b ∈ insertBucket key T bs, b.1 = key ∧ T ∈ b.2) ∧
    (∀ b ∈ bs, ∀ x ∈ b.2, ∃ b' ∈ insertBucket key T bs, b'.1 = b.1 ∧ x ∈ b'.2) ∧
    (∀ b ∈ insertBucket key T bs, b.1 = key ∨ ∃ b0 ∈ bs, b0.1 = b.1) := by
  induction bs with
  | nil =>
      refine ⟨⟨fun _ h => (by cases h), trivial⟩,
              ⟨(key, [T]), List.mem_cons_self .., rfl, List.mem_cons_self ..⟩,
              fun _ h => (by cases h),
              fun b hb => by simp only [insertBucket, List.mem_singleton] at hb; subst hb; exact Or.inl rfl⟩
  | cons p rest ih =>
      rcases p with ⟨k0, xs⟩
      rcases hnd with ⟨hk0, hnd_rest⟩
      rcases ih hnd_rest with ⟨hnd', hex, hpres, hkeys⟩
      simp only [insertBucket]
      by_cases heq : k0 = key
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte]
        refine ⟨⟨hk0, hnd_rest⟩,
                ⟨(k0, T :: xs), List.mem_cons_self .., rfl, List.mem_cons_self ..⟩, ?_, ?_⟩
        · intro b hb x hx
          rcases List.mem_cons.mp hb with rfl | hrest
          · exact ⟨(k0, T :: xs), List.mem_cons_self .., rfl, List.mem_cons_of_mem _ hx⟩
          · exact ⟨b, List.mem_cons_of_mem _ hrest, rfl, hx⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hrest
          · exact Or.inl rfl
          · exact Or.inr ⟨b, List.mem_cons_of_mem _ hrest, rfl⟩
      · have hne : (k0 == key) = false := beq_false_of_ne heq
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        refine ⟨⟨fun b hb => ?_, hnd'⟩, ?_, ?_, ?_⟩
        · rcases hkeys b hb with hbk | ⟨b0, hb0, hbe⟩
          · rw [hbk]; exact fun h => heq h.symm
          · rw [← hbe]; exact hk0 b0 hb0
        · rcases hex with ⟨b, hb, hk, ht⟩
          exact ⟨b, List.mem_cons_of_mem _ hb, hk, ht⟩
        · intro b hb x hx
          rcases List.mem_cons.mp hb with rfl | hrest
          · exact ⟨(k0, xs), List.mem_cons_self .., rfl, hx⟩
          · rcases hpres b hrest x hx with ⟨b', hb', hk', hx'⟩
            exact ⟨b', List.mem_cons_of_mem _ hb', hk', hx'⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hrest
          · exact Or.inr ⟨(k0, xs), List.mem_cons_self .., rfl⟩
          · rcases hkeys b hrest with hbk | ⟨b0, hb0, hbe⟩
            · exact Or.inl hbk
            · exact Or.inr ⟨b0, List.mem_cons_of_mem _ hb0, hbe⟩

theorem groupByKey_props {α : Type} [BEq α] [LawfulBEq α] (f : Tableau → α) (ts : List Tableau) :
    NoDupKeys (groupByKey f ts) ∧
    ∀ T ∈ ts, ∃ b ∈ groupByKey f ts, b.1 = f T ∧ T ∈ b.2 := by
  induction ts with
  | nil => exact ⟨trivial, fun _ h => by cases h⟩
  | cons T rest ih =>
      rcases ih with ⟨hnd, hcov⟩
      have hi := insertBucket_props (f T) T (groupByKey f rest) hnd
      refine ⟨hi.1, fun X hX => ?_⟩
      rcases List.mem_cons.mp hX with rfl | hrest
      · exact hi.2.1
      · rcases hcov X hrest with ⟨b, hb, hbk, hx⟩
        rcases hi.2.2.1 b hb X hx with ⟨b', hb', hbk', hx'⟩
        exact ⟨b', hb', hbk'.trans hbk, hx'⟩

theorem eq_of_noDupKeys {α : Type} {bs : List (α × List Tableau)} (hnd : NoDupKeys bs)
    {b₁ b₂ : α × List Tableau} (h1 : b₁ ∈ bs) (h2 : b₂ ∈ bs) (hk : b₁.1 = b₂.1) :
    b₁ = b₂ := by
  induction bs with
  | nil => cases h1
  | cons p rest ih =>
      rcases p with ⟨k0, xs⟩
      rcases hnd with ⟨hk0, hnd_rest⟩
      rcases List.mem_cons.mp h1 with rfl | h1r <;> rcases List.mem_cons.mp h2 with rfl | h2r
      · rfl
      · exact absurd hk.symm (hk0 b₂ h2r)
      · exact absurd hk (hk0 b₁ h1r)
      · exact ih hnd_rest h1r h2r

/-- Partition a list of tableaux into equivalence classes under a sound invariant `f`,
dropping classes of size `≤ 1`. -/
def partitionByKey {α : Type} [BEq α] (f : Tableau → α) (cls : List Tableau) :
    List (List Tableau) :=
  ((groupByKey f cls).map Prod.snd).filter fun sub => decide (2 ≤ sub.length)

theorem collidingCover_partitionByKey {α : Type} [BEq α] [LawfulBEq α] {k n : Nat}
    {C : List (List Tableau)} (h : CollidingCover k n C) (f : Tableau → α)
    (hinv : ∀ T₁ T₂, IsSYT n T₁ → IsSYT n T₂ → EqualMinorSets k T₁ T₂ → f T₁ = f T₂) :
    CollidingCover k n (C.flatMap (partitionByKey f)) := by
  apply collidingCover_refine h (partitionByKey f)
  intro cls _ T₁ T₂ h1 h2 hne heq ht1 ht2
  have gp := groupByKey_props f cls
  rcases gp.2 T₁ ht1 with ⟨b₁, hb1, hk1, hm1⟩
  rcases gp.2 T₂ ht2 with ⟨b₂, hb2, hk2, hm2⟩
  have hbeq : b₁ = b₂ := eq_of_noDupKeys gp.1 hb1 hb2 (by rw [hk1, hk2]; exact hinv T₁ T₂ h1 h2 heq)
  subst hbeq
  refine ⟨b₁.2, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨b₁, hb1, rfl⟩, decide_eq_true ?_⟩, hm1, hm2⟩
  cases hsub : b₁.2 with
  | nil => rw [hsub] at hm1; cases hm1
  | cons a rest =>
      cases rest with
      | nil =>
          rw [hsub] at hm1 hm2
          simp only [List.mem_singleton] at hm1 hm2
          exact absurd (hm1.trans hm2.symm) hne
      | cons _ _ => simp

/-- Partition a `CollidingCover` by `D_k(shape T)` using Lemma 3 (zero `deleteEntry` calls). -/
def partitionByDk (k n : Nat) (cls : List Tableau) : List (List Tableau) :=
  partitionByKey (fun T => subdiagramsOfSize (n - k) (shape T)) cls

theorem collidingCover_partitionByDk {k n : Nat} {C : List (List Tableau)}
    (hkn : k < n) (h : CollidingCover k n C) :
    CollidingCover k n (C.flatMap (partitionByDk k n)) :=
  collidingCover_partitionByKey h _ (fun _ _ h1 h2 heq =>
    subdiagramsOfSize_eq_of_equalMinorSets hkn h1 h2 heq)

/-! ### 4. 2-Sided Cell-Bound and `rem = 1` Rectangle-Restricted `noKMinorPruned` -/

theorem slideLoop_entry_and_corner (fuel n' m r c : Nat) (T : Tableau)
    (hP : IsPuncturedSYT (n' + 1) m T r c)
    (hfuel : totalCells T ≤ r + c + fuel) :
    (∀ i j, ¬ (r ≤ i ∧ c ≤ j) → entryAt (slideLoop fuel T r c) i j = entryAt T i j) ∧
    (∀ i j v, entryAt (slideLoop fuel T r c) i j = some v →
      entryAt T i j = some v ∨ entryAt T i (j + 1) = some v ∨ entryAt T (i + 1) j = some v) ∧
    (∀ rOut, shapeRowLen (shape (slideLoop fuel T r c)) rOut < shapeRowLen (shape T) rOut →
      r ≤ rOut ∧ c ≤ shapeRowLen (shape (slideLoop fuel T r c)) rOut) := by
  induction fuel generalizing T r c with
  | zero =>
      have := cell_coord_sum_lt_diagramSize hP.1 r c hP.2.1
      simp only [totalCells] at hfuel; omega
  | succ fuel' ih =>
      simp only [slideLoop]
      cases hR : entryAt T r (c + 1) with
      | none =>
          cases hD : entryAt T (r + 1) c with
          | none =>
              have hr : c + 1 = shapeRowLen (shape T) r := by
                have h1 := (entryAt_none_iff T r (c + 1)).mp hR; have h2 := hP.2.1; omega
              have hdown : shapeRowLen (shape T) (r + 1) ≤ c := (entryAt_none_iff T (r + 1) c).mp hD
              have hdec := shapeRowLen_decDiagramRow_of_oc hP.1 r c hr hdown
              refine ⟨fun i j hout => ?_, fun i j v hv => ?_, fun rOut hlt => ?_⟩
              · rw [entryAt_removeRowLast_of_oc hP.1 r c hr hdown]
                have hne : ¬ (i = r ∧ j = c) := fun ⟨a, b⟩ => hout ⟨by omega, by omega⟩
                simp [hne]
              · rw [entryAt_removeRowLast_of_oc hP.1 r c hr hdown] at hv
                split at hv
                · simp at hv
                · exact Or.inl hv
              · rw [shape_removeRowLast, hdec.2.1 rOut] at hlt ⊢
                split at hlt
                · rename_i heq; subst heq; simp only [↓reduceIte]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
                · omega
          | some vD =>
              have hP' := isPuncturedSYT_step_down hP hD (fun _ h => by rw [hR] at h; cases h)
              have hsh := shape_setCell T r c vD
              rcases ih (r + 1) c (setCell T r c vD) hP'
                (by rw [totalCells, hsh]; simp only [totalCells] at hfuel; omega) with
                ⟨hout', horig', hcor'⟩
              refine ⟨fun i j hout => ?_, fun i j v hv => ?_, fun rOut hlt => ?_⟩
              · have hout1 : ¬ (r + 1 ≤ i ∧ c ≤ j) := fun ⟨a, b⟩ => hout ⟨by omega, b⟩
                have hne : i ≠ r ∨ j ≠ c := ne_or_of_not_and (fun ⟨a, b⟩ => hout ⟨by omega, by omega⟩)
                rw [hout' i j hout1, entryAt_setCell_ne T r c i j vD hne]
              · by_cases hquad : r + 1 ≤ i ∧ c ≤ j
                · have hne1 : i ≠ r ∨ j ≠ c := Or.inl (by omega)
                  have hne2 : i ≠ r ∨ j + 1 ≠ c := Or.inl (by omega)
                  have hne3 : i + 1 ≠ r ∨ j ≠ c := Or.inl (by omega)
                  rcases horig' i j v hv with h1 | h2 | h3
                  · left; rwa [entryAt_setCell_ne T r c i j vD hne1] at h1
                  · right; left; rwa [entryAt_setCell_ne T r c i (j + 1) vD hne2] at h2
                  · right; right; rwa [entryAt_setCell_ne T r c (i + 1) j vD hne3] at h3
                · rw [hout' i j hquad] at hv
                  by_cases hrc : i = r ∧ j = c
                  · rcases hrc with ⟨hi_eq, hj_eq⟩
                    rw [hi_eq, hj_eq, entryAt_setCell_eq T r c vD hP.2.1] at hv
                    injection hv with hveq; subst hveq
                    rw [hi_eq, hj_eq]; exact Or.inr (Or.inr hD)
                  · rw [entryAt_setCell_ne T r c i j vD (ne_or_of_not_and hrc)] at hv
                    exact Or.inl hv
              · dsimp only at hlt ⊢
                rw [← hsh] at hlt
                have h := hcor' rOut hlt
                exact ⟨by omega, h.2⟩
      | some vR =>
          cases hD : entryAt T (r + 1) c with
          | none =>
              have hP' := isPuncturedSYT_step_right hP hR (fun _ h => by rw [hD] at h; cases h)
              have hsh := shape_setCell T r c vR
              rcases ih r (c + 1) (setCell T r c vR) hP'
                (by rw [totalCells, hsh]; simp only [totalCells] at hfuel; omega) with
                ⟨hout', horig', hcor'⟩
              refine ⟨fun i j hout => ?_, fun i j v hv => ?_, fun rOut hlt => ?_⟩
              · have hout1 : ¬ (r ≤ i ∧ c + 1 ≤ j) := fun ⟨a, b⟩ => hout ⟨a, by omega⟩
                have hne : i ≠ r ∨ j ≠ c := ne_or_of_not_and (fun ⟨a, b⟩ => hout ⟨by omega, by omega⟩)
                rw [hout' i j hout1, entryAt_setCell_ne T r c i j vR hne]
              · by_cases hquad : r ≤ i ∧ c + 1 ≤ j
                · have hne1 : i ≠ r ∨ j ≠ c := Or.inr (by omega)
                  have hne2 : i ≠ r ∨ j + 1 ≠ c := Or.inr (by omega)
                  have hne3 : i + 1 ≠ r ∨ j ≠ c := Or.inr (by omega)
                  rcases horig' i j v hv with h1 | h2 | h3
                  · left; rwa [entryAt_setCell_ne T r c i j vR hne1] at h1
                  · right; left; rwa [entryAt_setCell_ne T r c i (j + 1) vR hne2] at h2
                  · right; right; rwa [entryAt_setCell_ne T r c (i + 1) j vR hne3] at h3
                · rw [hout' i j hquad] at hv
                  by_cases hrc : i = r ∧ j = c
                  · rcases hrc with ⟨hi_eq, hj_eq⟩
                    rw [hi_eq, hj_eq, entryAt_setCell_eq T r c vR hP.2.1] at hv
                    injection hv with hveq; subst hveq
                    rw [hi_eq, hj_eq]; exact Or.inr (Or.inl hR)
                  · rw [entryAt_setCell_ne T r c i j vR (ne_or_of_not_and hrc)] at hv
                    exact Or.inl hv
              · dsimp only at hlt ⊢
                rw [← hsh] at hlt
                have h := hcor' rOut hlt
                exact ⟨h.1, by omega⟩
          | some vD =>
              by_cases hlt : vR < vD
              · simp only [hlt, ↓reduceIte]
                have hP' := isPuncturedSYT_step_right hP hR (fun vD' hvD' => by
                  rw [hD] at hvD'; injection hvD' with heq; subst heq; exact hlt)
                have hsh := shape_setCell T r c vR
                rcases ih r (c + 1) (setCell T r c vR) hP'
                  (by rw [totalCells, hsh]; simp only [totalCells] at hfuel; omega) with
                  ⟨hout', horig', hcor'⟩
                refine ⟨fun i j hout => ?_, fun i j v hv => ?_, fun rOut hlt' => ?_⟩
                · have hout1 : ¬ (r ≤ i ∧ c + 1 ≤ j) := fun ⟨a, b⟩ => hout ⟨a, by omega⟩
                  have hne : i ≠ r ∨ j ≠ c := ne_or_of_not_and (fun ⟨a, b⟩ => hout ⟨by omega, by omega⟩)
                  rw [hout' i j hout1, entryAt_setCell_ne T r c i j vR hne]
                · by_cases hquad : r ≤ i ∧ c + 1 ≤ j
                  · have hne1 : i ≠ r ∨ j ≠ c := Or.inr (by omega)
                    have hne2 : i ≠ r ∨ j + 1 ≠ c := Or.inr (by omega)
                    have hne3 : i + 1 ≠ r ∨ j ≠ c := Or.inr (by omega)
                    rcases horig' i j v hv with h1 | h2 | h3
                    · left; rwa [entryAt_setCell_ne T r c i j vR hne1] at h1
                    · right; left; rwa [entryAt_setCell_ne T r c i (j + 1) vR hne2] at h2
                    · right; right; rwa [entryAt_setCell_ne T r c (i + 1) j vR hne3] at h3
                  · rw [hout' i j hquad] at hv
                    by_cases hrc : i = r ∧ j = c
                    · rcases hrc with ⟨hi_eq, hj_eq⟩
                      rw [hi_eq, hj_eq, entryAt_setCell_eq T r c vR hP.2.1] at hv
                      injection hv with hveq; subst hveq
                      rw [hi_eq, hj_eq]; exact Or.inr (Or.inl hR)
                    · rw [entryAt_setCell_ne T r c i j vR (ne_or_of_not_and hrc)] at hv
                      exact Or.inl hv
                · rw [← hsh] at hlt'
                  have h := hcor' rOut hlt'
                  exact ⟨h.1, by omega⟩
              · simp only [hlt, ↓reduceIte]
                have hne_v : vR ≠ vD := fun heq => by
                  subst heq
                  have hb := hP.2.2.1 r (c + 1) vR (Or.inr (by omega)) hR
                  rcases hP.2.2.2.1 vR hb.1 hb.2.1 hb.2.2 with ⟨_, _, _, _, hu⟩
                  have h1 := hu r (c + 1) (Or.inr (by omega)) hR
                  have h2 := hu (r + 1) c (Or.inl (by omega)) hD; omega
                have hP' := isPuncturedSYT_step_down hP hD (fun vR' hvR' => by
                  rw [hR] at hvR'; injection hvR' with heq; subst heq; omega)
                have hsh := shape_setCell T r c vD
                rcases ih (r + 1) c (setCell T r c vD) hP'
                  (by rw [totalCells, hsh]; simp only [totalCells] at hfuel; omega) with
                  ⟨hout', horig', hcor'⟩
                refine ⟨fun i j hout => ?_, fun i j v hv => ?_, fun rOut hlt' => ?_⟩
                · have hout1 : ¬ (r + 1 ≤ i ∧ c ≤ j) := fun ⟨a, b⟩ => hout ⟨by omega, b⟩
                  have hne : i ≠ r ∨ j ≠ c := ne_or_of_not_and (fun ⟨a, b⟩ => hout ⟨by omega, by omega⟩)
                  rw [hout' i j hout1, entryAt_setCell_ne T r c i j vD hne]
                · by_cases hquad : r + 1 ≤ i ∧ c ≤ j
                  · have hne1 : i ≠ r ∨ j ≠ c := Or.inl (by omega)
                    have hne2 : i ≠ r ∨ j + 1 ≠ c := Or.inl (by omega)
                    have hne3 : i + 1 ≠ r ∨ j ≠ c := Or.inl (by omega)
                    rcases horig' i j v hv with h1 | h2 | h3
                    · left; rwa [entryAt_setCell_ne T r c i j vD hne1] at h1
                    · right; left; rwa [entryAt_setCell_ne T r c i (j + 1) vD hne2] at h2
                    · right; right; rwa [entryAt_setCell_ne T r c (i + 1) j vD hne3] at h3
                  · rw [hout' i j hquad] at hv
                    by_cases hrc : i = r ∧ j = c
                    · rcases hrc with ⟨hi_eq, hj_eq⟩
                      rw [hi_eq, hj_eq, entryAt_setCell_eq T r c vD hP.2.1] at hv
                      injection hv with hveq; subst hveq
                      rw [hi_eq, hj_eq]; exact Or.inr (Or.inr hD)
                    · rw [entryAt_setCell_ne T r c i j vD (ne_or_of_not_and hrc)] at hv
                      exact Or.inl hv
                · rw [← hsh] at hlt'
                  have h := hcor' rOut hlt'
                  exact ⟨by omega, h.2⟩

theorem decIfGt_bounds (m v : Nat) : decIfGt m v ≤ v ∧ v ≤ decIfGt m v + 1 := by
  cases v with
  | zero => simp [decIfGt]
  | succ v' => simp only [decIfGt]; split <;> omega

theorem deleteEntry_cell_bounds {n' m : Nat} {T : Tableau}
    (hT : IsSYT (n' + 1) T) (hm1 : 1 ≤ m) (hmn : m ≤ n' + 1) :
    (∀ r, shapeRowLen (shape (deleteEntry T m)) r ≤ shapeRowLen (shape T) r) ∧
    (∀ i j u, entryAt (deleteEntry T m) i j = some u →
      (∃ t, entryAt T i j = some t ∧ t ≤ u + 1) ∧
      (∃ i' j' t, i ≤ i' ∧ j ≤ j' ∧ (i' - i) + (j' - j) ≤ 1 ∧ entryAt T i' j' = some t ∧ u ≤ t)) ∧
    (∀ r c rOut, entryAt T r c = some m →
      shapeRowLen (shape (deleteEntry T m)) rOut < shapeRowLen (shape T) rOut →
      r ≤ rOut ∧ c ≤ shapeRowLen (shape (deleteEntry T m)) rOut) := by
  have hdel := deleteEntry_isSYT_and_shape hT hm1 hmn
  rcases entryAt_of_findEntry_isSYT hT hm1 hmn with ⟨r0, c0, hfind, hget0⟩
  have hP := isPuncturedSYT_of_isSYT hT hget0
  have hsc := slideLoop_entry_and_corner (totalCells T) n' m r0 c0 T hP (by omega)
  refine ⟨hdel.2.1.2.2, ?_, ?_⟩
  · intro i j u hu
    simp only [deleteEntry, hfind, entryAt_map] at hu
    cases hv : entryAt (slideLoop (totalCells T) T r0 c0) i j with
    | none => rw [hv] at hu; simp at hu
    | some v =>
        rw [hv] at hu; simp only [Option.map_some, Option.some.injEq] at hu
        have hdb := decIfGt_bounds m v
        have hij_in : j < shapeRowLen (shape T) i := by
          have := entryAt_lt_shapeRowLen hv
          have hsub := hdel.2.1.2.2 i
          simp only [deleteEntry, hfind, shape_map_entries] at hsub
          omega
        rcases (entryAt_isSome_iff T i j).mpr hij_in with ⟨t, ht⟩
        rcases hsc.2.1 i j v hv with h1 | h2 | h3
        · rw [ht] at h1; injection h1 with htv; subst htv
          exact ⟨⟨t, ht, by omega⟩, ⟨i, j, t, Nat.le_refl _, Nat.le_refl _, by omega, ht, by omega⟩⟩
        · have hlt := isSYT_row_strict hT (by omega) ht h2
          exact ⟨⟨t, ht, by omega⟩, ⟨i, j + 1, v, Nat.le_refl _, by omega, by omega, h2, by omega⟩⟩
        · have hlt := isSYT_col_strict hT (by omega) ht h3
          exact ⟨⟨t, ht, by omega⟩, ⟨i + 1, j, v, by omega, Nat.le_refl _, by omega, h3, by omega⟩⟩
  · intro r c rOut hget hlt
    rcases hT.2.2.1 m hm1 hmn with ⟨_, _, _, huniq⟩
    have h1 := huniq r c hget; have h2 := huniq r0 c0 hget0
    have hr_eq : r = r0 := by omega
    have hc_eq : c = c0 := by omega
    subst hr_eq; subst hc_eq
    simp only [deleteEntry, hfind, shape_map_entries] at hlt ⊢
    exact hsc.2.2 rOut hlt

theorem isKMinor_cell_bounds {k q n : Nat} {T U : Tableau}
    (hq : q + k = n) (hT : IsSYT n T) (hkm : IsKMinor k T U) :
    (∀ r, shapeRowLen (shape U) r ≤ shapeRowLen (shape T) r) ∧
    (∀ i j u, entryAt U i j = some u →
      (∃ t, entryAt T i j = some t ∧ t ≤ u + k) ∧
      (∃ i' j' t, i ≤ i' ∧ j ≤ j' ∧ (i' - i) + (j' - j) ≤ k ∧ entryAt T i' j' = some t ∧ u ≤ t)) := by
  induction hkm generalizing q n with
  | zero _ =>
      refine ⟨fun _ => Nat.le_refl _, fun i j u hu =>
        ⟨⟨u, hu, by omega⟩, ⟨i, j, u, Nat.le_refl _, Nat.le_refl _, by omega, hu, Nat.le_refl _⟩⟩⟩
  | @succ k' T0 U0 m hm1 hmn hrest ih =>
      have htc := isSYT_totalCells hT
      have hn : n = (q + k') + 1 := by omega
      subst hn
      have hT1 := (deleteEntry_isSYT_and_shape hT hm1 (by omega)).1
      have hstep := deleteEntry_cell_bounds hT hm1 (by omega)
      have hih := ih rfl hT1
      refine ⟨fun r => Nat.le_trans (hih.1 r) (hstep.1 r), fun i j u hu => ?_⟩
      rcases hih.2 i j u hu with ⟨⟨t1, ht1, hle1⟩, ⟨i1, j1, t2, hi1, hj1, hd1, ht2, hu2⟩⟩
      rcases (hstep.2.1 i j t1 ht1).1 with ⟨t0, ht0, hle0⟩
      rcases (hstep.2.1 i1 j1 t2 ht2).2 with ⟨i2, j2, t3, hi2, hj2, hd2, ht3, hu3⟩
      exact ⟨⟨t0, ht0, by omega⟩, ⟨i2, j2, t3, by omega, by omega, by omega, ht3, by omega⟩⟩

/-- Fast computable upper bound on `T[i'][j']` over `(i', j')` with `i ≤ i'`, `j ≤ j'`,
`(i' - i) + (j' - j) ≤ rem`, exploiting row-strictness of `T` (only `rem + 1` lookups!). -/
def maxInBallStep (T : Tableau) (i j rem : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | count + 1, acc =>
      let dr := count
      let r := i + dr
      let rowLen := shapeRowLen (shape T) r
      let acc' :=
        if j < rowLen then
          let cMax := min (rowLen - 1) (j + (rem - dr))
          match entryAt T r cMax with
          | some v => max acc v
          | none => acc
        else acc
      maxInBallStep T i j rem count acc'

def maxInBall (T : Tableau) (i j rem : Nat) : Nat :=
  maxInBallStep T i j rem (rem + 1) 0

theorem maxInBallStep_ge_acc (T : Tableau) (i j rem count acc : Nat) :
    acc ≤ maxInBallStep T i j rem count acc := by
  induction count generalizing acc with
  | zero => exact Nat.le_refl _
  | succ c' ih =>
      simp only [maxInBallStep]
      have h1 : acc ≤ if j < shapeRowLen (shape T) (i + c') then
          match entryAt T (i + c') (min (shapeRowLen (shape T) (i + c') - 1) (j + (rem - c'))) with
          | some v => max acc v | none => acc else acc := by
        split
        · cases entryAt T _ _ with | none => exact Nat.le_refl _ | some v => exact Nat.le_max_left acc v
        · exact Nat.le_refl _
      exact Nat.le_trans h1 (ih _)

theorem maxInBallStep_ge_entry {n : Nat} {T : Tableau} (hT : IsSYT n T)
    (i j rem count acc : Nat) {i' j' t : Nat}
    (hi : i ≤ i') (hcnt : i' - i < count) (hj : j ≤ j') (hd : (i' - i) + (j' - j) ≤ rem)
    (ht : entryAt T i' j' = some t) :
    t ≤ maxInBallStep T i j rem count acc := by
  induction count generalizing acc with
  | zero => omega
  | succ c' ih =>
      simp only [maxInBallStep]
      by_cases heq : i' - i = c'
      · have hr : i' = i + c' := by omega
        subst hr
        have hlen := entryAt_lt_shapeRowLen ht
        have hjlt : j < shapeRowLen (shape T) (i + c') := by omega
        simp only [hjlt, ↓reduceIte]
        let cMax := min (shapeRowLen (shape T) (i + c') - 1) (j + (rem - c'))
        have hcMax_lt : cMax < shapeRowLen (shape T) (i + c') := by dsimp only [cMax]; omega
        rcases (entryAt_isSome_iff T (i + c') cMax).mpr hcMax_lt with ⟨vMax, hvMax⟩
        rw [hvMax]
        have htv : t ≤ vMax := by
          have hjle : j' ≤ cMax := by dsimp only [cMax]; omega
          by_cases hjeq : j' = cMax
          · subst hjeq; rw [ht] at hvMax; injection hvMax with h; omega
          · exact Nat.le_of_lt (isSYT_row_strict hT (by omega) ht hvMax)
        exact Nat.le_trans htv (Nat.le_trans (Nat.le_max_right acc vMax) (maxInBallStep_ge_acc ..))
      · exact ih _ (by omega)

theorem maxInBall_ge_entry {n : Nat} {T : Tableau} (hT : IsSYT n T)
    {i j rem i' j' t : Nat} (hi : i ≤ i') (hj : j ≤ j') (hd : (i' - i) + (j' - j) ≤ rem)
    (ht : entryAt T i' j' = some t) :
    t ≤ maxInBall T i j rem :=
  maxInBallStep_ge_entry hT i j rem (rem + 1) 0 hi (by omega) hj hd ht

def checkRowCellBound (rem : Nat) (T : Tableau) (i j : Nat) : List Nat → Bool
  | [] => true
  | u :: us =>
      match entryAt T i j with
      | none => false
      | some t =>
          decide (t ≤ u + rem) && decide (u ≤ maxInBall T i j rem) &&
          checkRowCellBound rem T i (j + 1) us

def canReachCellBoundAux (rem : Nat) (T : Tableau) (i : Nat) : Tableau → Bool
  | [] => true
  | row :: rows =>
      decide (row.length ≤ shapeRowLen (shape T) i) &&
      checkRowCellBound rem T i 0 row &&
      canReachCellBoundAux rem T (i + 1) rows

/-- Fast 2-sided cell-bound necessary condition for `IsKMinor rem T U`. -/
def canReachCellBound (rem : Nat) (T U : Tableau) : Bool :=
  canReachCellBoundAux rem T 0 U

theorem canReachCellBound_of_isKMinor {rem q n : Nat} {T U : Tableau}
    (hq : q + rem = n) (hT : IsSYT n T) (hkm : IsKMinor rem T U) :
    canReachCellBound rem T U = true := by
  have hcb := isKMinor_cell_bounds hq hT hkm
  have hrow : ∀ i j (row : List Nat),
      (∀ k u, listGetOpt row k = some u → entryAt U i (j + k) = some u) →
      checkRowCellBound rem T i j row = true := by
    intro i j row; induction row generalizing j with
    | nil => intro _; rfl
    | cons u us ihr =>
        intro hget
        have hu : entryAt U i j = some u := by simpa using hget 0 u rfl
        rcases hcb.2 i j u hu with ⟨⟨t, ht, htu⟩, ⟨i', j', t', hi', hj', hd', ht', hut'⟩⟩
        have hmax := maxInBall_ge_entry hT hi' hj' hd' ht'
        simp only [checkRowCellBound, ht, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨htu, by omega⟩, ihr (j + 1) (fun k x hx => by
          rw [show j + 1 + k = j + (k + 1) by omega]; exact hget (k + 1) x hx)⟩
  have haux : ∀ i (rows : Tableau),
      (∀ r, shapeRowLen (shape rows) r ≤ shapeRowLen (shape T) (i + r)) →
      (∀ r c u, entryAt rows r c = some u → entryAt U (i + r) c = some u) →
      canReachCellBoundAux rem T i rows = true := by
    intro i rows; induction rows generalizing i with
    | nil => intro _ _; rfl
    | cons row rest ihr =>
        intro hsh hent
        simp only [canReachCellBoundAux, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨by simpa [shape, shapeRowLen] using hsh 0, ?_⟩, ?_⟩
        · exact hrow i 0 row (fun k u hk => by
            simpa using hent 0 k u (by simp [entryAt, listGetOpt, hk]))
        · exact ihr (i + 1)
            (fun r => by simpa [shape, shapeRowLen, show i + 1 + r = i + (r + 1) by omega] using hsh (r + 1))
            (fun r c u hu => by
              rw [show i + 1 + r = i + (r + 1) by omega]
              exact hent (r + 1) c u (by simpa [entryAt, listGetOpt] using hu))
  exact haux 0 U (fun r => by simpa using hcb.1 r) (fun r c u hu => by simpa using hu)

/-- Find a row index `r` where `shapeRowLen (shape U) r < shapeRowLen (shape T) r`. -/
def findDiffRowAux (r : Nat) : List Nat → List Nat → Option (Nat × Nat)
  | [], _ => none
  | a :: as, [] => if 0 < a then some (r, 0) else findDiffRowAux (r + 1) as []
  | a :: as, b :: bs =>
      if b < a then some (r, b) else findDiffRowAux (r + 1) as bs

theorem findDiffRowAux_spec (r : Nat) (sT sU : List Nat) (rOut cOut : Nat)
    (h : findDiffRowAux r sT sU = some (rOut, cOut)) :
    r ≤ rOut ∧ cOut = shapeRowLen sU (rOut - r) ∧
    shapeRowLen sU (rOut - r) < shapeRowLen sT (rOut - r) := by
  induction sT generalizing r sU with
  | nil => simp [findDiffRowAux] at h
  | cons a as ih =>
      cases sU with
      | nil =>
          simp only [findDiffRowAux] at h
          split at h
          · injection h with hp; injection hp with hr hc; subst hr; subst hc
            simp [shapeRowLen]; omega
          · rcases ih (r + 1) [] h with ⟨hge, hc, hlt⟩
            have hsub : rOut - r = (rOut - (r + 1)) + 1 := by omega
            rw [hsub]; simp only [shapeRowLen] at hc hlt ⊢
            exact ⟨by omega, hc, hlt⟩
      | cons b bs =>
          simp only [findDiffRowAux] at h
          split at h
          · injection h with hp; injection hp with hr hc; subst hr; subst hc
            simp [shapeRowLen]; omega
          · rcases ih (r + 1) bs h with ⟨hge, hc, hlt⟩
            have hsub : rOut - r = (rOut - (r + 1)) + 1 := by omega
            rw [hsub]; simp only [shapeRowLen]
            exact ⟨by omega, hc, hlt⟩

/-- Collect all entries of `T` in the rectangle `[0..rOut] × [0..cOut]`. -/
def rectEntriesRow (cOut : Nat) : List Nat → List Nat
  | row => row.take (cOut + 1)

def rectEntries (rOut cOut : Nat) (T : Tableau) : List Nat :=
  (T.take (rOut + 1)).flatMap (rectEntriesRow cOut)

theorem mem_rectEntries_of_entryAt {T : Tableau} {r c m rOut cOut : Nat}
    (hget : entryAt T r c = some m) (hr : r ≤ rOut) (hc : c ≤ cOut) :
    m ∈ rectEntries rOut cOut T := by
  unfold entryAt at hget
  cases hrow : listGetOpt T r with
  | none => rw [hrow] at hget; cases hget
  | some row =>
      rw [hrow] at hget
      have htake_get : ∀ {α : Type} (xs : List α) (k idx : Nat), idx < k →
          listGetOpt (xs.take k) idx = listGetOpt xs idx := by
        intro α xs; induction xs with
        | nil => intro k idx _; cases k <;> rfl
        | cons x rest ih =>
            intro k idx hlt; cases k with
            | zero => omega
            | succ k' =>
                cases idx with
                | zero => rfl
                | succ idx' => exact ih k' idx' (by omega)
      have hrm : row ∈ T.take (rOut + 1) :=
        (mem_iff_listGetOpt _ row).mpr ⟨r, by rw [htake_get T (rOut + 1) r (by omega)]; exact hrow⟩
      have hcm : m ∈ row.take (cOut + 1) :=
        (mem_iff_listGetOpt _ m).mpr ⟨c, by rw [htake_get row (cOut + 1) c (by omega)]; exact hget⟩
      exact List.mem_flatMap.mpr ⟨row, hrm, hcm⟩

/-- Fast 2-sided cell-bound + `rem = 1` rectangle-restricted non-reachability checker. -/
def noKMinorPruned : Nat → Tableau → Tableau → Bool
  | 0, T, U => T != U
  | 1, T, U =>
      if !canReachCellBound 1 T U then true
      else
        match findDiffRowAux 0 (shape T) (shape U) with
        | none => true
        | some (rOut, cOut) =>
            (rectEntries rOut cOut T).all fun m => deleteEntry T m != U
  | rem + 2, T, U =>
      if !canReachCellBound (rem + 2) T U then true
      else
        (range1Aux 1 (totalCells T)).all fun m =>
          noKMinorPruned (rem + 1) (deleteEntry T m) U

theorem not_isKMinor_of_noKMinorPruned :
    ∀ (rem q n : Nat) (T U : Tableau),
      q + rem = n → IsSYT n T → noKMinorPruned rem T U = true → ¬ IsKMinor rem T U := by
  intro rem
  induction rem with
  | zero =>
      intro q n T U _ _ hchk hkm
      cases hkm
      simp [noKMinorPruned] at hchk
  | succ rem' ih =>
      intro q n T U hq hT hchk hkm
      cases rem' with
      | zero =>
          simp only [noKMinorPruned] at hchk
          have hcb := canReachCellBound_of_isKMinor hq hT hkm
          simp only [hcb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
          cases hkm with
          | succ m hm1 hmn h0 =>
              cases h0
              have htc := isSYT_totalCells hT
              have hn : n = q + 1 := by omega
              subst hn
              have hdel := deleteEntry_isSYT_and_shape hT hm1 (by omega)
              have hcb1 := deleteEntry_cell_bounds hT hm1 (by omega)
              cases hf : findDiffRowAux 0 (shape T) (shape (deleteEntry T m)) with
              | none =>
                  have hge : ∀ r, shapeRowLen (shape T) r ≤ shapeRowLen (shape (deleteEntry T m)) r := by
                    have hgen : ∀ (r0 : Nat) (sT sU : List Nat),
                        findDiffRowAux r0 sT sU = none →
                        ∀ r, shapeRowLen sT r ≤ shapeRowLen sU r := by
                      intro r0 sT; induction sT generalizing r0 with
                      | nil => intro _ _ _; simp [shapeRowLen]
                      | cons a as iha =>
                          intro sU hnone r
                          cases sU with
                          | nil =>
                              simp only [findDiffRowAux] at hnone
                              split at hnone
                              · cases hnone
                              · cases r with
                                | zero => simp [shapeRowLen]; omega
                                | succ r' => exact iha (r0 + 1) [] hnone r'
                          | cons b bs =>
                              simp only [findDiffRowAux] at hnone
                              split at hnone
                              · cases hnone
                              · cases r with
                                | zero => simp [shapeRowLen]; omega
                                | succ r' => exact iha (r0 + 1) bs hnone r'
                    exact hgen 0 (shape T) (shape (deleteEntry T m)) hf
                  have hle_sz := diagramSize_le_of_subdiagram hge
                  have hsz := hdel.2.2; omega
              | some p =>
                  rcases p with ⟨rOut, cOut⟩
                  rw [hf] at hchk
                  simp only [List.all_eq_true, bne_iff_ne] at hchk
                  rcases findDiffRowAux_spec 0 (shape T) (shape (deleteEntry T m)) rOut cOut hf with
                    ⟨_, hcOut, hltOut⟩
                  simp only [Nat.sub_zero] at hcOut hltOut
                  rcases hT.2.2.1 m hm1 (by omega) with ⟨r, c, hgetm, _⟩
                  have hrc := hcb1.2.2 r c rOut hgetm hltOut
                  rw [← hcOut] at hrc
                  have hmem := mem_rectEntries_of_entryAt hgetm hrc.1 hrc.2
                  exact hchk m hmem rfl
      | succ rem'' =>
          simp only [noKMinorPruned] at hchk
          have hcb := canReachCellBound_of_isKMinor hq hT hkm
          simp only [hcb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
          simp only [List.all_eq_true] at hchk
          cases hkm with
          | succ m hm1 hmn hrest =>
              have htc := isSYT_totalCells hT
              have hn : n = (q + (rem'' + 1)) + 1 := by omega
              subst hn
              have hT1 := (deleteEntry_isSYT_and_shape hT hm1 (by omega)).1
              have hm_mem : m ∈ range1Aux 1 (totalCells T) :=
                (mem_range1Aux 1 (totalCells T) m).mpr ⟨hm1, by omega⟩
              exact ih q (q + (rem'' + 1)) (deleteEntry T m) U rfl hT1 (hchk m hm_mem) hrest

/-! ### 5. Certified Decision-Tree Refiner (`MinorDT`) -/

/-- Verify an explicit `k`-step deletion sequence `path` taking `T` to `u`. -/
def checkDelPath : Nat → Tableau → List Nat → Tableau → Bool
  | 0, T, [], u => T == u
  | k + 1, T, m :: ms, u =>
      decide (1 ≤ m) && decide (m ≤ totalCells T) &&
      checkDelPath k (deleteEntry T m) ms u
  | _, _, _, _ => false

theorem isKMinor_of_checkDelPath :
    ∀ (k : Nat) (T : Tableau) (path : List Nat) (u : Tableau),
      checkDelPath k T path u = true → IsKMinor k T u := by
  intro k; induction k with
  | zero =>
      intro T path u h
      cases path with
      | nil =>
          simp only [checkDelPath, beq_iff_eq] at h; subst h; exact IsKMinor.zero T
      | cons _ _ => simp [checkDelPath] at h
  | succ k' ih =>
      intro T path u h
      cases path with
      | nil => simp [checkDelPath] at h
      | cons m ms =>
          simp only [checkDelPath, Bool.and_eq_true, decide_eq_true_eq] at h
          exact IsKMinor.succ m h.1.1 h.1.2 (ih (deleteEntry T m) ms u h.2)

/-- Boolean membership in a list of tableaux. -/
def memTab (T : Tableau) : List Tableau → Bool
  | [] => false
  | x :: xs => (T == x) || memTab T xs

theorem memTab_eq_true_iff (T : Tableau) (xs : List Tableau) :
    memTab T xs = true ↔ T ∈ xs := by
  induction xs with
  | nil => simp [memTab]
  | cons x rest ih =>
      simp only [memTab, Bool.or_eq_true, beq_iff_eq, List.mem_cons, ih]

/-- Certified decision tree refining a candidate class of tableaux into surviving
colliding subclasses (size `≥ 2`) or empty. -/
inductive MinorDT where
  | leaf (cls : List Tableau)
  | split (u : Tableau)
      (yesWits : List (Tableau × List Nat))
      (noTabs : List Tableau)
      (yesTree noTree : MinorDT)

/-- Collect surviving leaf classes (size `≥ 2`) of a `MinorDT`. -/
def minorDTLeaves : MinorDT → List (List Tableau)
  | .leaf cls => if 2 ≤ cls.length then [cls] else []
  | .split _ _ _ yt nt => minorDTLeaves yt ++ minorDTLeaves nt

/-- Verify a `MinorDT` against a candidate class `cls` (structural on `dt`). -/
def checkMinorDT (k : Nat) (cls : List Tableau) : MinorDT → Bool
  | .leaf out => cls.all fun T => memTab T out
  | .split u yesWits noTabs yt nt =>
      let yesTabs := yesWits.map Prod.fst
      cls.all (fun T => memTab T yesTabs || memTab T noTabs) &&
      yesWits.all (fun p => checkDelPath k p.1 p.2 u) &&
      noTabs.all (fun T => noKMinorPruned k T u) &&
      checkMinorDT k yesTabs yt &&
      checkMinorDT k noTabs nt

theorem minorDT_sound {k n : Nat} (hkn : k ≤ n) (dt : MinorDT) :
    ∀ (cls : List Tableau), checkMinorDT k cls dt = true →
      ∀ T₁ T₂, IsSYT n T₁ → IsSYT n T₂ → T₁ ≠ T₂ → EqualMinorSets k T₁ T₂ →
        T₁ ∈ cls → T₂ ∈ cls →
        ∃ sub ∈ minorDTLeaves dt, T₁ ∈ sub ∧ T₂ ∈ sub := by
  induction dt with
  | leaf out =>
      intro cls hchk T₁ T₂ _ _ hne _ ht1 ht2
      simp only [checkMinorDT, List.all_eq_true, memTab_eq_true_iff] at hchk
      have ho1 := hchk T₁ ht1
      have ho2 := hchk T₂ ht2
      have hlen : 2 ≤ out.length := by
        cases out with
        | nil => cases ho1
        | cons a rest =>
            cases rest with
            | nil =>
                simp only [List.mem_singleton] at ho1 ho2
                exact absurd (ho1.trans ho2.symm) hne
            | cons _ _ => simp
      exact ⟨out, by simp [minorDTLeaves, hlen], ho1, ho2⟩
  | split u yesWits noTabs yt nt ihY ihN =>
      intro cls hchk T₁ T₂ h1 h2 hne heq ht1 ht2
      simp only [checkMinorDT, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        memTab_eq_true_iff] at hchk
      rcases hchk with ⟨⟨⟨⟨hcov, hyes⟩, hno⟩, hyt⟩, hnt⟩
      have hmemYes : ∀ T ∈ yesWits.map Prod.fst, IsKMinor k T u := by
        intro T hT
        rcases List.mem_map.mp hT with ⟨⟨T', path⟩, hp, rfl⟩
        exact isKMinor_of_checkDelPath k T' path u (hyes (T', path) hp)
      have hmemNo : ∀ T, IsSYT n T → T ∈ noTabs → ¬ IsKMinor k T u := by
        intro T hSYT hT
        exact not_isKMinor_of_noKMinorPruned k (n - k) n T u (by omega) hSYT (hno T hT)
      rcases hcov T₁ ht1 with h1y | h1n <;> rcases hcov T₂ ht2 with h2y | h2n
      · rcases ihY _ hyt T₁ T₂ h1 h2 hne heq h1y h2y with ⟨sub, hsub, hs1, hs2⟩
        exact ⟨sub, List.mem_append_left _ hsub, hs1, hs2⟩
      · exact absurd ((heq u).mp (hmemYes T₁ h1y)) (hmemNo T₂ h2 h2n)
      · exact absurd ((heq u).mpr (hmemYes T₂ h2y)) (hmemNo T₁ h1 h1n)
      · rcases ihN _ hnt T₁ T₂ h1 h2 hne heq h1n h2n with ⟨sub, hsub, hs1, hs2⟩
        exact ⟨sub, List.mem_append_right _ hsub, hs1, hs2⟩

/-- Refine a full `CollidingCover` using a parallel list of `MinorDT`s (one per class). -/
def checkDTList (k : Nat) : List (List Tableau) → List MinorDT → Bool
  | [], [] => true
  | cls :: cs, dt :: dts => checkMinorDT k cls dt && checkDTList k cs dts
  | _, _ => false

theorem collidingCover_of_dtList {k n : Nat} (hkn : k ≤ n)
    {C : List (List Tableau)} (hC : CollidingCover k n C) (dts : List MinorDT)
    (hchk : checkDTList k C dts = true) :
    CollidingCover k n (dts.flatMap minorDTLeaves) := by
  intro T₁ T₂ h1 h2 hne heq
  rcases hC T₁ T₂ h1 h2 hne heq with ⟨cls, hcls, ht1, ht2⟩
  clear hC
  induction C generalizing dts with
  | nil => cases hcls
  | cons c cs ih =>
      cases dts with
      | nil => simp [checkDTList] at hchk
      | cons dt dts' =>
          simp only [checkDTList, Bool.and_eq_true] at hchk
          simp only [List.flatMap_cons, List.mem_append]
          rcases List.mem_cons.mp hcls with rfl | hrest
          · rcases minorDT_sound hkn dt cls hchk.1 T₁ T₂ h1 h2 hne heq ht1 ht2 with
              ⟨sub, hsub, hs1, hs2⟩
            exact ⟨sub, Or.inl hsub, hs1, hs2⟩
          · rcases ih dts' hchk.2 hrest with ⟨sub, hsub, hs1, hs2⟩
            exact ⟨sub, Or.inr hsub, hs1, hs2⟩

/-! ### 6. Multiset-to-Set Bridge (`mM_k` → `M_k`) -/

theorem sumRange_pos_iff (start count : Nat) (f : Nat → Nat) :
    0 < sumRange start count f ↔ ∃ m, start ≤ m ∧ m < start + count ∧ 0 < f m := by
  induction count generalizing start with
  | zero =>
      simp only [sumRange, Nat.add_zero]
      constructor
      · omega
      · rintro ⟨_, h1, h2, _⟩; omega
  | succ c' ih =>
      simp only [sumRange]
      constructor
      · intro hpos
        by_cases h1 : 0 < f start
        · exact ⟨start, Nat.le_refl _, by omega, h1⟩
        · rcases (ih (start + 1)).mp (by omega) with ⟨m, h1', h2', hf⟩
          exact ⟨m, by omega, by omega, hf⟩
      · rintro ⟨m, h1, h2, hf⟩
        by_cases hms : m = start
        · subst hms; omega
        · have := (ih (start + 1)).mpr ⟨m, by omega, by omega, hf⟩; omega

/-- Exact equivalence: `0 < minorCount k T U ↔ IsKMinor k T U`. -/
theorem minorCount_pos_iff_isKMinor :
    ∀ (k : Nat) (T U : Tableau), 0 < minorCount k T U ↔ IsKMinor k T U := by
  intro k; induction k with
  | zero =>
      intro T U
      simp only [minorCount]
      constructor
      · intro h; split at h
        · subst ‹T = U›; exact IsKMinor.zero T
        · omega
      · intro h; cases h; simp
  | succ k' ih =>
      intro T U
      simp only [minorCount, sumRange_pos_iff]
      constructor
      · rintro ⟨m, hm1, hm2, hpos⟩
        exact IsKMinor.succ m hm1 (by omega) ((ih (deleteEntry T m) U).mp hpos)
      · intro hkm
        cases hkm with
        | succ m hm1 hmn hrest =>
            exact ⟨m, hm1, by omega, (ih (deleteEntry T m) U).mpr hrest⟩

/-- Equal `k`-minor multisets imply equal `k`-minor sets. -/
theorem equalMinorSets_of_equalMinorMultisets {k : Nat} {T T' : Tableau}
    (h : EqualMinorMultisets k T T') : EqualMinorSets k T T' := by
  intro U
  rw [← minorCount_pos_iff_isKMinor, ← minorCount_pos_iff_isKMinor, h U]

/-- Injectivity of `M_k` implies injectivity of `mM_k`. -/
theorem injectiveMinorMultiset_of_injectiveMinorSet {k n : Nat}
    (h : InjectiveMinorSet k n) : InjectiveMinorMultiset k n :=
  fun T T' hT hT' hm => h T T' hT hT' (equalMinorSets_of_equalMinorMultisets hm)

/-! ### 7. Clean Atomic Threshold Reductions (`k = 3, 4, 5, 6`) -/

/-- Exact `k = 3` threshold reduction from the single base `InjectiveMinorSet 3 11`
(uses the frozen `n = 14` ambiguous-triple classification and TopPart separation in `TopPart.lean`). -/
theorem k3_threshold_of_base (hbase : InjectiveMinorSet 3 11) (n : Nat) (hn : 2 ≤ n) :
    InjectiveMinorSet 3 n ↔ 11 ≤ n := by
  have h12 : InjectiveMinorSet 3 12 := by
    apply lemma5_step_and_lifting_impl.2.2 3 11 (by omega) (by omega) hbase
    intro mu r₁ c₁ r₂ c₂ _ hamb
    have := theorem1_k3_sharpness_and_n14_triple_impl.2.1.2 12 mu r₁ c₁ r₂ c₂ (by omega) hamb
    omega
  have h13 : InjectiveMinorSet 3 13 := by
    apply lemma5_step_and_lifting_impl.2.2 3 12 (by omega) (by omega) h12
    intro mu r₁ c₁ r₂ c₂ _ hamb
    have := theorem1_k3_sharpness_and_n14_triple_impl.2.1.2 13 mu r₁ c₁ r₂ c₂ (by omega) hamb
    omega
  have h14 : InjectiveMinorSet 3 14 := by
    apply lemma5_step_and_lifting_impl.2.2 3 13 (by omega) (by omega) h13
    intro mu r₁ c₁ r₂ c₂ S hamb hS hsh
    rcases theorem1_k3_sharpness_and_n14_triple_impl.2.1.2 14 mu r₁ c₁ r₂ c₂ (by omega) hamb with
      ⟨_, rfl, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact theorem1_k3_sharpness_and_n14_triple_impl.2.2 S hS hsh
    · intro heq; exact theorem1_k3_sharpness_and_n14_triple_impl.2.2 S hS hsh (fun U => (heq U).symm)
  constructor
  · intro hinj
    by_cases h : 11 ≤ n
    · exact h
    · exact False.elim (theorem1_k3_sharpness_and_n14_triple_impl.1.2.2.2.2.2.2 n hn (by omega) hinj)
  · intro h11
    by_cases h14le : 14 ≤ n
    · exact lemma5_step_and_lifting_impl.2.1 3 14 (by omega) (by omega) h14 n h14le
    · have : n = 11 ∨ n = 12 ∨ n = 13 := by omega
      rcases this with rfl | rfl | rfl
      · exact hbase
      · exact h12
      · exact h13

/-- Propagation from `n₀` to all `n ≥ n₀` given separation of all ambiguous triples in
`[n₀ + 1, k^2 + 2k - 1]`. -/
theorem injectiveMinorSet_propagate {k n₀ : Nat} (hk : 1 ≤ k) (hkn : k + 1 ≤ n₀)
    (hbase : InjectiveMinorSet k n₀)
    (htriples : ∀ n', n₀ ≤ n' → n' + 2 ≤ k * k + 2 * k → AllTriplesSeparated k n') :
    ∀ n, n₀ ≤ n → InjectiveMinorSet k n := by
  have hstep : ∀ d, InjectiveMinorSet k (n₀ + d) := by
    intro d; induction d with
    | zero => simpa using hbase
    | succ d' ih =>
        by_cases hbig : k * k + 2 * k ≤ n₀ + d' + 1
        · exact lemma5_step_and_lifting_impl.2.1 k (n₀ + d') hk hbig ih (n₀ + d' + 1) (by omega)
        · exact lemma5_step_and_lifting_impl.2.2 k (n₀ + d') hk (by omega) ih
            (htriples (n₀ + d') (by omega) (by omega))
  intro n hn
  rw [show n = n₀ + (n - n₀) by omega]
  exact hstep (n - n₀)

/-- Atomic threshold reduction for `k = 4` (`N(4) = 13`). -/
theorem k4_threshold_of_base (hbase : InjectiveMinorSet 4 13)
    (htriples : ∀ n', 13 ≤ n' → n' ≤ 22 → AllTriplesSeparated 4 n')
    (n : Nat) (hn : 2 ≤ n) :
    InjectiveMinorSet 4 n ↔ 13 ≤ n := by
  constructor
  · intro hinj
    by_cases h : 13 ≤ n
    · exact h
    · exact False.elim (theorem2_k4_lower_bound_impl.2.2.2.2.2.2 n hn (by omega) hinj)
  · exact injectiveMinorSet_propagate (k := 4) (n₀ := 13) (by omega) (by omega) hbase
      (fun n' h1 h2 => htriples n' h1 (by omega)) n

/-- Atomic threshold reduction for `k = 5` (`N(5) = 15`). -/
theorem k5_threshold_of_base (hbase : InjectiveMinorSet 5 15)
    (htriples : ∀ n', 15 ≤ n' → n' ≤ 33 → AllTriplesSeparated 5 n')
    (n : Nat) (hn : 2 ≤ n) :
    InjectiveMinorSet 5 n ↔ 15 ≤ n := by
  constructor
  · intro hinj
    by_cases h : 15 ≤ n
    · exact h
    · exact False.elim ((theorem4_general_lower_bound_impl.2 5 n (by omega) hn (by omega)).2 hinj)
  · exact injectiveMinorSet_propagate (k := 5) (n₀ := 15) (by omega) (by omega) hbase
      (fun n' h1 h2 => htriples n' h1 (by omega)) n

/-- Atomic threshold reduction for `k = 6` (`N(6) = 18`). -/
theorem k6_threshold_of_base (hbase : InjectiveMinorSet 6 18)
    (htriples : ∀ n', 18 ≤ n' → n' ≤ 46 → AllTriplesSeparated 6 n')
    (n : Nat) (hn : 2 ≤ n) :
    InjectiveMinorSet 6 n ↔ 18 ≤ n := by
  constructor
  · intro hinj
    by_cases h : 18 ≤ n
    · exact h
    · exact False.elim ((theorem4_general_lower_bound_impl.2 6 n (by omega) hn (by omega)).2 hinj)
  · exact injectiveMinorSet_propagate (k := 6) (n₀ := 18) (by omega) (by omega) hbase
      (fun n' h1 h2 => htriples n' h1 (by omega)) n

end SytHookConjectureRefutation.MaxLean

