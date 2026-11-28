/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache-2.0 license.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.MaxLeanSYTSparse

/-!
# Pure-Kernel Polynomial-Hash Sparse `SYTTrie` Multiset Engine (`mM_k`)

Certifies `InjectiveMinorMultiset k n` over any `CollidingCover k n C` without witness tables:
* `weightedMinorSum f k T`: exact linear functional `∑_U minorCount k T U * f U`, proved
  invariant under `EqualMinorMultisets k T₁ T₂` for any `f : Tableau → Nat`;
* `buildMultisetTrie f n₀ k tabs`: sparse bottom-up `SYTTrie` evaluating `weightedMinorSum f k`
  in `O(1)` per reachable subtableau using unboxed 64-bit arithmetic;
* `checkMultisetInjective n₀ k C`: checks that within every class `cls ∈ C`, all tableaux receive
  distinct `weightedMinorSum (tabWeight n₀) k` signatures -> proves `InjectiveMinorMultiset k (n₀ + k)`!
* `not_injectiveMinorMultiset_of_pair`: certifies `¬ InjectiveMinorMultiset k (n₀ + k)` from a
  single explicit counterexample pair checked on `allSYT n₀` (`|YT(3)| = 4`).

Pure core Lean 4 (zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only).
-/

@[expose] public section

namespace SytHookConjectureRefutation.MaxLean

open SytHookConjectureRefutation

/-! ### 1. Linear Functional `weightedMinorSum` and Multiset Invariance -/

def weightedMinorSum (f : Tableau → Nat) : Nat → Tableau → Nat
  | 0, T => f T
  | k + 1, T => sumRange 1 (totalCells T) fun m => weightedMinorSum f k (deleteEntry T m)

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

theorem sumRange_congr (start count : Nat) (f g : Nat → Nat)
    (h : ∀ m, start ≤ m → m < start + count → f m = g m) :
    sumRange start count f = sumRange start count g := by
  induction count generalizing start with
  | zero => rfl
  | succ c' ih =>
      simp only [sumRange, h start (Nat.le_refl _) (by omega)]
      congr 1; exact ih (start + 1) (fun m h1 h2 => h m (by omega) (by omega))

theorem sumRange_add (start count : Nat) (f g : Nat → Nat) :
    sumRange start count (fun m => f m + g m) =
      sumRange start count f + sumRange start count g := by
  induction count generalizing start with
  | zero => rfl
  | succ c' ih =>
      simp only [sumRange, ih (start + 1)]; omega

theorem sumRange_zero (start count : Nat) :
    sumRange start count (fun _ => 0) = 0 := by
  induction count generalizing start with
  | zero => rfl
  | succ c' ih => simp only [sumRange, ih (start + 1)]

theorem sumRange_mul_right (start count : Nat) (f : Nat → Nat) (c : Nat) :
    sumRange start count (fun m => f m * c) = (sumRange start count f) * c := by
  induction count generalizing start with
  | zero => simp [sumRange]
  | succ c' ih =>
      simp only [sumRange, ih (start + 1), Nat.add_mul]

theorem sumRange_listSum_comm (start count : Nat) (L : List Tableau) (g : Nat → Tableau → Nat) :
    sumRange start count (fun m => listSum (L.map (g m))) =
      listSum (L.map fun U => sumRange start count (fun m => g m U)) := by
  induction L with
  | nil =>
      simp only [List.map_nil, listSum]
      exact sumRange_zero start count
  | cons U rest ih =>
      simp only [List.map_cons, listSum, sumRange_add, ih]

theorem sumRange_split_last (start count : Nat) (f : Nat → Nat) :
    sumRange start (count + 1) f = sumRange start count f + f (start + count) := by
  induction count generalizing start with
  | zero => simp [sumRange]
  | succ c' ih =>
      rw [show c' + 1 + 1 = (c' + 1) + 1 by omega]
      conv => lhs; unfold sumRange
      conv => rhs; arg 1; unfold sumRange
      have hrec := ih (start + 1)
      rw [show start + 1 + c' = start + (c' + 1) by omega] at hrec
      rw [hrec]; omega

theorem listSum_eq_zero_of_all_zero {L : List Tableau} {g : Tableau → Nat}
    (h : ∀ U ∈ L, g U = 0) : listSum (L.map g) = 0 := by
  induction L with
  | nil => rfl
  | cons U rest ih =>
      simp only [List.map_cons, listSum, h U (List.mem_cons_self ..),
        ih (fun V hV => h V (List.mem_cons_of_mem _ hV))]

theorem listSum_indicator {L : List Tableau} {T : Tableau} {f : Tableau → Nat}
    (hnd : L.Nodup) (hmem : T ∈ L) :
    listSum (L.map fun U => minorCount 0 T U * f U) = f T := by
  induction L with
  | nil => cases hmem
  | cons U rest ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, listSum]
      rcases List.mem_cons.mp hmem with rfl | hrest
      · have h0 : listSum (rest.map fun V => minorCount 0 T V * f V) = 0 := by
          apply listSum_eq_zero_of_all_zero
          intro V hV
          have hne : T ≠ V := fun he => hnd.1 (he ▸ hV)
          simp [minorCount, hne]
        rw [h0]; simp [minorCount]
      · have hne : T ≠ U := fun he => hnd.1 (he ▸ hrest)
        rw [ih hnd.2 hrest]; simp [minorCount, hne]

theorem isKMinor_isSYT_gen :
    ∀ {k n₀ : Nat} {T U : Tableau}, IsSYT (n₀ + k) T → IsKMinor k T U → IsSYT n₀ U := by
  intro k; induction k with
  | zero =>
      intro n₀ T U hT hkm; cases hkm; simpa using hT
  | succ k' ih =>
      intro n₀ T U hT hkm
      cases hkm with
      | succ m hm1 hmn hrest =>
          have htc := isSYT_totalCells hT
          rw [htc] at hmn
          have hT' : IsSYT (n₀ + k' + 1) T := by simpa [Nat.add_assoc] using hT
          exact ih (deleteEntry_isSYT_and_shape hT' hm1 (by omega)).1 hrest

def nodupTabs : List Tableau → List Tableau
  | [] => []
  | T :: rest =>
      let r := nodupTabs rest
      if memTab T r then r else T :: r

theorem mem_nodupTabs (L : List Tableau) (T : Tableau) : T ∈ nodupTabs L ↔ T ∈ L := by
  induction L generalizing T with
  | nil => simp [nodupTabs]
  | cons X rest ih =>
      simp only [nodupTabs, List.mem_cons]
      cases hm : memTab X (nodupTabs rest) with
      | true =>
          have hX : X ∈ rest := (ih X).mp ((memTab_eq_true_iff X _).mp hm)
          simp only [↓reduceIte, ih T]
          exact ⟨Or.inr, fun h => h.elim (fun he => he ▸ hX) id⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih T]

theorem nodupTabs_nodup (L : List Tableau) : (nodupTabs L).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons X rest ih =>
      simp only [nodupTabs]
      cases hm : memTab X (nodupTabs rest) with
      | true => simp only [↓reduceIte]; exact ih
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [List.nodup_cons]
          refine ⟨fun hmem => ?_, ih⟩
          rw [(memTab_eq_true_iff X _).mpr hmem] at hm; cases hm

theorem weightedMinorSum_eq_listSum (f : Tableau → Nat) (n₀ : Nat) (L : List Tableau)
    (hnd : L.Nodup) (hcov : ∀ U, IsSYT n₀ U → U ∈ L) :
    ∀ (k : Nat) (T : Tableau), IsSYT (n₀ + k) T →
      weightedMinorSum f k T = listSum (L.map fun U => minorCount k T U * f U) := by
  intro k; induction k with
  | zero =>
      intro T hT
      simp only [weightedMinorSum]
      exact (listSum_indicator hnd (hcov T (by simpa using hT))).symm
  | succ k' ih =>
      intro T hT
      have hT' : IsSYT (n₀ + k' + 1) T := by simpa [Nat.add_assoc] using hT
      have htc : totalCells T = n₀ + k' + 1 := isSYT_totalCells hT'
      simp only [weightedMinorSum, minorCount]
      have hcongr := sumRange_congr 1 (totalCells T)
        (fun m => weightedMinorSum f k' (deleteEntry T m))
        (fun m => listSum (L.map fun U => minorCount k' (deleteEntry T m) U * f U))
        (fun m hm1 hm2 => ih (deleteEntry T m)
          (deleteEntry_isSYT_and_shape hT' hm1 (by omega)).1)
      rw [hcongr, sumRange_listSum_comm]
      congr 1
      apply List.map_congr_left
      intro U _
      exact sumRange_mul_right 1 (totalCells T) (fun m => minorCount k' (deleteEntry T m) U) (f U)

/-- Any linear functional `weightedMinorSum f k` is invariant under `EqualMinorMultisets k`. -/
theorem weightedMinorSum_eq_of_equalMinorMultisets {n₀ k : Nat} (f : Tableau → Nat)
    {T₁ T₂ : Tableau} (h1 : IsSYT (n₀ + k) T₁) (h2 : IsSYT (n₀ + k) T₂)
    (heq : EqualMinorMultisets k T₁ T₂) :
    weightedMinorSum f k T₁ = weightedMinorSum f k T₂ := by
  let L := nodupTabs (allSYT n₀)
  have hcov : ∀ U, IsSYT n₀ U → U ∈ L := fun U hU =>
    (mem_nodupTabs _ U).mpr (mem_allSYT_of_isSYT n₀ U hU)
  rw [weightedMinorSum_eq_listSum f n₀ L (nodupTabs_nodup _) hcov k T₁ h1,
      weightedMinorSum_eq_listSum f n₀ L (nodupTabs_nodup _) hcov k T₂ h2]
  congr 1
  apply List.map_congr_left
  intro U _
  rw [heq U]

/-! ### 2. Sparse `SYTTrie` Evaluator for `weightedMinorSum` (64-Bit Arithmetic) -/

/-- Closed-form polynomial hash on Yamanouchi row word `sytWord n₀ T` (stays within 30 bits). -/
def wordHash (acc : Nat) : List Nat → Nat
  | [] => acc
  | r :: rs => wordHash ((acc * 131 + r + 1) % 1000000007) rs

def tabWeight (n₀ : Nat) (T : Tableau) : Nat :=
  let h := wordHash 1 (sytWord n₀ T)
  (h * h + 1000003 * h + 1) % 1000000007

/-- Sum `prev.get (sytWord n' (deleteEntry T m))` over `m = 1..n'` plus `removeMax (n' + 1) T`. -/
def sumSYTDel (prev : SYTTrie) (n' : Nat) (T : Tableau) : Nat :=
  sumRange 1 n' (fun m => prev.get (sytWord n' (deleteEntry T m))) +
  prev.get (sytWord n' (removeMax (n' + 1) T))

/-- Build a balanced sparse `SYTTrie` evaluating `weightedMinorSum f k` on `tabs` (size `n₀ + k`). -/
def buildMultisetTrie (f : Tableau → Nat) (n₀ : Nat) : Nat → List Tableau → SYTTrie
  | 0, tabs => buildSYTFromList n₀ f tabs
  | k + 1, tabs =>
      let prevTabs := collectSYTDels (n₀ + k) tabs
      let prevTr := buildMultisetTrie f n₀ k prevTabs
      buildSYTFromList (n₀ + k + 1) (sumSYTDel prevTr (n₀ + k)) tabs

theorem buildMultisetTrie_get (f : Tableau → Nat) (n₀ : Nat) :
    ∀ (k : Nat) (tabs : List Tableau),
      (∀ T ∈ tabs, IsSYT (n₀ + k) T) →
      ∀ T ∈ tabs, (buildMultisetTrie f n₀ k tabs).get (sytWord (n₀ + k) T) = weightedMinorSum f k T := by
  intro k; induction k with
  | zero =>
      intro tabs hall T hT
      simp only [buildMultisetTrie, Nat.add_zero, weightedMinorSum]
      exact (buildSYTFromList_get n₀ f tabs (fun X hX => by simpa using hall X hX)).2.1 T hT
  | succ k' ih =>
      intro tabs hall T hT
      have hall' : ∀ X ∈ tabs, IsSYT (n₀ + k' + 1) X := fun X hX => by
        simpa [Nat.add_assoc] using hall X hX
      have hT' := hall' T hT
      have hprev := collectSYTDels_spec (n₀ + k') tabs hall'
      have hih := ih (collectSYTDels (n₀ + k') tabs) hprev.1
      simp only [buildMultisetTrie]
      rw [show n₀ + (k' + 1) = n₀ + k' + 1 by omega]
      rw [(buildSYTFromList_get (n₀ + k' + 1) _ tabs hall').2.1 T hT]
      unfold sumSYTDel weightedMinorSum
      have htc : totalCells T = n₀ + k' + 1 := isSYT_totalCells hT'
      rw [htc, sumRange_split_last, show 1 + (n₀ + k') = n₀ + k' + 1 by omega]
      have hrm_eq : deleteEntry T (n₀ + k' + 1) = removeMax (n₀ + k' + 1) T := by
        cases h0 : n₀ + k' with
        | zero =>
            have hT1 : T = [[1]] := isSYT_one_unique (by rwa [h0] at hT')
            subst hT1; rfl
        | succ _ => rw [← h0]; exact deleteEntry_max_eq_removeMax (n := n₀ + k' + 1) (by omega) hT'
      have hTd := hprev.2 T hT
      rw [hrm_eq, hih _ hTd.1]
      congr 1
      apply sumRange_congr
      intro m hm1 hm2
      exact hih _ (hTd.2 m hm1 (by omega))

/-! ### 3. Pure-Kernel Multiset Injectivity Checker Over Any `CollidingCover` -/

/-- Check that a sorted keyed list contains no two distinct tableaux with the same key. -/
def noDistinctSameKey : List (Nat × Tableau) → Bool
  | [] => true
  | [_] => true
  | (k₁, T₁) :: (k₂, T₂) :: rest =>
      (if k₁ = k₂ then decide (T₁ = T₂) else true) && noDistinctSameKey ((k₂, T₂) :: rest)

theorem noDistinctSameKey_sound :
    ∀ (xs : List (Nat × Tableau)),
      isSortedKeyed xs = true →
      noDistinctSameKey xs = true →
      ∀ k T₁ T₂, (k, T₁) ∈ xs → (k, T₂) ∈ xs → T₁ = T₂ := by
  intro xs; induction xs with
  | nil => intro _ _ _ _ _ h1 _; cases h1
  | cons p rest ih =>
      rcases p with ⟨k0, T0⟩
      intro hsorted hnd k T₁ T₂ h1 h2
      have htail : ∀ T, (k0, T) ∈ rest → T = T0 := by
        clear h1 h2 ih
        induction rest generalizing k0 T0 with
        | nil => intro _ hm; cases hm
        | cons q qs ihr =>
            rcases q with ⟨k1, T1⟩
            simp only [isSortedKeyed, noDistinctSameKey, Bool.and_eq_true, decide_eq_true_eq] at hsorted hnd
            intro T hm
            by_cases hk01 : k0 = k1
            · subst hk01
              simp only [↓reduceIte, decide_eq_true_eq] at hnd
              rcases List.mem_cons.mp hm with heq | hqs
              · injection heq with _ ht; rw [ht, ← hnd.1]
              · have := ihr k0 T1 hsorted.2 hnd.2 T hqs; rw [this, ← hnd.1]
            · rcases List.mem_cons.mp hm with heq | hqs
              · injection heq with hk _; exact absurd hk hk01
              · have hle := isSortedKeyed_head_le_all hsorted.2 (k0, T) hqs
                dsimp only at hle; have := hsorted.1; omega
      have hs_rest : isSortedKeyed rest = true := by
        cases rest with
        | nil => rfl
        | cons q qs => simp only [isSortedKeyed, Bool.and_eq_true] at hsorted; exact hsorted.2
      have hnd_rest : noDistinctSameKey rest = true := by
        cases rest with
        | nil => rfl
        | cons q qs => simp only [noDistinctSameKey, Bool.and_eq_true] at hnd; exact hnd.2
      rcases List.mem_cons.mp h1 with heq1 | hr1 <;> rcases List.mem_cons.mp h2 with heq2 | hr2
      · injection heq1 with _ h1t; injection heq2 with _ h2t; rw [h1t, h2t]
      · injection heq1 with hk h1t; subst hk; rw [h1t]; exact (htail T₂ hr2).symm
      · injection heq2 with hk h2t; subst hk; rw [h2t]; exact htail T₁ hr1
      · exact ih hs_rest hnd_rest k T₁ T₂ hr1 hr2

/-- Single-evaluation pure-kernel check proving `InjectiveMinorMultiset k (n₀ + k)`
given any `CollidingCover k (n₀ + k) C`. -/
def checkMultisetInjective (n₀ k : Nat) (C : List (List Tableau)) : Bool :=
  let n := n₀ + k
  let tabs := C.flatten
  tabs.all (isSYTBool n) &&
  let tr := buildMultisetTrie (tabWeight n₀) n₀ k tabs
  C.all fun cls =>
    let scls := sortKeyed (cls.map fun T => (tr.get (sytWord n T), T))
    isSortedKeyed scls && noDistinctSameKey scls

theorem injectiveMinorMultiset_of_cover (n₀ k : Nat) {C : List (List Tableau)}
    (hC : CollidingCover k (n₀ + k) C)
    (hok : checkMultisetInjective n₀ k C = true) :
    InjectiveMinorMultiset k (n₀ + k) := by
  simp only [checkMultisetInjective, Bool.and_eq_true, List.all_eq_true] at hok
  rcases hok with ⟨hvalid, hcls_ok⟩
  have hall : ∀ T ∈ C.flatten, IsSYT (n₀ + k) T := fun T hT =>
    isSYT_of_isSYTBool (n₀ + k) T (hvalid T hT)
  intro T₁ T₂ h1 h2 hmm
  by_cases hteq : T₁ = T₂
  · exact hteq
  · exfalso
    rcases hC T₁ T₂ h1 h2 hteq (equalMinorSets_of_equalMinorMultisets hmm) with ⟨cls, hcls, hm1, hm2⟩
    have hc := hcls_ok cls hcls
    let tr := buildMultisetTrie (tabWeight n₀) n₀ k C.flatten
    let scls := sortKeyed (cls.map fun T => (tr.get (sytWord (n₀ + k) T), T))
    have hget1 : tr.get (sytWord (n₀ + k) T₁) = weightedMinorSum (tabWeight n₀) k T₁ :=
      buildMultisetTrie_get (tabWeight n₀) n₀ k C.flatten hall T₁ (List.mem_flatten.mpr ⟨cls, hcls, hm1⟩)
    have hget2 : tr.get (sytWord (n₀ + k) T₂) = weightedMinorSum (tabWeight n₀) k T₂ :=
      buildMultisetTrie_get (tabWeight n₀) n₀ k C.flatten hall T₂ (List.mem_flatten.mpr ⟨cls, hcls, hm2⟩)
    have hkey_eq : tr.get (sytWord (n₀ + k) T₁) = tr.get (sytWord (n₀ + k) T₂) := by
      rw [hget1, hget2]
      exact weightedMinorSum_eq_of_equalMinorMultisets (tabWeight n₀) h1 h2 hmm
    have hs1 : (tr.get (sytWord (n₀ + k) T₁), T₁) ∈ scls := by
      dsimp only [scls]; rw [mem_sortKeyed, List.mem_map]; exact ⟨T₁, hm1, rfl⟩
    have hs2 : (tr.get (sytWord (n₀ + k) T₁), T₂) ∈ scls := by
      dsimp only [scls]; rw [mem_sortKeyed, List.mem_map]
      exact ⟨T₂, hm2, by dsimp only [tr]; rw [hkey_eq]⟩
    exact hteq (noDistinctSameKey_sound scls hc.1 hc.2 _ T₁ T₂ hs1 hs2)

/-! ### 4. Small-Pair Lower-Bound Verifier (`¬ InjectiveMinorMultiset k (n₀ + k)`) -/

def checkEqualMinorMultisetsOn (n₀ k : Nat) (T₁ T₂ : Tableau) : Bool :=
  isSYTBool (n₀ + k) T₁ &&
  isSYTBool (n₀ + k) T₂ &&
  decide (T₁ ≠ T₂) &&
  (allSYT n₀).all fun U => decide (minorCount k T₁ U = minorCount k T₂ U)

theorem not_injectiveMinorMultiset_of_pair (n₀ k : Nat) (T₁ T₂ : Tableau)
    (hok : checkEqualMinorMultisetsOn n₀ k T₁ T₂ = true) :
    ¬ InjectiveMinorMultiset k (n₀ + k) := by
  simp only [checkEqualMinorMultisetsOn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  rcases hok with ⟨⟨⟨h1b, h2b⟩, hne⟩, hall⟩
  have h1 := isSYT_of_isSYTBool (n₀ + k) T₁ h1b
  have h2 := isSYT_of_isSYTBool (n₀ + k) T₂ h2b
  intro hinj
  apply hne
  apply hinj T₁ T₂ h1 h2
  intro U
  by_cases hU : IsSYT n₀ U
  · exact hall U (mem_allSYT_of_isSYT n₀ U hU)
  · have hz1 : minorCount k T₁ U = 0 := by
      by_cases hp : 0 < minorCount k T₁ U
      · exact False.elim (hU (isKMinor_isSYT_gen h1 ((minorCount_pos_iff_isKMinor k T₁ U).mp hp)))
      · omega
    have hz2 : minorCount k T₂ U = 0 := by
      by_cases hp : 0 < minorCount k T₂ U
      · exact False.elim (hU (isKMinor_isSYT_gen h2 ((minorCount_pos_iff_isKMinor k T₂ U).mp hp)))
      · omega
    rw [hz1, hz2]

end SytHookConjectureRefutation.MaxLean
