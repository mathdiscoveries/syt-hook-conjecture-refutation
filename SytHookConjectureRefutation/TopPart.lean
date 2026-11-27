/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.Defs
public import SytHookConjectureRefutation.Basic
public import SytHookConjectureRefutation.TwoRow

namespace SytHookConjectureRefutation

def relabelAfterDelete (d : Nat) (U : Tableau) : Tableau :=
  U.map (fun row => row.map (decIfGt d))

theorem decIfGt_gt (m v : Nat) (h : m < v) : decIfGt m v = v - 1 := by
  cases v with
  | zero => omega
  | succ v' => simp [decIfGt, h]

theorem decIfGt_le (m v : Nat) (h : v ≤ m) : decIfGt m v = v := by
  cases v with
  | zero => rfl
  | succ v' => simp [decIfGt, show ¬ (m < v' + 1) by omega]

/-! ### 1. TopState List & Marked-Cell Helpers -/

theorem beqTopState_eq_true_iff (a b : TopState) : beqTopState a b = true ↔ a = b := by
  cases a; cases b
  simp [beqTopState]

theorem memTopState_eq_true_iff (x : TopState) (xs : List TopState) :
    memTopState x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [memTopState]
  | cons y ys ih =>
      simp only [memTopState, List.mem_cons]
      cases h : beqTopState x y with
      | true =>
          have heq := (beqTopState_eq_true_iff x y).mp h
          subst heq; simp
      | false =>
          have hne : x ≠ y := fun heq => by
            subst heq
            have ht := (beqTopState_eq_true_iff x x).mpr rfl
            rw [ht] at h; cases h
          simp [ih, hne]

theorem mem_dedupTopStates (xs : List TopState) (x : TopState) :
    x ∈ dedupTopStates xs ↔ x ∈ xs := by
  induction xs generalizing x with
  | nil => simp [dedupTopStates]
  | cons y ys ih =>
      simp only [dedupTopStates, List.mem_cons]
      cases hm : memTopState y (dedupTopStates ys) with
      | true =>
          have hy : y ∈ ys := (ih y).mp ((memTopState_eq_true_iff y _).mp hm)
          simp only [↓reduceIte, ih x]
          constructor
          · intro hx; exact Or.inr hx
          · intro hx; rcases hx with rfl | hx; exact hy; exact hx
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih x]

theorem memCell_eq_true_iff (rc : Nat × Nat) (xs : List (Nat × Nat)) :
    memCell rc xs = true ↔ rc ∈ xs := by
  induction xs with
  | nil => simp [memCell]
  | cons p ps ih =>
      simp only [memCell, List.mem_cons]
      by_cases h : p = rc
      · subst h; simp
      · have hne : rc ≠ p := fun heq => h heq.symm
        simp [h, hne, ih]

theorem memCell_eq_false_iff (rc : Nat × Nat) (xs : List (Nat × Nat)) :
    memCell rc xs = false ↔ rc ∉ xs := by
  cases h : memCell rc xs
  · simp [← memCell_eq_true_iff, h]
  · simp [← memCell_eq_true_iff, h]

theorem indexOfCell_eq_some_iff (rc : Nat × Nat) (base : Nat) (mk : List (Nat × Nat)) (k : Nat) :
    indexOfCell rc base mk = some k ↔
    ∃ idx, k = base + idx ∧ listGetOpt mk idx = some rc ∧ ∀ j < idx, listGetOpt mk j ≠ some rc := by
  induction mk generalizing base with
  | nil =>
      simp [indexOfCell, listGetOpt]
  | cons p ps ih =>
      simp only [indexOfCell]
      by_cases h : p = rc
      · subst h
        simp only [↓reduceIte, Option.some.injEq]
        constructor
        · intro hk; exact ⟨0, by omega, rfl, fun j hj => by omega⟩
        · rintro ⟨idx, hk, hget, hfirst⟩
          cases idx with
          | zero => omega
          | succ idx' => exact absurd rfl (hfirst 0 (by omega))
      · simp only [h, ↓reduceIte]
        rw [ih (base + 1)]
        constructor
        · rintro ⟨idx, hk, hget, hfirst⟩
          refine ⟨idx + 1, by omega, hget, fun j hj => ?_⟩
          cases j with
          | zero => simp [listGetOpt, h]
          | succ j' => exact hfirst j' (by omega)
        · rintro ⟨idx, hk, hget, hfirst⟩
          cases idx with
          | zero => simp [listGetOpt] at hget; exact absurd hget h
          | succ idx' =>
              exact ⟨idx', by omega, hget, fun j hj => hfirst (j + 1) (by omega)⟩

theorem indexOfCell_eq_none_iff (rc : Nat × Nat) (base : Nat) (mk : List (Nat × Nat)) :
    indexOfCell rc base mk = none ↔ rc ∉ mk := by
  induction mk generalizing base with
  | nil => simp [indexOfCell]
  | cons p ps ih =>
      simp only [indexOfCell, List.mem_cons]
      by_cases h : p = rc
      · subst h; simp
      · have hne : rc ≠ p := fun heq => h heq.symm
        simp [h, hne, ih (base + 1)]

theorem replaceCell_length (old new : Nat × Nat) (mk : List (Nat × Nat)) :
    (replaceCell old new mk).length = mk.length := by
  induction mk with
  | nil => rfl
  | cons p ps ih => simp [replaceCell, ih]

theorem listGetOpt_replaceCell (old new : Nat × Nat) (mk : List (Nat × Nat)) (i : Nat) :
    listGetOpt (replaceCell old new mk) i =
      (listGetOpt mk i).map (fun p => if p = old then new else p) := by
  induction mk generalizing i with
  | nil => cases i <;> rfl
  | cons p ps ih =>
      cases i with
      | zero => rfl
      | succ i' => exact ih i'

theorem mem_rowCells_iff (r c len : Nat) (p : Nat × Nat) :
    p ∈ rowCells r c len ↔ p.1 = r ∧ c ≤ p.2 ∧ p.2 < c + len := by
  induction len generalizing c with
  | zero => simp [rowCells]
  | succ len' ih =>
      simp only [rowCells, List.mem_cons, ih]
      rcases p with ⟨pr, pc⟩
      constructor
      · rintro (heq | ⟨h1, h2, h3⟩)
        · injection heq with h1 h2; omega
        · omega
      · rintro ⟨h1, h2, h3⟩
        by_cases h : pc = c
        · left; exact Prod.ext h1 h
        · right; omega

theorem mem_diagramCellsAux_iff (base : Nat) (lam : List Nat) (p : Nat × Nat) :
    p ∈ diagramCellsAux base lam ↔
    base ≤ p.1 ∧ p.2 < shapeRowLen lam (p.1 - base) := by
  induction lam generalizing base with
  | nil =>
      simp [diagramCellsAux, shapeRowLen]
  | cons a rest ih =>
      simp only [diagramCellsAux, List.mem_append, mem_rowCells_iff, ih]
      rcases p with ⟨pr, pc⟩
      simp only []
      constructor
      · rintro (⟨h1, _, h3⟩ | ⟨h1, h2⟩)
        · subst h1
          simp [shapeRowLen]; omega
        · have hsub : pr - base = (pr - (base + 1)) + 1 := by omega
          rw [hsub]
          simp [shapeRowLen] at h2 ⊢
          exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        by_cases heq : pr = base
        · subst heq
          left
          simp [shapeRowLen] at h2
          exact ⟨rfl, Nat.zero_le _, by omega⟩
        · right
          have hsub : pr - base = (pr - (base + 1)) + 1 := by omega
          rw [hsub] at h2
          simp [shapeRowLen] at h2 ⊢
          exact ⟨by omega, h2⟩

theorem collectMarkedCells_props {n : Nat} {T : Tableau} (hT : IsSYT n T)
    (start count : Nat) (hs : 1 ≤ start) (hsc : start + count ≤ n + 1) :
    (collectMarkedCells T start count).length = count ∧
    (∀ i rc, listGetOpt (collectMarkedCells T start count) i = some rc ↔
      i < count ∧ entryAt T rc.1 rc.2 = some (start + i)) := by
  induction count generalizing start with
  | zero =>
      simp [collectMarkedCells, listGetOpt]
  | succ count' ih =>
      rcases hT.2.2.1 start hs (by omega) with ⟨r0, c0, hget0, huniq0⟩
      have hfind0 := findEntry_of_isSYT hT hget0
      have hrec := ih (start + 1) (by omega) (by omega)
      simp only [collectMarkedCells, hfind0, List.length_cons, hrec.1, true_and]
      intro i rc
      cases i with
      | zero =>
          simp only [listGetOpt, Option.some.injEq, Nat.add_zero]
          constructor
          · intro heq; subst heq; exact ⟨by omega, hget0⟩
          · rintro ⟨_, hget⟩
            rcases huniq0 rc.1 rc.2 hget with ⟨hr, hc⟩
            exact Prod.ext hr.symm hc.symm
      | succ i' =>
          simp only [listGetOpt]
          rw [hrec.2 i' rc]
          constructor
          · rintro ⟨hlt, hget⟩; exact ⟨by omega, by rwa [show start + 1 + i' = start + (i' + 1) by omega] at hget⟩
          · rintro ⟨hlt, hget⟩; exact ⟨by omega, by rwa [show start + (i' + 1) = start + 1 + i' by omega] at hget⟩

theorem mem_collectMarkedCells_iff {n : Nat} {T : Tableau} (hT : IsSYT n T)
    (start count : Nat) (hs : 1 ≤ start) (hsc : start + count ≤ n + 1) (rc : Nat × Nat) :
    rc ∈ collectMarkedCells T start count ↔
    ∃ e, start ≤ e ∧ e < start + count ∧ entryAt T rc.1 rc.2 = some e := by
  have hp := (collectMarkedCells_props hT start count hs hsc).2
  rw [mem_iff_listGetOpt]
  constructor
  · rintro ⟨i, hi⟩
    rcases (hp i rc).mp hi with ⟨hlt, hget⟩
    exact ⟨start + i, by omega, by omega, hget⟩
  · rintro ⟨e, hlo, hhi, hget⟩
    refine ⟨e - start, (hp (e - start) rc).mpr ⟨by omega, ?_⟩⟩
    rwa [show start + (e - start) = e by omega]

theorem collectMarkedCells_add (T : Tableau) (start a b : Nat) :
    collectMarkedCells T start (a + b) =
      collectMarkedCells T start a ++ collectMarkedCells T (start + a) b := by
  induction a generalizing start with
  | zero => simp [collectMarkedCells]
  | succ a' ih =>
      rw [show a' + 1 + b = (a' + b) + 1 by omega]
      simp only [collectMarkedCells]
      cases findEntry T start with
      | none =>
          rw [ih (start + 1), show start + 1 + a' = start + (a' + 1) by omega]
      | some rc =>
          simp only [List.cons_append]
          rw [ih (start + 1), show start + 1 + a' = start + (a' + 1) by omega]

theorem reverse_take_reverse_append {α : Type} (xs ys : List α) :
    ((xs ++ ys).reverse.take ys.length).reverse = ys := by
  rw [List.reverse_append]
  have hlen : ys.reverse.length = ys.length := List.length_reverse
  rw [← hlen, List.take_left, List.reverse_reverse]

theorem cutTopState_topPartFrom {u m u' J' : Nat} {U : Tableau}
    (hU : IsSYT (u + m) U) (hsum : u' + J' = u + m) (hle : u' ≤ u) :
    cutTopState m (topPartFrom u' J' U) = topPartFrom u m U := by
  simp only [cutTopState, topPartFrom]
  have hJ : J' = (u - u') + m := by omega
  rw [hJ, collectMarkedCells_add]
  have hst : u' + 1 + (u - u') = u + 1 := by omega
  rw [hst]
  have hlen := (collectMarkedCells_props hU (u + 1) m (by omega) (by omega)).1
  have hrev := reverse_take_reverse_append
    (collectMarkedCells U (u' + 1) (u - u')) (collectMarkedCells U (u + 1) m)
  rw [hlen] at hrev
  rw [hrev]

theorem collectMarkedCells_of_spec {n' start count : Nat} {U' : Tableau}
    (hU : IsSYT n' U') (hs : 1 ≤ start) (hsc : start + count ≤ n' + 1)
    (mk : List (Nat × Nat)) (hlen : mk.length = count)
    (hspec : ∀ i rc, listGetOpt mk i = some rc → entryAt U' rc.1 rc.2 = some (start + i)) :
    collectMarkedCells U' start count = mk := by
  have hp := collectMarkedCells_props hU start count hs hsc
  apply listGetOpt_ext
  intro i
  by_cases hi : i < count
  · rcases (listGetOpt_isSome_iff mk i).mpr (by omega) with ⟨rc, hrc⟩
    rw [hrc]
    exact (hp.2 i rc).mpr ⟨hi, hspec i rc hrc⟩
  · have h1 : listGetOpt (collectMarkedCells U' start count) i = none :=
      (listGetOpt_none_iff _ i).mpr (by rw [hp.1]; omega)
    have h2 : listGetOpt mk i = none :=
      (listGetOpt_none_iff _ i).mpr (by omega)
    rw [h1, h2]

theorem isUnmarkedCell_topPartFrom_iff {u J : Nat} {T : Tableau} (hT : IsSYT (u + J) T) (r c : Nat) :
    isUnmarkedCell (topPartFrom u J T) r c = true ↔
    ∃ e, e ≤ u ∧ entryAt T r c = some e := by
  dsimp only [isUnmarkedCell, topPartFrom]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', memCell_eq_false_iff]
  rw [mem_collectMarkedCells_iff hT (u + 1) J (by omega) (by omega)]
  constructor
  · rintro ⟨hlt, hnot⟩
    rcases (entryAt_isSome_iff T r c).mpr hlt with ⟨e, he⟩
    have hbd := hT.2.1 r c e he
    refine ⟨e, ?_, he⟩
    by_cases hle : e ≤ u
    · exact hle
    · exfalso; exact hnot ⟨e, by omega, by omega, he⟩
  · rintro ⟨e, hle, he⟩
    refine ⟨entryAt_lt_shapeRowLen he, ?_⟩
    rintro ⟨e', hlo, _, he'⟩
    rw [he] at he'; injection he' with heq; omega

/-! ### 2. Jeu de Taquin ↔ `topSlideLoop` Simulation and Claim L6 -/

def ValsSpec (n d u : Nat) (vals : List Nat) : Prop :=
  (∀ i v, listGetOpt vals i = some v → u < v ∧ v ≤ n ∧ v ≠ d) ∧
  (∀ i j v₁ v₂, i < j → listGetOpt vals i = some v₁ → listGetOpt vals j = some v₂ → v₁ < v₂) ∧
  (∀ e, u < e → e ≤ n → e ≠ d → ∃ i, listGetOpt vals i = some e)

def MarkedZoneInv (n d u : Nat) (vals : List Nat) (T : Tableau) (mk : List (Nat × Nat)) (r c : Nat) : Prop :=
  IsPuncturedSYT n d T r c ∧
  ValsSpec n d u vals ∧
  mk.length = vals.length ∧
  (∀ i rc v, listGetOpt mk i = some rc → listGetOpt vals i = some v →
    rc ≠ (r, c) ∧ entryAt T rc.1 rc.2 = some v) ∧
  (∀ i j e, r ≤ i → c ≤ j → (i ≠ r ∨ j ≠ c) → entryAt T i j = some e → u < e)

theorem markedZone_indexOf_iff {n d u : Nat} {vals : List Nat} {T : Tableau}
    {mk : List (Nat × Nat)} {r c : Nat} (hinv : MarkedZoneInv n d u vals T mk r c)
    {i j e : Nat} (hne : i ≠ r ∨ j ≠ c) (he : entryAt T i j = some e) (hu : u < e) :
    ∃ idx, listGetOpt vals idx = some e ∧ listGetOpt mk idx = some (i, j) ∧
      indexOfCell (i, j) 0 mk = some idx := by
  rcases hinv with ⟨hP, ⟨hvbd, hvinc, hvsurj⟩, hlen, hmk, _⟩
  have hbd := hP.2.2.1 i j e hne he
  rcases hvsurj e hu hbd.2.1 hbd.2.2 with ⟨idx, hvi⟩
  have hidx_lt : idx < vals.length := listGetOpt_length_lt hvi
  rcases (listGetOpt_isSome_iff mk idx).mpr (by omega) with ⟨rc, hrc⟩
  rcases hmk idx rc e hrc hvi with ⟨hrc_ne, hrc_get⟩
  rcases hP.2.2.2.1 e hbd.1 hbd.2.1 hbd.2.2 with ⟨r0, c0, _, _, huniq⟩
  have h1 := huniq i j hne he
  have h2 := huniq rc.1 rc.2 (ne_or_of_not_and (fun ⟨ha, hb⟩ => hrc_ne (Prod.ext ha hb))) hrc_get
  have hrceq : rc = (i, j) := Prod.ext (by omega) (by omega)
  subst hrceq
  refine ⟨idx, hvi, hrc, (indexOfCell_eq_some_iff (i, j) 0 mk idx).mpr ⟨idx, by omega, hrc, ?_⟩⟩
  intro k hk hgetk
  have hk_lt : k < vals.length := by have := listGetOpt_length_lt hgetk; omega
  rcases (listGetOpt_isSome_iff vals k).mpr hk_lt with ⟨vk, hvk⟩
  rcases hmk k (i, j) vk hgetk hvk with ⟨_, hgetvk⟩
  rw [he] at hgetvk; injection hgetvk with hveq; subst hveq
  have hlt := hvinc k idx e e hk hvk hvi; omega

theorem markedZone_step_right {n d u : Nat} {vals : List Nat} {T : Tableau}
    {mk : List (Nat × Nat)} {r c vR : Nat} (hinv : MarkedZoneInv n d u vals T mk r c)
    (hR : entryAt T r (c + 1) = some vR)
    (hD : ∀ vD, entryAt T (r + 1) c = some vD → vR < vD) :
    MarkedZoneInv n d u vals (setCell T r c vR) (replaceCell (r, c + 1) (r, c) mk) r (c + 1) := by
  rcases hinv with ⟨hP, hV, hlen, hmk, hquad⟩
  have hP' := isPuncturedSYT_step_right hP hR hD
  refine ⟨hP', hV, by rw [replaceCell_length, hlen], ?_, ?_⟩
  · intro idx rc v hgetmk' hgetv
    rw [listGetOpt_replaceCell] at hgetmk'
    cases hgetmk : listGetOpt mk idx with
    | none => rw [hgetmk] at hgetmk'; simp at hgetmk'
    | some p =>
        rw [hgetmk] at hgetmk'; simp only [Option.map_some, Option.some.injEq] at hgetmk'
        rcases hmk idx p v hgetmk hgetv with ⟨hp_ne, hp_get⟩
        by_cases hpR : p = (r, c + 1)
        · subst hpR
          simp only [↓reduceIte] at hgetmk'; subst hgetmk'
          rw [hR] at hp_get; injection hp_get with hv; subst hv
          exact ⟨fun heq => by injection heq; omega, entryAt_setCell_eq T r c vR hP.2.1⟩
        · simp only [hpR, ↓reduceIte] at hgetmk'; subst hgetmk'
          have hp_ne_rc : p.1 ≠ r ∨ p.2 ≠ c :=
            ne_or_of_not_and (fun ⟨ha, hb⟩ => hp_ne (Prod.ext ha hb))
          exact ⟨hpR, by rw [entryAt_setCell_ne T r c p.1 p.2 vR hp_ne_rc]; exact hp_get⟩
  · intro i j e hi hj hne he
    have hne_rc : i ≠ r ∨ j ≠ c := Or.inr (by omega)
    rw [entryAt_setCell_ne T r c i j vR hne_rc] at he
    exact hquad i j e hi (by omega) hne_rc he

theorem markedZone_step_down {n d u : Nat} {vals : List Nat} {T : Tableau}
    {mk : List (Nat × Nat)} {r c vD : Nat} (hinv : MarkedZoneInv n d u vals T mk r c)
    (hD : entryAt T (r + 1) c = some vD)
    (hR : ∀ vR, entryAt T r (c + 1) = some vR → vD < vR) :
    MarkedZoneInv n d u vals (setCell T r c vD) (replaceCell (r + 1, c) (r, c) mk) (r + 1) c := by
  rcases hinv with ⟨hP, hV, hlen, hmk, hquad⟩
  have hP' := isPuncturedSYT_step_down hP hD hR
  refine ⟨hP', hV, by rw [replaceCell_length, hlen], ?_, ?_⟩
  · intro idx rc v hgetmk' hgetv
    rw [listGetOpt_replaceCell] at hgetmk'
    cases hgetmk : listGetOpt mk idx with
    | none => rw [hgetmk] at hgetmk'; simp at hgetmk'
    | some p =>
        rw [hgetmk] at hgetmk'; simp only [Option.map_some, Option.some.injEq] at hgetmk'
        rcases hmk idx p v hgetmk hgetv with ⟨hp_ne, hp_get⟩
        by_cases hpD : p = (r + 1, c)
        · subst hpD
          simp only [↓reduceIte] at hgetmk'; subst hgetmk'
          rw [hD] at hp_get; injection hp_get with hv; subst hv
          exact ⟨fun heq => by injection heq; omega, entryAt_setCell_eq T r c vD hP.2.1⟩
        · simp only [hpD, ↓reduceIte] at hgetmk'; subst hgetmk'
          have hp_ne_rc : p.1 ≠ r ∨ p.2 ≠ c :=
            ne_or_of_not_and (fun ⟨ha, hb⟩ => hp_ne (Prod.ext ha hb))
          exact ⟨hpD, by rw [entryAt_setCell_ne T r c p.1 p.2 vD hp_ne_rc]; exact hp_get⟩
  · intro i j e hi hj hne he
    have hne_rc : i ≠ r ∨ j ≠ c := Or.inl (by omega)
    rw [entryAt_setCell_ne T r c i j vD hne_rc] at he
    exact hquad i j e (by omega) hj hne_rc he

theorem slideLoop_eq_topSlideLoop {n d u : Nat} {vals : List Nat}
    (fuel₁ fuel₂ : Nat) (T : Tableau) (mk : List (Nat × Nat)) (r c : Nat)
    (hinv : MarkedZoneInv n d u vals T mk r c)
    (hf1 : diagramSize (shape T) ≤ r + c + fuel₁)
    (hf2 : diagramSize (shape T) ≤ r + c + fuel₂) :
    let U := slideLoop fuel₁ T r c
    let st := topSlideLoop fuel₂ (shape T) mk r c
    shape U = st.lam ∧
    st.marked.length = vals.length ∧
    ∀ i rc v, listGetOpt st.marked i = some rc → listGetOpt vals i = some v →
      entryAt U rc.1 rc.2 = some v := by
  induction fuel₁ generalizing fuel₂ T mk r c with
  | zero =>
      rcases hinv with ⟨hP, _, hlen, hmk, _⟩
      have hrc_lt := cell_coord_sum_lt_diagramSize hP.1 r c hP.2.1
      have hnoR : ¬ (c + 1 < shapeRowLen (shape T) r) := fun h => by
        have := cell_coord_sum_lt_diagramSize hP.1 r (c + 1) h; omega
      have hnoD : ¬ (c < shapeRowLen (shape T) (r + 1)) := fun h => by
        have := cell_coord_sum_lt_diagramSize hP.1 (r + 1) c h; omega
      have hst : topSlideLoop fuel₂ (shape T) mk r c = { lam := decDiagramRow (shape T) r, marked := mk } := by
        cases fuel₂ with
        | zero => rfl
        | succ _ => simp [topSlideLoop, hnoR, hnoD]
      rw [hst]
      simp only [slideLoop]
      refine ⟨shape_removeRowLast T r, hlen, ?_⟩
      intro i rc v hgetmk hgetv
      rcases hmk i rc v hgetmk hgetv with ⟨hrc_ne, hrc_get⟩
      have hoc_c : c + 1 = shapeRowLen (shape T) r := by have := hP.2.1; omega
      have hoc_d : shapeRowLen (shape T) (r + 1) ≤ c := by omega
      have hne_or : rc.1 ≠ r ∨ rc.2 ≠ c := ne_or_of_not_and (fun ⟨ha, hb⟩ => hrc_ne (Prod.ext ha hb))
      rw [entryAt_removeRowLast_of_oc hP.1 r c hoc_c hoc_d rc.1 rc.2]
      have hnot : ¬ (rc.1 = r ∧ rc.2 = c) := not_and_of_ne_or hne_or
      simp [hnot, hrc_get]
  | succ fuel₁' ih =>
      have hP := hinv.1
      have hV := hinv.2.1
      have hlen := hinv.2.2.1
      have hmk := hinv.2.2.2.1
      have hquad := hinv.2.2.2.2
      cases hR : entryAt T r (c + 1) with
      | none =>
          have hnoR : ¬ (c + 1 < shapeRowLen (shape T) r) := by
            have := (entryAt_none_iff T r (c + 1)).mp hR; omega
          cases hD : entryAt T (r + 1) c with
          | none =>
              have hnoD : ¬ (c < shapeRowLen (shape T) (r + 1)) := by
                have := (entryAt_none_iff T (r + 1) c).mp hD; omega
              have hst : topSlideLoop fuel₂ (shape T) mk r c =
                  { lam := decDiagramRow (shape T) r, marked := mk } := by
                cases fuel₂ with
                | zero => rfl
                | succ _ => simp [topSlideLoop, hnoR, hnoD]
              rw [hst]
              simp only [slideLoop, hR, hD]
              refine ⟨shape_removeRowLast T r, hlen, ?_⟩
              intro i rc v hgetmk hgetv
              rcases hmk i rc v hgetmk hgetv with ⟨hrc_ne, hrc_get⟩
              have hoc_c : c + 1 = shapeRowLen (shape T) r := by have := hP.2.1; omega
              have hoc_d : shapeRowLen (shape T) (r + 1) ≤ c := by omega
              have hnot : ¬ (rc.1 = r ∧ rc.2 = c) := fun ⟨ha, hb⟩ => hrc_ne (Prod.ext ha hb)
              rw [entryAt_removeRowLast_of_oc hP.1 r c hoc_c hoc_d rc.1 rc.2]
              simp [hnot, hrc_get]
          | some vD =>
              have hD_in := entryAt_lt_shapeRowLen hD
              have hlt_sz := cell_coord_sum_lt_diagramSize hP.1 (r + 1) c hD_in
              cases fuel₂ with
              | zero => omega
              | succ fuel₂' =>
                  have huD : u < vD := hquad (r + 1) c vD (by omega) (Nat.le_refl c) (Or.inl (by omega)) hD
                  rcases markedZone_indexOf_iff hinv (Or.inl (by omega)) hD huD with ⟨dRank, _, _, hdIdx⟩
                  simp only [slideLoop, topSlideLoop, hR, hD, hnoR, hD_in, ↓reduceIte, hdIdx]
                  have hinv' := markedZone_step_down hinv hD (fun _ h => by rw [hR] at h; cases h)
                  have hsh := shape_setCell T r c vD
                  have hrec := ih fuel₂' (setCell T r c vD) (replaceCell (r + 1, c) (r, c) mk) (r + 1) c hinv'
                    (by rw [hsh]; omega) (by rw [hsh]; omega)
                  rw [hsh] at hrec
                  exact hrec
      | some vR =>
          have hR_in := entryAt_lt_shapeRowLen hR
          have hlt_szR := cell_coord_sum_lt_diagramSize hP.1 r (c + 1) hR_in
          cases fuel₂ with
          | zero => omega
          | succ fuel₂' =>
              have huR : u < vR := hquad r (c + 1) vR (Nat.le_refl r) (by omega) (Or.inr (by omega)) hR
              rcases markedZone_indexOf_iff hinv (Or.inr (by omega)) hR huR with ⟨rRank, hvr, _, hrIdx⟩
              cases hD : entryAt T (r + 1) c with
              | none =>
                  have hnoD : ¬ (c < shapeRowLen (shape T) (r + 1)) := by
                    have := (entryAt_none_iff T (r + 1) c).mp hD; omega
                  simp only [slideLoop, topSlideLoop, hR, hD, hR_in, hnoD, ↓reduceIte, hrIdx]
                  have hinv' := markedZone_step_right hinv hR (fun _ h => by rw [hD] at h; cases h)
                  have hsh := shape_setCell T r c vR
                  have hrec := ih fuel₂' (setCell T r c vR) (replaceCell (r, c + 1) (r, c) mk) r (c + 1) hinv'
                    (by rw [hsh]; omega) (by rw [hsh]; omega)
                  rw [hsh] at hrec
                  exact hrec
              | some vD =>
                  have hD_in := entryAt_lt_shapeRowLen hD
                  have huD : u < vD := hquad (r + 1) c vD (by omega) (Nat.le_refl c) (Or.inl (by omega)) hD
                  rcases markedZone_indexOf_iff hinv (Or.inl (by omega)) hD huD with ⟨dRank, hvd, _, hdIdx⟩
                  have hlt_iff : rRank < dRank ↔ vR < vD := by
                    constructor
                    · intro hlt; exact hV.2.1 rRank dRank vR vD hlt hvr hvd
                    · intro hlt
                      by_cases h1 : rRank < dRank
                      · exact h1
                      · by_cases h2 : rRank = dRank
                        · subst h2; rw [hvr] at hvd; injection hvd with hv; omega
                        · have := hV.2.1 dRank rRank vD vR (by omega) hvd hvr; omega
                  have hne_v : vR ≠ vD := fun heq => by
                    subst heq
                    have hbdR := hP.2.2.1 r (c + 1) vR (Or.inr (by omega)) hR
                    rcases hP.2.2.2.1 vR hbdR.1 hbdR.2.1 hbdR.2.2 with ⟨r0, c0, _, _, huniq⟩
                    have h1 := huniq r (c + 1) (Or.inr (by omega)) hR
                    have h2 := huniq (r + 1) c (Or.inl (by omega)) hD; omega
                  simp only [slideLoop, topSlideLoop, hR, hD, hR_in, hD_in, ↓reduceIte, hrIdx, hdIdx]
                  by_cases hcmp : vR < vD
                  · have hrcmp : rRank < dRank := hlt_iff.mpr hcmp
                    simp only [hcmp, hrcmp, ↓reduceIte]
                    have hinv' := markedZone_step_right hinv hR (fun vD' h => by
                      rw [hD] at h; injection h with heq; subst heq; exact hcmp)
                    have hsh := shape_setCell T r c vR
                    have hrec := ih fuel₂' (setCell T r c vR) (replaceCell (r, c + 1) (r, c) mk) r (c + 1) hinv'
                      (by rw [hsh]; omega) (by rw [hsh]; omega)
                    rw [hsh] at hrec
                    exact hrec
                  · have hrcmp : ¬ (rRank < dRank) := fun h => hcmp (hlt_iff.mp h)
                    simp only [hcmp, hrcmp, ↓reduceIte]
                    have hinv' := markedZone_step_down hinv hD (fun vR' h => by
                      rw [hR] at h; injection h with heq; subst heq; omega)
                    have hsh := shape_setCell T r c vD
                    have hrec := ih fuel₂' (setCell T r c vD) (replaceCell (r + 1, c) (r, c) mk) (r + 1) c hinv'
                      (by rw [hsh]; omega) (by rw [hsh]; omega)
                    rw [hsh] at hrec
                    exact hrec

theorem range1Aux_props (start count : Nat) :
    (range1Aux start count).length = count ∧
    ∀ i v, listGetOpt (range1Aux start count) i = some v ↔ i < count ∧ v = start + i := by
  induction count generalizing start with
  | zero => simp [range1Aux, listGetOpt]
  | succ count' ih =>
      have hrec := ih (start + 1)
      simp only [range1Aux, List.length_cons, hrec.1, true_and]
      intro i v
      cases i with
      | zero => simp [listGetOpt]; omega
      | succ i' =>
          simp only [listGetOpt]
          rw [hrec.2 i' v]
          constructor <;> rintro ⟨hlt, hv⟩ <;> exact ⟨by omega, by omega⟩

theorem deleteEntry_marked_eq_topSlide {u J idx : Nat} {T : Tableau}
    (hT : IsSYT (u + J) T) (hidx : idx < J) :
    let st := topPartFrom u J T
    ∀ r c, listGetOpt st.marked idx = some (r, c) →
      topPartFrom u (J - 1) (deleteEntry T (u + 1 + idx)) =
        topSlideLoop (diagramSize st.lam) st.lam (eraseAt st.marked idx) r c := by
  intro st r c hgetmk
  have hcm := collectMarkedCells_props hT (u + 1) J (by omega) (by omega)
  rcases (hcm.2 idx (r, c)).mp hgetmk with ⟨_, hget_rc⟩
  have hfind := findEntry_of_isSYT hT hget_rc
  have htc : totalCells T = diagramSize (shape T) := by
    simp [totalCells, shape]
  have hP := isPuncturedSYT_of_isSYT hT hget_rc
  let vals := eraseAt (range1Aux (u + 1) J) idx
  have hrp := range1Aux_props (u + 1) J
  have hvlen : vals.length = J - 1 := by
    have h1 := eraseAt_length_basic (range1Aux (u + 1) J) idx (by rw [hrp.1]; exact hidx)
    rw [hrp.1] at h1
    change (eraseAt (range1Aux (u + 1) J) idx).length = J - 1
    omega
  have hvget : ∀ i v, listGetOpt vals i = some v ↔
      i < J - 1 ∧ v = if i < idx then u + 1 + i else u + 1 + (i + 1) := by
    intro i v
    by_cases hilt : i < idx
    · rw [listGetOpt_eraseAt_lt _ idx i hilt, hrp.2]
      simp only [hilt, ↓reduceIte]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
    · rw [listGetOpt_eraseAt_ge _ idx i (by omega), hrp.2]
      simp only [hilt, ↓reduceIte]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
  have hV : ValsSpec (u + J) (u + 1 + idx) u vals := by
    refine ⟨?_, ?_, ?_⟩
    · intro i v hv
      rcases (hvget i v).mp hv with ⟨hlt, hv'⟩
      split at hv' <;> omega
    · intro i j v₁ v₂ hij h1 h2
      rcases (hvget i v₁).mp h1 with ⟨_, hv1⟩
      rcases (hvget j v₂).mp h2 with ⟨_, hv2⟩
      split at hv1 <;> split at hv2 <;> omega
    · intro e hlo hhi hne
      by_cases hel : e < u + 1 + idx
      · exact ⟨e - (u + 1), (hvget (e - (u + 1)) e).mpr ⟨by omega, by simp [show e - (u + 1) < idx by omega]; omega⟩⟩
      · exact ⟨e - (u + 2), (hvget (e - (u + 2)) e).mpr ⟨by omega, by simp [show ¬ (e - (u + 2) < idx) by omega]; omega⟩⟩
  have hinv : MarkedZoneInv (u + J) (u + 1 + idx) u vals T (eraseAt st.marked idx) r c := by
    refine ⟨hP, hV, ?_, ?_, ?_⟩
    · have h1 := eraseAt_length_basic st.marked idx (by change idx < (collectMarkedCells T (u + 1) J).length; omega)
      have h2 : st.marked.length = J := hcm.1
      omega
    · intro i p v hp hv
      rcases (hvget i v).mp hv with ⟨hilt', hv'⟩
      by_cases hlt : i < idx
      · rw [listGetOpt_eraseAt_lt _ idx i hlt] at hp
        rcases (hcm.2 i p).mp hp with ⟨_, hgetp⟩
        simp only [hlt, ↓reduceIte] at hv'
        refine ⟨fun heq => by subst heq; rw [hget_rc] at hgetp; injection hgetp; omega, ?_⟩
        rw [hv']; exact hgetp
      · rw [listGetOpt_eraseAt_ge _ idx i (by omega)] at hp
        rcases (hcm.2 (i + 1) p).mp hp with ⟨_, hgetp⟩
        simp only [hlt, ↓reduceIte] at hv'
        refine ⟨fun heq => by subst heq; rw [hget_rc] at hgetp; injection hgetp; omega, ?_⟩
        rw [hv']; exact hgetp
    · intro i j e hi hj hne he
      by_cases h1 : r < i
      · have hrc_in := entryAt_lt_shapeRowLen he
        have hj_in : c < shapeRowLen (shape T) i := by
          have := hT.1; omega
        rcases (entryAt_isSome_iff T i c).mpr hj_in with ⟨e0, he0⟩
        have hlt1 := isSYT_col_strict hT h1 hget_rc he0
        by_cases h2 : c < j
        · have hlt2 := isSYT_row_strict hT h2 he0 he; omega
        · have hcj : c = j := by omega
          subst hcj; rw [he0] at he; injection he; omega
      · have hri : r = i := by omega
        subst hri
        have hlt2 := isSYT_row_strict hT (by omega) hget_rc he; omega
  have hsim := slideLoop_eq_topSlideLoop (diagramSize (shape T)) (diagramSize (shape T))
    T (eraseAt st.marked idx) r c hinv (by omega) (by omega)
  have hdel_eq : deleteEntry T (u + 1 + idx) =
      relabelAfterDelete (u + 1 + idx) (slideLoop (diagramSize (shape T)) T r c) := by
    simp only [deleteEntry, relabelAfterDelete, hfind, htc]
  have hU' : IsSYT (u + (J - 1)) (deleteEntry T (u + 1 + idx)) := by
    have hT' : IsSYT ((u + (J - 1)) + 1) T := by rwa [show u + (J - 1) + 1 = u + J by omega]
    exact (deleteEntry_isSYT_and_shape hT' (by omega) (by omega)).1
  rw [topPartFrom]
  cases hts : topSlideLoop (diagramSize (shape T)) (shape T) (eraseAt st.marked idx) r c with
  | mk lam' mk' =>
      rw [hts] at hsim
      have hsh' : shape (deleteEntry T (u + 1 + idx)) = lam' := by
        rw [hdel_eq, relabelAfterDelete, shape_map_entries, hsim.1]
      have hmk' : collectMarkedCells (deleteEntry T (u + 1 + idx)) (u + 1) (J - 1) = mk' := by
        apply collectMarkedCells_of_spec hU' (by omega) (by omega) mk' (by rw [hsim.2.1, hvlen])
        intro i p hp
        have hi_lt : i < J - 1 := by have := listGetOpt_length_lt hp; rw [hsim.2.1, hvlen] at this; exact this
        rcases (listGetOpt_isSome_iff vals i).mpr (by omega) with ⟨v, hv⟩
        have hget_u := hsim.2.2 i p v hp hv
        rcases (hvget i v).mp hv with ⟨_, hv'⟩
        rw [hdel_eq, relabelAfterDelete, entryAt_map, hget_u]
        simp only [Option.map_some, Option.some.injEq]
        split at hv'
        · rw [decIfGt_le _ _ (by omega)]; omega
        · rw [decIfGt_gt _ _ (by omega)]; omega
      simp only [hsh', hmk']
      exact hts.symm

theorem isSYT_unmarked_downward {u J : Nat} {T : Tableau} (hT : IsSYT (u + J) T)
    {r c r' c' : Nat} (hunm : isUnmarkedCell (topPartFrom u J T) r c = true)
    (hr : r' ≤ r) (hc : c' ≤ c) :
    isUnmarkedCell (topPartFrom u J T) r' c' = true := by
  rcases (isUnmarkedCell_topPartFrom_iff hT r c).mp hunm with ⟨e, heu, he⟩
  have hrc_in := entryAt_lt_shapeRowLen he
  have hrc'_in : c' < shapeRowLen (shape T) r' := by
    have ha := isYoungDiagram_anti hT.1 hr; omega
  rcases (entryAt_isSome_iff T r' c').mpr hrc'_in with ⟨e', he'⟩
  have hle : e' ≤ e := by
    have hmid_in : c' < shapeRowLen (shape T) r := by omega
    rcases (entryAt_isSome_iff T r c').mpr hmid_in with ⟨em, hem⟩
    have h1 : e' ≤ em := by
      by_cases hlt : r' < r
      · exact Nat.le_of_lt (isSYT_col_strict hT hlt he' hem)
      · have : r' = r := by omega
        subst this; rw [he'] at hem; injection hem with heq; omega
    have h2 : em ≤ e := by
      by_cases hlt : c' < c
      · exact Nat.le_of_lt (isSYT_row_strict hT hlt hem he)
      · have : c' = c := by omega
        subst this; rw [hem] at he; injection he with heq; omega
    omega
  exact (isUnmarkedCell_topPartFrom_iff hT r' c').mpr ⟨e', by omega, he'⟩

theorem unmarked_oc_quadrant {u : Nat} {T : Tableau} {mk : List (Nat × Nat)}
    {r c : Nat}
    (hdown : ∀ i j i' j', isUnmarkedCell { lam := shape T, marked := mk } i j = true →
      i' ≤ i → j' ≤ j → isUnmarkedCell { lam := shape T, marked := mk } i' j' = true)
    (hmk_iff : ∀ i j e, (i ≠ r ∨ j ≠ c) → entryAt T i j = some e →
      (u < e ↔ (i, j) ∈ mk))
    (hoc : isUnmarkedOC { lam := shape T, marked := mk } r c = true) :
    ∀ i j e, r ≤ i → c ≤ j → (i ≠ r ∨ j ≠ c) → entryAt T i j = some e → u < e := by
  simp only [isUnmarkedOC, Bool.and_eq_true, Bool.not_eq_true'] at hoc
  rcases hoc with ⟨⟨_, hnoR⟩, hnoD⟩
  intro i j e hi hj hne he
  apply (hmk_iff i j e hne he).mpr
  by_cases hmem : (i, j) ∈ mk
  · exact hmem
  · exfalso
    have hunm : isUnmarkedCell { lam := shape T, marked := mk } i j = true := by
      simp [isUnmarkedCell, entryAt_lt_shapeRowLen he, memCell_eq_false_iff, hmem]
    rcases hne with hri | hcj
    · have := hdown i j (r + 1) c hunm (by omega) hj; rw [this] at hnoD; cases hnoD
    · have := hdown i j r (c + 1) hunm hi (by omega); rw [this] at hnoR; cases hnoR

theorem unmarked_vals_spec (u J d : Nat) (_hd1 : 1 ≤ d) (hdu : d ≤ u) :
    ValsSpec (u + J) d u (range1Aux (u + 1) J) := by
  have hrp := range1Aux_props (u + 1) J
  refine ⟨?_, ?_, ?_⟩
  · intro i v hv; rcases (hrp.2 i v).mp hv with ⟨hlt, hv'⟩; omega
  · intro i j v₁ v₂ hij h1 h2
    rcases (hrp.2 i v₁).mp h1 with ⟨_, h1'⟩
    rcases (hrp.2 j v₂).mp h2 with ⟨_, h2'⟩; omega
  · intro e hlo hhi _
    exact ⟨e - (u + 1), (hrp.2 (e - (u + 1)) e).mpr ⟨by omega, by omega⟩⟩

theorem unmarked_oc_slide_eq {u J d : Nat} {T : Tableau} {mk : List (Nat × Nat)}
    {r c fuel : Nat} (hd1 : 1 ≤ d) (hdu : d ≤ u)
    (hP : IsPuncturedSYT (u + J) d T r c)
    (hmk_len : mk.length = J)
    (hmk : ∀ i rc, listGetOpt mk i = some rc → rc ≠ (r, c) ∧ entryAt T rc.1 rc.2 = some (u + 1 + i))
    (hdown : ∀ i j i' j', isUnmarkedCell { lam := shape T, marked := mk } i j = true →
      i' ≤ i → j' ≤ j → isUnmarkedCell { lam := shape T, marked := mk } i' j' = true)
    (hoc : isUnmarkedOC { lam := shape T, marked := mk } r c = true)
    (hf : diagramSize (shape T) ≤ r + c + fuel) :
    topPartFrom (u - 1) J (relabelAfterDelete d (slideLoop fuel T r c)) =
      topSlideLoop (diagramSize (shape T)) (shape T) mk r c := by
  have hrp := range1Aux_props (u + 1) J
  have hmk_iff : ∀ i j e, (i ≠ r ∨ j ≠ c) → entryAt T i j = some e → (u < e ↔ (i, j) ∈ mk) := by
    intro i j e hne he
    constructor
    · intro hu
      have hbd := hP.2.2.1 i j e hne he
      have hidx_lt : e - (u + 1) < mk.length := by omega
      rcases (listGetOpt_isSome_iff mk (e - (u + 1))).mpr hidx_lt with ⟨p, hp⟩
      rcases hmk (e - (u + 1)) p hp with ⟨hp_ne, hp_get⟩
      rw [show u + 1 + (e - (u + 1)) = e by omega] at hp_get
      rcases hP.2.2.2.1 e hbd.1 hbd.2.1 hbd.2.2 with ⟨r0, c0, _, _, huniq⟩
      have h1 := huniq i j hne he
      have h2 := huniq p.1 p.2 (ne_or_of_not_and (fun ⟨ha, hb⟩ => hp_ne (Prod.ext ha hb))) hp_get
      have hpeq : p = (i, j) := Prod.ext (by omega) (by omega)
      subst hpeq; exact (mem_iff_listGetOpt mk (i, j)).mpr ⟨e - (u + 1), hp⟩
    · intro hmem
      rcases (mem_iff_listGetOpt mk (i, j)).mp hmem with ⟨idx, hidx⟩
      rcases hmk idx (i, j) hidx with ⟨_, hget⟩
      rw [he] at hget; injection hget; omega
  have hquad := unmarked_oc_quadrant hdown hmk_iff hoc
  have hinv : MarkedZoneInv (u + J) d u (range1Aux (u + 1) J) T mk r c := by
    refine ⟨hP, unmarked_vals_spec u J d hd1 hdu, by rw [hmk_len, hrp.1], ?_, hquad⟩
    intro i rc v hgetmk hgetv
    rcases (hrp.2 i v).mp hgetv with ⟨_, hv'⟩
    rw [hv']; exact hmk i rc hgetmk
  have hsim := slideLoop_eq_topSlideLoop fuel (diagramSize (shape T)) T mk r c hinv hf (by omega)
  have htc : totalCells T = diagramSize (shape T) := by simp [totalCells, shape]
  have hU' : IsSYT (u - 1 + J) (relabelAfterDelete d (slideLoop fuel T r c)) := by
    have hP' : IsPuncturedSYT ((u - 1 + J) + 1) d T r c := by
      rwa [show u - 1 + J + 1 = u + J by omega]
    exact (slideLoop_isSYT_and_shape fuel (u - 1 + J) d r c T hd1 (by omega) hP' (by rw [htc]; exact hf)).1
  rw [topPartFrom]
  cases hts : topSlideLoop (diagramSize (shape T)) (shape T) mk r c with
  | mk lam' mk' =>
      rw [hts] at hsim
      have hsh' : shape (relabelAfterDelete d (slideLoop fuel T r c)) = lam' := by
        rw [relabelAfterDelete, shape_map_entries, hsim.1]
      have hmk' : collectMarkedCells (relabelAfterDelete d (slideLoop fuel T r c)) (u - 1 + 1) J = mk' := by
        apply collectMarkedCells_of_spec hU' (by omega) (by omega) mk' (by rw [hsim.2.1, hrp.1])
        intro i p hp
        have hi_lt : i < J := by have := listGetOpt_length_lt hp; rw [hsim.2.1, hrp.1] at this; exact this
        have hv : listGetOpt (range1Aux (u + 1) J) i = some (u + 1 + i) := (hrp.2 i _).mpr ⟨hi_lt, rfl⟩
        have hget_u := hsim.2.2 i p (u + 1 + i) hp hv
        rw [relabelAfterDelete, entryAt_map, hget_u]
        simp only [Option.map_some, Option.some.injEq]
        rw [decIfGt_gt _ _ (by omega)]
        omega
      simp only [hsh', hmk']

theorem slideLoop_unmarked_phase {u J d : Nat} (hd1 : 1 ≤ d) (hdu : d ≤ u)
    (fuel : Nat) (T : Tableau) (mk : List (Nat × Nat)) (r c : Nat)
    (hP : IsPuncturedSYT (u + J) d T r c)
    (hmk_len : mk.length = J)
    (hmk : ∀ i rc, listGetOpt mk i = some rc → rc ≠ (r, c) ∧ entryAt T rc.1 rc.2 = some (u + 1 + i))
    (hdown : ∀ i j i' j', isUnmarkedCell { lam := shape T, marked := mk } i j = true →
      i' ≤ i → j' ≤ j → isUnmarkedCell { lam := shape T, marked := mk } i' j' = true)
    (hrc_unm : (r, c) ∉ mk)
    (hf : diagramSize (shape T) ≤ r + c + fuel) :
    ∃ r' c', isUnmarkedOC { lam := shape T, marked := mk } r' c' = true ∧
      topPartFrom (u - 1) J (relabelAfterDelete d (slideLoop fuel T r c)) =
        topSlideLoop (diagramSize (shape T)) (shape T) mk r' c' := by
  induction fuel generalizing T r c with
  | zero =>
      have hnoR : ¬ (c + 1 < shapeRowLen (shape T) r) := fun h => by
        have := cell_coord_sum_lt_diagramSize hP.1 r (c + 1) h; omega
      have hnoD : ¬ (c < shapeRowLen (shape T) (r + 1)) := fun h => by
        have := cell_coord_sum_lt_diagramSize hP.1 (r + 1) c h; omega
      have hoc : isUnmarkedOC { lam := shape T, marked := mk } r c = true := by
        simp [isUnmarkedOC, isUnmarkedCell, hP.2.1, hnoR, hnoD, memCell_eq_false_iff, hrc_unm]
      exact ⟨r, c, hoc, unmarked_oc_slide_eq hd1 hdu hP hmk_len hmk hdown hoc hf⟩
  | succ fuel' ih =>
      by_cases hoc : isUnmarkedOC { lam := shape T, marked := mk } r c = true
      · exact ⟨r, c, hoc, unmarked_oc_slide_eq hd1 hdu hP hmk_len hmk hdown hoc hf⟩
      · have hunm_rc : isUnmarkedCell { lam := shape T, marked := mk } r c = true := by
          simp [isUnmarkedCell, hP.2.1, memCell_eq_false_iff, hrc_unm]
        have hmk_val : ∀ i j e, (i ≠ r ∨ j ≠ c) → entryAt T i j = some e →
            (u < e ↔ (i, j) ∈ mk) := by
          intro i j e hne he
          constructor
          · intro hu
            have hbd := hP.2.2.1 i j e hne he
            rcases (listGetOpt_isSome_iff mk (e - (u + 1))).mpr (by omega) with ⟨p, hp⟩
            rcases hmk (e - (u + 1)) p hp with ⟨hp_ne, hp_get⟩
            rw [show u + 1 + (e - (u + 1)) = e by omega] at hp_get
            rcases hP.2.2.2.1 e hbd.1 hbd.2.1 hbd.2.2 with ⟨r0, c0, _, _, huniq⟩
            have h1 := huniq i j hne he
            have h2 := huniq p.1 p.2 (ne_or_of_not_and (fun ⟨ha, hb⟩ => hp_ne (Prod.ext ha hb))) hp_get
            have : p = (i, j) := Prod.ext (by omega) (by omega)
            subst this; exact (mem_iff_listGetOpt mk (i, j)).mpr ⟨e - (u + 1), hp⟩
          · intro hmem
            rcases (mem_iff_listGetOpt mk (i, j)).mp hmem with ⟨idx, hidx⟩
            rcases hmk idx (i, j) hidx with ⟨_, hget⟩
            rw [he] at hget; injection hget; omega
        have hnot_both : isUnmarkedCell { lam := shape T, marked := mk } r (c + 1) = true ∨
            isUnmarkedCell { lam := shape T, marked := mk } (r + 1) c = true := by
          cases h1 : isUnmarkedCell { lam := shape T, marked := mk } r (c + 1) <;>
          cases h2 : isUnmarkedCell { lam := shape T, marked := mk } (r + 1) c
          · exfalso; apply hoc; simp [isUnmarkedOC, hunm_rc, h1, h2]
          · exact Or.inr rfl
          · exact Or.inl rfl
          · exact Or.inl rfl
        have hstepR : ∀ vR, entryAt T r (c + 1) = some vR → (r, c + 1) ∉ mk →
            (∀ vD, entryAt T (r + 1) c = some vD → vR < vD) →
            ∃ r' c', isUnmarkedOC { lam := shape T, marked := mk } r' c' = true ∧
              topPartFrom (u - 1) J (relabelAfterDelete d (slideLoop fuel' (setCell T r c vR) r (c + 1))) =
                topSlideLoop (diagramSize (shape T)) (shape T) mk r' c' := by
          intro vR hR hR_unm hRD
          have hP' := isPuncturedSYT_step_right hP hR hRD
          have hsh := shape_setCell T r c vR
          have hmk' : ∀ i p, listGetOpt mk i = some p → p ≠ (r, c + 1) ∧
              entryAt (setCell T r c vR) p.1 p.2 = some (u + 1 + i) := by
            intro i p hp
            rcases hmk i p hp with ⟨hp_ne, hp_get⟩
            have hp_mem : p ∈ mk := (mem_iff_listGetOpt mk p).mpr ⟨i, hp⟩
            refine ⟨fun heq => hR_unm (heq ▸ hp_mem), ?_⟩
            rw [entryAt_setCell_ne T r c p.1 p.2 vR (ne_or_of_not_and (fun ⟨ha, hb⟩ => hp_ne (Prod.ext ha hb)))]
            exact hp_get
          have hres := ih (setCell T r c vR) r (c + 1) hP' hmk' (by rw [hsh]; exact hdown) hR_unm (by rw [hsh]; omega)
          rw [hsh] at hres; exact hres
        have hstepD : ∀ vD, entryAt T (r + 1) c = some vD → (r + 1, c) ∉ mk →
            (∀ vR, entryAt T r (c + 1) = some vR → vD < vR) →
            ∃ r' c', isUnmarkedOC { lam := shape T, marked := mk } r' c' = true ∧
              topPartFrom (u - 1) J (relabelAfterDelete d (slideLoop fuel' (setCell T r c vD) (r + 1) c)) =
                topSlideLoop (diagramSize (shape T)) (shape T) mk r' c' := by
          intro vD hD hD_unm hDR
          have hP' := isPuncturedSYT_step_down hP hD hDR
          have hsh := shape_setCell T r c vD
          have hmk' : ∀ i p, listGetOpt mk i = some p → p ≠ (r + 1, c) ∧
              entryAt (setCell T r c vD) p.1 p.2 = some (u + 1 + i) := by
            intro i p hp
            rcases hmk i p hp with ⟨hp_ne, hp_get⟩
            have hp_mem : p ∈ mk := (mem_iff_listGetOpt mk p).mpr ⟨i, hp⟩
            refine ⟨fun heq => hD_unm (heq ▸ hp_mem), ?_⟩
            rw [entryAt_setCell_ne T r c p.1 p.2 vD (ne_or_of_not_and (fun ⟨ha, hb⟩ => hp_ne (Prod.ext ha hb)))]
            exact hp_get
          have hres := ih (setCell T r c vD) (r + 1) c hP' hmk' (by rw [hsh]; exact hdown) hD_unm (by rw [hsh]; omega)
          rw [hsh] at hres; exact hres
        simp only [slideLoop]
        cases hR : entryAt T r (c + 1) with
        | none =>
            have hR_f : isUnmarkedCell { lam := shape T, marked := mk } r (c + 1) = false := by
              have := (entryAt_none_iff T r (c + 1)).mp hR; simp [isUnmarkedCell, show ¬ (c + 1 < shapeRowLen (shape T) r) by omega]
            have hD_t : isUnmarkedCell { lam := shape T, marked := mk } (r + 1) c = true := by
              rcases hnot_both with h | h; rw [hR_f] at h; cases h; exact h
            simp only [isUnmarkedCell, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
              memCell_eq_false_iff] at hD_t
            cases hD : entryAt T (r + 1) c with
            | none => have := (entryAt_none_iff T (r + 1) c).mp hD; omega
            | some vD => exact hstepD vD hD hD_t.2 (fun _ h => by rw [hR] at h; cases h)
        | some vR =>
            cases hD : entryAt T (r + 1) c with
            | none =>
                have hD_f : isUnmarkedCell { lam := shape T, marked := mk } (r + 1) c = false := by
                  have := (entryAt_none_iff T (r + 1) c).mp hD; simp [isUnmarkedCell, show ¬ (c < shapeRowLen (shape T) (r + 1)) by omega]
                have hR_t : isUnmarkedCell { lam := shape T, marked := mk } r (c + 1) = true := by
                  rcases hnot_both with h | h; exact h; rw [hD_f] at h; cases h
                simp only [isUnmarkedCell, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
                  memCell_eq_false_iff] at hR_t
                exact hstepR vR hR hR_t.2 (fun _ h => by rw [hD] at h; cases h)
            | some vD =>
                have hne_v : vR ≠ vD := fun heq => by
                  subst heq
                  have hbdR := hP.2.2.1 r (c + 1) vR (Or.inr (by omega)) hR
                  rcases hP.2.2.2.1 vR hbdR.1 hbdR.2.1 hbdR.2.2 with ⟨r0, c0, _, _, huniq⟩
                  have h1 := huniq r (c + 1) (Or.inr (by omega)) hR
                  have h2 := huniq (r + 1) c (Or.inl (by omega)) hD; omega
                by_cases hcmp : vR < vD
                · simp only [hcmp, ↓reduceIte]
                  have hR_unm : (r, c + 1) ∉ mk := fun hmem => by
                    have hvR_gt : u < vR := (hmk_val r (c + 1) vR (Or.inr (by omega)) hR).mpr hmem
                    have hvD_gt : u < vD := by omega
                    have hD_mem : (r + 1, c) ∈ mk := (hmk_val (r + 1) c vD (Or.inl (by omega)) hD).mp hvD_gt
                    have hmR := (memCell_eq_true_iff (r, c + 1) mk).mpr hmem
                    have hmD := (memCell_eq_true_iff (r + 1, c) mk).mpr hD_mem
                    rcases hnot_both with h | h <;> simp [isUnmarkedCell, hmR, hmD] at h
                  exact hstepR vR hR hR_unm (fun vD' h => by rw [hD] at h; injection h with heq; subst heq; exact hcmp)
                · simp only [hcmp, ↓reduceIte]
                  have hD_unm : (r + 1, c) ∉ mk := fun hmem => by
                    have hvD_gt : u < vD := (hmk_val (r + 1) c vD (Or.inl (by omega)) hD).mpr hmem
                    have hvR_gt : u < vR := by omega
                    have hR_mem : (r, c + 1) ∈ mk := (hmk_val r (c + 1) vR (Or.inr (by omega)) hR).mp hvR_gt
                    have hmD := (memCell_eq_true_iff (r + 1, c) mk).mpr hmem
                    have hmR := (memCell_eq_true_iff (r, c + 1) mk).mpr hR_mem
                    rcases hnot_both with h | h <;> simp [isUnmarkedCell, hmR, hmD] at h
                  exact hstepD vD hD hD_unm (fun vR' h => by rw [hR] at h; injection h with heq; subst heq; omega)

theorem mem_markedDeletionSteps_iff (st : TopState) (base : Nat) (xs : List (Nat × Nat)) (s : TopState) :
    s ∈ markedDeletionSteps st base xs ↔
    ∃ idx r c, listGetOpt xs idx = some (r, c) ∧
      s = topSlideLoop (diagramSize st.lam) st.lam (eraseAt st.marked (base + idx)) r c := by
  induction xs generalizing base with
  | nil => simp [markedDeletionSteps, listGetOpt]
  | cons p ps ih =>
      rcases p with ⟨r0, c0⟩
      simp only [markedDeletionSteps, List.mem_cons, ih (base + 1)]
      constructor
      · rintro (heq | ⟨idx, r, c, hget, heq⟩)
        · exact ⟨0, r0, c0, rfl, by simpa using heq⟩
        · exact ⟨idx + 1, r, c, hget, by rwa [show base + 1 + idx = base + (idx + 1) by omega] at heq⟩
      · rintro ⟨idx, r, c, hget, heq⟩
        cases idx with
        | zero =>
            simp [listGetOpt] at hget; rcases hget with ⟨rfl, rfl⟩
            left; simpa using heq
        | succ idx' =>
            right; exact ⟨idx', r, c, hget, by rwa [show base + (idx' + 1) = base + 1 + idx' by omega] at heq⟩

theorem mem_unmarkedOCSteps_iff (st : TopState) (xs : List (Nat × Nat)) (s : TopState) :
    s ∈ unmarkedOCSteps st xs ↔
    ∃ r c, (r, c) ∈ xs ∧ isUnmarkedOC st r c = true ∧
      s = topSlideLoop (diagramSize st.lam) st.lam st.marked r c := by
  induction xs with
  | nil => simp [unmarkedOCSteps]
  | cons p ps ih =>
      rcases p with ⟨r0, c0⟩
      simp only [unmarkedOCSteps]
      cases hoc : isUnmarkedOC st r0 c0 with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons]
          constructor
          · rintro ⟨r, c, hm, h1, h2⟩; exact ⟨r, c, Or.inr hm, h1, h2⟩
          · rintro ⟨r, c, (heq | hm), h1, h2⟩
            · injection heq with hr hc; subst hr; subst hc; rw [hoc] at h1; cases h1
            · exact ⟨r, c, hm, h1, h2⟩
      | true =>
          simp only [↓reduceIte, List.mem_cons, ih]
          constructor
          · rintro (heq | ⟨r, c, hm, h1, h2⟩)
            · exact ⟨r0, c0, Or.inl rfl, hoc, heq⟩
            · exact ⟨r, c, Or.inr hm, h1, h2⟩
          · rintro ⟨r, c, (heq | hm), h1, h2⟩
            · injection heq with hr hc; subst hr; subst hc; left; exact h2
            · right; exact ⟨r, c, hm, h1, h2⟩

theorem mem_topSteps1_topPartFrom {u J : Nat} {T : Tableau}
    (hT : IsSYT (u + J) T) (hJ : 1 ≤ J) (s : TopState) :
    s ∈ topSteps1 (topPartFrom u J T) ↔
    (∃ d, u + 1 ≤ d ∧ d ≤ u + J ∧ s = topPartFrom u (J - 1) (deleteEntry T d)) ∨
    (∃ d, 1 ≤ d ∧ d ≤ u ∧ s = topPartFrom (u - 1) J (deleteEntry T d)) := by
  simp only [topSteps1, mem_dedupTopStates, List.mem_append,
    mem_markedDeletionSteps_iff, mem_unmarkedOCSteps_iff]
  have hcm := collectMarkedCells_props hT (u + 1) J (by omega) (by omega)
  constructor
  · rintro (⟨idx, r, c, hget, hs⟩ | ⟨r, c, _, hoc, hs⟩)
    · left
      rcases (hcm.2 idx (r, c)).mp hget with ⟨hidx, _⟩
      refine ⟨u + 1 + idx, by omega, by omega, ?_⟩
      have heq := deleteEntry_marked_eq_topSlide hT hidx r c hget
      have hs' : s = topSlideLoop (diagramSize (topPartFrom u J T).lam) (topPartFrom u J T).lam
          (eraseAt (topPartFrom u J T).marked idx) r c := by simpa using hs
      exact hs'.trans heq.symm
    · right
      have hunm : isUnmarkedCell (topPartFrom u J T) r c = true := by
        simp only [isUnmarkedOC, Bool.and_eq_true] at hoc; exact hoc.1.1
      rcases (isUnmarkedCell_topPartFrom_iff hT r c).mp hunm with ⟨d, hdu, hgetd⟩
      have hd1 := (hT.2.1 r c d hgetd).1
      refine ⟨d, hd1, hdu, ?_⟩
      have hfind := findEntry_of_isSYT hT hgetd
      have htc : totalCells T = diagramSize (shape T) := by simp [totalCells, shape]
      have hP := isPuncturedSYT_of_isSYT hT hgetd
      have hmk : ∀ i p, listGetOpt (topPartFrom u J T).marked i = some p →
          p ≠ (r, c) ∧ entryAt T p.1 p.2 = some (u + 1 + i) := by
        intro i p hp
        rcases (hcm.2 i p).mp hp with ⟨_, hpget⟩
        refine ⟨fun heq => by subst heq; rw [hgetd] at hpget; injection hpget; omega, hpget⟩
      have heq := unmarked_oc_slide_eq (fuel := diagramSize (shape T)) hd1 hdu hP hcm.1 hmk
        (fun i j i' j' h => isSYT_unmarked_downward hT h) hoc (by omega)
      simp only [deleteEntry, hfind, htc]
      exact hs.trans heq.symm
  · rintro (⟨d, hlo, hhi, hs⟩ | ⟨d, hd1, hdu, hs⟩)
    · left
      have hidx : d - (u + 1) < J := by omega
      rcases (listGetOpt_isSome_iff (topPartFrom u J T).marked (d - (u + 1))).mpr (by change _ < (collectMarkedCells T (u + 1) J).length; omega) with ⟨⟨r, c⟩, hrc⟩
      refine ⟨d - (u + 1), r, c, hrc, ?_⟩
      have heq := deleteEntry_marked_eq_topSlide hT hidx r c hrc
      rw [show u + 1 + (d - (u + 1)) = d by omega] at heq
      simpa using hs.trans heq
    · right
      rcases hT.2.2.1 d hd1 (by omega) with ⟨r0, c0, hgetd, _⟩
      have hfind := findEntry_of_isSYT hT hgetd
      have htc : totalCells T = diagramSize (shape T) := by simp [totalCells, shape]
      have hP := isPuncturedSYT_of_isSYT hT hgetd
      have hmk : ∀ i p, listGetOpt (topPartFrom u J T).marked i = some p →
          p ≠ (r0, c0) ∧ entryAt T p.1 p.2 = some (u + 1 + i) := by
        intro i p hp
        rcases (hcm.2 i p).mp hp with ⟨_, hpget⟩
        refine ⟨fun heq => by subst heq; rw [hgetd] at hpget; injection hpget; omega, hpget⟩
      have hrc_unm : (r0, c0) ∉ (topPartFrom u J T).marked := fun hmem => by
        rcases (mem_collectMarkedCells_iff hT (u + 1) J (by omega) (by omega) (r0, c0)).mp hmem with ⟨e, hlo, _, he⟩
        rw [hgetd] at he; injection he; omega
      rcases slideLoop_unmarked_phase hd1 hdu (diagramSize (shape T)) T (topPartFrom u J T).marked r0 c0
        hP hcm.1 hmk (fun i j i' j' h => isSYT_unmarked_downward hT h) hrc_unm (by omega) with ⟨r', c', hoc, heq⟩
      have hr'_in : (r', c') ∈ diagramCellsAux 0 (shape T) := by
        rw [mem_diagramCellsAux_iff]
        simp only [isUnmarkedOC, isUnmarkedCell, Bool.and_eq_true, decide_eq_true_eq] at hoc
        exact ⟨Nat.zero_le _, by simpa using hoc.1.1.1⟩
      refine ⟨r', c', hr'_in, hoc, ?_⟩
      simp only [deleteEntry, hfind, htc] at hs
      exact hs.trans heq

inductive TopStepPath : Nat → TopState → TopState → Prop
  | zero (st : TopState) : TopStepPath 0 st st
  | succ {k : Nat} {st s st' : TopState}
      (h1 : s ∈ topSteps1 st) (h2 : TopStepPath k s st') : TopStepPath (k + 1) st st'

theorem mem_topStepsList_iff (k : Nat) (sts : List TopState) (st' : TopState) :
    st' ∈ topStepsList k sts ↔ ∃ st ∈ sts, TopStepPath k st st' := by
  induction k generalizing sts with
  | zero =>
      simp only [topStepsList, mem_dedupTopStates]
      constructor
      · intro h; exact ⟨st', h, TopStepPath.zero st'⟩
      · rintro ⟨st, hm, hp⟩; cases hp; exact hm
  | succ k' ih =>
      simp only [topStepsList]
      rw [ih]
      constructor
      · rintro ⟨s, hs, hp⟩
        rw [mem_dedupTopStates, List.mem_flatMap] at hs
        rcases hs with ⟨st, hst, h1⟩
        exact ⟨st, hst, TopStepPath.succ h1 hp⟩
      · rintro ⟨st, hst, hp⟩
        cases hp with
        | succ h1 h2 =>
            exact ⟨_, (mem_dedupTopStates _ _).mpr (List.mem_flatMap.mpr ⟨st, hst, h1⟩), h2⟩

theorem topStepPath_to_kminor (k : Nat) :
    ∀ u J T st', IsSYT (u + J) T → k < J →
      TopStepPath k (topPartFrom u J T) st' →
      ∃ U u' J', u' + J' + k = u + J ∧ u' ≤ u ∧ IsKMinor k T U ∧ st' = topPartFrom u' J' U := by
  induction k with
  | zero =>
      intro u J T st' _ _ hp
      cases hp
      exact ⟨T, u, J, by omega, Nat.le_refl u, IsKMinor.zero T, rfl⟩
  | succ k' ih =>
      intro u J T st' hT hkJ hp
      cases hp with
      | @succ _ _ s _ h1 h2 =>
          rcases (mem_topSteps1_topPartFrom hT (by omega) s).mp h1 with
            ⟨d, hlo, hhi, hs⟩ | ⟨d, hd1, hdu, hs⟩
          · subst hs
            have hT' : IsSYT (u + (J - 1)) (deleteEntry T d) := by
              have hT1 : IsSYT ((u + (J - 1)) + 1) T := by rwa [show u + (J - 1) + 1 = u + J by omega]
              exact (deleteEntry_isSYT_and_shape hT1 (by omega) (by omega)).1
            rcases ih u (J - 1) (deleteEntry T d) st' hT' (by omega) h2 with
              ⟨U, u', J', hsum, hle, hkm, hst'⟩
            have htc := isSYT_totalCells hT
            exact ⟨U, u', J', by omega, hle, IsKMinor.succ d (by omega) (by omega) hkm, hst'⟩
          · subst hs
            have hT' : IsSYT (u - 1 + J) (deleteEntry T d) := by
              have hT1 : IsSYT ((u - 1 + J) + 1) T := by rwa [show u - 1 + J + 1 = u + J by omega]
              exact (deleteEntry_isSYT_and_shape hT1 hd1 (by omega)).1
            rcases ih (u - 1) J (deleteEntry T d) st' hT' (by omega) h2 with
              ⟨U, u', J', hsum, hle, hkm, hst'⟩
            have htc := isSYT_totalCells hT
            exact ⟨U, u', J', by omega, by omega, IsKMinor.succ d hd1 (by omega) hkm, hst'⟩

theorem kminor_to_topStepPath (k : Nat) :
    ∀ u J T U, IsSYT (u + J) T → k < J → IsKMinor k T U →
      ∃ u' J', u' + J' + k = u + J ∧ u' ≤ u ∧
        TopStepPath k (topPartFrom u J T) (topPartFrom u' J' U) := by
  induction k with
  | zero =>
      intro u J T U _ _ hkm
      cases hkm
      exact ⟨u, J, by omega, Nat.le_refl u, TopStepPath.zero _⟩
  | succ k' ih =>
      intro u J T U hT hkJ hkm
      cases hkm with
      | @succ _ _ _ d hd1 hdtc hkm' =>
          have htc := isSYT_totalCells hT
          by_cases hdu : d ≤ u
          · have h1 : topPartFrom (u - 1) J (deleteEntry T d) ∈ topSteps1 (topPartFrom u J T) :=
              (mem_topSteps1_topPartFrom hT (by omega) _).mpr (Or.inr ⟨d, hd1, hdu, rfl⟩)
            have hT' : IsSYT (u - 1 + J) (deleteEntry T d) := by
              have hT1 : IsSYT ((u - 1 + J) + 1) T := by rwa [show u - 1 + J + 1 = u + J by omega]
              exact (deleteEntry_isSYT_and_shape hT1 hd1 (by omega)).1
            rcases ih (u - 1) J (deleteEntry T d) U hT' (by omega) hkm' with ⟨u', J', hsum, hle, hp⟩
            exact ⟨u', J', by omega, by omega, TopStepPath.succ h1 hp⟩
          · have h1 : topPartFrom u (J - 1) (deleteEntry T d) ∈ topSteps1 (topPartFrom u J T) :=
              (mem_topSteps1_topPartFrom hT (by omega) _).mpr (Or.inl ⟨d, by omega, by omega, rfl⟩)
            have hT' : IsSYT (u + (J - 1)) (deleteEntry T d) := by
              have hT1 : IsSYT ((u + (J - 1)) + 1) T := by rwa [show u + (J - 1) + 1 = u + J by omega]
              exact (deleteEntry_isSYT_and_shape hT1 hd1 (by omega)).1
            rcases ih u (J - 1) (deleteEntry T d) U hT' (by omega) hkm' with ⟨u', J', hsum, hle, hp⟩
            exact ⟨u', J', by omega, hle, TopStepPath.succ h1 hp⟩

/-- **Claim L6 (Lemma 6):** Top-part invariance: `Q_J(T)` equals the abstract reachability
set of `top_J(T)`, and distinct abstract `Q_J` sets imply `M_k(T) ≠ M_k(T')`. -/
public theorem lemma6_top_part_invariance_impl (u m k n : Nat) (T : Tableau)
    (hm : 1 ≤ m) (_hk : 1 ≤ k) (hn : u + m + k = n) (hT : IsSYT n T) :
    (∀ st' : TopState,
      InTopQ k m (topPartFrom u (m + k) T) st' ↔
      ∃ U : Tableau, IsKMinor k T U ∧ topPartFrom u m U = st') ∧
    (∀ T' : Tableau, IsSYT n T' →
      (∃ st' : TopState,
        InTopQ k m (topPartFrom u (m + k) T) st' ↔
        ¬ InTopQ k m (topPartFrom u (m + k) T') st') →
      ¬ EqualMinorSets k T T') := by
  have hT' : IsSYT (u + (m + k)) T := by rwa [show u + (m + k) = n by omega]
  have hpart1 : ∀ st' : TopState,
      InTopQ k m (topPartFrom u (m + k) T) st' ↔
      ∃ U : Tableau, IsKMinor k T U ∧ topPartFrom u m U = st' := by
    intro st'
    simp only [InTopQ, topReachCutList, mem_dedupTopStates, List.mem_map, mem_topStepsList_iff,
      List.mem_singleton]
    constructor
    · rintro ⟨s, ⟨_, rfl, hp⟩, hcut⟩
      rcases topStepPath_to_kminor k u (m + k) T s hT' (by omega) hp with
        ⟨U, u', J', hsum, hle, hkm, rfl⟩
      have hU : IsSYT (u + m) U := isKMinor_isSYT (by omega) hT hkm
      refine ⟨U, hkm, ?_⟩
      rw [← hcut, cutTopState_topPartFrom hU (by omega) hle]
    · rintro ⟨U, hkm, rfl⟩
      rcases kminor_to_topStepPath k u (m + k) T U hT' (by omega) hkm with
        ⟨u', J', hsum, hle, hp⟩
      have hU : IsSYT (u + m) U := isKMinor_isSYT (by omega) hT hkm
      exact ⟨topPartFrom u' J' U, ⟨_, rfl, hp⟩, cutTopState_topPartFrom hU (by omega) hle⟩
  refine ⟨hpart1, ?_⟩
  intro T2 hT2 ⟨st', hdiff⟩ heq
  have hT2' : IsSYT (u + (m + k)) T2 := by rwa [show u + (m + k) = n by omega]
  have hpart2 : InTopQ k m (topPartFrom u (m + k) T2) st' ↔
      ∃ U : Tableau, IsKMinor k T2 U ∧ topPartFrom u m U = st' := by
    simp only [InTopQ, topReachCutList, mem_dedupTopStates, List.mem_map, mem_topStepsList_iff,
      List.mem_singleton]
    constructor
    · rintro ⟨s, ⟨_, rfl, hp⟩, hcut⟩
      rcases topStepPath_to_kminor k u (m + k) T2 s hT2' (by omega) hp with
        ⟨U, u', J', hsum, hle, hkm, rfl⟩
      have hU : IsSYT (u + m) U := isKMinor_isSYT (by omega) hT2 hkm
      exact ⟨U, hkm, by rw [← hcut, cutTopState_topPartFrom hU (by omega) hle]⟩
    · rintro ⟨U, hkm, rfl⟩
      rcases kminor_to_topStepPath k u (m + k) T2 U hT2' (by omega) hkm with
        ⟨u', J', hsum, hle, hp⟩
      have hU : IsSYT (u + m) U := isKMinor_isSYT (by omega) hT2 hkm
      exact ⟨topPartFrom u' J' U, ⟨_, rfl, hp⟩, cutTopState_topPartFrom hU (by omega) hle⟩
  have hsame : InTopQ k m (topPartFrom u (m + k) T) st' ↔
      InTopQ k m (topPartFrom u (m + k) T2) st' := by
    rw [hpart1, hpart2]
    constructor
    · rintro ⟨U, hkm, htop⟩; exact ⟨U, (heq U).mp hkm, htop⟩
    · rintro ⟨U, hkm, htop⟩; exact ⟨U, (heq U).mpr hkm, htop⟩
  have hn1 : ¬ InTopQ k m (topPartFrom u (m + k) T) st' := fun h => (hdiff.mp h) (hsame.mp h)
  exact hn1 (hdiff.mpr (fun h => hn1 (hsame.mpr h)))

/-! ### 3. Claim T1a (`theorem1_k3_sharpness_and_n14_triple_impl`) -/

def k3WordA : List RowDir :=
  [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T,
   RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T]

def k3WordB : List RowDir :=
  [RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T,
   RowDir.B, RowDir.T, RowDir.T, RowDir.B, RowDir.T]

theorem k3WordA_tab : ballotTableau k3WordA = k3CounterTableauA := rfl
theorem k3WordB_tab : ballotTableau k3WordB = k3CounterTableauB := rfl

def checkWitness3 (w0 : List RowDir) (t : List RowDir × Nat × Nat × Nat) : Bool :=
  let (tgt, i1, i2, i3) := t
  let w1 := ballotDelete w0 i1
  let w2 := ballotDelete w1 i2
  let w3 := ballotDelete w2 i3
  decide (i1 < w0.length) && decide (i2 < w1.length) &&
  decide (i3 < w2.length) && (w3 == tgt)

theorem isWordKMinor3_of_checkWitness3 {w0 tgt : List RowDir} {i1 i2 i3 : Nat}
    (hc : checkWitness3 w0 (tgt, i1, i2, i3) = true) :
    IsWordKMinor 3 w0 tgt := by
  simp only [checkWitness3, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  rcases hc with ⟨⟨⟨h1, h2⟩, h3⟩, heq⟩
  subst heq
  exact IsWordKMinor.succ i1 h1 (IsWordKMinor.succ i2 h2 (IsWordKMinor.succ i3 h3 (IsWordKMinor.zero _)))

def k3S1A : List (List RowDir) := [44, 140, 146, 148, 172, 300].map (decodeWord 9)
def k3S2A : List (List RowDir) := [12, 18, 20, 44, 66, 68, 72, 74, 76, 82, 84, 140, 146, 148, 172].map (decodeWord 8)
def k3S1B : List (List RowDir) := [42, 138, 146, 148, 170, 298].map (decodeWord 9)
def k3S2B : List (List RowDir) := [10, 18, 20, 42, 66, 68, 72, 74, 76, 82, 84, 138, 146, 148, 170].map (decodeWord 8)
def k3Tgt : List (List RowDir) := [2, 4, 8, 10, 12, 18, 20, 32, 34, 36, 40, 42, 44, 50, 52, 66, 68, 72, 74, 76, 82, 84].map (decodeWord 7)

def k3WitA : List (List RowDir × Nat × Nat × Nat) := [
  (decodeWord 7 2, 0, 4, 6), (decodeWord 7 4, 2, 4, 6), (decodeWord 7 8, 0, 0, 6),
  (decodeWord 7 10, 0, 2, 6), (decodeWord 7 12, 2, 3, 6), (decodeWord 7 18, 0, 5, 6),
  (decodeWord 7 20, 2, 5, 6), (decodeWord 7 32, 0, 0, 3), (decodeWord 7 34, 0, 2, 2),
  (decodeWord 7 36, 0, 0, 0), (decodeWord 7 40, 0, 0, 4), (decodeWord 7 42, 0, 2, 4),
  (decodeWord 7 44, 2, 3, 4), (decodeWord 7 50, 0, 5, 5), (decodeWord 7 52, 2, 5, 5),
  (decodeWord 7 66, 0, 4, 7), (decodeWord 7 68, 2, 4, 7), (decodeWord 7 72, 0, 0, 7),
  (decodeWord 7 74, 0, 2, 7), (decodeWord 7 76, 2, 3, 7), (decodeWord 7 82, 0, 5, 7),
  (decodeWord 7 84, 2, 5, 7)
]

def k3WitB : List (List RowDir × Nat × Nat × Nat) := [
  (decodeWord 7 2, 2, 4, 6), (decodeWord 7 4, 0, 4, 6), (decodeWord 7 8, 0, 2, 6),
  (decodeWord 7 10, 0, 0, 6), (decodeWord 7 12, 0, 3, 6), (decodeWord 7 18, 2, 5, 6),
  (decodeWord 7 20, 0, 5, 6), (decodeWord 7 32, 0, 2, 3), (decodeWord 7 34, 0, 0, 2),
  (decodeWord 7 36, 0, 0, 0), (decodeWord 7 40, 0, 2, 4), (decodeWord 7 42, 0, 0, 4),
  (decodeWord 7 44, 0, 3, 4), (decodeWord 7 50, 2, 5, 5), (decodeWord 7 52, 0, 5, 5),
  (decodeWord 7 66, 2, 4, 7), (decodeWord 7 68, 0, 4, 7), (decodeWord 7 72, 0, 2, 7),
  (decodeWord 7 74, 0, 0, 7), (decodeWord 7 76, 0, 3, 7), (decodeWord 7 82, 2, 5, 7),
  (decodeWord 7 84, 0, 5, 7)
]

theorem k3_clA1 : closedUnder1 [k3WordA] k3S1A = true := by decide
theorem k3_clA2 : closedUnder1 k3S1A k3S2A = true := by decide
theorem k3_clA3 : closedUnder1 k3S2A k3Tgt = true := by decide
theorem k3_clB1 : closedUnder1 [k3WordB] k3S1B = true := by decide
theorem k3_clB2 : closedUnder1 k3S1B k3S2B = true := by decide
theorem k3_clB3 : closedUnder1 k3S2B k3Tgt = true := by decide
theorem k3_witA_ok : k3WitA.all (checkWitness3 k3WordA) = true := by decide
theorem k3_witB_ok : k3WitB.all (checkWitness3 k3WordB) = true := by decide
theorem k3_witA_cov : k3WitA.map Prod.fst = k3Tgt := rfl
theorem k3_witB_cov : k3WitB.map Prod.fst = k3Tgt := rfl

theorem k3_word_minor_iff (w0 : List RowDir) (S1 S2 : List (List RowDir))
    (wits : List (List RowDir × Nat × Nat × Nat))
    (c1 : closedUnder1 [w0] S1 = true)
    (c2 : closedUnder1 S1 S2 = true)
    (c3 : closedUnder1 S2 k3Tgt = true)
    (hw : wits.all (checkWitness3 w0) = true)
    (hcov : wits.map Prod.fst = k3Tgt) (u : List RowDir) :
    IsWordKMinor 3 w0 u ↔ u ∈ k3Tgt := by
  constructor
  · intro h
    cases h with
    | succ i1 h1 h' =>
      have hu1 := isWordKMinor_of_closedUnder1 c1 (List.mem_singleton.mpr rfl)
        (IsWordKMinor.succ i1 h1 (IsWordKMinor.zero _))
      cases h' with
      | succ i2 h2 h'' =>
        have hu2 := isWordKMinor_of_closedUnder1 c2 hu1
          (IsWordKMinor.succ i2 h2 (IsWordKMinor.zero _))
        cases h'' with
        | succ i3 h3 h0 =>
          cases h0
          exact isWordKMinor_of_closedUnder1 c3 hu2
            (IsWordKMinor.succ i3 h3 (IsWordKMinor.zero _))
  · intro hu
    rw [← hcov, List.mem_map] at hu
    rcases hu with ⟨⟨tgt, i1, i2, i3⟩, hmem, rfl⟩
    exact isWordKMinor3_of_checkWitness3 (List.all_eq_true.mp hw _ hmem)

theorem ambig_k3_ordered {n : Nat} {mu : List Nat} {r₁ c₁ r₂ c₂ : Nat}
    (hn11 : 11 ≤ n) (hamb : IsAmbiguousTriple 3 n mu r₁ c₁ r₂ c₂) (hlt : r₁ < r₂) :
    n = 14 ∧ mu = [4, 4, 3, 2] ∧ r₁ = 2 ∧ c₁ = 3 ∧ r₂ = 3 ∧ c₂ = 2 := by
  rcases hamb with ⟨hsz, h1, h2, hne, hD⟩
  have hL4 := lemma4_ambiguous_triples_impl 3 n mu r₁ c₁ r₂ c₂ (by omega) (by omega) hsz h1 h2 hne
  have hcrit := hL4.1.mp ⟨hsz, h1, h2, hne, hD⟩
  have hup := hL4.2 ⟨hsz, h1, h2, hne, hD⟩
  simp only [rectSize] at hcrit
  rcases h1 with ⟨hyd, hc1, hprev1⟩
  rcases h2 with ⟨_, hc2, hprev2⟩
  have hc2_lt_c1 : c₂ < c₁ := by
    have hp := hprev2 (r₂ - 1) (by omega)
    have ha := isYoungDiagram_anti hyd (show r₁ ≤ r₂ - 1 by omega)
    omega
  -- Lower bound on diagramSize mu by prefix sum through row r₂
  let f : Nat → Nat := fun i =>
    if i < r₁ then c₁ + 1
    else if i = r₁ then c₁
    else if i < r₂ then c₂ + 1
    else c₂
  have hf_le : ∀ i, i ≤ r₂ → f i ≤ shapeRowLen mu i := by
    intro i hi
    simp only [f]
    by_cases hlt1 : i < r₁
    · simp only [hlt1, ↓reduceIte]
      have hp := hprev1 (r₁ - 1) (by omega)
      have ha := isYoungDiagram_anti hyd (show i ≤ r₁ - 1 by omega)
      omega
    · simp only [hlt1, ↓reduceIte]
      by_cases heq1 : i = r₁
      · subst heq1; simp [hc1]
      · simp only [heq1, ↓reduceIte]
        by_cases hlt2 : i < r₂
        · simp only [hlt2, ↓reduceIte]
          have hp := hprev2 (r₂ - 1) (by omega)
          have ha := isYoungDiagram_anti hyd (show i ≤ r₂ - 1 by omega)
          omega
        · have heq2 : i = r₂ := by omega
          subst heq2; simp [hc2]
  have hsum_le := diagramSize_ge_prefix_sum mu r₂ f hf_le
  -- Evaluate sumRange 0 (r₂ + 1) f
  have hsum_split : ∀ k, k ≤ r₂ + 1 →
      sumRange 0 k f =
        if k ≤ r₁ then k * (c₁ + 1)
        else if k = r₁ + 1 then r₁ * (c₁ + 1) + c₁
        else if k ≤ r₂ then r₁ * (c₁ + 1) + c₁ + (k - (r₁ + 1)) * (c₂ + 1)
        else r₁ * (c₁ + 1) + c₁ + (r₂ - (r₁ + 1)) * (c₂ + 1) + c₂ := by
    intro k hk
    induction k with
    | zero => simp [sumRange]
    | succ k' ih =>
        have hstep : sumRange 0 (k' + 1) f = sumRange 0 k' f + f k' := by
          suffices ∀ s m, sumRange s (m + 1) f = sumRange s m f + f (s + m) from by
            simpa using this 0 k'
          intro s m
          induction m generalizing s with
          | zero => simp [sumRange]
          | succ m' ihm =>
              change f s + sumRange (s + 1) (m' + 1) f = f s + sumRange (s + 1) m' f + f (s + (m' + 1))
              rw [ihm (s + 1)]
              have : s + 1 + m' = s + (m' + 1) := by omega
              rw [this]; omega
        rw [hstep, ih (by omega)]
        simp only [f]
        by_cases h1' : k' < r₁
        · have ha : k' ≤ r₁ := by omega
          have hb : k' + 1 ≤ r₁ := by omega
          simp only [h1', ha, hb, ↓reduceIte]
          rw [Nat.succ_mul]
        · by_cases h2' : k' = r₁
          · subst k'
            simp only [Nat.lt_irrefl, Nat.le_refl, show ¬ (r₁ + 1 ≤ r₁) by omega, ↓reduceIte]
          · by_cases h3' : k' < r₂
            · have hle1 : ¬ (k' ≤ r₁) := by omega
              have hle1' : ¬ (k' + 1 ≤ r₁) := by omega
              have hne1' : ¬ (k' + 1 = r₁ + 1) := by omega
              have hle2 : k' ≤ r₂ := by omega
              have hle2' : k' + 1 ≤ r₂ := by omega
              by_cases heq : k' = r₁ + 1
              · subst k'
                simp only [h1', h2', h3', hle1, hle1', hne1', hle2', ↓reduceIte]
                have : r₁ + 1 + 1 - (r₁ + 1) = 1 := by omega
                rw [this]; omega
              · simp only [h1', h2', h3', hle1, hle1', heq, hne1', hle2, hle2', ↓reduceIte]
                have : k' + 1 - (r₁ + 1) = (k' - (r₁ + 1)) + 1 := by omega
                rw [this, Nat.succ_mul]; omega
            · have hk2 : k' = r₂ := by omega
              subst k'
              have hle1 : ¬ (r₂ ≤ r₁) := by omega
              have hle1' : ¬ (r₂ + 1 ≤ r₁) := by omega
              have hne1' : ¬ (r₂ + 1 = r₁ + 1) := by omega
              have hle2' : ¬ (r₂ + 1 ≤ r₂) := by omega
              by_cases heq : r₂ = r₁ + 1
              · rw [heq]
                simp only [show ¬ (r₁ + 1 < r₁) by omega, show ¬ (r₁ + 1 = r₁) by omega,
                  show ¬ (r₁ + 1 ≤ r₁) by omega, show ¬ (r₁ + 1 + 1 ≤ r₁) by omega,
                  show ¬ (r₁ + 1 + 1 = r₁ + 1) by omega, show ¬ (r₁ + 1 + 1 ≤ r₁ + 1) by omega,
                  Nat.lt_irrefl, Nat.sub_self, Nat.zero_mul, Nat.add_zero, ↓reduceIte]
              · simp only [h1', h2', Nat.lt_irrefl, hle1, hle1', heq, hne1', hle2', Nat.le_refl, ↓reduceIte]
  have hsum_val := hsum_split (r₂ + 1) (Nat.le_refl _)
  simp only [show ¬ (r₂ + 1 ≤ r₁) by omega, show ¬ (r₂ + 1 = r₁ + 1) by omega,
    show ¬ (r₂ + 1 ≤ r₂) by omega, ↓reduceIte] at hsum_val
  rw [hsum_val] at hsum_le
  -- Now set a = r₁ + 1, b = c₂ + 1, x = r₂ - r₁, y = c₁ - c₂
  have hrect1 : (r₁ + 1) * (c₁ + 1) = (r₁ + 1) * (c₂ + 1) + (r₁ + 1) * (c₁ - c₂) := by
    have : c₁ + 1 = (c₂ + 1) + (c₁ - c₂) := by omega
    rw [this, Nat.mul_add]
  have hrect2 : (r₂ + 1) * (c₂ + 1) = (r₁ + 1) * (c₂ + 1) + (r₂ - r₁) * (c₂ + 1) := by
    have : r₂ + 1 = (r₁ + 1) + (r₂ - r₁) := by omega
    rw [this, Nat.add_mul]
  have hlow : (r₁ + 1) * (c₂ + 1) + (r₁ + 1) * (c₁ - c₂) + (r₂ - r₁) * (c₂ + 1) ≤ n + 1 := by
    have h1eq : r₁ * (c₁ + 1) + c₁ + 1 = (r₁ + 1) * (c₁ + 1) := by
      rw [Nat.succ_mul]; omega
    have h2eq : (r₂ - (r₁ + 1)) * (c₂ + 1) + c₂ + 1 = (r₂ - r₁) * (c₂ + 1) := by
      rw [show r₂ - r₁ = (r₂ - (r₁ + 1)) + 1 by omega, Nat.succ_mul]; omega
    omega
  rw [hrect1, hrect2] at hcrit
  have hxb_le : (r₂ - r₁) * (c₂ + 1) ≤ 3 := by omega
  have hay_le : (r₁ + 1) * (c₁ - c₂) ≤ 3 := by omega
  have ha_le : r₁ + 1 ≤ 3 := by
    have : (r₁ + 1) * 1 ≤ (r₁ + 1) * (c₁ - c₂) := Nat.mul_le_mul_left _ (by omega); omega
  have hb_le : c₂ + 1 ≤ 3 := by
    have : 1 * (c₂ + 1) ≤ (r₂ - r₁) * (c₂ + 1) := Nat.mul_le_mul_right _ (by omega); omega
  have hab_ge : 6 ≤ (r₁ + 1) * (c₂ + 1) := by omega
  have hab_eq : r₁ + 1 = 3 ∧ c₂ + 1 = 3 := by
    have : (r₁ + 1 = 1 ∨ r₁ + 1 = 2 ∨ r₁ + 1 = 3) ∧ (c₂ + 1 = 1 ∨ c₂ + 1 = 2 ∨ c₂ + 1 = 3) := by omega
    rcases this with ⟨ha_c | ha_c | ha_c, hb_c | hb_c | hb_c⟩
    · rw [ha_c, hb_c] at hab_ge; omega
    · rw [ha_c, hb_c] at hab_ge; omega
    · rw [ha_c, hb_c] at hab_ge; omega
    · rw [ha_c, hb_c] at hab_ge; omega
    · rw [ha_c, hb_c] at hab_ge; omega
    · rw [ha_c] at hay_le hcrit; rw [hb_c] at hxb_le hcrit
      have hy_eq : c₁ - c₂ = 1 := by omega
      have hx_eq : r₂ - r₁ = 1 := by omega
      rw [hy_eq, hx_eq] at hcrit; omega
    · rw [ha_c, hb_c] at hab_ge; omega
    · rw [ha_c] at hay_le hcrit; rw [hb_c] at hxb_le hcrit
      have hy_eq : c₁ - c₂ = 1 := by omega
      have hx_eq : r₂ - r₁ = 1 := by omega
      rw [hy_eq, hx_eq] at hcrit; omega
    · exact ⟨ha_c, hb_c⟩
  rcases hab_eq with ⟨ha3, hb3⟩
  have hy1' : c₁ - c₂ = 1 := by rw [ha3] at hay_le; omega
  have hx1' : r₂ - r₁ = 1 := by rw [hb3] at hxb_le; omega
  have hr1 : r₁ = 2 := by omega
  have hc2' : c₂ = 2 := by omega
  have hr2 : r₂ = 3 := by omega
  have hc1' : c₁ = 3 := by omega
  have hn14 : n = 14 := by rw [ha3, hb3, hy1', hx1'] at hlow; omega
  -- Deduce mu = [4, 4, 3, 2]
  have hmu_eq : mu = [4, 4, 3, 2] := by
    have hrl0 : 4 ≤ shapeRowLen mu 0 := by
      have hp := hprev1 1 (by omega)
      have ha := isYoungDiagram_anti hyd (show 0 ≤ 1 by omega); omega
    have hrl1 : 4 ≤ shapeRowLen mu 1 := by have := hprev1 1 (by omega); omega
    have hrl2 : shapeRowLen mu 2 = 3 := by rw [hr1] at hc1; omega
    have hrl3 : shapeRowLen mu 3 = 2 := by rw [hr2] at hc2; omega
    cases mu with
    | nil => simp [shapeRowLen] at hrl3
    | cons a0 r0 =>
        cases r0 with
        | nil => simp [shapeRowLen] at hrl3
        | cons a1 r1 =>
            cases r1 with
            | nil => simp [shapeRowLen] at hrl3
            | cons a2 r2 =>
                cases r2 with
                | nil => simp [shapeRowLen] at hrl3
                | cons a3 rest =>
                    simp [shapeRowLen] at hrl0 hrl1 hrl2 hrl3
                    simp [diagramSize] at hsz
                    have ha0 : a0 = 4 := by omega
                    have ha1' : a1 = 4 := by omega
                    have hrest0 : diagramSize rest = 0 := by omega
                    have hrest_nil : rest = [] := by
                      cases rest with
                      | nil => rfl
                      | cons a4 _ =>
                          have hpos := isYoungDiagram_pos hyd 4 (by simp)
                          simp [shapeRowLen] at hpos
                          simp [diagramSize] at hrest0; omega
                    subst ha0; subst ha1'; subst hrl2; subst hrl3; subst hrest_nil; rfl
  exact ⟨hn14, hmu_eq, hr1, hc1', hr2, hc2'⟩

def outerCornersAux (r : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | a :: rest =>
      (if shapeRowLen rest 0 < a then [(r, a - 1)] else []) ++ outerCornersAux (r + 1) rest

def outerCorners (lam : List Nat) : List (Nat × Nat) :=
  outerCornersAux 0 lam

theorem mem_outerCornersAux {base r c : Nat} {lam : List Nat}
    (hge : base ≤ r) (hc : c + 1 = shapeRowLen lam (r - base))
    (hnext : shapeRowLen lam (r - base + 1) ≤ c) :
    (r, c) ∈ outerCornersAux base lam := by
  induction lam generalizing base with
  | nil => simp [shapeRowLen] at hc
  | cons a rest ih =>
      simp only [outerCornersAux, List.mem_append]
      by_cases heq : r = base
      · subst heq
        have hc' : c + 1 = a := by simpa [shapeRowLen] using hc
        have hn' : shapeRowLen rest 0 ≤ c := by simpa [shapeRowLen] using hnext
        have hlt : shapeRowLen rest 0 < a := by omega
        left; simp only [hlt, ↓reduceIte, List.mem_singleton]
        exact Prod.ext rfl (by omega)
      · right
        have hsub : r - base = (r - (base + 1)) + 1 := by omega
        rw [hsub] at hc hnext
        have hc' : c + 1 = shapeRowLen rest (r - (base + 1)) := by simpa [shapeRowLen] using hc
        have hn' : shapeRowLen rest (r - (base + 1) + 1) ≤ c := by simpa [shapeRowLen] using hnext
        exact ih (by omega) hc' hn'

theorem max_mem_outerCorners {m r c : Nat} {T : Tableau} (hT : IsSYT (m + 1) T)
    (hget : entryAt T r c = some (m + 1)) :
    (r, c) ∈ outerCorners (shape T) ∧ shape (removeMax (m + 1) T) = decDiagramRow (shape T) r := by
  have hrc := entryAt_lt_shapeRowLen hget
  have hoc_c : c + 1 = shapeRowLen (shape T) r := by
    by_cases hlt : c + 1 < shapeRowLen (shape T) r
    · rcases (entryAt_isSome_iff T r (c + 1)).mpr hlt with ⟨e, he⟩
      have hgt := isSYT_row_strict hT (by omega) hget he
      have hbd := hT.2.1 r (c + 1) e he; omega
    · omega
  have hoc_d : shapeRowLen (shape T) (r + 1) ≤ c := by
    by_cases hlt : c < shapeRowLen (shape T) (r + 1)
    · rcases (entryAt_isSome_iff T (r + 1) c).mpr hlt with ⟨e, he⟩
      have hgt := isSYT_col_strict hT (by omega) hget he
      have hbd := hT.2.1 (r + 1) c e he; omega
    · omega
  refine ⟨mem_outerCornersAux (Nat.zero_le r) (by simpa using hoc_c) (by simpa using hoc_d), ?_⟩
  rw [removeMax_eq_removeRowLast hT hget, shape_removeRowLast]

def validChains3 (lam : List Nat) : List (List (Nat × Nat)) :=
  (outerCorners lam).flatMap fun c13 =>
    let lam12 := decDiagramRow lam c13.1
    (outerCorners lam12).flatMap fun c12 =>
      let lam11 := decDiagramRow lam12 c12.1
      (outerCorners lam11).map fun c11 => [c11, c12, c13]

theorem collectMarkedCells_n13_mem {S : Tableau} (hS : IsSYT 13 S) (hsh : shape S = [4, 4, 3, 2]) :
    collectMarkedCells S 11 3 ∈ validChains3 [4, 4, 3, 2] := by
  rcases hS.2.2.1 13 (by omega) (by omega) with ⟨r13, c13, hg13, _⟩
  rcases hS.2.2.1 12 (by omega) (by omega) with ⟨r12, c12, hg12, _⟩
  rcases hS.2.2.1 11 (by omega) (by omega) with ⟨r11, c11, hg11, _⟩
  have hf13 := findEntry_of_isSYT hS hg13
  have hf12 := findEntry_of_isSYT hS hg12
  have hf11 := findEntry_of_isSYT hS hg11
  have hcm : collectMarkedCells S 11 3 = [(r11, c11), (r12, c12), (r13, c13)] := by
    simp [collectMarkedCells, hf11, hf12, hf13]
  rw [hcm]
  have hm13 := max_mem_outerCorners hS hg13
  have hS12 : IsSYT 12 (removeMax 13 S) := removeMax_isSYT hS
  have hrm13 := removeMax_eq_removeRowLast hS hg13
  have hoc13_c : c13 + 1 = shapeRowLen (shape S) r13 := by
    have hlt := entryAt_lt_shapeRowLen hg13
    by_cases h : c13 + 1 < shapeRowLen (shape S) r13
    · rcases (entryAt_isSome_iff S r13 (c13 + 1)).mpr h with ⟨e, he⟩
      have := isSYT_row_strict hS (by omega) hg13 he; have := hS.2.1 r13 (c13 + 1) e he; omega
    · omega
  have hoc13_d : shapeRowLen (shape S) (r13 + 1) ≤ c13 := by
    by_cases h : c13 < shapeRowLen (shape S) (r13 + 1)
    · rcases (entryAt_isSome_iff S (r13 + 1) c13).mpr h with ⟨e, he⟩
      have := isSYT_col_strict hS (by omega) hg13 he; have := hS.2.1 (r13 + 1) c13 e he; omega
    · omega
  have hg12' : entryAt (removeMax 13 S) r12 c12 = some 12 := by
    rw [hrm13, entryAt_removeRowLast_of_oc hS.1 r13 c13 hoc13_c hoc13_d]
    have hne : ¬ (r12 = r13 ∧ c12 = c13) := fun ⟨hr, hc⟩ => by
      subst hr; subst hc; rw [hg13] at hg12; cases hg12
    simp [hne, hg12]
  have hg11' : entryAt (removeMax 13 S) r11 c11 = some 11 := by
    rw [hrm13, entryAt_removeRowLast_of_oc hS.1 r13 c13 hoc13_c hoc13_d]
    have hne : ¬ (r11 = r13 ∧ c11 = c13) := fun ⟨hr, hc⟩ => by
      subst hr; subst hc; rw [hg13] at hg11; cases hg11
    simp [hne, hg11]
  have hm12 := max_mem_outerCorners hS12 hg12'
  have hrm12 := removeMax_eq_removeRowLast hS12 hg12'
  have hoc12_c : c12 + 1 = shapeRowLen (shape (removeMax 13 S)) r12 := by
    have hlt := entryAt_lt_shapeRowLen hg12'
    by_cases h : c12 + 1 < shapeRowLen (shape (removeMax 13 S)) r12
    · rcases (entryAt_isSome_iff (removeMax 13 S) r12 (c12 + 1)).mpr h with ⟨e, he⟩
      have := isSYT_row_strict hS12 (by omega) hg12' he; have := hS12.2.1 r12 (c12 + 1) e he; omega
    · omega
  have hoc12_d : shapeRowLen (shape (removeMax 13 S)) (r12 + 1) ≤ c12 := by
    by_cases h : c12 < shapeRowLen (shape (removeMax 13 S)) (r12 + 1)
    · rcases (entryAt_isSome_iff (removeMax 13 S) (r12 + 1) c12).mpr h with ⟨e, he⟩
      have := isSYT_col_strict hS12 (by omega) hg12' he; have := hS12.2.1 (r12 + 1) c12 e he; omega
    · omega
  have hg11'' : entryAt (removeMax 12 (removeMax 13 S)) r11 c11 = some 11 := by
    rw [hrm12, entryAt_removeRowLast_of_oc hS12.1 r12 c12 hoc12_c hoc12_d]
    have hne : ¬ (r11 = r12 ∧ c11 = c12) := fun ⟨hr, hc⟩ => by
      subst hr; subst hc; rw [hg12'] at hg11'; cases hg11'
    simp [hne, hg11']
  have hS11 : IsSYT 11 (removeMax 12 (removeMax 13 S)) := removeMax_isSYT hS12
  have hm11 := max_mem_outerCorners hS11 hg11''
  simp only [validChains3, List.mem_flatMap, List.mem_map]
  refine ⟨(r13, c13), by rw [← hsh]; exact hm13.1, (r12, c12), ?_, (r11, c11), ?_, rfl⟩
  · rw [← hsh, ← hm13.2]; exact hm12.1
  · rw [← hsh, ← hm13.2, ← hm12.2]; exact hm11.1

theorem addCellToRow_isSYT_n14 {S : Tableau} (hS : IsSYT 13 S) (hsh : shape S = [4, 4, 3, 2])
    {r c : Nat} (hrc : (r = 2 ∧ c = 3) ∨ (r = 3 ∧ c = 2)) :
    IsSYT 14 (addCellToRow S r 14) ∧
    shape (addCellToRow S r 14) = addCellToDiagram [4, 4, 3, 2] r ∧
    topPartFrom 10 4 (addCellToRow S r 14) =
      { lam := addCellToDiagram [4, 4, 3, 2] r, marked := collectMarkedCells S 11 3 ++ [(r, c)] } := by
  have hSlen : S.length = 4 := by
    have := congrArg List.length hsh; simpa [shape] using this
  have hadd : IsAddableCell (shape S) r c := by
    rw [hsh]
    rcases hrc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by simp [IsYoungDiagram], rfl, fun r' hr' => ?_⟩
      have : r' = 1 := by omega
      subst this; simp [shapeRowLen]
    · refine ⟨by simp [IsYoungDiagram], rfl, fun r' hr' => ?_⟩
      have : r' = 2 := by omega
      subst this; simp [shapeRowLen]
  have hsh_add : shape (addCellToRow S r 14) = addCellToDiagram (shape S) r :=
    shape_addCellToRow S r 14 (by rcases hrc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
  have hadd_p := addCellToDiagram_props hadd
  have hent := fun i j => entryAt_addCellToRow (S := S) (r := r) (c := c) (v := 14) hadd i j
  have hSYT14 : IsSYT 14 (addCellToRow S r 14) := by
    refine ⟨by rw [hsh_add]; exact hadd_p.1, ?_, ?_, ?_, ?_⟩
    · intro i j e he
      rw [hent] at he
      by_cases hhit : i = r ∧ j = c
      · simp only [hhit] at he; injection he with hv; omega
      · simp only [hhit, ↓reduceIte] at he
        have hb := hS.2.1 i j e he; omega
    · intro v hv1 hv14
      by_cases hv : v = 14
      · subst hv
        refine ⟨r, c, by rw [hent]; simp, fun i j hij => ?_⟩
        rw [hent] at hij
        by_cases hhit : i = r ∧ j = c
        · exact hhit
        · simp only [hhit, ↓reduceIte] at hij
          have hb := hS.2.1 i j 14 hij; omega
      · rcases hS.2.2.1 v hv1 (by omega) with ⟨i0, j0, hg0, huniq0⟩
        have hne0 : ¬ (i0 = r ∧ j0 = c) := fun ⟨ha, hb⟩ => by
          subst ha; subst hb
          have := entryAt_lt_shapeRowLen hg0; have := hadd.2.1; omega
        refine ⟨i0, j0, by rw [hent]; simp [hne0, hg0], fun i j hij => ?_⟩
        rw [hent] at hij
        by_cases hhit : i = r ∧ j = c
        · simp only [hhit] at hij; injection hij with hv'; omega
        · simp only [hhit, ↓reduceIte] at hij; exact huniq0 i j hij
    · intro i j e₁ e₂ h1 h2
      rw [hent] at h1 h2
      by_cases hhit1 : i = r ∧ j = c
      · rcases hhit1 with ⟨hi, hj⟩; subst i; subst j
        have hnone : entryAt S r (c + 1) = none := (entryAt_none_iff S r (c + 1)).mpr (by have := hadd.2.1; omega)
        simp [hnone] at h2
      · simp only [hhit1, ↓reduceIte] at h1
        by_cases hhit2 : i = r ∧ j + 1 = c
        · simp only [hhit2] at h2; injection h2 with hv2
          have hb := hS.2.1 i j e₁ h1; omega
        · simp only [hhit2, ↓reduceIte] at h2
          exact hS.2.2.2.1 i j e₁ e₂ h1 h2
    · intro i j e₁ e₂ h1 h2
      rw [hent] at h1 h2
      by_cases hhit1 : i = r ∧ j = c
      · rcases hhit1 with ⟨hi, hj⟩; subst i; subst j
        have hnone : entryAt S (r + 1) c = none := by
          apply (entryAt_none_iff S (r + 1) c).mpr
          rw [hsh]; rcases hrc with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> subst h1' <;> subst h2' <;> simp [shapeRowLen]
        simp [hnone] at h2
      · simp only [hhit1, ↓reduceIte] at h1
        by_cases hhit2 : i + 1 = r ∧ j = c
        · simp only [hhit2] at h2; injection h2 with hv2
          have hb := hS.2.1 i j e₁ h1; omega
        · simp only [hhit2, ↓reduceIte] at h2
          exact hS.2.2.2.2 i j e₁ e₂ h1 h2
  have hsh_add' : shape (addCellToRow S r 14) = addCellToDiagram [4, 4, 3, 2] r := by
    rw [hsh_add, hsh]
  refine ⟨hSYT14, hsh_add', ?_⟩
  simp only [topPartFrom, hsh_add']
  congr 1
  have hcm3 := collectMarkedCells_props hS 11 3 (by omega) (by omega)
  apply collectMarkedCells_of_spec hSYT14 (by omega) (by omega)
    (collectMarkedCells S 11 3 ++ [(r, c)]) (by simp [hcm3.1])
  intro i p hp
  by_cases hi : i < 3
  · rw [listGetOpt_append_left _ _ i (by omega)] at hp
    rcases (hcm3.2 i p).mp hp with ⟨_, hgetp⟩
    rcases p with ⟨pr, pc⟩
    simp only [] at hgetp
    have hne : ¬ (pr = r ∧ pc = c) := fun ⟨ha, hb⟩ => by
      subst pr; subst pc
      have := entryAt_lt_shapeRowLen hgetp; have := hadd.2.1; omega
    rw [hent]; simp [hne, hgetp]
  · have hi_lt : i < 4 := by have := listGetOpt_length_lt hp; simp [hcm3.1] at this; omega
    have hi3 : i = 3 := by omega
    subst hi3
    have hr' := listGetOpt_append_right (collectMarkedCells S 11 3) [(r, c)] 0
    rw [hcm3.1] at hr'
    rw [hr'] at hp; simp [listGetOpt] at hp; subst hp
    rw [hent]; simp

def some3StepReaches (st0 w : TopState) : Bool :=
  let s2 := dedupTopStates ((topSteps1 st0).flatMap topSteps1)
  s2.any fun st2 => (topSteps1 st2).any fun st3 => beqTopState (cutTopState 1 st3) w

def no3StepReaches (st0 w : TopState) : Bool :=
  let s2 := dedupTopStates ((topSteps1 st0).flatMap topSteps1)
  s2.all fun st2 => (topSteps1 st2).all fun st3 => !(beqTopState (cutTopState 1 st3) w)

theorem inTopQ_3_1_iff (st0 w : TopState) :
    InTopQ 3 1 st0 w ↔
    ∃ st2 ∈ dedupTopStates ((topSteps1 st0).flatMap topSteps1),
      ∃ st3 ∈ topSteps1 st2, cutTopState 1 st3 = w := by
  simp only [InTopQ, topReachCutList, mem_dedupTopStates, List.mem_map, mem_topStepsList_iff,
    List.mem_singleton]
  constructor
  · rintro ⟨st3, ⟨_, rfl, hp⟩, hcut⟩
    cases hp with
    | @succ _ _ st1 _ h1 hp2 =>
        cases hp2 with
        | @succ _ _ st2 _ h2 hp3 =>
            cases hp3 with
            | @succ _ _ st3' _ h3 hp0 =>
                cases hp0
                exact ⟨st2, List.mem_flatMap.mpr ⟨st1, h1, h2⟩, st3, h3, hcut⟩
  · rintro ⟨st2, hst2, st3, h3, hcut⟩
    rw [List.mem_flatMap] at hst2
    rcases hst2 with ⟨st1, h1, h2⟩
    exact ⟨st3, ⟨st0, rfl, TopStepPath.succ h1 (TopStepPath.succ h2 (TopStepPath.succ h3 (TopStepPath.zero st3)))⟩, hcut⟩

theorem inTopQ_of_some3Step {st0 w : TopState} (h : some3StepReaches st0 w = true) :
    InTopQ 3 1 st0 w := by
  simp only [some3StepReaches, List.any_eq_true] at h
  rcases h with ⟨st2, h2, st3, h3, hbeq⟩
  exact (inTopQ_3_1_iff st0 w).mpr ⟨st2, h2, st3, h3, (beqTopState_eq_true_iff _ _).mp hbeq⟩

theorem not_inTopQ_of_no3Step {st0 w : TopState} (h : no3StepReaches st0 w = true) :
    ¬ InTopQ 3 1 st0 w := by
  simp only [no3StepReaches, List.all_eq_true] at h
  intro hin
  rcases (inTopQ_3_1_iff st0 w).mp hin with ⟨st2, h2, st3, h3, hcut⟩
  have hnb := h st2 h2 st3 h3
  have hb := (beqTopState_eq_true_iff _ _).mpr hcut
  rw [hb] at hnb; cases hnb

def checkN14Wit (entry : List (Nat × Nat) × Bool × TopState) : Bool :=
  let c3 := entry.1
  let isA := entry.2.1
  let w := entry.2.2
  let stA : TopState := { lam := [4, 4, 4, 2], marked := c3 ++ [(2, 3)] }
  let stB : TopState := { lam := [4, 4, 3, 3], marked := c3 ++ [(3, 2)] }
  if isA then some3StepReaches stA w && no3StepReaches stB w
  else some3StepReaches stB w && no3StepReaches stA w

def k3N14Wit0 : List (List (Nat × Nat) × Bool × TopState) := [
  ([(2, 2), (0, 3), (1, 3)], false, { lam := [3, 3, 3, 2], marked := [(3, 1)] }),
  ([(3, 1), (0, 3), (1, 3)], false, { lam := [4, 3, 2, 2], marked := [(3, 1)] }),
  ([(0, 3), (2, 2), (1, 3)], false, { lam := [3, 3, 3, 2], marked := [(3, 1)] }),
  ([(1, 2), (2, 2), (1, 3)], false, { lam := [3, 3, 3, 2], marked := [(3, 1)] }),
  ([(3, 1), (2, 2), (1, 3)], false, { lam := [3, 3, 3, 2], marked := [(3, 1)] }),
  ([(0, 3), (3, 1), (1, 3)], false, { lam := [4, 4, 2, 1], marked := [(3, 0)] })
]

def k3N14Wit1 : List (List (Nat × Nat) × Bool × TopState) := [
  ([(2, 2), (3, 1), (1, 3)], false, { lam := [4, 4, 2, 1], marked := [(3, 0)] }),
  ([(3, 0), (3, 1), (1, 3)], false, { lam := [4, 4, 2, 1], marked := [(3, 0)] }),
  ([(0, 3), (1, 3), (2, 2)], true, { lam := [4, 3, 3, 1], marked := [(0, 3)] }),
  ([(1, 2), (1, 3), (2, 2)], true, { lam := [4, 3, 3, 1], marked := [(0, 3)] }),
  ([(3, 1), (1, 3), (2, 2)], true, { lam := [4, 3, 3, 1], marked := [(0, 3)] })
]

def k3N14Wit2 : List (List (Nat × Nat) × Bool × TopState) := [
  ([(1, 3), (3, 1), (2, 2)], true, { lam := [4, 3, 2, 2], marked := [(0, 3)] }),
  ([(2, 1), (3, 1), (2, 2)], true, { lam := [4, 3, 2, 2], marked := [(0, 3)] }),
  ([(3, 0), (3, 1), (2, 2)], true, { lam := [4, 3, 2, 2], marked := [(0, 3)] }),
  ([(0, 3), (1, 3), (3, 1)], true, { lam := [4, 3, 2, 2], marked := [(0, 3)] }),
  ([(2, 2), (1, 3), (3, 1)], true, { lam := [4, 3, 2, 2], marked := [(0, 3)] }),
  ([(3, 0), (1, 3), (3, 1)], true, { lam := [4, 3, 2, 2], marked := [(0, 3)] })
]

def k3N14Wit3 : List (List (Nat × Nat) × Bool × TopState) := [
  ([(1, 3), (2, 2), (3, 1)], true, { lam := [4, 3, 2, 2], marked := [(0, 3)] }),
  ([(2, 1), (2, 2), (3, 1)], true, { lam := [4, 3, 2, 2], marked := [(0, 3)] }),
  ([(3, 0), (2, 2), (3, 1)], true, { lam := [4, 3, 2, 2], marked := [(0, 3)] }),
  ([(1, 3), (3, 0), (3, 1)], true, { lam := [4, 3, 2, 2], marked := [(0, 3)] }),
  ([(2, 2), (3, 0), (3, 1)], true, { lam := [4, 3, 2, 2], marked := [(0, 3)] })
]

def k3N14Wits : List (List (Nat × Nat) × Bool × TopState) :=
  k3N14Wit0 ++ k3N14Wit1 ++ k3N14Wit2 ++ k3N14Wit3

theorem k3N14_ok0 : k3N14Wit0.all checkN14Wit = true := by decide
theorem k3N14_ok1 : k3N14Wit1.all checkN14Wit = true := by decide
theorem k3N14_ok2 : k3N14Wit2.all checkN14Wit = true := by decide
theorem k3N14_ok3 : k3N14Wit3.all checkN14Wit = true := by decide
theorem k3N14_cov : k3N14Wits.map Prod.fst = validChains3 [4, 4, 3, 2] := rfl

theorem k3N14_all_sep (c3 : List (Nat × Nat)) (hc3 : c3 ∈ validChains3 [4, 4, 3, 2]) :
    ∃ w : TopState,
      InTopQ 3 1 { lam := [4, 4, 4, 2], marked := c3 ++ [(2, 3)] } w ↔
      ¬ InTopQ 3 1 { lam := [4, 4, 3, 3], marked := c3 ++ [(3, 2)] } w := by
  rw [← k3N14_cov, List.mem_map] at hc3
  rcases hc3 with ⟨⟨c3', isA, w⟩, hmem, rfl⟩
  have hok : checkN14Wit (c3', isA, w) = true := by
    simp only [k3N14Wits, List.mem_append] at hmem
    rcases hmem with ((h | h) | h) | h
    · exact List.all_eq_true.mp k3N14_ok0 _ h
    · exact List.all_eq_true.mp k3N14_ok1 _ h
    · exact List.all_eq_true.mp k3N14_ok2 _ h
    · exact List.all_eq_true.mp k3N14_ok3 _ h
  simp only [checkN14Wit] at hok
  cases isA
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
    have hB := inTopQ_of_some3Step hok.1
    have hA := not_inTopQ_of_no3Step hok.2
    exact ⟨w, ⟨fun h => absurd h hA, fun h => absurd hB h⟩⟩
  · simp only [↓reduceIte, Bool.and_eq_true] at hok
    have hA := inTopQ_of_some3Step hok.1
    have hB := not_inTopQ_of_no3Step hok.2
    exact ⟨w, ⟨fun _ => hB, fun _ => hA⟩⟩

theorem k3Tgt_ballot : k3Tgt.all (isBallotFromBool 0 0) = true := by decide
theorem k3Tgt_nodup : listNodupWords k3Tgt = true := by decide

/-- **Claim T1a (Theorem 1 Sharp Lower Bound and Unique `n = 14` Ambiguous Triple):**
(a) `k3CounterTableauA` and `k3CounterTableauB` are distinct `SYT 10` with 22 common
    `3`-minors, their `n`-entry prefixes for `4 ≤ n ≤ 10` are distinct `SYT n` with equal
    `M_3`, and `M_3` is not injective on `YT(n)` for every `2 ≤ n ≤ 10`;
(b) `([4, 4, 3, 2], (2, 3), (3, 2))` IS an ambiguous triple for `k = 3, n = 14`, and is
    the unique ambiguous triple (up to swapping `c₁, c₂`) for `k = 3` and `n ≥ 11`;
(c) For every `S ∈ YT(13)` of shape `[4, 4, 3, 2]`, `M_3(S + 14@(2,3)) ≠ M_3(S + 14@(3,2))`. -/
public theorem theorem1_k3_sharpness_and_n14_triple_impl :
    (IsSYT 10 k3CounterTableauA ∧ IsSYT 10 k3CounterTableauB ∧
      k3CounterTableauA ≠ k3CounterTableauB ∧
      EqualMinorSets 3 k3CounterTableauA k3CounterTableauB ∧
      (∃ L : List Tableau, L.length = 22 ∧
        (∀ i j T₁ T₂, i < j → listGetOpt L i = some T₁ → listGetOpt L j = some T₂ → T₁ ≠ T₂) ∧
        (∀ U, IsKMinor 3 k3CounterTableauA U ↔ U ∈ L)) ∧
      (∀ n : Nat, 4 ≤ n → n ≤ 10 →
        IsSYT n (prefixTableau n k3CounterTableauA) ∧
        IsSYT n (prefixTableau n k3CounterTableauB) ∧
        prefixTableau n k3CounterTableauA ≠ prefixTableau n k3CounterTableauB ∧
        EqualMinorSets 3 (prefixTableau n k3CounterTableauA) (prefixTableau n k3CounterTableauB)) ∧
      ∀ n : Nat, 2 ≤ n → n ≤ 10 → ¬ InjectiveMinorSet 3 n) ∧
    (IsAmbiguousTriple 3 14 [4, 4, 3, 2] 2 3 3 2 ∧
      ∀ n : Nat, ∀ mu : List Nat, ∀ r₁ c₁ r₂ c₂ : Nat,
        11 ≤ n → IsAmbiguousTriple 3 n mu r₁ c₁ r₂ c₂ →
        n = 14 ∧ mu = [4, 4, 3, 2] ∧
        ((r₁ = 2 ∧ c₁ = 3 ∧ r₂ = 3 ∧ c₂ = 2) ∨ (r₁ = 3 ∧ c₁ = 2 ∧ r₂ = 2 ∧ c₂ = 3))) ∧
    (∀ S : Tableau, IsSYT 13 S → shape S = [4, 4, 3, 2] →
      ¬ EqualMinorSets 3 (addCellToRow S 2 14) (addCellToRow S 3 14)) := by
  have hbA : IsBallot k3WordA := by simp [k3WordA, IsBallot, IsBallotFrom]
  have hbB : IsBallot k3WordB := by simp [k3WordB, IsBallot, IsBallotFrom]
  have hA10 : IsSYT 10 k3CounterTableauA := by
    rw [← k3WordA_tab]; exact (lemma7_two_row_deletion_impl k3WordA hbA).1.1
  have hB10 : IsSYT 10 k3CounterTableauB := by
    rw [← k3WordB_tab]; exact (lemma7_two_row_deletion_impl k3WordB hbB).1.1
  have hne10 : k3CounterTableauA ≠ k3CounterTableauB := by decide
  have hminA : ∀ U, IsKMinor 3 k3CounterTableauA U ↔ U ∈ k3Tgt.map ballotTableau := by
    intro U
    rw [← k3WordA_tab, isKMinor_ballot_iff 3 k3WordA hbA U, List.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, (k3_word_minor_iff k3WordA k3S1A k3S2A k3WitA k3_clA1 k3_clA2 k3_clA3 k3_witA_ok k3_witA_cov u).mp hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, (k3_word_minor_iff k3WordA k3S1A k3S2A k3WitA k3_clA1 k3_clA2 k3_clA3 k3_witA_ok k3_witA_cov u).mpr hu, rfl⟩
  have heq10 : EqualMinorSets 3 k3CounterTableauA k3CounterTableauB := by
    rw [← k3WordA_tab, ← k3WordB_tab]
    intro U
    rw [isKMinor_ballot_iff 3 k3WordA hbA U, isKMinor_ballot_iff 3 k3WordB hbB U]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, (k3_word_minor_iff k3WordB k3S1B k3S2B k3WitB k3_clB1 k3_clB2 k3_clB3 k3_witB_ok k3_witB_cov u).mpr
        ((k3_word_minor_iff k3WordA k3S1A k3S2A k3WitA k3_clA1 k3_clA2 k3_clA3 k3_witA_ok k3_witA_cov u).mp hu), rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, (k3_word_minor_iff k3WordA k3S1A k3S2A k3WitA k3_clA1 k3_clA2 k3_clA3 k3_witA_ok k3_witA_cov u).mpr
        ((k3_word_minor_iff k3WordB k3S1B k3S2B k3WitB k3_clB1 k3_clB2 k3_clB3 k3_witB_ok k3_witB_cov u).mp hu), rfl⟩
  have hL_nd : ListNodup (k3Tgt.map ballotTableau) := by
    apply listNodup_map_of_inj (listNodup_of_listNodupWords k3Tgt_nodup)
    intro a b ha hb htab
    exact ballotTableau_injective_of_isBallot
      (isBallotFrom_of_bool 0 0 a (List.all_eq_true.mp k3Tgt_ballot a ha))
      (isBallotFrom_of_bool 0 0 b (List.all_eq_true.mp k3Tgt_ballot b hb)) htab
  have hpref : ∀ n : Nat, 4 ≤ n → n ≤ 10 →
      IsSYT n (prefixTableau n k3CounterTableauA) ∧
      IsSYT n (prefixTableau n k3CounterTableauB) ∧
      prefixTableau n k3CounterTableauA ≠ prefixTableau n k3CounterTableauB ∧
      EqualMinorSets 3 (prefixTableau n k3CounterTableauA) (prefixTableau n k3CounterTableauB) := by
    intro n hn4 hn10
    have hcases : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
    have hstep_ge5 : ∀ d : Nat, d ≤ 5 →
        prefixTableau (10 - d) k3CounterTableauA = ballotTableau (k3WordA.take (k3WordA.length - d)) →
        prefixTableau (10 - d) k3CounterTableauB = ballotTableau (k3WordB.take (k3WordB.length - d)) →
        prefixTableau (10 - d) k3CounterTableauA ≠ prefixTableau (10 - d) k3CounterTableauB →
        IsSYT (10 - d) (prefixTableau (10 - d) k3CounterTableauA) ∧
        IsSYT (10 - d) (prefixTableau (10 - d) k3CounterTableauB) ∧
        prefixTableau (10 - d) k3CounterTableauA ≠ prefixTableau (10 - d) k3CounterTableauB ∧
        EqualMinorSets 3 (prefixTableau (10 - d) k3CounterTableauA) (prefixTableau (10 - d) k3CounterTableauB) := by
      intro d hd hpa hpb hne'
      have hdrop := equalMinorSets_prefix_drop (k := 3) d k3WordA k3WordB hbA hbB rfl (by omega)
        (by change 3 + 2 + d ≤ 10; omega) (by rw [k3WordA_tab, k3WordB_tab]; exact heq10)
      rcases hdrop with ⟨hb1, hb2, heq'⟩
      have hl1 : (k3WordA.take (k3WordA.length - d)).length = 10 - d := by
        change (k3WordA.take (10 - d)).length = 10 - d; rw [List.length_take]; change min (10 - d) 10 = 10 - d; omega
      have hl2 : (k3WordB.take (k3WordB.length - d)).length = 10 - d := by
        change (k3WordB.take (10 - d)).length = 10 - d; rw [List.length_take]; change min (10 - d) 10 = 10 - d; omega
      rw [hpa, hpb]
      exact ⟨by rw [← hl1]; exact (lemma7_two_row_deletion_impl _ hb1).1.1,
             by rw [← hl2]; exact (lemma7_two_row_deletion_impl _ hb2).1.1,
             by rwa [← hpa, ← hpb], heq'⟩
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hA4 : IsSYT 4 (prefixTableau 4 k3CounterTableauA) :=
        (lemma7_two_row_deletion_impl (k3WordA.take 4) (by simp [k3WordA, IsBallot, IsBallotFrom])).1.1
      have hB4 : IsSYT 4 (prefixTableau 4 k3CounterTableauB) :=
        (lemma7_two_row_deletion_impl (k3WordB.take 4) (by simp [k3WordB, IsBallot, IsBallotFrom])).1.1
      exact ⟨hA4, hB4, by decide, equalMinorSets_of_le_k_plus_1 (by omega) (by omega) hA4 hB4⟩
    · exact hstep_ge5 5 (by omega) rfl rfl (by decide)
    · exact hstep_ge5 4 (by omega) rfl rfl (by decide)
    · exact hstep_ge5 3 (by omega) rfl rfl (by decide)
    · exact hstep_ge5 2 (by omega) rfl rfl (by decide)
    · exact hstep_ge5 1 (by omega) rfl rfl (by decide)
    · exact ⟨hA10, hB10, hne10, heq10⟩
  have hex_ambig : IsAmbiguousTriple 3 14 [4, 4, 3, 2] 2 3 3 2 := by
    have h1 : IsAddableCell [4, 4, 3, 2] 2 3 := by
      refine ⟨by simp [IsYoungDiagram], rfl, fun r' hr' => ?_⟩
      have : r' = 1 := by omega
      subst this; simp [shapeRowLen]
    have h2 : IsAddableCell [4, 4, 3, 2] 3 2 := by
      refine ⟨by simp [IsYoungDiagram], rfl, fun r' hr' => ?_⟩
      have : r' = 2 := by omega
      subst this; simp [shapeRowLen]
    exact (lemma4_ambiguous_triples_impl 3 14 [4, 4, 3, 2] 2 3 3 2
      (by omega) (by omega) rfl h1 h2 (Or.inl (by omega))).1.mpr
      ⟨by decide, by decide⟩
  refine ⟨⟨hA10, hB10, hne10, heq10,
      ⟨k3Tgt.map ballotTableau, rfl, listNodup_pairwise_ne hL_nd, hminA⟩, hpref, ?_⟩,
      ⟨hex_ambig, ?_⟩, ?_⟩
  · intro n hn2 hn10
    by_cases hle8 : n ≤ 8
    · exact (theorem4_general_lower_bound_impl.2 3 n (by omega) hn2 (by omega)).2
    · rcases hpref n (by omega) hn10 with ⟨hAn, hBn, hnen, heqn⟩
      intro hinj; exact hnen (hinj _ _ hAn hBn heqn)
  · intro n mu r₁ c₁ r₂ c₂ hn11 hamb
    by_cases hlt : r₁ < r₂
    · rcases ambig_k3_ordered hn11 hamb hlt with ⟨hn, hmu, hr1, hc1, hr2, hc2⟩
      exact ⟨hn, hmu, Or.inl ⟨hr1, hc1, hr2, hc2⟩⟩
    · by_cases heq : r₁ = r₂
      · subst heq
        rcases hamb with ⟨_, ⟨_, hc1, _⟩, ⟨_, hc2, _⟩, hne, _⟩
        rcases hne with h | h
        · exact absurd rfl h
        · omega
      · have hgt : r₂ < r₁ := by omega
        have hamb_sym : IsAmbiguousTriple 3 n mu r₂ c₂ r₁ c₁ := by
          rcases hamb with ⟨hsz, h1, h2, hne, hD⟩
          exact ⟨hsz, h2, h1, hne.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm), fun nu => (hD nu).symm⟩
        rcases ambig_k3_ordered hn11 hamb_sym hgt with ⟨hn, hmu, hr2, hc2, hr1, hc1⟩
        exact ⟨hn, hmu, Or.inr ⟨hr1, hc1, hr2, hc2⟩⟩
  · intro S hS hsh
    have hA := addCellToRow_isSYT_n14 hS hsh (Or.inl ⟨rfl, rfl⟩)
    have hB := addCellToRow_isSYT_n14 hS hsh (Or.inr ⟨rfl, rfl⟩)
    have hc3_mem := collectMarkedCells_n13_mem hS hsh
    have hsep := k3N14_all_sep (collectMarkedCells S 11 3) hc3_mem
    have hL6 := (lemma6_top_part_invariance_impl 10 1 3 14 (addCellToRow S 2 14)
      (by omega) (by omega) rfl hA.1).2 (addCellToRow S 3 14) hB.1
    rw [hA.2.2, hB.2.2] at hL6
    exact hL6 hsep

end SytHookConjectureRefutation
