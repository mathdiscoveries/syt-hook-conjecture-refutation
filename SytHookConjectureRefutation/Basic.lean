/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.Defs

/-!
# General Structural Theory (Lemmas 1–5)

Pure-kernel Lean 4 proofs (zero Mathlib, zero `sorry`, zero `native_decide`) of:
* Core SYT / Young diagram / jeu de taquin `slideLoop` invariants;
* **Claim L1 (`lemma1_largest_entry_impl`)**: largest-entry deletion, commutation with `R_n`,
  and `k`-minor lifting;
* **Claim L2 (`lemma2_monotone_in_k_impl`)**: monotonicity of both `M_k` and `mM_k` in `k`;
* **Claim L3 (`lemma3_minor_shapes_impl`)**: shapes of `M_k(T)` equal `D_k(shape T)`;
* **Claim L4 (`lemma4_ambiguous_triples_impl`)**: Monks's ambiguity criterion and sharp bound
  `n + 1 ≤ k^2 + 2k`;
* **Claim L5 (`lemma5_step_and_lifting_impl`)**: step dichotomy and lifting consequences (a)–(b).
-/

@[expose] public section

namespace SytHookConjectureRefutation

/-! ### 1. Basic Logic, List, Diagram, and `entryAt` Primitives -/

theorem ne_or_of_not_and {a b c d : Nat} (h : ¬ (a = b ∧ c = d)) : a ≠ b ∨ c ≠ d := by
  by_cases hab : a = b
  · exact Or.inr (fun hcd => h ⟨hab, hcd⟩)
  · exact Or.inl hab

theorem not_and_of_ne_or {a b c d : Nat} (h : a ≠ b ∨ c ≠ d) : ¬ (a = b ∧ c = d) := by
  intro ⟨hab, hcd⟩
  cases h with
  | inl h1 => exact h1 hab
  | inr h2 => exact h2 hcd

theorem listGetOpt_length_lt {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : listGetOpt xs i = some x) : i < xs.length := by
  induction xs generalizing i with
  | nil => simp [listGetOpt] at h
  | cons _ _ ih =>
      cases i with
      | zero => simp
      | succ i' =>
          simp only [listGetOpt] at h
          have := ih h
          simp; omega

theorem listGetOpt_none_iff {α : Type} (xs : List α) (i : Nat) :
    listGetOpt xs i = none ↔ xs.length ≤ i := by
  induction xs generalizing i with
  | nil => simp [listGetOpt]
  | cons _ _ ih =>
      cases i with
      | zero => simp [listGetOpt]
      | succ i' =>
          simp only [listGetOpt, List.length_cons]
          rw [ih]; omega

theorem listGetOpt_isSome_iff {α : Type} (xs : List α) (i : Nat) :
    (∃ x, listGetOpt xs i = some x) ↔ i < xs.length := by
  constructor
  · rintro ⟨_, hx⟩; exact listGetOpt_length_lt hx
  · intro hlt
    cases h : listGetOpt xs i with
    | none => have := (listGetOpt_none_iff xs i).mp h; omega
    | some x => exact ⟨x, rfl⟩

theorem mem_iff_listGetOpt {α : Type} (xs : List α) (x : α) :
    x ∈ xs ↔ ∃ i, listGetOpt xs i = some x := by
  induction xs with
  | nil => simp [listGetOpt]
  | cons a rest ih =>
      simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨i, hi⟩)
        · exact ⟨0, rfl⟩
        · exact ⟨i + 1, hi⟩
      · rintro ⟨i, hi⟩
        cases i with
        | zero => simp [listGetOpt] at hi; exact Or.inl hi.symm
        | succ i' => exact Or.inr ⟨i', hi⟩

theorem listGetOpt_ext {α : Type} {xs ys : List α}
    (h : ∀ i, listGetOpt xs i = listGetOpt ys i) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons _ _ => have := h 0; simp [listGetOpt] at this
  | cons x xs' ih =>
      cases ys with
      | nil => have := h 0; simp [listGetOpt] at this
      | cons y ys' =>
          have h0 := h 0; simp [listGetOpt] at h0; subst h0
          congr 1; exact ih (fun i => h (i + 1))

theorem listGetOpt_map {α β : Type} (f : α → β) (xs : List α) (i : Nat) :
    listGetOpt (xs.map f) i = (listGetOpt xs i).map f := by
  induction xs generalizing i with
  | nil => simp [listGetOpt]
  | cons _ _ ih =>
      cases i with
      | zero => simp [listGetOpt]
      | succ i' => exact ih i'

theorem listGetOpt_append_left {α : Type} (xs ys : List α) (i : Nat) (h : i < xs.length) :
    listGetOpt (xs ++ ys) i = listGetOpt xs i := by
  induction xs generalizing i with
  | nil => simp at h
  | cons _ _ ih =>
      cases i with
      | zero => rfl
      | succ i' => exact ih i' (by simp at h; omega)

theorem listGetOpt_append_right {α : Type} (xs ys : List α) (i : Nat) :
    listGetOpt (xs ++ ys) (xs.length + i) = listGetOpt ys i := by
  induction xs with
  | nil => simp
  | cons _ xs ih =>
      simp only [List.cons_append, List.length_cons]
      have : xs.length + 1 + i = (xs.length + i) + 1 := by omega
      rw [this, listGetOpt, ih]

theorem listSet_length {α : Type} (xs : List α) (i : Nat) (v : α) :
    (listSet xs i v).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons _ _ ih =>
      cases i with
      | zero => rfl
      | succ i' => simp [listSet, ih]

theorem listGetOpt_listSet_eq {α : Type} (xs : List α) (i : Nat) (v : α) (h : i < xs.length) :
    listGetOpt (listSet xs i v) i = some v := by
  induction xs generalizing i with
  | nil => simp at h
  | cons _ _ ih =>
      cases i with
      | zero => rfl
      | succ i' => exact ih i' (by simp at h; omega)

theorem listGetOpt_listSet_ne {α : Type} (xs : List α) (i j : Nat) (v : α) (hne : j ≠ i) :
    listGetOpt (listSet xs i v) j = listGetOpt xs j := by
  induction xs generalizing i j with
  | nil => rfl
  | cons _ _ ih =>
      cases i with
      | zero =>
          cases j with
          | zero => exact False.elim (hne rfl)
          | succ _ => rfl
      | succ i' =>
          cases j with
          | zero => rfl
          | succ j' => exact ih i' j' (by omega)

theorem listDropLast_length {α : Type} (xs : List α) (h : 1 ≤ xs.length) :
    (listDropLast xs).length + 1 = xs.length := by
  induction xs with
  | nil => simp at h
  | cons _ xs ih =>
      cases xs with
      | nil => simp [listDropLast]
      | cons _ _ =>
          simp only [listDropLast, List.length_cons]
          have := ih (by simp); simp at this; omega

theorem listGetOpt_listDropLast_lt {α : Type} (xs : List α) (i : Nat)
    (h : i + 1 < xs.length) :
    listGetOpt (listDropLast xs) i = listGetOpt xs i := by
  induction xs generalizing i with
  | nil => simp at h
  | cons _ xs ih =>
      cases xs with
      | nil => simp at h
      | cons _ _ =>
          cases i with
          | zero => rfl
          | succ i' =>
              simp only [listDropLast, listGetOpt]
              exact ih i' (by simp at h ⊢; omega)

theorem list_eq_dropLast_snoc {α : Type} (xs : List α) (c : Nat) (x : α)
    (hlen : c + 1 = xs.length) (hget : listGetOpt xs c = some x) :
    xs = listDropLast xs ++ [x] := by
  induction xs generalizing c with
  | nil => simp at hlen
  | cons a as ih =>
      cases as with
      | nil =>
          cases c with
          | zero => simp [listGetOpt] at hget; subst hget; rfl
          | succ _ => simp at hlen
      | cons b bs =>
          cases c with
          | zero => simp at hlen
          | succ c' =>
              simp only [listDropLast, List.cons_append]
              congr 1
              exact ih c' (by simp at hlen ⊢; omega) hget

theorem shapeRowLen_shape (T : Tableau) (r : Nat) :
    shapeRowLen (shape T) r =
      match listGetOpt T r with
      | none => 0
      | some row => row.length := by
  induction T generalizing r with
  | nil => simp [shape, shapeRowLen, listGetOpt]
  | cons _ _ ih =>
      cases r with
      | zero => simp [shape, shapeRowLen, listGetOpt]
      | succ r' => exact ih r'

theorem entryAt_none_iff (T : Tableau) (r c : Nat) :
    entryAt T r c = none ↔ shapeRowLen (shape T) r ≤ c := by
  simp only [entryAt, shapeRowLen_shape]
  cases listGetOpt T r with
  | none => simp
  | some row => exact listGetOpt_none_iff row c

theorem entryAt_isSome_iff (T : Tableau) (r c : Nat) :
    (∃ e, entryAt T r c = some e) ↔ c < shapeRowLen (shape T) r := by
  simp only [entryAt, shapeRowLen_shape]
  cases listGetOpt T r with
  | none => simp
  | some row => exact listGetOpt_isSome_iff row c

theorem entryAt_lt_shapeRowLen {T : Tableau} {r c e : Nat} (h : entryAt T r c = some e) :
    c < shapeRowLen (shape T) r :=
  (entryAt_isSome_iff T r c).mp ⟨e, h⟩

theorem entryAt_map (f : Nat → Nat) (T : Tableau) (r c : Nat) :
    entryAt (T.map (fun row => row.map f)) r c = (entryAt T r c).map f := by
  simp only [entryAt, listGetOpt_map]
  cases listGetOpt T r with
  | none => rfl
  | some row => exact listGetOpt_map f row c

theorem shape_map_entries (f : Nat → Nat) (T : Tableau) :
    shape (T.map (fun row => row.map f)) = shape T := by
  induction T with
  | nil => rfl
  | cons _ _ ih => simp [shape]

theorem isYoungDiagram_pos {lam : List Nat} (h : IsYoungDiagram lam) (r : Nat)
    (hr : r < lam.length) : 1 ≤ shapeRowLen lam r := by
  induction lam generalizing r with
  | nil => simp at hr
  | cons _ rest ih =>
      cases rest with
      | nil =>
          cases r with
          | zero => exact h
          | succ _ => simp at hr
      | cons _ _ =>
          cases r with
          | zero => exact h.1
          | succ r' => exact ih h.2.2 r' (by simp at hr ⊢; omega)

theorem isYoungDiagram_zero_iff {lam : List Nat} (h : IsYoungDiagram lam) (r : Nat) :
    shapeRowLen lam r = 0 ↔ lam.length ≤ r := by
  constructor
  · intro hz
    by_cases hlt : r < lam.length
    · have := isYoungDiagram_pos h r hlt; omega
    · omega
  · intro hge
    induction lam generalizing r with
    | nil => rfl
    | cons _ rest ih =>
        cases r with
        | zero => simp at hge
        | succ r' =>
            have hrest : IsYoungDiagram rest := by
              cases rest with | nil => trivial | cons _ _ => exact h.2.2
            exact ih hrest r' (by simp at hge; omega)

theorem isYoungDiagram_anti_step {lam : List Nat} (h : IsYoungDiagram lam) (r : Nat) :
    shapeRowLen lam (r + 1) ≤ shapeRowLen lam r := by
  induction lam generalizing r with
  | nil => simp [shapeRowLen]
  | cons _ rest ih =>
      cases rest with
      | nil => cases r <;> simp [shapeRowLen]
      | cons _ _ =>
          cases r with
          | zero => exact h.2.1
          | succ r' => exact ih h.2.2 r'

theorem isYoungDiagram_anti {lam : List Nat} (h : IsYoungDiagram lam) {r₁ r₂ : Nat}
    (hle : r₁ ≤ r₂) : shapeRowLen lam r₂ ≤ shapeRowLen lam r₁ := by
  induction hle with
  | refl => exact Nat.le_refl _
  | @step m _ ih => exact Nat.le_trans (isYoungDiagram_anti_step h m) ih

theorem isYoungDiagram_ext {lam₁ lam₂ : List Nat}
    (h1 : IsYoungDiagram lam₁) (h2 : IsYoungDiagram lam₂)
    (heq : ∀ r, shapeRowLen lam₁ r = shapeRowLen lam₂ r) : lam₁ = lam₂ := by
  induction lam₁ generalizing lam₂ with
  | nil =>
      cases lam₂ with
      | nil => rfl
      | cons _ _ =>
          have h0 := heq 0; have hb := isYoungDiagram_pos h2 0 (by simp)
          simp [shapeRowLen] at h0 hb; omega
  | cons _ rest₁ ih =>
      cases lam₂ with
      | nil =>
          have h0 := heq 0; have ha := isYoungDiagram_pos h1 0 (by simp)
          simp [shapeRowLen] at h0 ha; omega
      | cons _ rest₂ =>
          have h0 := heq 0; simp [shapeRowLen] at h0; subst h0
          have hr1 : IsYoungDiagram rest₁ := by cases rest₁ with | nil => trivial | cons _ _ => exact h1.2.2
          have hr2 : IsYoungDiagram rest₂ := by cases rest₂ with | nil => trivial | cons _ _ => exact h2.2.2
          congr 1; exact ih hr1 hr2 (fun r => heq (r + 1))

theorem isYoungDiagram_of_anti {lam : List Nat}
    (hpos : ∀ r, r < lam.length → 1 ≤ shapeRowLen lam r)
    (hanti : ∀ r, shapeRowLen lam (r + 1) ≤ shapeRowLen lam r) :
    IsYoungDiagram lam := by
  induction lam with
  | nil => trivial
  | cons _ rest ih =>
      cases rest with
      | nil => exact hpos 0 (by simp)
      | cons _ _ =>
          refine ⟨hpos 0 (by simp), hanti 0, ih ?_ ?_⟩
          · intro r hr; exact hpos (r + 1) (by simp at hr ⊢; omega)
          · intro r; exact hanti (r + 1)

theorem tableau_ext_of_entryAt {T₁ T₂ : Tableau}
    (h1 : IsYoungDiagram (shape T₁)) (h2 : IsYoungDiagram (shape T₂))
    (heq : ∀ r c, entryAt T₁ r c = entryAt T₂ r c) : T₁ = T₂ := by
  have hsh : shape T₁ = shape T₂ := by
    apply isYoungDiagram_ext h1 h2
    intro r
    by_cases hlt : shapeRowLen (shape T₁) r < shapeRowLen (shape T₂) r
    · rcases (entryAt_isSome_iff T₂ r (shapeRowLen (shape T₁) r)).mpr hlt with ⟨_, he⟩
      rw [← heq] at he; have := entryAt_lt_shapeRowLen he; omega
    · by_cases hgt : shapeRowLen (shape T₂) r < shapeRowLen (shape T₁) r
      · rcases (entryAt_isSome_iff T₁ r (shapeRowLen (shape T₂) r)).mpr hgt with ⟨_, he⟩
        rw [heq] at he; have := entryAt_lt_shapeRowLen he; omega
      · omega
  apply listGetOpt_ext
  intro r
  cases g1 : listGetOpt T₁ r with
  | none =>
      have hlen1 : T₁.length ≤ r := (listGetOpt_none_iff T₁ r).mp g1
      have hlen2 : T₂.length ≤ r := by
        have := congrArg List.length hsh; simp [shape] at this; omega
      exact ((listGetOpt_none_iff T₂ r).mpr hlen2).symm
  | some row1 =>
      have hlen1 : r < T₁.length := listGetOpt_length_lt g1
      have hlen2 : r < T₂.length := by
        have := congrArg List.length hsh; simp [shape] at this; omega
      rcases (listGetOpt_isSome_iff T₂ r).mpr hlen2 with ⟨row2, g2⟩
      rw [g2]; congr 1
      apply listGetOpt_ext
      intro c
      have hrc := heq r c; simp only [entryAt, g1, g2] at hrc; exact hrc

theorem diagramSize_ge_row (lam : List Nat) (r : Nat) :
    shapeRowLen lam r ≤ diagramSize lam := by
  induction lam generalizing r with
  | nil => simp [diagramSize, shapeRowLen]
  | cons _ _ ih =>
      cases r with
      | zero => simp [diagramSize, shapeRowLen]
      | succ r' => have := ih r'; simp [diagramSize, shapeRowLen]; omega

theorem cell_coord_sum_lt_diagramSize {lam : List Nat} (h : IsYoungDiagram lam)
    (r c : Nat) (hc : c < shapeRowLen lam r) : r + c < diagramSize lam := by
  induction lam generalizing r c with
  | nil => simp [shapeRowLen] at hc
  | cons _ rest ih =>
      cases r with
      | zero => simp only [shapeRowLen] at hc; simp only [diagramSize]; omega
      | succ r' =>
          have hrest : IsYoungDiagram rest := by cases rest with | nil => trivial | cons _ _ => exact h.2.2
          have hih := ih hrest r' c hc
          have ha := isYoungDiagram_pos h 0 (by simp)
          simp only [shapeRowLen] at ha
          simp only [diagramSize]; omega

/-! ### 2. `totalCells T = n` for `IsSYT n T` and `findEntry` Characterization -/

def countInList (m : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x = m then 1 else 0) + countInList m xs

theorem sumRange_add_basic (start count : Nat) (f g : Nat → Nat) :
    sumRange start count (fun i => f i + g i) =
      sumRange start count f + sumRange start count g := by
  induction count generalizing start with
  | zero => rfl
  | succ _ ih => simp only [sumRange, ih]; omega

theorem sumRange_congr_basic (start count : Nat) (f g : Nat → Nat)
    (h : ∀ i, start ≤ i → i < start + count → f i = g i) :
    sumRange start count f = sumRange start count g := by
  induction count generalizing start with
  | zero => rfl
  | succ _ ih =>
      simp only [sumRange]
      rw [h start (Nat.le_refl _) (by omega),
          ih (start + 1) (fun i _ _ => h i (by omega) (by omega))]

theorem sumRange_const_basic (start count v : Nat) :
    sumRange start count (fun _ => v) = count * v := by
  induction count generalizing start with
  | zero => simp [sumRange]
  | succ _ ih => simp only [sumRange, ih, Nat.succ_mul]; omega

theorem sumRange_indicator (start count a : Nat) :
    sumRange start count (fun m => if a = m then 1 else 0) =
      if start ≤ a ∧ a < start + count then 1 else 0 := by
  induction count generalizing start with
  | zero => simp [sumRange]
  | succ k ih =>
      simp only [sumRange, ih]
      by_cases h1 : a = start
      · subst h1
        have hL : ¬ (a + 1 ≤ a ∧ a < a + 1 + k) := by omega
        have hR : a ≤ a ∧ a < a + (k + 1) := by omega
        simp [hL, hR]
      · by_cases h2 : start + 1 ≤ a ∧ a < start + 1 + k
        · have hR : start ≤ a ∧ a < start + (k + 1) := by omega
          simp [h1, h2, hR]
        · have hR : ¬ (start ≤ a ∧ a < start + (k + 1)) := by omega
          simp [h1, h2, hR]

theorem sumRange_countInList (n : Nat) (xs : List Nat)
    (hbound : ∀ x, x ∈ xs → 1 ≤ x ∧ x ≤ n) :
    sumRange 1 n (fun m => countInList m xs) = xs.length := by
  induction xs with
  | nil =>
      change sumRange 1 n (fun _ => 0) = 0
      rw [sumRange_const_basic]; simp
  | cons a rest ih =>
      have ha := hbound a (List.mem_cons_self ..)
      have hrest : ∀ x, x ∈ rest → 1 ≤ x ∧ x ≤ n :=
        fun x hx => hbound x (List.mem_cons_of_mem a hx)
      have hstep : sumRange 1 n (fun m => countInList m (a :: rest)) =
          sumRange 1 n (fun m => if a = m then 1 else 0) +
          sumRange 1 n (fun m => countInList m rest) := by
        rw [← sumRange_add_basic]; rfl
      rw [hstep, sumRange_indicator, ih hrest]
      have hcond : 1 ≤ a ∧ a < 1 + n := by omega
      simp [hcond]; omega

theorem countInList_eq_zero_of_none (m : Nat) (xs : List Nat)
    (hnone : ∀ c, listGetOpt xs c ≠ some m) :
    countInList m xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a _ ih =>
      have hne : a ≠ m := fun ha => hnone 0 (by simp [listGetOpt, ha])
      simp only [countInList, hne, ↓reduceIte, Nat.zero_add]
      exact ih (fun c hc => hnone (c + 1) hc)

theorem countInList_eq_one_of_unique (m : Nat) (xs : List Nat) (c : Nat)
    (hget : listGetOpt xs c = some m)
    (huniq : ∀ c', listGetOpt xs c' = some m → c' = c) :
    countInList m xs = 1 := by
  induction xs generalizing c with
  | nil => simp [listGetOpt] at hget
  | cons a rest ih =>
      cases c with
      | zero =>
          simp only [listGetOpt] at hget
          injection hget with ha; subst ha
          have hzero := countInList_eq_zero_of_none a rest (fun c' hc' => by
            have := huniq (c' + 1) hc'; omega)
          simp [countInList, hzero]
      | succ c' =>
          simp only [listGetOpt] at hget
          have hne : a ≠ m := fun ha => by have := huniq 0 (by simp [listGetOpt, ha]); omega
          simp only [countInList, hne, ↓reduceIte, Nat.zero_add]
          exact ih c' hget (fun j hj => by have := huniq (j + 1) hj; omega)

theorem countInList_append (m : Nat) (xs ys : List Nat) :
    countInList m (xs ++ ys) = countInList m xs + countInList m ys := by
  induction xs with
  | nil => simp [countInList]
  | cons _ _ ih => simp [countInList, ih]; omega

theorem flatten_length_eq_totalCells (T : Tableau) :
    T.flatten.length = totalCells T := by
  induction T with
  | nil => rfl
  | cons _ _ ih => simp [totalCells, shape, diagramSize, ih]

theorem mem_flatten_iff (T : Tableau) (e : Nat) :
    e ∈ T.flatten ↔ ∃ r c, entryAt T r c = some e := by
  induction T with
  | nil => simp [entryAt, listGetOpt]
  | cons row rows ih =>
      simp only [List.flatten_cons, List.mem_append, ih]
      constructor
      · rintro (hmem | ⟨r, c, hrc⟩)
        · rcases (mem_iff_listGetOpt row e).mp hmem with ⟨c, hc⟩
          exact ⟨0, c, hc⟩
        · exact ⟨r + 1, c, hrc⟩
      · rintro ⟨r, c, hrc⟩
        cases r with
        | zero => exact Or.inl ((mem_iff_listGetOpt row e).mpr ⟨c, hrc⟩)
        | succ r' => exact Or.inr ⟨r', c, hrc⟩

theorem countInList_flatten_unique (T : Tableau) (m r c : Nat)
    (hget : entryAt T r c = some m)
    (huniq : ∀ r' c', entryAt T r' c' = some m → r' = r ∧ c' = c) :
    countInList m T.flatten = 1 := by
  induction T generalizing r with
  | nil => simp [entryAt, listGetOpt] at hget
  | cons row rows ih =>
      simp only [List.flatten_cons, countInList_append]
      cases r with
      | zero =>
          have hrow := countInList_eq_one_of_unique m row c hget (fun c' hc' => (huniq 0 c' hc').2)
          have hrows : countInList m rows.flatten = 0 :=
            countInList_eq_zero_of_none m rows.flatten (fun idx hidx => by
              have hmem : m ∈ rows.flatten := (mem_iff_listGetOpt rows.flatten m).mpr ⟨idx, hidx⟩
              rcases (mem_flatten_iff rows m).mp hmem with ⟨r', c', hrc'⟩
              have := (huniq (r' + 1) c' hrc').1; omega)
          omega
      | succ r' =>
          have hrow := countInList_eq_zero_of_none m row (fun c' hc' => by
            have := (huniq 0 c' hc').1; omega)
          have hrows := ih r' hget (fun r'' c'' h'' => by
            have := huniq (r'' + 1) c'' h''; exact ⟨by omega, this.2⟩)
          omega

theorem isSYT_totalCells {n : Nat} {T : Tableau} (hT : IsSYT n T) :
    totalCells T = n := by
  rw [← flatten_length_eq_totalCells]
  have hbound : ∀ x, x ∈ T.flatten → 1 ≤ x ∧ x ≤ n := fun x hx => by
    rcases (mem_flatten_iff T x).mp hx with ⟨r, c, hrc⟩
    exact hT.2.1 r c x hrc
  rw [← sumRange_countInList n T.flatten hbound]
  rw [sumRange_congr_basic 1 n _ (fun _ => 1)]
  · rw [sumRange_const_basic]; omega
  · intro m hm1 hmn
    rcases hT.2.2.1 m hm1 (by omega) with ⟨r, c, hget, huniq⟩
    exact countInList_flatten_unique T m r c hget huniq

theorem isSYT_row_strict {n : Nat} {T : Tableau} (hT : IsSYT n T)
    {r c₁ c₂ e₁ e₂ : Nat} (hlt : c₁ < c₂)
    (h1 : entryAt T r c₁ = some e₁) (h2 : entryAt T r c₂ = some e₂) : e₁ < e₂ := by
  have hstep : ∀ d e, entryAt T r (c₁ + d + 1) = some e → e₁ < e := by
    intro d
    induction d with
    | zero => intro e he; exact hT.2.2.2.1 r c₁ e₁ e h1 he
    | succ d' ih =>
        intro e he
        have hlt_len : c₁ + d' + 1 < shapeRowLen (shape T) r := by
          have := entryAt_lt_shapeRowLen he; omega
        rcases (entryAt_isSome_iff T r (c₁ + d' + 1)).mpr hlt_len with ⟨em, hem⟩
        have hlt1 := ih em hem
        have hlt2 := hT.2.2.2.1 r (c₁ + d' + 1) em e hem he
        omega
  have : c₂ = c₁ + (c₂ - c₁ - 1) + 1 := by omega
  rw [this] at h2
  exact hstep (c₂ - c₁ - 1) e₂ h2

theorem isSYT_col_strict {n : Nat} {T : Tableau} (hT : IsSYT n T)
    {r₁ r₂ c e₁ e₂ : Nat} (hlt : r₁ < r₂)
    (h1 : entryAt T r₁ c = some e₁) (h2 : entryAt T r₂ c = some e₂) : e₁ < e₂ := by
  have hstep : ∀ d e, entryAt T (r₁ + d + 1) c = some e → e₁ < e := by
    intro d
    induction d with
    | zero => intro e he; exact hT.2.2.2.2 r₁ c e₁ e h1 he
    | succ d' ih =>
        intro e he
        have hlt_len : c < shapeRowLen (shape T) (r₁ + d' + 1) := by
          have := entryAt_lt_shapeRowLen he
          have hanti := isYoungDiagram_anti hT.1 (r₁ := r₁ + d' + 1) (r₂ := r₁ + (d' + 1) + 1) (by omega)
          omega
        rcases (entryAt_isSome_iff T (r₁ + d' + 1) c).mpr hlt_len with ⟨em, hem⟩
        have hlt1 := ih em hem
        have hlt2 := hT.2.2.2.2 (r₁ + d' + 1) c em e hem he
        omega
  have : r₂ = r₁ + (r₂ - r₁ - 1) + 1 := by omega
  rw [this] at h2
  exact hstep (r₂ - r₁ - 1) e₂ h2

theorem findInRow_some_of_unique (m base c : Nat) (row : List Nat)
    (hget : listGetOpt row c = some m)
    (huniq : ∀ c', listGetOpt row c' = some m → c' = c) :
    findInRow m base row = some (base + c) := by
  induction row generalizing base c with
  | nil => simp [listGetOpt] at hget
  | cons a _ ih =>
      cases c with
      | zero =>
          simp only [listGetOpt] at hget; injection hget with ha; subst ha
          simp [findInRow]
      | succ c' =>
          simp only [listGetOpt] at hget
          have hne : a ≠ m := fun ha => by have := huniq 0 (by simp [listGetOpt, ha]); omega
          simp only [findInRow, hne, ↓reduceIte]
          have := ih (base + 1) c' hget (fun j hj => by have := huniq (j + 1) hj; omega)
          rw [this]; congr 1; omega

theorem findInRow_none_of_all_ne (m base : Nat) (row : List Nat)
    (hnone : ∀ c, listGetOpt row c ≠ some m) :
    findInRow m base row = none := by
  induction row generalizing base with
  | nil => rfl
  | cons a _ ih =>
      have hne : a ≠ m := fun ha => hnone 0 (by simp [listGetOpt, ha])
      simp only [findInRow, hne, ↓reduceIte]
      exact ih (base + 1) (fun c hc => hnone (c + 1) hc)

theorem findEntryAux_some_of_unique (m base r c : Nat) (T : Tableau)
    (hget : entryAt T r c = some m)
    (huniq : ∀ r' c', entryAt T r' c' = some m → r' = r ∧ c' = c) :
    findEntryAux m base T = some (base + r, c) := by
  induction T generalizing base r with
  | nil => simp [entryAt, listGetOpt] at hget
  | cons row _ ih =>
      cases r with
      | zero =>
          simp only [findEntryAux]
          have hfr := findInRow_some_of_unique m 0 c row hget (fun c' hc' => (huniq 0 c' hc').2)
          rw [hfr]; simp
      | succ r' =>
          simp only [findEntryAux]
          have hfr := findInRow_none_of_all_ne m 0 row (fun c' hc' => by
            have := (huniq 0 c' hc').1; omega)
          rw [hfr]; dsimp only
          have := ih (base + 1) r' hget (fun r'' c'' h'' => by
            have := huniq (r'' + 1) c'' h''; exact ⟨by omega, this.2⟩)
          rw [this]; congr 1; exact Prod.ext (by omega) rfl

theorem findEntry_of_isSYT {n : Nat} {T : Tableau} (hT : IsSYT n T)
    {m r c : Nat} (hget : entryAt T r c = some m) :
    findEntry T m = some (r, c) := by
  have hb := hT.2.1 r c m hget
  rcases hT.2.2.1 m hb.1 hb.2 with ⟨r0, c0, _, huniq⟩
  rcases huniq r c hget with ⟨hr0, hc0⟩
  subst hr0; subst hc0
  have := findEntryAux_some_of_unique m 0 r c T hget huniq
  simpa [findEntry] using this

theorem entryAt_of_findEntry_isSYT {n : Nat} {T : Tableau} (hT : IsSYT n T)
    {m : Nat} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    ∃ r c, findEntry T m = some (r, c) ∧ entryAt T r c = some m := by
  rcases hT.2.2.1 m hm1 hmn with ⟨r, c, hget, _⟩
  exact ⟨r, c, findEntry_of_isSYT hT hget, hget⟩

/-! ### 3. Punctured SYTs, `setCell`, `removeRowLast`, and `slideLoop` Invariants -/

theorem shape_setCell (T : Tableau) (r c v : Nat) :
    shape (setCell T r c v) = shape T := by
  induction T generalizing r with
  | nil => rfl
  | cons _ _ ih =>
      cases r with
      | zero => simp [setCell, shape, listSet_length]
      | succ r' => simp [setCell, shape]; exact ih r'

theorem entryAt_setCell_eq (T : Tableau) (r c v : Nat) (h : c < shapeRowLen (shape T) r) :
    entryAt (setCell T r c v) r c = some v := by
  induction T generalizing r with
  | nil => simp [shape, shapeRowLen] at h
  | cons row _ ih =>
      cases r with
      | zero =>
          simp only [shape, List.map_cons, shapeRowLen] at h
          simp only [setCell, entryAt, listGetOpt]
          exact listGetOpt_listSet_eq row c v h
      | succ r' =>
          simp only [setCell, entryAt, listGetOpt]
          exact ih r' h

theorem entryAt_setCell_ne (T : Tableau) (r c r' c' v : Nat)
    (hne : r' ≠ r ∨ c' ≠ c) :
    entryAt (setCell T r c v) r' c' = entryAt T r' c' := by
  induction T generalizing r r' with
  | nil => rfl
  | cons row _ ih =>
      cases r with
      | zero =>
          cases r' with
          | zero =>
              have hcne : c' ≠ c := Or.elim hne (fun hr => False.elim (hr rfl)) id
              simp only [setCell, entryAt, listGetOpt]
              exact listGetOpt_listSet_ne row c c' v hcne
          | succ _ => rfl
      | succ r0 =>
          cases r' with
          | zero => rfl
          | succ r'' =>
              simp only [setCell, entryAt, listGetOpt]
              exact ih r0 r'' (Or.elim hne (fun hr => Or.inl (by omega)) Or.inr)

theorem shape_removeRowLast (T : Tableau) (r : Nat) :
    shape (removeRowLast T r) = decDiagramRow (shape T) r := by
  induction T generalizing r with
  | nil => rfl
  | cons row _ ih =>
      cases r with
      | zero =>
          cases row with
          | nil => simp [removeRowLast, listDropLast, shape, decDiagramRow]
          | cons _ as =>
              cases as with
              | nil => simp [removeRowLast, listDropLast, shape, decDiagramRow]
              | cons b bs =>
                  simp only [removeRowLast, listDropLast, List.isEmpty_cons, Bool.false_eq_true,
                    ↓reduceIte, shape, List.map_cons, List.length_cons, decDiagramRow]
                  congr 1
                  have hlen := listDropLast_length (b :: bs) (by simp)
                  simp at hlen; omega
      | succ r' =>
          simp only [removeRowLast, shape, List.map_cons, decDiagramRow]
          congr 1; exact ih r'

theorem shapeRowLen_decDiagramRow_of_oc {lam : List Nat} (h : IsYoungDiagram lam)
    (r c : Nat) (hr : c + 1 = shapeRowLen lam r) (hdown : shapeRowLen lam (r + 1) ≤ c) :
    IsYoungDiagram (decDiagramRow lam r) ∧
    (∀ i, shapeRowLen (decDiagramRow lam r) i =
      if i = r then c else shapeRowLen lam i) ∧
    diagramSize (decDiagramRow lam r) + 1 = diagramSize lam := by
  induction lam generalizing r with
  | nil => simp [shapeRowLen] at hr
  | cons a rest ih =>
      cases r with
      | zero =>
          simp only [shapeRowLen] at hr hdown
          cases c with
          | zero =>
              have ha : a = 1 := by omega
              subst ha
              have hrest_nil : rest = [] := by
                cases rest with
                | nil => rfl
                | cons _ _ =>
                    have hb := isYoungDiagram_pos h.2.2 0 (by simp)
                    simp [shapeRowLen] at hdown hb; omega
              subst hrest_nil
              refine ⟨trivial, ?_, by simp [decDiagramRow, diagramSize]⟩
              intro i; cases i <;> simp [decDiagramRow, shapeRowLen]
          | succ c' =>
              have ha : a = c' + 2 := by omega
              subst ha
              have hyd : IsYoungDiagram ((c' + 1) :: rest) := by
                cases rest with
                | nil => simp [IsYoungDiagram]
                | cons _ _ => simp only [shapeRowLen] at hdown; exact ⟨by omega, by omega, h.2.2⟩
              refine ⟨hyd, ?_, by simp [decDiagramRow, diagramSize]; omega⟩
              intro i; cases i <;> simp [decDiagramRow, shapeRowLen]
      | succ r' =>
          have hrest : IsYoungDiagram rest := by cases rest with | nil => trivial | cons _ _ => exact h.2.2
          have hih := ih hrest r' hr hdown
          have hfirst_le : shapeRowLen (decDiagramRow rest r') 0 ≤ a := by
            rw [hih.2.1 0]
            have ha0 := isYoungDiagram_anti_step h 0
            split
            · subst ‹0 = r'›; simp [shapeRowLen] at hr ha0; omega
            · exact ha0
          have hyd : IsYoungDiagram (a :: decDiagramRow rest r') := by
            cases hd : decDiagramRow rest r' with
            | nil => exact isYoungDiagram_pos h 0 (by simp)
            | cons _ _ =>
                rw [hd] at hfirst_le; simp only [shapeRowLen] at hfirst_le
                exact ⟨isYoungDiagram_pos h 0 (by simp), hfirst_le, by rw [← hd]; exact hih.1⟩
          simp only [decDiagramRow]
          refine ⟨hyd, ?_, by simp [diagramSize]; omega⟩
          intro i
          cases i with
          | zero => simp [shapeRowLen]
          | succ i' =>
              simp only [shapeRowLen, hih.2.1 i']
              by_cases hieq : i' = r'
              · subst hieq; simp
              · simp [hieq]

theorem entryAt_removeRowLast_of_oc {T : Tableau} (h : IsYoungDiagram (shape T))
    (r c : Nat) (hr : c + 1 = shapeRowLen (shape T) r)
    (hdown : shapeRowLen (shape T) (r + 1) ≤ c) (r' c' : Nat) :
    entryAt (removeRowLast T r) r' c' =
      if r' = r ∧ c' = c then none else entryAt T r' c' := by
  induction T generalizing r r' with
  | nil => simp [shape, shapeRowLen] at hr
  | cons row rows ih =>
      cases r with
      | zero =>
          simp only [shape, List.map_cons, shapeRowLen] at hr hdown
          cases c with
          | zero =>
              have hrowlen : row.length = 1 := by omega
              have hrows_nil : rows = [] := by
                cases rows with
                | nil => rfl
                | cons row2 rows2 =>
                    have h2 := isYoungDiagram_pos h.2.2 0 (by simp)
                    simp only [List.map_cons, shapeRowLen] at hdown
                    simp only [shapeRowLen] at h2
                    omega
              subst hrows_nil
              cases row with
              | nil => simp at hrowlen
              | cons _ xs =>
                  cases xs with
                  | nil =>
                      simp only [removeRowLast, listDropLast, List.isEmpty_nil, ↓reduceIte]
                      cases r' with
                      | zero => cases c' <;> simp [entryAt, listGetOpt]
                      | succ _ => simp [entryAt, listGetOpt]
                  | cons _ _ => simp at hrowlen
          | succ c'0 =>
              have hrowlen : row.length = c'0 + 2 := by omega
              have hdl_len : (listDropLast row).length = c'0 + 1 := by
                have := listDropLast_length row (by omega); omega
              have hne : (listDropLast row).isEmpty = false := by
                cases hdl : listDropLast row with
                | nil => rw [hdl] at hdl_len; simp at hdl_len
                | cons _ _ => rfl
              simp only [removeRowLast, hne, Bool.false_eq_true, ↓reduceIte]
              cases r' with
              | zero =>
                  simp only [entryAt, listGetOpt]
                  by_cases hc : c' = c'0 + 1
                  · subst hc; simp only [true_and, ↓reduceIte]
                    exact (listGetOpt_none_iff (listDropLast row) (c'0 + 1)).mpr (by omega)
                  · simp only [hc, and_false, ↓reduceIte]
                    by_cases hlt : c' < c'0 + 1
                    · exact listGetOpt_listDropLast_lt row c' (by omega)
                    · rw [(listGetOpt_none_iff (listDropLast row) c').mpr (by omega),
                          (listGetOpt_none_iff row c').mpr (by omega)]
              | succ _ => simp [entryAt, listGetOpt]
      | succ r0 =>
          have hrest : IsYoungDiagram (shape rows) := by
            cases rows with | nil => trivial | cons _ _ => exact h.2.2
          cases r' with
          | zero => simp [removeRowLast, entryAt, listGetOpt]
          | succ r'' =>
              simp only [removeRowLast, entryAt, listGetOpt]
              have hih := ih hrest r0 hr hdown r''
              simp only [entryAt] at hih
              rw [hih]
              by_cases hr' : r'' = r0
              · subst hr'; simp
              · simp [hr']

/-- Punctured SYT invariant during jeu de taquin sliding of a hole at `(r, c)`. -/
def IsPuncturedSYT (n m : Nat) (T : Tableau) (r c : Nat) : Prop :=
  IsYoungDiagram (shape T) ∧
  c < shapeRowLen (shape T) r ∧
  (∀ r' c' e, (r' ≠ r ∨ c' ≠ c) → entryAt T r' c' = some e → 1 ≤ e ∧ e ≤ n ∧ e ≠ m) ∧
  (∀ v, 1 ≤ v → v ≤ n → v ≠ m →
    ∃ r' c', (r' ≠ r ∨ c' ≠ c) ∧ entryAt T r' c' = some v ∧
      ∀ r'' c'', (r'' ≠ r ∨ c'' ≠ c) → entryAt T r'' c'' = some v → r'' = r' ∧ c'' = c') ∧
  (∀ i c₁ c₂ e₁ e₂, c₁ < c₂ → (i ≠ r ∨ c₁ ≠ c) → (i ≠ r ∨ c₂ ≠ c) →
    entryAt T i c₁ = some e₁ → entryAt T i c₂ = some e₂ → e₁ < e₂) ∧
  (∀ r₁ r₂ j e₁ e₂, r₁ < r₂ → (r₁ ≠ r ∨ j ≠ c) → (r₂ ≠ r ∨ j ≠ c) →
    entryAt T r₁ j = some e₁ → entryAt T r₂ j = some e₂ → e₁ < e₂)

theorem isPuncturedSYT_of_isSYT {n m r c : Nat} {T : Tableau} (hT : IsSYT n T)
    (hget : entryAt T r c = some m) : IsPuncturedSYT n m T r c := by
  have hb := hT.2.1 r c m hget
  rcases hT.2.2.1 m hb.1 hb.2 with ⟨r0, c0, _, huniqm⟩
  rcases huniqm r c hget with ⟨hr0, hc0⟩
  subst hr0; subst hc0
  refine ⟨hT.1, entryAt_lt_shapeRowLen hget, ?_, ?_, ?_, ?_⟩
  · intro r' c' e hne he
    have hbe := hT.2.1 r' c' e he
    refine ⟨hbe.1, hbe.2, fun heq => ?_⟩
    subst heq
    exact not_and_of_ne_or hne (huniqm r' c' he)
  · intro v hv1 hvn hvm
    rcases hT.2.2.1 v hv1 hvn with ⟨r', c', hgetv, huniqv⟩
    have hne : r' ≠ r ∨ c' ≠ c := ne_or_of_not_and (fun ⟨hr', hc'⟩ => by
      subst r'; subst c'; rw [hget] at hgetv; injection hgetv with heq; exact hvm heq.symm)
    exact ⟨r', c', hne, hgetv, fun r'' c'' _ h'' => huniqv r'' c'' h''⟩
  · intro i c₁ c₂ e₁ e₂ hlt _ _ h1 h2; exact isSYT_row_strict hT hlt h1 h2
  · intro r₁ r₂ j e₁ e₂ hlt _ _ h1 h2; exact isSYT_col_strict hT hlt h1 h2

theorem isPuncturedSYT_step_right {n m r c vR : Nat} {T : Tableau}
    (hP : IsPuncturedSYT n m T r c)
    (hR : entryAt T r (c + 1) = some vR)
    (hD : ∀ vD, entryAt T (r + 1) c = some vD → vR < vD) :
    IsPuncturedSYT n m (setCell T r c vR) r (c + 1) := by
  rcases hP with ⟨hyd, hrc, hbd, hbij, hrow, hcol⟩
  have hsh := shape_setCell T r c vR
  have hrcR := entryAt_lt_shapeRowLen hR
  refine ⟨by rw [hsh]; exact hyd, by rw [hsh]; exact hrcR, ?_, ?_, ?_, ?_⟩
  · intro r' c' e _ he
    by_cases hhit : r' = r ∧ c' = c
    · rcases hhit with ⟨hr', hc'⟩; subst r'; subst c'
      rw [entryAt_setCell_eq T r c vR hrc] at he; injection he with hv; subst hv
      exact hbd r (c + 1) vR (Or.inr (by omega)) hR
    · have hne0 := ne_or_of_not_and hhit
      rw [entryAt_setCell_ne T r c r' c' vR hne0] at he
      exact hbd r' c' e hne0 he
  · intro v hv1 hvn hvm
    rcases hbij v hv1 hvn hvm with ⟨r', c', hne0, hgetv, huniqv⟩
    by_cases hhit : r' = r ∧ c' = c + 1
    · rcases hhit with ⟨hr', hc'⟩; subst r'; subst c'
      rw [hR] at hgetv; injection hgetv with hv; subst hv
      refine ⟨r, c, Or.inr (by omega), entryAt_setCell_eq T r c vR hrc, ?_⟩
      intro r'' c'' hne1 h''
      by_cases h0 : r'' = r ∧ c'' = c
      · exact h0
      · have hne0' := ne_or_of_not_and h0
        rw [entryAt_setCell_ne T r c r'' c'' vR hne0'] at h''
        exact False.elim (not_and_of_ne_or hne1 (huniqv r'' c'' hne0' h''))
    · have hne1 := ne_or_of_not_and hhit
      refine ⟨r', c', hne1, by rw [entryAt_setCell_ne T r c r' c' vR hne0]; exact hgetv, ?_⟩
      intro r'' c'' _ h''
      by_cases h0 : r'' = r ∧ c'' = c
      · rcases h0 with ⟨hr'', hc''⟩; subst r''; subst c''
        rw [entryAt_setCell_eq T r c vR hrc] at h''; injection h'' with hv; subst hv
        have := huniqv r (c + 1) (Or.inr (by omega)) hR
        exact False.elim (not_and_of_ne_or hne1 ⟨this.1.symm, this.2.symm⟩)
      · have hne0' := ne_or_of_not_and h0
        rw [entryAt_setCell_ne T r c r'' c'' vR hne0'] at h''
        exact huniqv r'' c'' hne0' h''
  · intro i c₁ c₂ e₁ e₂ hlt hne1 hne2 h1 h2
    by_cases hi : i = r
    · subst i
      have hc1 : c₁ ≠ c + 1 := Or.elim hne1 (fun h => False.elim (h rfl)) id
      have hc2 : c₂ ≠ c + 1 := Or.elim hne2 (fun h => False.elim (h rfl)) id
      by_cases h1c : c₁ = c
      · subst c₁
        rw [entryAt_setCell_eq T r c vR hrc] at h1; injection h1 with hv; subst hv
        rw [entryAt_setCell_ne T r c r c₂ vR (Or.inr (by omega))] at h2
        exact hrow r (c + 1) c₂ vR e₂ (by omega) (Or.inr (by omega)) (Or.inr (by omega)) hR h2
      · by_cases h2c : c₂ = c
        · subst c₂
          rw [entryAt_setCell_eq T r c vR hrc] at h2; injection h2 with hv; subst hv
          rw [entryAt_setCell_ne T r c r c₁ vR (Or.inr h1c)] at h1
          exact hrow r c₁ (c + 1) e₁ vR (by omega) (Or.inr h1c) (Or.inr (by omega)) h1 hR
        · rw [entryAt_setCell_ne T r c r c₁ vR (Or.inr h1c)] at h1
          rw [entryAt_setCell_ne T r c r c₂ vR (Or.inr h2c)] at h2
          exact hrow r c₁ c₂ e₁ e₂ hlt (Or.inr h1c) (Or.inr h2c) h1 h2
    · rw [entryAt_setCell_ne T r c i c₁ vR (Or.inl hi)] at h1
      rw [entryAt_setCell_ne T r c i c₂ vR (Or.inl hi)] at h2
      exact hrow i c₁ c₂ e₁ e₂ hlt (Or.inl hi) (Or.inl hi) h1 h2
  · intro r₁ r₂ j e₁ e₂ hlt _ _ h1 h2
    by_cases hj : j = c
    · subst j
      by_cases h1r : r₁ = r
      · subst r₁
        rw [entryAt_setCell_eq T r c vR hrc] at h1; injection h1 with hv; subst hv
        rw [entryAt_setCell_ne T r c r₂ c vR (Or.inl (by omega))] at h2
        have hd_lt : c < shapeRowLen (shape T) (r + 1) := by
          have h2lt := entryAt_lt_shapeRowLen h2
          have hanti := isYoungDiagram_anti hyd (r₁ := r + 1) (r₂ := r₂) (by omega)
          omega
        rcases (entryAt_isSome_iff T (r + 1) c).mpr hd_lt with ⟨vD, hvD⟩
        have hltD := hD vD hvD
        by_cases hr2 : r₂ = r + 1
        · subst r₂; rw [hvD] at h2; injection h2 with he; subst he; exact hltD
        · have hlt2 := hcol (r + 1) r₂ c vD e₂ (by omega) (Or.inl (by omega)) (Or.inl (by omega)) hvD h2
          omega
      · by_cases h2r : r₂ = r
        · subst r₂
          rw [entryAt_setCell_eq T r c vR hrc] at h2; injection h2 with hv; subst hv
          rw [entryAt_setCell_ne T r c r₁ c vR (Or.inl h1r)] at h1
          have hmid_lt : c + 1 < shapeRowLen (shape T) r₁ := by
            have hanti := isYoungDiagram_anti hyd (r₁ := r₁) (r₂ := r) (by omega); omega
          rcases (entryAt_isSome_iff T r₁ (c + 1)).mpr hmid_lt with ⟨em, hem⟩
          have hlt1 := hrow r₁ c (c + 1) e₁ em (by omega) (Or.inl h1r) (Or.inl h1r) h1 hem
          have hlt2 := hcol r₁ r (c + 1) em vR (by omega) (Or.inl h1r) (Or.inr (by omega)) hem hR
          omega
        · rw [entryAt_setCell_ne T r c r₁ c vR (Or.inl h1r)] at h1
          rw [entryAt_setCell_ne T r c r₂ c vR (Or.inl h2r)] at h2
          exact hcol r₁ r₂ c e₁ e₂ hlt (Or.inl h1r) (Or.inl h2r) h1 h2
    · rw [entryAt_setCell_ne T r c r₁ j vR (Or.inr hj)] at h1
      rw [entryAt_setCell_ne T r c r₂ j vR (Or.inr hj)] at h2
      exact hcol r₁ r₂ j e₁ e₂ hlt (Or.inr hj) (Or.inr hj) h1 h2

theorem isPuncturedSYT_step_down {n m r c vD : Nat} {T : Tableau}
    (hP : IsPuncturedSYT n m T r c)
    (hD : entryAt T (r + 1) c = some vD)
    (hR : ∀ vR, entryAt T r (c + 1) = some vR → vD < vR) :
    IsPuncturedSYT n m (setCell T r c vD) (r + 1) c := by
  rcases hP with ⟨hyd, hrc, hbd, hbij, hrow, hcol⟩
  have hsh := shape_setCell T r c vD
  have hrcD := entryAt_lt_shapeRowLen hD
  refine ⟨by rw [hsh]; exact hyd, by rw [hsh]; exact hrcD, ?_, ?_, ?_, ?_⟩
  · intro r' c' e _ he
    by_cases hhit : r' = r ∧ c' = c
    · rcases hhit with ⟨hr', hc'⟩; subst r'; subst c'
      rw [entryAt_setCell_eq T r c vD hrc] at he; injection he with hv; subst hv
      exact hbd (r + 1) c vD (Or.inl (by omega)) hD
    · have hne0 := ne_or_of_not_and hhit
      rw [entryAt_setCell_ne T r c r' c' vD hne0] at he
      exact hbd r' c' e hne0 he
  · intro v hv1 hvn hvm
    rcases hbij v hv1 hvn hvm with ⟨r', c', hne0, hgetv, huniqv⟩
    by_cases hhit : r' = r + 1 ∧ c' = c
    · rcases hhit with ⟨hr', hc'⟩; subst r'; subst c'
      rw [hD] at hgetv; injection hgetv with hv; subst hv
      refine ⟨r, c, Or.inl (by omega), entryAt_setCell_eq T r c vD hrc, ?_⟩
      intro r'' c'' hne1 h''
      by_cases h0 : r'' = r ∧ c'' = c
      · exact h0
      · have hne0' := ne_or_of_not_and h0
        rw [entryAt_setCell_ne T r c r'' c'' vD hne0'] at h''
        exact False.elim (not_and_of_ne_or hne1 (huniqv r'' c'' hne0' h''))
    · have hne1 := ne_or_of_not_and hhit
      refine ⟨r', c', hne1, by rw [entryAt_setCell_ne T r c r' c' vD hne0]; exact hgetv, ?_⟩
      intro r'' c'' _ h''
      by_cases h0 : r'' = r ∧ c'' = c
      · rcases h0 with ⟨hr'', hc''⟩; subst r''; subst c''
        rw [entryAt_setCell_eq T r c vD hrc] at h''; injection h'' with hv; subst hv
        have := huniqv (r + 1) c (Or.inl (by omega)) hD
        exact False.elim (not_and_of_ne_or hne1 ⟨this.1.symm, this.2.symm⟩)
      · have hne0' := ne_or_of_not_and h0
        rw [entryAt_setCell_ne T r c r'' c'' vD hne0'] at h''
        exact huniqv r'' c'' hne0' h''
  · intro i c₁ c₂ e₁ e₂ hlt _ _ h1 h2
    by_cases hi : i = r
    · subst i
      by_cases h1c : c₁ = c
      · subst c₁
        rw [entryAt_setCell_eq T r c vD hrc] at h1; injection h1 with hv; subst hv
        rw [entryAt_setCell_ne T r c r c₂ vD (Or.inr (by omega))] at h2
        have hr_lt : c + 1 < shapeRowLen (shape T) r := by have := entryAt_lt_shapeRowLen h2; omega
        rcases (entryAt_isSome_iff T r (c + 1)).mpr hr_lt with ⟨vR, hvR⟩
        have hltR := hR vR hvR
        by_cases hc2 : c₂ = c + 1
        · subst c₂; rw [hvR] at h2; injection h2 with he; subst he; exact hltR
        · have hlt2 := hrow r (c + 1) c₂ vR e₂ (by omega) (Or.inr (by omega)) (Or.inr (by omega)) hvR h2
          omega
      · by_cases h2c : c₂ = c
        · subst c₂
          rw [entryAt_setCell_eq T r c vD hrc] at h2; injection h2 with hv; subst hv
          rw [entryAt_setCell_ne T r c r c₁ vD (Or.inr h1c)] at h1
          have hmid_lt : c₁ < shapeRowLen (shape T) (r + 1) := by omega
          rcases (entryAt_isSome_iff T (r + 1) c₁).mpr hmid_lt with ⟨em, hem⟩
          have hlt1 := hcol r (r + 1) c₁ e₁ em (by omega) (Or.inr h1c) (Or.inr h1c) h1 hem
          have hlt2 := hrow (r + 1) c₁ c em vD (by omega) (Or.inl (by omega)) (Or.inl (by omega)) hem hD
          omega
        · rw [entryAt_setCell_ne T r c r c₁ vD (Or.inr h1c)] at h1
          rw [entryAt_setCell_ne T r c r c₂ vD (Or.inr h2c)] at h2
          exact hrow r c₁ c₂ e₁ e₂ hlt (Or.inr h1c) (Or.inr h2c) h1 h2
    · rw [entryAt_setCell_ne T r c i c₁ vD (Or.inl hi)] at h1
      rw [entryAt_setCell_ne T r c i c₂ vD (Or.inl hi)] at h2
      exact hrow i c₁ c₂ e₁ e₂ hlt (Or.inl hi) (Or.inl hi) h1 h2
  · intro r₁ r₂ j e₁ e₂ hlt hne1 hne2 h1 h2
    by_cases hj : j = c
    · subst j
      have hr1 : r₁ ≠ r + 1 := Or.elim hne1 id (fun h => False.elim (h rfl))
      have hr2 : r₂ ≠ r + 1 := Or.elim hne2 id (fun h => False.elim (h rfl))
      by_cases h1r : r₁ = r
      · subst r₁
        rw [entryAt_setCell_eq T r c vD hrc] at h1; injection h1 with hv; subst hv
        rw [entryAt_setCell_ne T r c r₂ c vD (Or.inl (by omega))] at h2
        exact hcol (r + 1) r₂ c vD e₂ (by omega) (Or.inl (by omega)) (Or.inl (by omega)) hD h2
      · by_cases h2r : r₂ = r
        · subst r₂
          rw [entryAt_setCell_eq T r c vD hrc] at h2; injection h2 with hv; subst hv
          rw [entryAt_setCell_ne T r c r₁ c vD (Or.inl h1r)] at h1
          exact hcol r₁ (r + 1) c e₁ vD (by omega) (Or.inl h1r) (Or.inl (by omega)) h1 hD
        · rw [entryAt_setCell_ne T r c r₁ c vD (Or.inl h1r)] at h1
          rw [entryAt_setCell_ne T r c r₂ c vD (Or.inl h2r)] at h2
          exact hcol r₁ r₂ c e₁ e₂ hlt (Or.inl h1r) (Or.inl h2r) h1 h2
    · rw [entryAt_setCell_ne T r c r₁ j vD (Or.inr hj)] at h1
      rw [entryAt_setCell_ne T r c r₂ j vD (Or.inr hj)] at h2
      exact hcol r₁ r₂ j e₁ e₂ hlt (Or.inr hj) (Or.inr hj) h1 h2

theorem decIfGt_lt_iff (m a b : Nat) (ha : a ≠ m) (hb : b ≠ m) :
    decIfGt m a < decIfGt m b ↔ a < b := by
  cases a with
  | zero => cases b with | zero => simp [decIfGt] | succ _ => simp only [decIfGt]; split <;> omega
  | succ _ => cases b with | zero => simp only [decIfGt]; split <;> omega | succ _ => simp only [decIfGt]; split <;> split <;> omega

theorem decIfGt_eq_iff (m a b : Nat) (ha : a ≠ m) (hb : b ≠ m) :
    decIfGt m a = decIfGt m b ↔ a = b := by
  cases a with
  | zero => cases b with | zero => simp [decIfGt] | succ _ => simp only [decIfGt]; split <;> omega
  | succ _ => cases b with | zero => simp only [decIfGt]; split <;> omega | succ _ => simp only [decIfGt]; split <;> split <;> omega

theorem slideLoop_isSYT_and_shape (fuel n' m r c : Nat) (T : Tableau)
    (hm1 : 1 ≤ m) (hmn : m ≤ n' + 1)
    (hP : IsPuncturedSYT (n' + 1) m T r c)
    (hfuel : totalCells T ≤ r + c + fuel) :
    IsSYT n' ((slideLoop fuel T r c).map (fun row => row.map (decIfGt m))) ∧
    InDiagramsAfterK 1 (shape T) (shape (slideLoop fuel T r c)) ∧
    (∀ a b e, entryAt (slideLoop fuel T r c) a b = some e → e ≠ m) := by
  induction fuel generalizing T r c with
  | zero =>
      have hlt := cell_coord_sum_lt_diagramSize hP.1 r c hP.2.1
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
              have hsh_rm := shape_removeRowLast T r
              have hin : InDiagramsAfterK 1 (shape T) (shape (removeRowLast T r)) := by
                rw [hsh_rm]
                refine ⟨⟨hdec.1, hP.1, fun i => ?_⟩, hdec.2.2⟩
                rw [hdec.2.1 i]; split
                · subst ‹i = r›; omega
                · exact Nat.le_refl _
              have hnem : ∀ a b e, entryAt (removeRowLast T r) a b = some e → e ≠ m := by
                intro a b e he
                rw [entryAt_removeRowLast_of_oc hP.1 r c hr hdown] at he
                split at he
                · simp at he
                · exact (hP.2.2.1 a b e (ne_or_of_not_and ‹¬ (a = r ∧ b = c)›) he).2.2
              refine ⟨?_, hin, hnem⟩
              refine ⟨by rw [shape_map_entries, hsh_rm]; exact hdec.1, ?_, ?_, ?_, ?_⟩
              · intro r' c' e he
                rw [entryAt_map] at he
                cases hrm : entryAt (removeRowLast T r) r' c' with
                | none => rw [hrm] at he; simp at he
                | some e0 =>
                    rw [hrm] at he; simp only [Option.map_some, Option.some.injEq] at he
                    rw [entryAt_removeRowLast_of_oc hP.1 r c hr hdown] at hrm
                    by_cases hhit : r' = r ∧ c' = c
                    · simp [hhit] at hrm
                    · simp only [hhit, ↓reduceIte] at hrm
                      have hb := hP.2.2.1 r' c' e0 (ne_or_of_not_and hhit) hrm
                      subst he
                      cases e0 with | zero => omega | succ _ => simp only [decIfGt]; split <;> omega
              · intro v hv1 hvn
                let v0 := if v < m then v else v + 1
                have hv0_1 : 1 ≤ v0 := by dsimp only [v0]; split <;> omega
                have hv0_n : v0 ≤ n' + 1 := by dsimp only [v0]; split <;> omega
                have hv0_ne : v0 ≠ m := by dsimp only [v0]; split <;> omega
                have hdecv0 : decIfGt m v0 = v := by
                  dsimp only [v0]; split
                  · cases v with | zero => omega | succ _ => simp only [decIfGt]; split <;> omega
                  · simp only [decIfGt]; split <;> omega
                rcases hP.2.2.2.1 v0 hv0_1 hv0_n hv0_ne with ⟨r', c', hne, hget0, huniq0⟩
                have hnhit := not_and_of_ne_or hne
                refine ⟨r', c', ?_, ?_⟩
                · rw [entryAt_map, entryAt_removeRowLast_of_oc hP.1 r c hr hdown]
                  simp [hnhit, hget0, hdecv0]
                · intro r'' c'' h''
                  rw [entryAt_map] at h''
                  cases hrm : entryAt (removeRowLast T r) r'' c'' with
                  | none => rw [hrm] at h''; simp at h''
                  | some e0 =>
                      rw [hrm] at h''; simp only [Option.map_some, Option.some.injEq] at h''
                      rw [entryAt_removeRowLast_of_oc hP.1 r c hr hdown] at hrm
                      by_cases hhit : r'' = r ∧ c'' = c
                      · simp [hhit] at hrm
                      · simp only [hhit, ↓reduceIte] at hrm
                        have hne' := ne_or_of_not_and hhit
                        have hb := hP.2.2.1 r'' c'' e0 hne' hrm
                        have heq := (decIfGt_eq_iff m e0 v0 hb.2.2 hv0_ne).mp (by rw [h'', hdecv0])
                        subst heq; exact huniq0 r'' c'' hne' hrm
              · intro r' c' e₁ e₂ h1 h2
                rw [entryAt_map] at h1 h2
                cases hrm1 : entryAt (removeRowLast T r) r' c' with
                | none => rw [hrm1] at h1; simp at h1
                | some a1 =>
                    cases hrm2 : entryAt (removeRowLast T r) r' (c' + 1) with
                    | none => rw [hrm2] at h2; simp at h2
                    | some a2 =>
                        rw [hrm1] at h1; rw [hrm2] at h2
                        simp only [Option.map_some, Option.some.injEq] at h1 h2
                        rw [entryAt_removeRowLast_of_oc hP.1 r c hr hdown] at hrm1 hrm2
                        by_cases hh1 : r' = r ∧ c' = c
                        · simp [hh1] at hrm1
                        · by_cases hh2 : r' = r ∧ c' + 1 = c
                          · simp [hh2] at hrm2
                          · simp only [hh1, hh2, ↓reduceIte] at hrm1 hrm2
                            have hne1 := ne_or_of_not_and hh1; have hne2 := ne_or_of_not_and hh2
                            have hb1 := hP.2.2.1 r' c' a1 hne1 hrm1
                            have hb2 := hP.2.2.1 r' (c' + 1) a2 hne2 hrm2
                            rw [← h1, ← h2]
                            exact (decIfGt_lt_iff m a1 a2 hb1.2.2 hb2.2.2).mpr
                              (hP.2.2.2.2.1 r' c' (c' + 1) a1 a2 (by omega) hne1 hne2 hrm1 hrm2)
              · intro r' c' e₁ e₂ h1 h2
                rw [entryAt_map] at h1 h2
                cases hrm1 : entryAt (removeRowLast T r) r' c' with
                | none => rw [hrm1] at h1; simp at h1
                | some a1 =>
                    cases hrm2 : entryAt (removeRowLast T r) (r' + 1) c' with
                    | none => rw [hrm2] at h2; simp at h2
                    | some a2 =>
                        rw [hrm1] at h1; rw [hrm2] at h2
                        simp only [Option.map_some, Option.some.injEq] at h1 h2
                        rw [entryAt_removeRowLast_of_oc hP.1 r c hr hdown] at hrm1 hrm2
                        by_cases hh1 : r' = r ∧ c' = c
                        · simp [hh1] at hrm1
                        · by_cases hh2 : r' + 1 = r ∧ c' = c
                          · simp [hh2] at hrm2
                          · simp only [hh1, hh2, ↓reduceIte] at hrm1 hrm2
                            have hne1 := ne_or_of_not_and hh1; have hne2 := ne_or_of_not_and hh2
                            have hb1 := hP.2.2.1 r' c' a1 hne1 hrm1
                            have hb2 := hP.2.2.1 (r' + 1) c' a2 hne2 hrm2
                            rw [← h1, ← h2]
                            exact (decIfGt_lt_iff m a1 a2 hb1.2.2 hb2.2.2).mpr
                              (hP.2.2.2.2.2 r' (r' + 1) c' a1 a2 (by omega) hne1 hne2 hrm1 hrm2)
          | some vD =>
              have hP' := isPuncturedSYT_step_down hP hD (fun _ h => by rw [hR] at h; simp at h)
              have hsh := shape_setCell T r c vD
              have hres := ih (r + 1) c (setCell T r c vD) hP' (by rw [totalCells, hsh]; simp only [totalCells] at hfuel; omega)
              rw [hsh] at hres; exact hres
      | some vR =>
          cases hD : entryAt T (r + 1) c with
          | none =>
              have hP' := isPuncturedSYT_step_right hP hR (fun _ h => by rw [hD] at h; simp at h)
              have hsh := shape_setCell T r c vR
              have hres := ih r (c + 1) (setCell T r c vR) hP' (by rw [totalCells, hsh]; simp only [totalCells] at hfuel; omega)
              rw [hsh] at hres; exact hres
          | some vD =>
              by_cases hlt : vR < vD
              · simp only [hlt, ↓reduceIte]
                have hP' := isPuncturedSYT_step_right hP hR (fun vD' hvD' => by
                  rw [hD] at hvD'; injection hvD' with heq; subst heq; exact hlt)
                have hsh := shape_setCell T r c vR
                have hres := ih r (c + 1) (setCell T r c vR) hP' (by rw [totalCells, hsh]; simp only [totalCells] at hfuel; omega)
                rw [hsh] at hres; exact hres
              · simp only [hlt, ↓reduceIte]
                have hne : vR ≠ vD := fun heq => by
                  subst heq
                  have hb := hP.2.2.1 r (c + 1) vR (Or.inr (by omega)) hR
                  rcases hP.2.2.2.1 vR hb.1 hb.2.1 hb.2.2 with ⟨_, _, _, _, hu⟩
                  have h1 := hu r (c + 1) (Or.inr (by omega)) hR
                  have h2 := hu (r + 1) c (Or.inl (by omega)) hD; omega
                have hP' := isPuncturedSYT_step_down hP hD (fun vR' hvR' => by
                  rw [hR] at hvR'; injection hvR' with heq; subst heq; omega)
                have hsh := shape_setCell T r c vD
                have hres := ih (r + 1) c (setCell T r c vD) hP' (by rw [totalCells, hsh]; simp only [totalCells] at hfuel; omega)
                rw [hsh] at hres; exact hres

theorem deleteEntry_isSYT_and_shape {n' m : Nat} {T : Tableau}
    (hT : IsSYT (n' + 1) T) (hm1 : 1 ≤ m) (hmn : m ≤ n' + 1) :
    IsSYT n' (deleteEntry T m) ∧ InDiagramsAfterK 1 (shape T) (shape (deleteEntry T m)) := by
  rcases entryAt_of_findEntry_isSYT hT hm1 hmn with ⟨r, c, hfind, hget⟩
  simp only [deleteEntry, hfind]
  have hres := slideLoop_isSYT_and_shape (totalCells T) n' m r c T hm1 hmn (isPuncturedSYT_of_isSYT hT hget) (by omega)
  exact ⟨hres.1, by rw [shape_map_entries]; exact hres.2.1⟩

theorem isKMinor_isSYT {k q n : Nat} {T U : Tableau}
    (hq : q + k = n) (hT : IsSYT n T) (hU : IsKMinor k T U) : IsSYT q U := by
  induction hU generalizing q n with
  | zero _ =>
      have : q = n := by omega
      subst this; exact hT
  | @succ k' _ _ m hm1 hmn _ ih =>
      have htc := isSYT_totalCells hT
      have hn : n = (q + k') + 1 := by omega
      subst hn
      exact ih rfl (deleteEntry_isSYT_and_shape hT hm1 (by omega)).1

/-! ### 4. `removeMax`, `addCellToRow`, and Claim L1 (`lemma1_largest_entry_impl`) -/

theorem filter_ne_of_all_ne {M : Nat} (row : List Nat) (h : ∀ x, x ∈ row → x ≠ M) :
    row.filter (fun v => v != M) = row := by
  induction row with
  | nil => rfl
  | cons a _ ih =>
      have ha : (a != M) = true := by simp [h a (List.mem_cons_self ..)]
      simp [ha, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem filter_ne_snoc_eq {M : Nat} (row : List Nat) (h : ∀ x, x ∈ row → x ≠ M) :
    (row ++ [M]).filter (fun v => v != M) = row := by
  rw [List.filter_append, filter_ne_of_all_ne row h]; simp

theorem removeMax_of_all_ne (M : Nat) (U : Tableau)
    (hyd : IsYoungDiagram (shape U))
    (hne : ∀ i j e, entryAt U i j = some e → e ≠ M) :
    removeMax M U = U := by
  induction U with
  | nil => rfl
  | cons row rows ih =>
      have hrow_ne : row ≠ [] := fun he => by
        subst he; have := isYoungDiagram_pos hyd 0 (by simp [shape])
        simp [shape, shapeRowLen] at this
      have hrow_all : ∀ x ∈ row, x ≠ M := fun x hx => by
        rcases (mem_iff_listGetOpt row x).mp hx with ⟨j, hj⟩
        exact hne 0 j x hj
      have hf := filter_ne_of_all_ne row hrow_all
      have hne_b : (!row.isEmpty) = true := by
        cases row with | nil => exact False.elim (hrow_ne rfl) | cons _ _ => rfl
      have hrest : IsYoungDiagram (shape rows) := by
        cases rows with | nil => trivial | cons _ _ => exact hyd.2.2
      simp only [removeMax, List.map_cons, List.filter_cons, hf, hne_b, ↓reduceIte]
      congr 1
      exact ih hrest (fun i j e he => hne (i + 1) j e he)

theorem removeMax_eq_removeRowLast_gen (M r c : Nat) (U : Tableau)
    (hyd : IsYoungDiagram (shape U))
    (hget : entryAt U r c = some M)
    (huniq : ∀ i j, entryAt U i j = some M → i = r ∧ j = c)
    (hlen : c + 1 = shapeRowLen (shape U) r) :
    removeMax M U = removeRowLast U r := by
  induction U generalizing r with
  | nil => simp [entryAt, listGetOpt] at hget
  | cons row rows ih =>
      have hrest : IsYoungDiagram (shape rows) := by
        cases rows with | nil => trivial | cons _ _ => exact hyd.2.2
      cases r with
      | zero =>
          simp only [shape, List.map_cons, shapeRowLen] at hlen
          have hsplit := list_eq_dropLast_snoc row c M hlen hget
          have hdl_ne : ∀ x ∈ listDropLast row, x ≠ M := fun x hx => by
            rcases (mem_iff_listGetOpt (listDropLast row) x).mp hx with ⟨j, hj⟩
            have hjlt := listGetOpt_length_lt hj
            have hdllen := listDropLast_length row (by omega)
            have hjget : listGetOpt row j = some x := by
              rw [← listGetOpt_listDropLast_lt row j (by omega)]; exact hj
            intro heq; subst heq
            have := (huniq 0 j hjget).2; omega
          have hrows_same : removeMax M rows = rows :=
            removeMax_of_all_ne M rows hrest (fun i j e he heq => by
              subst heq; have := (huniq (i + 1) j he).1; omega)
          have hf0 : row.filter (fun v => v != M) = listDropLast row := by
            conv => lhs; rw [hsplit]
            exact filter_ne_snoc_eq (listDropLast row) hdl_ne
          simp only [removeMax, List.map_cons, List.filter_cons, hf0, removeRowLast]
          cases (listDropLast row).isEmpty with
          | true => exact hrows_same
          | false => simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]; congr 1
      | succ r' =>
          have hrow_ne : row ≠ [] := fun he => by
            subst he; have := isYoungDiagram_pos hyd 0 (by simp [shape])
            simp [shape, shapeRowLen] at this
          have hrow_all : ∀ x ∈ row, x ≠ M := fun x hx => by
            rcases (mem_iff_listGetOpt row x).mp hx with ⟨j, hj⟩
            intro heq; subst heq; have := (huniq 0 j hj).1; omega
          have hf0 := filter_ne_of_all_ne row hrow_all
          have hne0 : (!row.isEmpty) = true := by
            cases row with | nil => exact False.elim (hrow_ne rfl) | cons _ _ => rfl
          simp only [removeMax, List.map_cons, List.filter_cons, hf0, hne0, ↓reduceIte, removeRowLast]
          congr 1
          exact ih r' hrest hget (fun i j hij => by
            have := huniq (i + 1) j hij; exact ⟨by omega, this.2⟩) hlen

theorem removeMax_eq_removeRowLast {n' r c : Nat} {T : Tableau}
    (hT : IsSYT (n' + 1) T) (hget : entryAt T r c = some (n' + 1)) :
    removeMax (n' + 1) T = removeRowLast T r := by
  have hR_none : entryAt T r (c + 1) = none := by
    cases h : entryAt T r (c + 1) with
    | none => rfl
    | some e => have := hT.2.2.2.1 r c (n' + 1) e hget h; have := hT.2.1 r (c + 1) e h; omega
  have hr : c + 1 = shapeRowLen (shape T) r := by
    have h1 := (entryAt_none_iff T r (c + 1)).mp hR_none
    have h2 := entryAt_lt_shapeRowLen hget; omega
  rcases hT.2.2.1 (n' + 1) (by omega) (Nat.le_refl _) with ⟨r0, c0, _, hu⟩
  rcases hu r c hget with ⟨hr0, hc0⟩; subst hr0; subst hc0
  exact removeMax_eq_removeRowLast_gen (n' + 1) r c T hT.1 hget hu hr

theorem removeMax_isSYT {n' : Nat} {T : Tableau} (hT : IsSYT (n' + 1) T) :
    IsSYT n' (removeMax (n' + 1) T) := by
  rcases hT.2.2.1 (n' + 1) (by omega) (Nat.le_refl _) with ⟨r, c, hget, _⟩
  rw [removeMax_eq_removeRowLast hT hget]
  have hdel := (deleteEntry_isSYT_and_shape hT (m := n' + 1) (by omega) (Nat.le_refl _)).1
  have hfind := findEntry_of_isSYT hT hget
  have htc := isSYT_totalCells hT
  have hR : entryAt T r (c + 1) = none := by
    cases h : entryAt T r (c + 1) with
    | none => rfl
    | some e => have := hT.2.2.2.1 r c (n' + 1) e hget h; have := hT.2.1 r (c + 1) e h; omega
  have hD : entryAt T (r + 1) c = none := by
    cases h : entryAt T (r + 1) c with
    | none => rfl
    | some e => have := hT.2.2.2.2 r c (n' + 1) e hget h; have := hT.2.1 (r + 1) c e h; omega
  simp only [deleteEntry, hfind, htc, slideLoop, hR, hD] at hdel
  have hhr : c + 1 = shapeRowLen (shape T) r := by
    have h1 := (entryAt_none_iff T r (c + 1)).mp hR; have h2 := entryAt_lt_shapeRowLen hget; omega
  have hdown : shapeRowLen (shape T) (r + 1) ≤ c := (entryAt_none_iff T (r + 1) c).mp hD
  have hsh_yd : IsYoungDiagram (shape (removeRowLast T r)) := by
    rw [← shape_map_entries (decIfGt (n' + 1))]; exact hdel.1
  have hdec_id : (removeRowLast T r).map (fun row => row.map (decIfGt (n' + 1))) = removeRowLast T r := by
    apply tableau_ext_of_entryAt hdel.1 hsh_yd
    intro r' c'
    rw [entryAt_map]
    cases he : entryAt (removeRowLast T r) r' c' with
    | none => rfl
    | some e =>
        rw [entryAt_removeRowLast_of_oc hT.1 r c hhr hdown] at he
        split at he
        · simp at he
        · have hle := (hT.2.1 r' c' e he).2
          simp only [Option.map_some, Option.some.injEq]
          cases e with | zero => rfl | succ _ => simp only [decIfGt]; split <;> omega
  rw [hdec_id] at hdel; exact hdel

theorem deleteEntry_max_eq_removeMax {n : Nat} {T : Tableau}
    (hn : 2 ≤ n) (hT : IsSYT n T) : deleteEntry T n = removeMax n T := by
  cases n with
  | zero => omega
  | succ n' =>
      rcases hT.2.2.1 (n' + 1) (by omega) (Nat.le_refl _) with ⟨r, c, hget, _⟩
      have hfind := findEntry_of_isSYT hT hget
      have htc := isSYT_totalCells hT
      have hR : entryAt T r (c + 1) = none := by
        cases h : entryAt T r (c + 1) with
        | none => rfl
        | some e => have := hT.2.2.2.1 r c (n' + 1) e hget h; have := hT.2.1 r (c + 1) e h; omega
      have hD : entryAt T (r + 1) c = none := by
        cases h : entryAt T (r + 1) c with
        | none => rfl
        | some e => have := hT.2.2.2.2 r c (n' + 1) e hget h; have := hT.2.1 (r + 1) c e h; omega
      rw [removeMax_eq_removeRowLast hT hget]
      simp only [deleteEntry, hfind, htc, slideLoop, hR, hD]
      have hrmSYT := removeMax_isSYT hT
      rw [removeMax_eq_removeRowLast hT hget] at hrmSYT
      apply tableau_ext_of_entryAt (by rw [shape_map_entries]; exact hrmSYT.1) hrmSYT.1
      intro r' c'
      rw [entryAt_map]
      cases he : entryAt (removeRowLast T r) r' c' with
      | none => rfl
      | some e =>
          have hb := hrmSYT.2.1 r' c' e he
          simp only [Option.map_some, Option.some.injEq]
          cases e with | zero => rfl | succ _ => simp only [decIfGt]; split <;> omega

theorem hrel_after_setCell {T T0 : Tableau} {r c rMax cMax v : Nat}
    (hrc : c < shapeRowLen (shape T) r) (hrc0 : c < shapeRowLen (shape T0) r)
    (hneMax : rMax ≠ r ∨ cMax ≠ c)
    (hrel : ∀ i j, entryAt T0 i j = if i = rMax ∧ j = cMax then none else entryAt T i j)
    (i j : Nat) :
    entryAt (setCell T0 r c v) i j =
      if i = rMax ∧ j = cMax then none else entryAt (setCell T r c v) i j := by
  by_cases h1 : i = r ∧ j = c
  · rcases h1 with ⟨hi, hj⟩; subst i; subst j
    have hnm : ¬ (r = rMax ∧ c = cMax) := fun ⟨a, b⟩ => not_and_of_ne_or hneMax ⟨a.symm, b.symm⟩
    simp only [hnm, ↓reduceIte]
    rw [entryAt_setCell_eq T0 r c v hrc0, entryAt_setCell_eq T r c v hrc]
  · have hne0 := ne_or_of_not_and h1
    rw [entryAt_setCell_ne T0 r c i j v hne0, entryAt_setCell_ne T r c i j v hne0]
    exact hrel i j

theorem slideLoop_commute_removeMax (fuel fuel0 n' m r c rMax cMax : Nat) (T T0 : Tableau)
    (hP : IsPuncturedSYT (n' + 1) m T r c)
    (hP0 : IsPuncturedSYT n' m T0 r c)
    (hm : m ≤ n')
    (hmax : entryAt T rMax cMax = some (n' + 1))
    (hneMax : rMax ≠ r ∨ cMax ≠ c)
    (hRmax : entryAt T rMax (cMax + 1) = none)
    (hDmax : entryAt T (rMax + 1) cMax = none)
    (hrel : ∀ i j, entryAt T0 i j = if i = rMax ∧ j = cMax then none else entryAt T i j)
    (hfuel : totalCells T ≤ r + c + fuel)
    (hfuel0 : totalCells T0 ≤ r + c + fuel0) :
    ∃ r' c',
      entryAt (slideLoop fuel T r c) r' c' = some (n' + 1) ∧
      ((r' = rMax ∧ c' = cMax) ∨ (r' = rMax ∧ c' + 1 = cMax) ∨ (r' + 1 = rMax ∧ c' = cMax)) ∧
      removeMax (n' + 1) (slideLoop fuel T r c) = slideLoop fuel0 T0 r c := by
  induction fuel generalizing fuel0 T T0 r c with
  | zero =>
      have := cell_coord_sum_lt_diagramSize hP.1 r c hP.2.1; simp only [totalCells] at hfuel; omega
  | succ fuel' ih =>
      cases fuel0 with
      | zero =>
          have := cell_coord_sum_lt_diagramSize hP0.1 r c hP0.2.1; simp only [totalCells] at hfuel0; omega
      | succ fuel0' =>
          have hrMax_len : cMax + 1 = shapeRowLen (shape T) rMax := by
            have h1 := (entryAt_none_iff T rMax (cMax + 1)).mp hRmax
            have h2 := entryAt_lt_shapeRowLen hmax; omega
          have hdownMax : shapeRowLen (shape T) (rMax + 1) ≤ cMax :=
            (entryAt_none_iff T (rMax + 1) cMax).mp hDmax
          have hsh_rel : ∀ i, shapeRowLen (shape T0) i =
              if i = rMax then cMax else shapeRowLen (shape T) i := by
            intro i
            have hdec := shapeRowLen_decDiagramRow_of_oc hP.1 rMax cMax hrMax_len hdownMax
            have hT0_eq : T0 = removeRowLast T rMax := by
              apply tableau_ext_of_entryAt hP0.1 (by rw [shape_removeRowLast]; exact hdec.1)
              intro a b; rw [hrel, entryAt_removeRowLast_of_oc hP.1 rMax cMax hrMax_len hdownMax]
            rw [hT0_eq, shape_removeRowLast]; exact hdec.2.1 i
          have hlt_other : ∀ i j e, (i ≠ r ∨ j ≠ c) → (i ≠ rMax ∨ j ≠ cMax) →
              entryAt T i j = some e → e < n' + 1 := by
            intro i j e hne hnem he
            have hb := hP.2.2.1 i j e hne he
            have hne_val : e ≠ n' + 1 := fun heq => by
              subst heq
              rcases hP.2.2.2.1 (n' + 1) (by omega) (Nat.le_refl _) (by omega) with ⟨_, _, _, _, hu⟩
              have h1 := hu rMax cMax hneMax hmax
              have h2 := hu i j hne he
              exact not_and_of_ne_or hnem ⟨by omega, by omega⟩
            omega
          have hRmax_ne : rMax ≠ r ∨ cMax + 1 ≠ c := by
            by_cases hr : rMax = r
            · right; intro hc; subst hr; subst hc
              have := hP.2.1; omega
            · exact Or.inl hr
          have hDmax_ne : rMax + 1 ≠ r ∨ cMax ≠ c := by
            by_cases hr : rMax + 1 = r
            · right; intro hc; subst hr; subst hc
              have := hP.2.1; omega
            · exact Or.inl hr
          simp only [slideLoop]
          by_cases hRhit : r = rMax ∧ c + 1 = cMax
          · rcases hRhit with ⟨hr_eq, hcMax⟩; subst hr_eq
            have hR_T : entryAt T r (c + 1) = some (n' + 1) := by rw [hcMax]; exact hmax
            have hR_T0 : entryAt T0 r (c + 1) = none := by rw [hrel]; simp [hcMax]
            have hD_eq : entryAt T0 (r + 1) c = entryAt T (r + 1) c := by rw [hrel]; simp
            rw [hR_T, hR_T0, hD_eq]
            cases hD : entryAt T (r + 1) c with
            | none =>
                have hfuel_ge : 1 ≤ fuel' := by
                  have := cell_coord_sum_lt_diagramSize hP.1 r cMax (entryAt_lt_shapeRowLen hmax)
                  simp only [totalCells] at hfuel; omega
                cases fuel' with
                | zero => omega
                | succ fuel'' =>
                    simp only [slideLoop]
                    have hR2 : entryAt (setCell T r c (n' + 1)) r (c + 1 + 1) = none := by
                      rw [entryAt_setCell_ne T r c r (c + 1 + 1) (n' + 1) (Or.inr (by omega)), hcMax]; exact hRmax
                    have hD2 : entryAt (setCell T r c (n' + 1)) (r + 1) (c + 1) = none := by
                      rw [entryAt_setCell_ne T r c (r + 1) (c + 1) (n' + 1) (Or.inl (by omega)), hcMax]; exact hDmax
                    rw [hR2, hD2]
                    have hhr : cMax + 1 = shapeRowLen (shape (setCell T r c (n' + 1))) r := by
                      rw [shape_setCell]; exact hrMax_len
                    have hdown : shapeRowLen (shape (setCell T r c (n' + 1))) (r + 1) ≤ cMax := by
                      rw [shape_setCell]; exact hdownMax
                    have hr0 : c + 1 = shapeRowLen (shape T0) r := by rw [hsh_rel r]; simp [hcMax]
                    have hdown0 : shapeRowLen (shape T0) (r + 1) ≤ c := by
                      rw [hsh_rel (r + 1)]; simp; exact (entryAt_none_iff T (r + 1) c).mp hD
                    have hslid_entry : ∀ i j, entryAt (removeRowLast (setCell T r c (n' + 1)) r) i j =
                        if i = r ∧ j = c then some (n' + 1) else entryAt (removeRowLast T0 r) i j := by
                      intro i j
                      rw [entryAt_removeRowLast_of_oc (by rw [shape_setCell]; exact hP.1) r cMax hhr hdown,
                          entryAt_removeRowLast_of_oc hP0.1 r c hr0 hdown0, hrel]
                      by_cases h1 : i = r ∧ j = c
                      · rcases h1 with ⟨hi, hj⟩; subst i; subst j
                        simp only [show c ≠ cMax by omega, and_false, and_self, ↓reduceIte]
                        exact entryAt_setCell_eq T r c (n' + 1) hP.2.1
                      · simp only [h1, ↓reduceIte]
                        by_cases h2 : i = r ∧ j = cMax
                        · simp [h2]
                        · simp only [h2, ↓reduceIte]
                          exact entryAt_setCell_ne T r c i j (n' + 1) (ne_or_of_not_and h1)
                    have h_at_rc : entryAt (removeRowLast (setCell T r c (n' + 1)) r) r c = some (n' + 1) := by
                      rw [hslid_entry]; simp
                    refine ⟨r, c, h_at_rc, Or.inr (Or.inl ⟨rfl, hcMax⟩), ?_⟩
                    have hslid_yd : IsYoungDiagram (shape (removeRowLast (setCell T r c (n' + 1)) r)) := by
                      rw [shape_removeRowLast]
                      exact (shapeRowLen_decDiagramRow_of_oc (by rw [shape_setCell]; exact hP.1) r cMax hhr hdown).1
                    have hrm0_yd : IsYoungDiagram (shape (removeRowLast T0 r)) := by
                      rw [shape_removeRowLast]; exact (shapeRowLen_decDiagramRow_of_oc hP0.1 r c hr0 hdown0).1
                    have hlen_r : c + 1 = shapeRowLen (shape (removeRowLast (setCell T r c (n' + 1)) r)) r := by
                      rw [shape_removeRowLast,
                          (shapeRowLen_decDiagramRow_of_oc (by rw [shape_setCell]; exact hP.1) r cMax hhr hdown).2.1 r]
                      simp [hcMax]
                    have hdown_r : shapeRowLen (shape (removeRowLast (setCell T r c (n' + 1)) r)) (r + 1) ≤ c := by
                      rw [shape_removeRowLast,
                          (shapeRowLen_decDiagramRow_of_oc (by rw [shape_setCell]; exact hP.1) r cMax hhr hdown).2.1 (r + 1)]
                      simp [shape_setCell]; exact (entryAt_none_iff T (r + 1) c).mp hD
                    have hU_uniq : ∀ i j, entryAt (removeRowLast (setCell T r c (n' + 1)) r) i j = some (n' + 1) →
                        i = r ∧ j = c := by
                      intro i j he
                      rw [hslid_entry] at he; split at he
                      · exact ‹i = r ∧ j = c›
                      · rw [entryAt_removeRowLast_of_oc hP0.1 r c hr0 hdown0] at he; split at he
                        · simp at he
                        · have hb := hP0.2.2.1 i j (n' + 1) (ne_or_of_not_and ‹¬ (i = r ∧ j = c)›) he; omega
                    rw [removeMax_eq_removeRowLast_gen (n' + 1) r c _ hslid_yd h_at_rc hU_uniq hlen_r]
                    apply tableau_ext_of_entryAt (by
                      rw [shape_removeRowLast]; exact (shapeRowLen_decDiagramRow_of_oc hslid_yd r c hlen_r hdown_r).1) hrm0_yd
                    intro i j
                    rw [entryAt_removeRowLast_of_oc hslid_yd r c hlen_r hdown_r, hslid_entry]
                    by_cases h1 : i = r ∧ j = c
                    · rcases h1 with ⟨hi, hj⟩; subst i; subst j
                      simp only [true_and, ↓reduceIte]
                      rw [entryAt_removeRowLast_of_oc hP0.1 r c hr0 hdown0]; simp
                    · simp [h1]
            | some vD =>
                have hvD_lt := hlt_other (r + 1) c vD (Or.inl (by omega)) (Or.inl (by omega)) hD
                have hnotlt : ¬ (n' + 1 < vD) := by omega
                simp only [hnotlt, ↓reduceIte]
                have hP' := isPuncturedSYT_step_down hP hD (fun _ hvR => by
                  rw [hR_T] at hvR; injection hvR with h; subst h; exact hvD_lt)
                have hP0' := isPuncturedSYT_step_down hP0 (by rw [hD_eq]; exact hD) (fun _ hvR => by
                  rw [hR_T0] at hvR; simp at hvR)
                exact ih fuel0' (r + 1) c (setCell T r c vD) (setCell T0 r c vD) hP' hP0'
                  (by rw [entryAt_setCell_ne T r c r cMax vD (Or.inr (by omega))]; exact hmax)
                  (Or.inl (by omega))
                  (by rw [entryAt_setCell_ne T r c r (cMax + 1) vD (Or.inr (by omega))]; exact hRmax)
                  (by rw [entryAt_setCell_ne T r c (r + 1) cMax vD (Or.inl (by omega))]; exact hDmax)
                  (hrel_after_setCell hP.2.1 hP0.2.1 hneMax hrel)
                  (by rw [totalCells, shape_setCell]; simp only [totalCells] at hfuel; omega)
                  (by rw [totalCells, shape_setCell]; simp only [totalCells] at hfuel0; omega)
          · by_cases hDhit : r + 1 = rMax ∧ c = cMax
            · rcases hDhit with ⟨hrMax, hc_eq⟩; subst hc_eq
              have hD_T : entryAt T (r + 1) c = some (n' + 1) := by rw [hrMax]; exact hmax
              have hD_T0 : entryAt T0 (r + 1) c = none := by rw [hrel]; simp [hrMax]
              have hR_eq : entryAt T0 r (c + 1) = entryAt T r (c + 1) := by rw [hrel]; simp
              rw [hD_T, hD_T0, hR_eq]
              cases hR : entryAt T r (c + 1) with
              | none =>
                  have hfuel_ge : 1 ≤ fuel' := by
                    have := cell_coord_sum_lt_diagramSize hP.1 rMax c (entryAt_lt_shapeRowLen hmax)
                    simp only [totalCells] at hfuel; omega
                  cases fuel' with
                  | zero => omega
                  | succ fuel'' =>
                      simp only [slideLoop]
                      have hR2 : entryAt (setCell T r c (n' + 1)) (r + 1) (c + 1) = none := by
                        rw [entryAt_setCell_ne T r c (r + 1) (c + 1) (n' + 1) (Or.inl (by omega)), hrMax]; exact hRmax
                      have hD2 : entryAt (setCell T r c (n' + 1)) (r + 1 + 1) c = none := by
                        rw [entryAt_setCell_ne T r c (r + 1 + 1) c (n' + 1) (Or.inl (by omega)), hrMax]; exact hDmax
                      rw [hR2, hD2]
                      have hhr : c + 1 = shapeRowLen (shape (setCell T r c (n' + 1))) (r + 1) := by
                        rw [shape_setCell, hrMax]; exact hrMax_len
                      have hdown : shapeRowLen (shape (setCell T r c (n' + 1))) (r + 1 + 1) ≤ c := by
                        rw [shape_setCell, hrMax]; exact hdownMax
                      have hr0 : c + 1 = shapeRowLen (shape T0) r := by
                        rw [hsh_rel r]; simp [show r ≠ rMax by omega]
                        have h1 := (entryAt_none_iff T r (c + 1)).mp hR; have h2 := hP.2.1; omega
                      have hdown0 : shapeRowLen (shape T0) (r + 1) ≤ c := by
                        rw [hsh_rel (r + 1)]; simp [hrMax]
                      have hslid_entry : ∀ i j, entryAt (removeRowLast (setCell T r c (n' + 1)) (r + 1)) i j =
                          if i = r ∧ j = c then some (n' + 1) else entryAt (removeRowLast T0 r) i j := by
                        intro i j
                        rw [entryAt_removeRowLast_of_oc (by rw [shape_setCell]; exact hP.1) (r + 1) c hhr hdown,
                            entryAt_removeRowLast_of_oc hP0.1 r c hr0 hdown0, hrel]
                        by_cases h1 : i = r ∧ j = c
                        · rcases h1 with ⟨hi, hj⟩; subst i; subst j
                          simp only [show r ≠ r + 1 by omega, false_and, and_self, ↓reduceIte]
                          exact entryAt_setCell_eq T r c (n' + 1) hP.2.1
                        · simp only [h1, ↓reduceIte]
                          by_cases h2 : i = r + 1 ∧ j = c
                          · simp [h2, hrMax]
                          · have h2' : ¬ (i = rMax ∧ j = c) := by rw [← hrMax]; exact h2
                            simp only [h2, h2', ↓reduceIte]
                            exact entryAt_setCell_ne T r c i j (n' + 1) (ne_or_of_not_and h1)
                      have h_at_rc : entryAt (removeRowLast (setCell T r c (n' + 1)) (r + 1)) r c = some (n' + 1) := by
                        rw [hslid_entry]; simp
                      refine ⟨r, c, h_at_rc, Or.inr (Or.inr ⟨hrMax, rfl⟩), ?_⟩
                      have hslid_yd : IsYoungDiagram (shape (removeRowLast (setCell T r c (n' + 1)) (r + 1))) := by
                        rw [shape_removeRowLast]
                        exact (shapeRowLen_decDiagramRow_of_oc (by rw [shape_setCell]; exact hP.1) (r + 1) c hhr hdown).1
                      have hrm0_yd : IsYoungDiagram (shape (removeRowLast T0 r)) := by
                        rw [shape_removeRowLast]; exact (shapeRowLen_decDiagramRow_of_oc hP0.1 r c hr0 hdown0).1
                      have hlen_r : c + 1 = shapeRowLen (shape (removeRowLast (setCell T r c (n' + 1)) (r + 1))) r := by
                        rw [shape_removeRowLast,
                            (shapeRowLen_decDiagramRow_of_oc (by rw [shape_setCell]; exact hP.1) (r + 1) c hhr hdown).2.1 r]
                        simp [shape_setCell]
                        have h1 := (entryAt_none_iff T r (c + 1)).mp hR; have h2 := hP.2.1; omega
                      have hdown_r : shapeRowLen (shape (removeRowLast (setCell T r c (n' + 1)) (r + 1))) (r + 1) ≤ c := by
                        rw [shape_removeRowLast,
                            (shapeRowLen_decDiagramRow_of_oc (by rw [shape_setCell]; exact hP.1) (r + 1) c hhr hdown).2.1 (r + 1)]
                        simp
                      have hU_uniq : ∀ i j, entryAt (removeRowLast (setCell T r c (n' + 1)) (r + 1)) i j = some (n' + 1) →
                          i = r ∧ j = c := by
                        intro i j he
                        rw [hslid_entry] at he; split at he
                        · exact ‹i = r ∧ j = c›
                        · rw [entryAt_removeRowLast_of_oc hP0.1 r c hr0 hdown0] at he; split at he
                          · simp at he
                          · have hb := hP0.2.2.1 i j (n' + 1) (ne_or_of_not_and ‹¬ (i = r ∧ j = c)›) he; omega
                      rw [removeMax_eq_removeRowLast_gen (n' + 1) r c _ hslid_yd h_at_rc hU_uniq hlen_r]
                      apply tableau_ext_of_entryAt (by
                        rw [shape_removeRowLast]; exact (shapeRowLen_decDiagramRow_of_oc hslid_yd r c hlen_r hdown_r).1) hrm0_yd
                      intro i j
                      rw [entryAt_removeRowLast_of_oc hslid_yd r c hlen_r hdown_r, hslid_entry]
                      by_cases h1 : i = r ∧ j = c
                      · rcases h1 with ⟨hi, hj⟩; subst i; subst j
                        simp only [true_and, ↓reduceIte]
                        rw [entryAt_removeRowLast_of_oc hP0.1 r c hr0 hdown0]; simp
                      · simp [h1]
              | some vR =>
                  have hvR_lt := hlt_other r (c + 1) vR (Or.inr (by omega)) (Or.inl (by omega)) hR
                  simp only [hvR_lt, ↓reduceIte]
                  have hP' := isPuncturedSYT_step_right hP hR (fun _ hvD => by
                    rw [hD_T] at hvD; injection hvD with h; subst h; exact hvR_lt)
                  have hP0' := isPuncturedSYT_step_right hP0 (by rw [hR_eq]; exact hR) (fun _ hvD => by
                    rw [hD_T0] at hvD; simp at hvD)
                  exact ih fuel0' r (c + 1) (setCell T r c vR) (setCell T0 r c vR) hP' hP0'
                    (by rw [entryAt_setCell_ne T r c rMax c vR (Or.inl (by omega))]; exact hmax)
                    (Or.inr (by omega))
                    (by rw [entryAt_setCell_ne T r c rMax (c + 1) vR (Or.inl (by omega))]; exact hRmax)
                    (by rw [entryAt_setCell_ne T r c (rMax + 1) c vR (Or.inl (by omega))]; exact hDmax)
                    (hrel_after_setCell hP.2.1 hP0.2.1 hneMax hrel)
                    (by rw [totalCells, shape_setCell]; simp only [totalCells] at hfuel; omega)
                    (by rw [totalCells, shape_setCell]; simp only [totalCells] at hfuel0; omega)
            · have hR_eq : entryAt T0 r (c + 1) = entryAt T r (c + 1) := by rw [hrel]; simp [hRhit]
              have hD_eq : entryAt T0 (r + 1) c = entryAt T (r + 1) c := by rw [hrel]; simp [hDhit]
              rw [hR_eq, hD_eq]
              have hneMax_R : rMax ≠ r ∨ cMax ≠ c + 1 := ne_or_of_not_and (fun ⟨a, b⟩ => hRhit ⟨a.symm, b.symm⟩)
              have hneMax_D : rMax ≠ r + 1 ∨ cMax ≠ c := ne_or_of_not_and (fun ⟨a, b⟩ => hDhit ⟨a.symm, b.symm⟩)
              cases hR : entryAt T r (c + 1) with
              | none =>
                  cases hD : entryAt T (r + 1) c with
                  | none =>
                      have hr : c + 1 = shapeRowLen (shape T) r := by
                        have h1 := (entryAt_none_iff T r (c + 1)).mp hR; have h2 := hP.2.1; omega
                      have hdown : shapeRowLen (shape T) (r + 1) ≤ c := (entryAt_none_iff T (r + 1) c).mp hD
                      have hr0 : c + 1 = shapeRowLen (shape T0) r := by
                        have h1 := (entryAt_none_iff T0 r (c + 1)).mp (by rw [hR_eq]; exact hR)
                        have h2 := hP0.2.1; omega
                      have hdown0 : shapeRowLen (shape T0) (r + 1) ≤ c :=
                        (entryAt_none_iff T0 (r + 1) c).mp (by rw [hD_eq]; exact hD)
                      have hrm_max : entryAt (removeRowLast T r) rMax cMax = some (n' + 1) := by
                        rw [entryAt_removeRowLast_of_oc hP.1 r c hr hdown]
                        simp [not_and_of_ne_or hneMax, hmax]
                      refine ⟨rMax, cMax, hrm_max, Or.inl ⟨rfl, rfl⟩, ?_⟩
                      have hrm_yd : IsYoungDiagram (shape (removeRowLast T r)) := by
                        rw [shape_removeRowLast]; exact (shapeRowLen_decDiagramRow_of_oc hP.1 r c hr hdown).1
                      have hrm0_yd : IsYoungDiagram (shape (removeRowLast T0 r)) := by
                        rw [shape_removeRowLast]; exact (shapeRowLen_decDiagramRow_of_oc hP0.1 r c hr0 hdown0).1
                      have hrm_len_max : cMax + 1 = shapeRowLen (shape (removeRowLast T r)) rMax := by
                        rw [shape_removeRowLast, (shapeRowLen_decDiagramRow_of_oc hP.1 r c hr hdown).2.1 rMax]
                        by_cases hrr : rMax = r
                        · subst hrr; exact False.elim (not_and_of_ne_or hneMax ⟨rfl, by omega⟩)
                        · simp [hrr, hrMax_len]
                      have hrm_down_max : shapeRowLen (shape (removeRowLast T r)) (rMax + 1) ≤ cMax := by
                        rw [shape_removeRowLast, (shapeRowLen_decDiagramRow_of_oc hP.1 r c hr hdown).2.1 (rMax + 1)]
                        split
                        · subst ‹rMax + 1 = r›; omega
                        · exact hdownMax
                      have hU_uniq : ∀ i j, entryAt (removeRowLast T r) i j = some (n' + 1) →
                          i = rMax ∧ j = cMax := by
                        intro i j he
                        rw [entryAt_removeRowLast_of_oc hP.1 r c hr hdown] at he; split at he
                        · simp at he
                        · rcases hP.2.2.2.1 (n' + 1) (by omega) (Nat.le_refl _) (by omega) with ⟨_, _, _, _, hu⟩
                          have h1 := hu rMax cMax hneMax hmax
                          have h2 := hu i j (ne_or_of_not_and ‹¬ (i = r ∧ j = c)›) he
                          exact ⟨by omega, by omega⟩
                      rw [removeMax_eq_removeRowLast_gen (n' + 1) rMax cMax _ hrm_yd hrm_max hU_uniq hrm_len_max]
                      apply tableau_ext_of_entryAt (by
                        rw [shape_removeRowLast]
                        exact (shapeRowLen_decDiagramRow_of_oc hrm_yd rMax cMax hrm_len_max hrm_down_max).1) hrm0_yd
                      intro i j
                      rw [entryAt_removeRowLast_of_oc hrm_yd rMax cMax hrm_len_max hrm_down_max,
                          entryAt_removeRowLast_of_oc hP.1 r c hr hdown,
                          entryAt_removeRowLast_of_oc hP0.1 r c hr0 hdown0, hrel]
                      by_cases h1 : i = rMax ∧ j = cMax <;> by_cases h2 : i = r ∧ j = c <;> simp [h1, h2]
                  | some vD =>
                      have hP' := isPuncturedSYT_step_down hP hD (fun _ h => by rw [hR] at h; simp at h)
                      have hP0' := isPuncturedSYT_step_down hP0 (by rw [hD_eq]; exact hD) (fun _ h => by
                        rw [hR_eq, hR] at h; simp at h)
                      exact ih fuel0' (r + 1) c (setCell T r c vD) (setCell T0 r c vD) hP' hP0'
                        (by rw [entryAt_setCell_ne T r c rMax cMax vD hneMax]; exact hmax) hneMax_D
                        (by rw [entryAt_setCell_ne T r c rMax (cMax + 1) vD hRmax_ne]; exact hRmax)
                        (by rw [entryAt_setCell_ne T r c (rMax + 1) cMax vD hDmax_ne]; exact hDmax)
                        (hrel_after_setCell hP.2.1 hP0.2.1 hneMax hrel)
                        (by rw [totalCells, shape_setCell]; simp only [totalCells] at hfuel; omega)
                        (by rw [totalCells, shape_setCell]; simp only [totalCells] at hfuel0; omega)
              | some vR =>
                  cases hD : entryAt T (r + 1) c with
                  | none =>
                      have hP' := isPuncturedSYT_step_right hP hR (fun _ h => by rw [hD] at h; simp at h)
                      have hP0' := isPuncturedSYT_step_right hP0 (by rw [hR_eq]; exact hR) (fun _ h => by
                        rw [hD_eq, hD] at h; simp at h)
                      exact ih fuel0' r (c + 1) (setCell T r c vR) (setCell T0 r c vR) hP' hP0'
                        (by rw [entryAt_setCell_ne T r c rMax cMax vR hneMax]; exact hmax) hneMax_R
                        (by rw [entryAt_setCell_ne T r c rMax (cMax + 1) vR hRmax_ne]; exact hRmax)
                        (by rw [entryAt_setCell_ne T r c (rMax + 1) cMax vR hDmax_ne]; exact hDmax)
                        (hrel_after_setCell hP.2.1 hP0.2.1 hneMax hrel)
                        (by rw [totalCells, shape_setCell]; simp only [totalCells] at hfuel; omega)
                        (by rw [totalCells, shape_setCell]; simp only [totalCells] at hfuel0; omega)
                  | some vD =>
                      by_cases hlt : vR < vD
                      · simp only [hlt, ↓reduceIte]
                        have hP' := isPuncturedSYT_step_right hP hR (fun _ hvD' => by
                          rw [hD] at hvD'; injection hvD' with h; subst h; exact hlt)
                        have hP0' := isPuncturedSYT_step_right hP0 (by rw [hR_eq]; exact hR) (fun _ hvD' => by
                          rw [hD_eq, hD] at hvD'; injection hvD' with h; subst h; exact hlt)
                        exact ih fuel0' r (c + 1) (setCell T r c vR) (setCell T0 r c vR) hP' hP0'
                          (by rw [entryAt_setCell_ne T r c rMax cMax vR hneMax]; exact hmax) hneMax_R
                          (by rw [entryAt_setCell_ne T r c rMax (cMax + 1) vR hRmax_ne]; exact hRmax)
                          (by rw [entryAt_setCell_ne T r c (rMax + 1) cMax vR hDmax_ne]; exact hDmax)
                          (hrel_after_setCell hP.2.1 hP0.2.1 hneMax hrel)
                          (by rw [totalCells, shape_setCell]; simp only [totalCells] at hfuel; omega)
                          (by rw [totalCells, shape_setCell]; simp only [totalCells] at hfuel0; omega)
                      · simp only [hlt, ↓reduceIte]
                        have hne_val : vR ≠ vD := fun heq => by
                          subst heq
                          have hb := hP.2.2.1 r (c + 1) vR (Or.inr (by omega)) hR
                          rcases hP.2.2.2.1 vR hb.1 hb.2.1 hb.2.2 with ⟨_, _, _, _, hu⟩
                          have h1 := hu r (c + 1) (Or.inr (by omega)) hR
                          have h2 := hu (r + 1) c (Or.inl (by omega)) hD; omega
                        have hP' := isPuncturedSYT_step_down hP hD (fun _ hvR' => by
                          rw [hR] at hvR'; injection hvR' with h; subst h; omega)
                        have hP0' := isPuncturedSYT_step_down hP0 (by rw [hD_eq]; exact hD) (fun _ hvR' => by
                          rw [hR_eq, hR] at hvR'; injection hvR' with h; subst h; omega)
                        exact ih fuel0' (r + 1) c (setCell T r c vD) (setCell T0 r c vD) hP' hP0'
                          (by rw [entryAt_setCell_ne T r c rMax cMax vD hneMax]; exact hmax) hneMax_D
                          (by rw [entryAt_setCell_ne T r c rMax (cMax + 1) vD hRmax_ne]; exact hRmax)
                          (by rw [entryAt_setCell_ne T r c (rMax + 1) cMax vD hDmax_ne]; exact hDmax)
                          (hrel_after_setCell hP.2.1 hP0.2.1 hneMax hrel)
                          (by rw [totalCells, shape_setCell]; simp only [totalCells] at hfuel; omega)
                          (by rw [totalCells, shape_setCell]; simp only [totalCells] at hfuel0; omega)

theorem removeMax_map_decIfGt (n' m : Nat) (U : Tableau) (hm : m ≤ n')
    (hbd : ∀ row ∈ U, ∀ x ∈ row, x ≠ m) :
    removeMax n' (U.map (fun row => row.map (decIfGt m))) =
      (removeMax (n' + 1) U).map (fun row => row.map (decIfGt m)) := by
  induction U with
  | nil => rfl
  | cons row rows ih =>
      have hrow_bd : ∀ x ∈ row, x ≠ m := hbd row (List.mem_cons_self ..)
      have hrows_bd : ∀ r ∈ rows, ∀ x ∈ r, x ≠ m := fun r hr => hbd r (List.mem_cons_of_mem row hr)
      have hfilt : (row.map (decIfGt m)).filter (fun v => v != n') =
          (row.filter (fun v => v != n' + 1)).map (decIfGt m) := by
        clear ih hrows_bd hbd
        induction row with
        | nil => rfl
        | cons a as iha =>
            have ha := hrow_bd a (List.mem_cons_self ..)
            have has : ∀ x ∈ as, x ≠ m := fun x hx => hrow_bd x (List.mem_cons_of_mem a hx)
            have hdec : decIfGt m a = n' ↔ a = n' + 1 := by
              have h1 : decIfGt m (n' + 1) = n' := by simp only [decIfGt]; split <;> omega
              conv => lhs; rhs; rw [← h1]
              exact decIfGt_eq_iff m a (n' + 1) ha (by omega)
            have hiff : (decIfGt m a != n') = (a != n' + 1) := by
              by_cases h : a = n' + 1
              · rw [hdec.mpr h, h]; simp
              · have h' : decIfGt m a ≠ n' := fun hd => h (hdec.mp hd)
                have h1 : (decIfGt m a != n') = true := by simp [h']
                have h2 : (a != n' + 1) = true := by simp [h]
                rw [h1, h2]
            simp only [List.map_cons, List.filter_cons, hiff]
            cases (a != n' + 1) <;> simp [iha has]
      simp only [removeMax, List.map_cons, List.filter_cons, hfilt]
      cases h : row.filter (fun v => v != n' + 1) with
      | nil => exact ih hrows_bd
      | cons _ _ => simp only [List.map_cons, List.isEmpty_cons, Bool.not_false, ↓reduceIte]; congr 1; exact ih hrows_bd

theorem lemma1_part_b (n' : Nat) (T : Tableau) (m rMax cMax : Nat)
    (hn' : 1 ≤ n') (hT : IsSYT (n' + 1) T) (hmax : entryAt T rMax cMax = some (n' + 1))
    (hm1 : 1 ≤ m) (hmn : m ≤ n') :
    removeMax n' (deleteEntry T m) = deleteEntry (removeMax (n' + 1) T) m ∧
    ∃ r' c', entryAt (deleteEntry T m) r' c' = some n' ∧
      ((r' = rMax ∧ c' = cMax) ∨ (r' = rMax ∧ c' + 1 = cMax) ∨ (r' + 1 = rMax ∧ c' = cMax)) := by
  let _ := hn'
  have hT0 := removeMax_isSYT hT
  have hRmax : entryAt T rMax (cMax + 1) = none := by
    cases h : entryAt T rMax (cMax + 1) with
    | none => rfl
    | some e => have := hT.2.2.2.1 rMax cMax (n' + 1) e hmax h; have := hT.2.1 rMax (cMax + 1) e h; omega
  have hDmax : entryAt T (rMax + 1) cMax = none := by
    cases h : entryAt T (rMax + 1) cMax with
    | none => rfl
    | some e => have := hT.2.2.2.2 rMax cMax (n' + 1) e hmax h; have := hT.2.1 (rMax + 1) cMax e h; omega
  have hrMax_len : cMax + 1 = shapeRowLen (shape T) rMax := by
    have h1 := (entryAt_none_iff T rMax (cMax + 1)).mp hRmax; have h2 := entryAt_lt_shapeRowLen hmax; omega
  have hdownMax : shapeRowLen (shape T) (rMax + 1) ≤ cMax := (entryAt_none_iff T (rMax + 1) cMax).mp hDmax
  have hrel : ∀ i j, entryAt (removeMax (n' + 1) T) i j =
      if i = rMax ∧ j = cMax then none else entryAt T i j := fun i j => by
    rw [removeMax_eq_removeRowLast hT hmax]
    exact entryAt_removeRowLast_of_oc hT.1 rMax cMax hrMax_len hdownMax i j
  rcases entryAt_of_findEntry_isSYT hT hm1 (by omega) with ⟨r, c, hfindT, hgetT⟩
  have hneMax : rMax ≠ r ∨ cMax ≠ c := ne_or_of_not_and (fun ⟨a, b⟩ => by
    subst a; subst b; rw [hmax] at hgetT; injection hgetT with h; omega)
  have hgetT0 : entryAt (removeMax (n' + 1) T) r c = some m := by
    rw [hrel]; simp [show ¬ (r = rMax ∧ c = cMax) from fun ⟨a, b⟩ => not_and_of_ne_or hneMax ⟨a.symm, b.symm⟩, hgetT]
  have hfindT0 := findEntry_of_isSYT hT0 hgetT0
  have hP := isPuncturedSYT_of_isSYT hT hgetT
  have hP0 := isPuncturedSYT_of_isSYT hT0 hgetT0
  rcases slideLoop_commute_removeMax (totalCells T) (totalCells (removeMax (n' + 1) T))
    n' m r c rMax cMax T (removeMax (n' + 1) T) hP hP0 hmn hmax hneMax hRmax hDmax hrel
    (by omega) (by omega) with ⟨r', c', hmax_slid, hpos_slid, hrm_slid⟩
  simp only [deleteEntry, hfindT, hfindT0]
  have hnem := (slideLoop_isSYT_and_shape (totalCells T) n' m r c T hm1 (by omega) hP (by omega)).2.2
  have hbd_slid : ∀ row ∈ slideLoop (totalCells T) T r c, ∀ x ∈ row, x ≠ m := by
    intro row hrmem x hxmem
    rcases (mem_flatten_iff _ x).mp (List.mem_flatten.mpr ⟨row, hrmem, hxmem⟩) with ⟨i, j, hij⟩
    exact hnem i j x hij
  constructor
  · rw [removeMax_map_decIfGt n' m _ hmn hbd_slid, hrm_slid]
  · refine ⟨r', c', ?_, hpos_slid⟩
    rw [entryAt_map, hmax_slid]
    simp only [Option.map_some, Option.some.injEq, decIfGt]; split <;> omega

theorem lemma1_part_c (k q n : Nat) (T : Tableau)
    (hk : 1 ≤ k) (hq : 2 ≤ q) (hqk : q + k = n) (hT : IsSYT n T) (V : Tableau) :
    IsKMinor k (removeMax n T) V ↔ ∃ U, IsKMinor k T U ∧ V = removeMax q U := by
  induction k generalizing q n T with
  | zero => omega
  | succ k' ih =>
      cases k' with
      | zero =>
          have hn : n = q + 1 := by omega
          subst hn
          have hT0 := removeMax_isSYT hT
          have htcT := isSYT_totalCells hT; have htcT0 := isSYT_totalCells hT0
          constructor
          · intro hV
            cases hV with
            | succ m hm1 hmq h0 =>
                cases h0; rw [htcT0] at hmq
                rcases hT.2.2.1 (q + 1) (by omega) (Nat.le_refl _) with ⟨r, c, hmax, _⟩
                have hpb := (lemma1_part_b q T m r c (by omega) hT hmax hm1 hmq).1
                exact ⟨deleteEntry T m, IsKMinor.succ m hm1 (by omega) (IsKMinor.zero _), hpb.symm⟩
          · rintro ⟨U, hU, rfl⟩
            cases hU with
            | succ m hm1 hmn h0 =>
                cases h0; rw [htcT] at hmn
                by_cases hmq : m ≤ q
                · rcases hT.2.2.1 (q + 1) (by omega) (Nat.le_refl _) with ⟨r, c, hmax, _⟩
                  rw [(lemma1_part_b q T m r c (by omega) hT hmax hm1 hmq).1]
                  exact IsKMinor.succ m hm1 (by omega) (IsKMinor.zero _)
                · have hmeq : m = q + 1 := by omega
                  subst hmeq
                  rw [deleteEntry_max_eq_removeMax (by omega) hT, ← deleteEntry_max_eq_removeMax hq hT0]
                  exact IsKMinor.succ q (by omega) (by omega) (IsKMinor.zero _)
      | succ k'' =>
          have hn : n = (q + k'' + 1) + 1 := by omega
          subst hn
          have hT0 := removeMax_isSYT hT
          have htcT := isSYT_totalCells hT; have htcT0 := isSYT_totalCells hT0
          constructor
          · intro hV
            cases hV with
            | succ m hm1 hmn hrest =>
                rw [htcT0] at hmn
                rcases hT.2.2.1 (q + k'' + 2) (by omega) (Nat.le_refl _) with ⟨r, c, hmax, _⟩
                rw [← (lemma1_part_b (q + k'' + 1) T m r c (by omega) hT hmax hm1 hmn).1] at hrest
                have hdelSYT := (deleteEntry_isSYT_and_shape hT hm1 (by omega)).1
                rcases (ih q (q + k'' + 1) (deleteEntry T m) (by omega) hq (by omega) hdelSYT).mp hrest with
                  ⟨U, hU, rfl⟩
                exact ⟨U, IsKMinor.succ m hm1 (by omega) hU, rfl⟩
          · rintro ⟨U, hU, rfl⟩
            cases hU with
            | succ m hm1 hmn hrest =>
                rw [htcT] at hmn
                by_cases hle : m ≤ q + k'' + 1
                · rcases hT.2.2.1 (q + k'' + 2) (by omega) (Nat.le_refl _) with ⟨r, c, hmax, _⟩
                  have hpb := (lemma1_part_b (q + k'' + 1) T m r c (by omega) hT hmax hm1 hle).1
                  have hdelSYT := (deleteEntry_isSYT_and_shape hT hm1 (by omega)).1
                  have hmid := (ih q (q + k'' + 1) (deleteEntry T m) (by omega) hq (by omega) hdelSYT).mpr
                    ⟨U, hrest, rfl⟩
                  rw [hpb] at hmid
                  exact IsKMinor.succ m hm1 (by omega) hmid
                · have hmeq : m = q + k'' + 2 := by omega
                  subst hmeq
                  rw [deleteEntry_max_eq_removeMax (by omega) hT] at hrest
                  have hrest_step :=
                    (ih q (q + k'' + 1) (removeMax (q + k'' + 2) T) (by omega) hq (by omega) hT0).mpr ⟨U, hrest, rfl⟩
                  rw [← deleteEntry_max_eq_removeMax (by omega) hT0] at hrest_step
                  exact IsKMinor.succ (q + k'' + 1) (by omega) (by omega) hrest_step

theorem lemma1_largest_entry_impl :
    (∀ n T, 2 ≤ n → IsSYT n T → deleteEntry T n = removeMax n T) ∧
    (∀ n' T m r c, 1 ≤ n' → IsSYT (n' + 1) T → entryAt T r c = some (n' + 1) →
      1 ≤ m → m ≤ n' →
      removeMax n' (deleteEntry T m) = deleteEntry (removeMax (n' + 1) T) m ∧
      ∃ r' c', entryAt (deleteEntry T m) r' c' = some n' ∧
        ((r' = r ∧ c' = c) ∨ (r' = r ∧ c' + 1 = c) ∨ (r' + 1 = r ∧ c' = c))) ∧
    (∀ k q n T, 1 ≤ k → 2 ≤ q → q + k = n → IsSYT n T →
      ∀ V, IsKMinor k (removeMax n T) V ↔
        ∃ U, IsKMinor k T U ∧ V = removeMax q U) ∧
    (∀ k n T T', 1 ≤ k → k + 2 ≤ n → IsSYT n T → IsSYT n T' →
      EqualMinorSets k T T' → EqualMinorSets k (removeMax n T) (removeMax n T')) := by
  refine ⟨fun _ _ hn hT => deleteEntry_max_eq_removeMax hn hT,
          fun n' T m r c hn' hT hmax hm1 hmn => lemma1_part_b n' T m r c hn' hT hmax hm1 hmn,
          fun k q n T hk hq hqk hT V => lemma1_part_c k q n T hk hq hqk hT V, ?_⟩
  intro k n T T' hk hkn hT hT' heq V
  rw [lemma1_part_c k (n - k) n T hk (by omega) (by omega) hT V,
      lemma1_part_c k (n - k) n T' hk (by omega) (by omega) hT' V]
  constructor
  · rintro ⟨U, hU, rfl⟩; exact ⟨U, (heq U).mp hU, rfl⟩
  · rintro ⟨U, hU, rfl⟩; exact ⟨U, (heq U).mpr hU, rfl⟩

/-! ### 5. Claim L2 (`lemma2_monotone_in_k_impl`) -/

theorem isKMinor_trans {j d : Nat} {T V U : Tableau}
    (h1 : IsKMinor j T V) (h2 : IsKMinor d V U) : IsKMinor (j + d) T U := by
  induction h1 with
  | zero _ => simpa using h2
  | @succ k' _ _ m hm1 hmn _ ih =>
      have : k' + 1 + d = (k' + d) + 1 := by omega
      rw [this]; exact IsKMinor.succ m hm1 hmn (ih h2)

theorem isKMinor_split {j d : Nat} {T U : Tableau} (h : IsKMinor (j + d) T U) :
    ∃ V, IsKMinor j T V ∧ IsKMinor d V U := by
  induction j generalizing T with
  | zero => exact ⟨T, IsKMinor.zero T, by simpa using h⟩
  | succ j' ih =>
      have heq : (j' + 1) + d = (j' + d) + 1 := by omega
      rw [heq] at h
      cases h with
      | succ m hm1 hmn hrest =>
          rcases ih hrest with ⟨V, hV1, hV2⟩
          exact ⟨V, IsKMinor.succ m hm1 hmn hV1, hV2⟩

def minorWeight : Nat → Tableau → (Tableau → Nat) → Nat
  | 0, T, f => f T
  | j + 1, T, f => sumRange 1 (totalCells T) (fun m => minorWeight j (deleteEntry T m) f)

theorem minorWeight_add (j d : Nat) (T : Tableau) (f : Tableau → Nat) :
    minorWeight (j + d) T f = minorWeight j T (fun V => minorWeight d V f) := by
  induction j generalizing T with
  | zero => simp [minorWeight]
  | succ j' ih =>
      have heq : (j' + 1) + d = (j' + d) + 1 := by omega
      rw [heq]; simp only [minorWeight]
      exact sumRange_congr_basic 1 (totalCells T) _ _ (fun m _ _ => ih (deleteEntry T m))

theorem minorCount_eq_minorWeight (j : Nat) (T U : Tableau) :
    minorCount j T U = minorWeight j T (fun V => if V = U then 1 else 0) := by
  induction j generalizing T with
  | zero => rfl
  | succ _ ih =>
      simp only [minorCount, minorWeight]
      exact sumRange_congr_basic 1 (totalCells T) _ _ (fun m _ _ => ih (deleteEntry T m))

def range1Aux (start : Nat) : Nat → List Nat
  | 0 => []
  | count + 1 => start :: range1Aux (start + 1) count

def dedupTableaux : List Tableau → List Tableau
  | [] => []
  | x :: xs =>
      let rest := dedupTableaux xs
      if x ∈ rest then rest else x :: rest

def allMinorList : Nat → Tableau → List Tableau
  | 0, T => [T]
  | j + 1, T =>
      dedupTableaux ((range1Aux 1 (totalCells T)).flatMap (fun m => allMinorList j (deleteEntry T m)))

theorem mem_range1Aux (start count m : Nat) :
    m ∈ range1Aux start count ↔ start ≤ m ∧ m < start + count := by
  induction count generalizing start with
  | zero => simp [range1Aux]
  | succ _ ih => simp only [range1Aux, List.mem_cons, ih]; omega

theorem mem_dedupTableaux (xs : List Tableau) (x : Tableau) :
    x ∈ dedupTableaux xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedupTableaux]
  | cons a rest ih =>
      simp only [dedupTableaux]
      by_cases h : a ∈ dedupTableaux rest
      · simp only [h, ↓reduceIte, ih, List.mem_cons]
        constructor
        · exact Or.inr
        · intro hx; cases hx with | inl hax => subst hax; exact ih.mp h | inr hxr => exact hxr
      · simp only [h, ↓reduceIte, List.mem_cons, ih]

def ListNodup {α : Type} : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ ListNodup xs

theorem dedupTableaux_nodup (xs : List Tableau) : ListNodup (dedupTableaux xs) := by
  induction xs with
  | nil => trivial
  | cons a rest ih =>
      simp only [dedupTableaux]; split
      · exact ih
      · exact ⟨‹a ∉ dedupTableaux rest›, ih⟩

theorem minorCount_pos_mem_allMinorList (j : Nat) (T U : Tableau)
    (hpos : 0 < minorCount j T U) : U ∈ allMinorList j T := by
  induction j generalizing T with
  | zero =>
      simp only [minorCount] at hpos; split at hpos
      · subst ‹T = U›; simp [allMinorList]
      · omega
  | succ j' ih =>
      simp only [minorCount] at hpos
      have hex : ∀ s c, 0 < sumRange s c (fun m => minorCount j' (deleteEntry T m) U) →
          ∃ m, s ≤ m ∧ m < s + c ∧ 0 < minorCount j' (deleteEntry T m) U := by
        intro s c
        induction c generalizing s with
        | zero => simp [sumRange]
        | succ _ ihc =>
            simp only [sumRange]; intro hp
            by_cases h1 : 0 < minorCount j' (deleteEntry T s) U
            · exact ⟨s, Nat.le_refl _, by omega, h1⟩
            · rcases ihc (s + 1) (by omega) with ⟨m, _, _, hpm⟩
              exact ⟨m, by omega, by omega, hpm⟩
      rcases hex 1 (totalCells T) hpos with ⟨m, hm1, hm2, hpm⟩
      simp only [allMinorList, mem_dedupTableaux, List.mem_flatMap]
      exact ⟨m, (mem_range1Aux 1 (totalCells T) m).mpr ⟨hm1, hm2⟩, ih (deleteEntry T m) hpm⟩

def sumWeighted (L : List Tableau) (g : Tableau → Nat) : Nat :=
  match L with
  | [] => 0
  | V :: Vs => g V + sumWeighted Vs g

theorem sumWeighted_add (L : List Tableau) (g₁ g₂ : Tableau → Nat) :
    sumWeighted L (fun V => g₁ V + g₂ V) = sumWeighted L g₁ + sumWeighted L g₂ := by
  induction L with | nil => rfl | cons _ _ ih => simp [sumWeighted, ih]; omega

theorem sumWeighted_zero (L : List Tableau) (g : Tableau → Nat) (h : ∀ V ∈ L, g V = 0) :
    sumWeighted L g = 0 := by
  induction L with
  | nil => rfl
  | cons V _ ih => simp [sumWeighted, h V (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem V hx))]

theorem sumWeighted_congr (L : List Tableau) (g₁ g₂ : Tableau → Nat)
    (h : ∀ V ∈ L, g₁ V = g₂ V) : sumWeighted L g₁ = sumWeighted L g₂ := by
  induction L with
  | nil => rfl
  | cons V _ ih => simp [sumWeighted, h V (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem V hx))]

theorem sumRange_sumWeighted (s c : Nat) (L : List Tableau) (F : Nat → Tableau → Nat) :
    sumRange s c (fun m => sumWeighted L (F m)) =
      sumWeighted L (fun V => sumRange s c (fun m => F m V)) := by
  induction c generalizing s with
  | zero => simp only [sumRange]; exact (sumWeighted_zero L _ (fun _ _ => rfl)).symm
  | succ _ ih => simp only [sumRange, ih, ← sumWeighted_add]

theorem sumWeighted_mul_right (L : List Tableau) (s c : Nat) (F : Nat → Tableau → Nat)
    (f : Tableau → Nat) :
    sumWeighted L (fun V => sumRange s c (fun m => F m V * f V)) =
      sumWeighted L (fun V => sumRange s c (fun m => F m V) * f V) := by
  apply sumWeighted_congr; intro V hV; clear hV L
  induction c generalizing s with
  | zero => simp [sumRange]
  | succ _ ih => simp [sumRange, ih, Nat.add_mul]

theorem minorWeight_eq_sumWeighted (j : Nat) (T : Tableau) (L : List Tableau)
    (hnodup : ListNodup L)
    (hcov : ∀ U, 0 < minorCount j T U → U ∈ L) (f : Tableau → Nat) :
    minorWeight j T f = sumWeighted L (fun V => minorCount j T V * f V) := by
  induction j generalizing T with
  | zero =>
      have hTmem : T ∈ L := hcov T (by simp [minorCount])
      simp only [minorWeight, minorCount]; clear hcov
      induction L with
      | nil => simp at hTmem
      | cons V Vs ih =>
          rcases hnodup with ⟨hVnot, hnd⟩
          simp only [sumWeighted]
          by_cases hTV : T = V
          · subst hTV; simp only [↓reduceIte, Nat.one_mul]
            rw [sumWeighted_zero Vs _ (fun W hW => by simp [show T ≠ W from fun heq => hVnot (heq ▸ hW)]),
                Nat.add_zero]
          · simp only [hTV, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
            exact ih hnd (Or.elim (List.mem_cons.mp hTmem) (fun h => False.elim (hTV h)) id)
  | succ j' ih =>
      simp only [minorWeight]
      have hcov_sub : ∀ m, 1 ≤ m → m < 1 + totalCells T →
          ∀ U, 0 < minorCount j' (deleteEntry T m) U → U ∈ L := by
        intro m hm1 hm2 U hpos
        apply hcov U; simp only [minorCount]
        have hge : ∀ s c, s ≤ m → m < s + c →
            minorCount j' (deleteEntry T m) U ≤
              sumRange s c (fun i => minorCount j' (deleteEntry T i) U) := by
          intro s c
          induction c generalizing s with
          | zero => intro _ _; omega
          | succ _ ihc =>
              intro _ _; simp only [sumRange]
              by_cases hms : m = s
              · subst hms; omega
              · have := ihc (s + 1) (by omega) (by omega); omega
        have := hge 1 (totalCells T) hm1 hm2; omega
      rw [sumRange_congr_basic 1 (totalCells T) _
          (fun m => sumWeighted L (fun V => minorCount j' (deleteEntry T m) V * f V))
          (fun m hm1 hm2 => ih (deleteEntry T m) (hcov_sub m hm1 hm2)),
          sumRange_sumWeighted, sumWeighted_mul_right]
      rfl

theorem lemma2_monotone_in_k_impl (j k n : Nat) (T T' : Tableau)
    (hj : 1 ≤ j) (hjk : j ≤ k) (hkn : k < n)
    (hT : IsSYT n T) (hT' : IsSYT n T') :
    (EqualMinorSets j T T' → EqualMinorSets k T T') ∧
    (EqualMinorMultisets j T T' → EqualMinorMultisets k T T') := by
  let _ := hj; let _ := hkn; let _ := hT; let _ := hT'
  have hd : j + (k - j) = k := by omega
  constructor
  · intro heq U; rw [← hd]
    constructor
    · intro hU; rcases isKMinor_split hU with ⟨V, hV1, hV2⟩; exact isKMinor_trans ((heq V).mp hV1) hV2
    · intro hU; rcases isKMinor_split hU with ⟨V, hV1, hV2⟩; exact isKMinor_trans ((heq V).mpr hV1) hV2
  · intro heq U
    rw [← hd, minorCount_eq_minorWeight, minorCount_eq_minorWeight, minorWeight_add, minorWeight_add]
    let L := dedupTableaux (allMinorList j T ++ allMinorList j T')
    have hnd : ListNodup L := dedupTableaux_nodup _
    have hcovT : ∀ V, 0 < minorCount j T V → V ∈ L := fun V hp =>
      (mem_dedupTableaux _ V).mpr (List.mem_append_left _ (minorCount_pos_mem_allMinorList j T V hp))
    have hcovT' : ∀ V, 0 < minorCount j T' V → V ∈ L := fun V hp =>
      (mem_dedupTableaux _ V).mpr (List.mem_append_right _ (minorCount_pos_mem_allMinorList j T' V hp))
    rw [minorWeight_eq_sumWeighted j T L hnd hcovT, minorWeight_eq_sumWeighted j T' L hnd hcovT']
    exact sumWeighted_congr L _ _ (fun V _ => by rw [heq V])

/-! ### 6. Claim L3 (`lemma3_minor_shapes_impl`) -/

theorem diagramSize_le_of_subdiagram {nu lam : List Nat}
    (hle : ∀ r, shapeRowLen nu r ≤ shapeRowLen lam r) :
    diagramSize nu ≤ diagramSize lam := by
  induction nu generalizing lam with
  | nil => simp [diagramSize]
  | cons _ _ ih =>
      cases lam with
      | nil =>
          have h0 := hle 0; simp [shapeRowLen] at h0
          have ih0 := ih (lam := []) (fun r => hle (r + 1))
          simp [diagramSize] at ih0 ⊢; omega
      | cons _ rest' =>
          have h0 := hle 0; simp [shapeRowLen] at h0
          have ih0 := ih (lam := rest') (fun r => hle (r + 1))
          simp [diagramSize]; omega

theorem subdiagram_eq_of_size_eq {nu lam : List Nat}
    (hsub : Subdiagram nu lam) (hsz : diagramSize nu = diagramSize lam) :
    nu = lam := by
  apply isYoungDiagram_ext hsub.1 hsub.2.1
  have hgen : ∀ (nu' lam' : List Nat),
      (∀ i, shapeRowLen nu' i ≤ shapeRowLen lam' i) →
      diagramSize nu' = diagramSize lam' →
      ∀ i, shapeRowLen nu' i = shapeRowLen lam' i := by
    intro nu'
    induction nu' with
    | nil =>
        intro lam' _ hsz'
        induction lam' with
        | nil => intro _; rfl
        | cons _ _ ihb =>
            simp [diagramSize] at hsz'; intro i
            cases i with
            | zero => simp [shapeRowLen]; omega
            | succ i' => exact ihb (fun _ => by simp [shapeRowLen]) (by simp [diagramSize]; omega) i'
    | cons _ _ iha =>
        intro lam' hle' hsz'
        cases lam' with
        | nil =>
            have h0 := hle' 0; simp [shapeRowLen] at h0; simp [diagramSize] at hsz'
            intro i
            cases i with
            | zero => simp [shapeRowLen]; omega
            | succ i' => exact iha [] (fun j => hle' (j + 1)) (by simp [diagramSize]; omega) i'
        | cons _ bs =>
            have h0 := hle' 0; simp [shapeRowLen] at h0
            have htail := diagramSize_le_of_subdiagram (fun j => hle' (j + 1))
            simp [diagramSize] at hsz'; intro i
            cases i with
            | zero => simp [shapeRowLen]; omega
            | succ i' => exact iha bs (fun j => hle' (j + 1)) (by omega) i'
  exact hgen nu lam hsub.2.2 hsz

theorem exists_outer_corner_diff {nu lam : List Nat}
    (hsub : Subdiagram nu lam) (hlt : diagramSize nu < diagramSize lam) :
    ∃ r c,
      c + 1 = shapeRowLen lam r ∧
      shapeRowLen lam (r + 1) ≤ c ∧
      shapeRowLen nu r ≤ c ∧
      Subdiagram nu (decDiagramRow lam r) ∧
      InDiagramsAfterK 1 lam (decDiagramRow lam r) := by
  have hex : ∃ r, r < lam.length ∧ shapeRowLen nu r < shapeRowLen lam r := by
    have hfind : ∀ (k : Nat), (∃ r, r < k ∧ shapeRowLen nu r < shapeRowLen lam r) ∨
        (∀ r, r < k → shapeRowLen nu r = shapeRowLen lam r) := by
      intro k
      induction k with
      | zero => exact Or.inr (fun _ hr => by omega)
      | succ k' ih =>
          rcases ih with ⟨r, hr, hl⟩ | h
          · exact Or.inl ⟨r, by omega, hl⟩
          · by_cases hlt' : shapeRowLen nu k' < shapeRowLen lam k'
            · exact Or.inl ⟨k', by omega, hlt'⟩
            · exact Or.inr (fun r hr => by
                by_cases hr' : r < k'
                · exact h r hr'
                · have hreq : r = k' := by omega
                  subst r; have := hsub.2.2 k'; omega)
    rcases hfind lam.length with h | hall
    · exact h
    · have heq : ∀ r, shapeRowLen nu r = shapeRowLen lam r := fun r => by
        by_cases hr : r < lam.length
        · exact hall r hr
        · have hz := (isYoungDiagram_zero_iff hsub.2.1 r).mpr (by omega)
          have hle := hsub.2.2 r; omega
      have := isYoungDiagram_ext hsub.1 hsub.2.1 heq; subst this; omega
  have hmax_aux : ∀ (B : Nat), (∃ r, r < B ∧ shapeRowLen nu r < shapeRowLen lam r) →
      ∃ r, r < B ∧ shapeRowLen nu r < shapeRowLen lam r ∧
        ∀ r', r < r' → r' < B → shapeRowLen nu r' = shapeRowLen lam r' := by
    intro B
    induction B with
    | zero => rintro ⟨_, hr, _⟩; omega
    | succ B' ih =>
        intro hex'
        by_cases htop : shapeRowLen nu B' < shapeRowLen lam B'
        · exact ⟨B', by omega, htop, fun _ _ _ => by omega⟩
        · rcases hex' with ⟨r0, hr0, hl0⟩
          have hex_prev : ∃ r, r < B' ∧ shapeRowLen nu r < shapeRowLen lam r := by
            by_cases hrb : r0 = B'
            · subst r0; exact False.elim (htop hl0)
            · exact ⟨r0, by omega, hl0⟩
          rcases ih hex_prev with ⟨r, hr, hl, hmax⟩
          refine ⟨r, by omega, hl, fun r' h1 h2 => ?_⟩
          by_cases hrb : r' = B'
          · subst r'; have := hsub.2.2 B'; omega
          · exact hmax r' h1 (by omega)
  rcases hmax_aux lam.length hex with ⟨r, hrlt, hlt_r, hmax⟩
  have hpos := isYoungDiagram_pos hsub.2.1 r hrlt
  let c := shapeRowLen lam r - 1
  have hcr : c + 1 = shapeRowLen lam r := by omega
  have hnu_le : shapeRowLen nu r ≤ c := by omega
  have hdown : shapeRowLen lam (r + 1) ≤ c := by
    by_cases hr1 : r + 1 < lam.length
    · have heq := hmax (r + 1) (by omega) hr1
      have hanti := isYoungDiagram_anti_step hsub.1 r; omega
    · have hz := (isYoungDiagram_zero_iff hsub.2.1 (r + 1)).mpr (by omega); omega
  have hdec := shapeRowLen_decDiagramRow_of_oc hsub.2.1 r c hcr hdown
  refine ⟨r, c, hcr, hdown, hnu_le, ⟨hsub.1, hdec.1, fun i => ?_⟩, ⟨⟨hdec.1, hsub.2.1, fun i => ?_⟩, hdec.2.2⟩⟩
  · rw [hdec.2.1 i]; split
    · subst ‹i = r›; exact hnu_le
    · exact hsub.2.2 i
  · rw [hdec.2.1 i]; split
    · subst ‹i = r›; omega
    · exact Nat.le_refl _

theorem lemma3_minor_shapes_impl (k n : Nat) (T : Tableau) (hkn : k < n) (hT : IsSYT n T) :
    ∀ nu : List Nat,
      (∃ U : Tableau, IsKMinor k T U ∧ shape U = nu) ↔
      InDiagramsAfterK k (shape T) nu := by
  induction k generalizing n T with
  | zero =>
      intro nu; constructor
      · rintro ⟨_, hU, rfl⟩; cases hU; exact ⟨⟨hT.1, hT.1, fun _ => Nat.le_refl _⟩, by omega⟩
      · intro hin; exact ⟨T, IsKMinor.zero T, (subdiagram_eq_of_size_eq hin.1 (by have := hin.2; omega)).symm⟩
  | succ k' ih =>
      intro nu
      have hn : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rcases hn with ⟨n', rfl⟩
      have htc := isSYT_totalCells hT
      constructor
      · rintro ⟨U, hU, rfl⟩
        cases hU with
        | succ m hm1 hmn hrest =>
            rw [htc] at hmn
            have hdel := deleteEntry_isSYT_and_shape hT hm1 hmn
            have hih := (ih n' (deleteEntry T m) (by omega) hdel.1 (shape U)).mp ⟨U, hrest, rfl⟩
            refine ⟨⟨hih.1.1, hT.1, fun r => Nat.le_trans (hih.1.2.2 r) (hdel.2.1.2.2 r)⟩, ?_⟩
            have h1 := hih.2; have h2 := hdel.2.2; omega
      · intro hin
        have hlt : diagramSize nu < diagramSize (shape T) := by have := hin.2; omega
        rcases exists_outer_corner_diff hin.1 hlt with ⟨r, c, hcr, hdown, _, hsub_dec, hdec_after⟩
        rcases (entryAt_isSome_iff T r c).mpr (by omega) with ⟨m, hget⟩
        have hb := hT.2.1 r c m hget
        have hfind := findEntry_of_isSYT hT hget
        have hR : entryAt T r (c + 1) = none := (entryAt_none_iff T r (c + 1)).mpr (by omega)
        have hD : entryAt T (r + 1) c = none := (entryAt_none_iff T (r + 1) c).mpr hdown
        have hsh_del : shape (deleteEntry T m) = decDiagramRow (shape T) r := by
          simp only [deleteEntry, hfind, htc, slideLoop, hR, hD, shape_map_entries, shape_removeRowLast]
        have hdel_syt := (deleteEntry_isSYT_and_shape hT hb.1 hb.2).1
        have hin_k' : InDiagramsAfterK k' (shape (deleteEntry T m)) nu := by
          rw [hsh_del]; refine ⟨hsub_dec, ?_⟩; have h1 := hin.2; have h2 := hdec_after.2; omega
        rcases (ih n' (deleteEntry T m) (by omega) hdel_syt nu).mpr hin_k' with ⟨U, hU, hshU⟩
        exact ⟨U, IsKMinor.succ m hb.1 (by omega) hU, hshU⟩

/-! ### 7. Claim L4 (`lemma4_ambiguous_triples_impl`) and Claim L5 (`lemma5_step_and_lifting_impl`) -/

def rectDiagram (r c : Nat) : List Nat := List.replicate (r + 1) (c + 1)

theorem shapeRowLen_rectDiagram (r c i : Nat) :
    shapeRowLen (rectDiagram r c) i = if i ≤ r then c + 1 else 0 := by
  unfold rectDiagram
  induction r generalizing i with
  | zero => cases i <;> simp [shapeRowLen]
  | succ r' ih =>
      cases i with
      | zero => rw [List.replicate_succ]; simp [shapeRowLen]
      | succ i' =>
          rw [List.replicate_succ]; simp only [shapeRowLen]
          rw [ih i']
          by_cases h : i' ≤ r'
          · simp [h, show i' + 1 ≤ r' + 1 by omega]
          · simp [h, show ¬ (i' + 1 ≤ r' + 1) by omega]

theorem isYoungDiagram_rectDiagram (r c : Nat) : IsYoungDiagram (rectDiagram r c) := by
  apply isYoungDiagram_of_anti
  · intro i hi; simp only [rectDiagram, List.length_replicate] at hi
    rw [shapeRowLen_rectDiagram]; simp [show i ≤ r by omega]
  · intro i; rw [shapeRowLen_rectDiagram, shapeRowLen_rectDiagram]; split <;> split <;> omega

theorem diagramSize_rectDiagram (r c : Nat) : diagramSize (rectDiagram r c) = rectSize r c := by
  unfold rectDiagram rectSize
  induction r with
  | zero => simp [diagramSize]
  | succ r' ih =>
      rw [List.replicate_succ]; simp only [diagramSize]
      rw [ih]
      have : (r' + 1 + 1) * (c + 1) = (c + 1) + (r' + 1) * (c + 1) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      omega

theorem addCellToDiagram_props {mu : List Nat} {r c : Nat} (h : IsAddableCell mu r c) :
    IsYoungDiagram (addCellToDiagram mu r) ∧
    (∀ i, shapeRowLen (addCellToDiagram mu r) i = if i = r then c + 1 else shapeRowLen mu i) ∧
    diagramSize (addCellToDiagram mu r) = diagramSize mu + 1 := by
  rcases h with ⟨hyd, hc, hprev⟩
  have hr_le : r ≤ mu.length := by
    by_cases hgt : mu.length < r
    · have hp := hprev (r - 1) (by omega)
      have hz := (isYoungDiagram_zero_iff hyd (r - 1)).mpr (by omega); omega
    · omega
  have hgen : ∀ (mu' : List Nat) (r' c' : Nat),
      IsYoungDiagram mu' → c' = shapeRowLen mu' r' →
      (∀ i, i + 1 = r' → c' < shapeRowLen mu' i) → r' ≤ mu'.length →
      IsYoungDiagram (addCellToDiagram mu' r') ∧
      (∀ i, shapeRowLen (addCellToDiagram mu' r') i = if i = r' then c' + 1 else shapeRowLen mu' i) ∧
      diagramSize (addCellToDiagram mu' r') = diagramSize mu' + 1 := by
    intro mu'
    induction mu' with
    | nil =>
        intro r' c' _ hc' _ hr'
        have hr0 : r' = 0 := by simp at hr'; omega
        subst hr0; simp only [shapeRowLen] at hc'; subst hc'
        refine ⟨by simp [addCellToDiagram, IsYoungDiagram], ?_, by simp [addCellToDiagram, diagramSize]⟩
        intro i; cases i <;> simp [addCellToDiagram, shapeRowLen]
    | cons a rest ih =>
        intro r' c' hyd' hc' hprev' hr'
        cases r' with
        | zero =>
            simp only [shapeRowLen] at hc'; subst c'
            have hyd_new : IsYoungDiagram ((a + 1) :: rest) := by
              cases rest with
              | nil => simp [IsYoungDiagram]
              | cons _ _ => exact ⟨by omega, by have := hyd'.2.1; omega, hyd'.2.2⟩
            refine ⟨hyd_new, ?_, by simp [addCellToDiagram, diagramSize]; omega⟩
            intro i; cases i <;> simp [addCellToDiagram, shapeRowLen]
        | succ r'' =>
            have hrest : IsYoungDiagram rest := by cases rest with | nil => trivial | cons _ _ => exact hyd'.2.2
            have hih := ih r'' c' hrest hc' (fun i hi => hprev' (i + 1) (by omega)) (by simp at hr'; omega)
            have hfirst : shapeRowLen (addCellToDiagram rest r'') 0 ≤ a := by
              rw [hih.2.1 0]; split
              · subst ‹0 = r''›; have hp := hprev' 0 rfl; simp only [shapeRowLen] at hp; omega
              · exact isYoungDiagram_anti_step hyd' 0
            have hyd_new : IsYoungDiagram (a :: addCellToDiagram rest r'') := by
              cases hadd : addCellToDiagram rest r'' with
              | nil => exact isYoungDiagram_pos hyd' 0 (by simp)
              | cons _ _ =>
                  rw [hadd] at hfirst; simp only [shapeRowLen] at hfirst
                  exact ⟨isYoungDiagram_pos hyd' 0 (by simp), hfirst, by rw [← hadd]; exact hih.1⟩
            simp only [addCellToDiagram]
            refine ⟨hyd_new, ?_, by simp [diagramSize]; omega⟩
            intro i; cases i with
            | zero => simp [shapeRowLen]
            | succ i' =>
                simp only [shapeRowLen, hih.2.1 i']
                by_cases h1 : i' = r''
                · subst h1; simp
                · simp [h1]
  exact hgen mu r c hyd hc hprev hr_le

theorem subdiagram_rect_of_addable {mu : List Nat} {r c : Nat} (h : IsAddableCell mu r c) :
    Subdiagram (rectDiagram r c) (addCellToDiagram mu r) := by
  have hp := addCellToDiagram_props h
  refine ⟨isYoungDiagram_rectDiagram r c, hp.1, fun i => ?_⟩
  rw [shapeRowLen_rectDiagram, hp.2.1 i]
  by_cases hir : i ≤ r
  · simp only [hir, ↓reduceIte]
    by_cases heq : i = r
    · simp [heq]
    · simp only [heq, ↓reduceIte]
      have hp1 := h.2.2 (r - 1) (by omega)
      have hanti := isYoungDiagram_anti h.1 (r₁ := i) (r₂ := r - 1) (by omega); omega
  · simp [hir]

theorem exists_intermediate_subdiagram {alpha beta : List Nat}
    (hsub : Subdiagram alpha beta) (d : Nat) (hd : diagramSize alpha + d ≤ diagramSize beta) :
    ∃ nu, Subdiagram alpha nu ∧ Subdiagram nu beta ∧ diagramSize nu + d = diagramSize beta := by
  induction d generalizing beta with
  | zero => exact ⟨beta, hsub, ⟨hsub.2.1, hsub.2.1, fun _ => Nat.le_refl _⟩, by omega⟩
  | succ d' ih =>
      rcases exists_outer_corner_diff hsub (by omega) with ⟨r, _, _, _, _, hsub_dec, hdec_after⟩
      rcases ih hsub_dec (by have := hdec_after.2; omega) with ⟨nu, h1, h2, hsz⟩
      refine ⟨nu, h1, ⟨h2.1, hsub.2.1, fun i => Nat.le_trans (h2.2.2 i) (hdec_after.1.2.2 i)⟩, ?_⟩
      have := hdec_after.2; omega

theorem diagramSize_ge_prefix_sum (mu : List Nat) (r : Nat) (f : Nat → Nat)
    (hle : ∀ i, i ≤ r → f i ≤ shapeRowLen mu i) :
    sumRange 0 (r + 1) f ≤ diagramSize mu := by
  induction r generalizing mu f with
  | zero =>
      simp only [sumRange, Nat.add_zero]
      exact Nat.le_trans (hle 0 (Nat.le_refl _)) (diagramSize_ge_row mu 0)
  | succ r' ih =>
      cases mu with
      | nil =>
          have h0 : ∀ i, i ≤ r' + 1 → f i = 0 := fun i hi => by
            have := hle i hi; simp [shapeRowLen] at this; omega
          rw [sumRange_congr_basic 0 (r' + 1 + 1) f (fun _ => 0) (fun i _ h2 => h0 i (by omega)),
              sumRange_const_basic]
          simp
      | cons a rest =>
          rw [sumRange, diagramSize]
          have h0 := hle 0 (Nat.zero_le _); simp only [shapeRowLen] at h0
          have hshift : ∀ s c (g : Nat → Nat),
              sumRange (s + 1) c g = sumRange s c (fun i => g (i + 1)) := by
            intro s c g; induction c generalizing s with
            | zero => rfl | succ _ ihk => simp [sumRange, ihk]
          rw [hshift 0 (r' + 1) f]
          have htail := ih rest (fun i => f (i + 1)) (fun i hi => hle (i + 1) (by omega))
          omega

theorem lemma4_ambiguous_triples_impl (k n : Nat) (mu : List Nat) (r₁ c₁ r₂ c₂ : Nat)
    (hk : 1 ≤ k) (hkn : k < n) (hsz : diagramSize mu + 1 = n)
    (h1 : IsAddableCell mu r₁ c₁) (h2 : IsAddableCell mu r₂ c₂)
    (hne : r₁ ≠ r₂ ∨ c₁ ≠ c₂) :
    (IsAmbiguousTriple k n mu r₁ c₁ r₂ c₂ ↔
      n < rectSize r₁ c₁ + k ∧ n < rectSize r₂ c₂ + k) ∧
    (IsAmbiguousTriple k n mu r₁ c₁ r₂ c₂ → n + 1 ≤ k * k + 2 * k) := by
  let _ := hk; let _ := hkn
  have hrne : r₁ ≠ r₂ := fun heq => by
    subst heq; have := h1.2.1; have := h2.2.1; cases hne with | inl h => exact h rfl | inr h => omega
  have hcrit : IsAmbiguousTriple k n mu r₁ c₁ r₂ c₂ ↔
      n < rectSize r₁ c₁ + k ∧ n < rectSize r₂ c₂ + k := by
    have hdir : ∀ (ra ca rb cb : Nat),
        IsAddableCell mu ra ca → IsAddableCell mu rb cb → ra ≠ rb →
        ((∀ nu, InDiagramsAfterK k (addCellToDiagram mu ra) nu →
                InDiagramsAfterK k (addCellToDiagram mu rb) nu) ↔
         n < rectSize ra ca + k) := by
      intro ra ca rb cb ha hb hrab
      have hpa := addCellToDiagram_props ha; have hpb := addCellToDiagram_props hb
      constructor
      · intro hsub_all
        by_cases hle : rectSize ra ca + k ≤ n
        · rcases exists_intermediate_subdiagram (subdiagram_rect_of_addable ha) k
            (by rw [diagramSize_rectDiagram, hpa.2.2]; omega) with ⟨nu, hrect_nu, hnu_a, hnu_sz⟩
          have hin_b := hsub_all nu ⟨hnu_a, hnu_sz⟩
          have h1_le := hrect_nu.2.2 ra; rw [shapeRowLen_rectDiagram] at h1_le
          simp only [Nat.le_refl, ↓reduceIte] at h1_le
          have h2_le := hin_b.1.2.2 ra
          simp only [hpb.2.1 ra, hrab, ↓reduceIte, ← ha.2.1] at h2_le
          omega
        · omega
      · intro hlt nu hin_a
        refine ⟨⟨hin_a.1.1, hpb.1, fun i => ?_⟩, by rw [hpb.2.2, ← hpa.2.2]; exact hin_a.2⟩
        rw [hpb.2.1 i]
        by_cases hi_b : i = rb
        · subst i
          have hle := hin_a.1.2.2 rb
          simp only [hpa.2.1 rb, Ne.symm hrab, ↓reduceIte, ← hb.2.1] at hle
          simp only [↓reduceIte]; omega
        · simp only [hi_b, ↓reduceIte]
          by_cases hi_a : i = ra
          · subst i
            have hle_a := hin_a.1.2.2 ra; simp only [hpa.2.1 ra, ↓reduceIte] at hle_a
            by_cases hbig : ca + 1 ≤ shapeRowLen nu ra
            · have hrect_nu : Subdiagram (rectDiagram ra ca) nu :=
                ⟨isYoungDiagram_rectDiagram ra ca, hin_a.1.1, fun j => by
                  rw [shapeRowLen_rectDiagram]; split
                  · have hanti := isYoungDiagram_anti hin_a.1.1 (r₁ := j) (r₂ := ra) (by omega); omega
                  · exact Nat.zero_le _⟩
              have hsz_le := diagramSize_le_of_subdiagram hrect_nu.2.2
              rw [diagramSize_rectDiagram] at hsz_le
              have hsz_nu := hin_a.2; rw [hpa.2.2] at hsz_nu; omega
            · rw [← ha.2.1]; omega
          · have hle := hin_a.1.2.2 i; simp only [hpa.2.1 i, hi_a, ↓reduceIte] at hle; exact hle
    constructor
    · intro hamb
      exact ⟨(hdir r₁ c₁ r₂ c₂ h1 h2 hrne).mp (fun nu h => (hamb.2.2.2.2 nu).mp h),
             (hdir r₂ c₂ r₁ c₁ h2 h1 (Ne.symm hrne)).mp (fun nu h => (hamb.2.2.2.2 nu).mpr h)⟩
    · rintro ⟨hf, hb⟩
      exact ⟨hsz, h1, h2, hne, fun nu => ⟨(hdir r₁ c₁ r₂ c₂ h1 h2 hrne).mpr hf nu,
                                          (hdir r₂ c₂ r₁ c₁ h2 h1 (Ne.symm hrne)).mpr hb nu⟩⟩
  refine ⟨hcrit, fun hamb => ?_⟩
  have hrects := hcrit.mp hamb
  have hbound : ∀ (ra ca rb cb : Nat),
      IsAddableCell mu ra ca → IsAddableCell mu rb cb →
      ra < rb → n < rectSize ra ca + k → n < rectSize rb cb + k →
      n + 1 ≤ k * k + 2 * k := by
    intro ra ca rb cb ha hb hlt hra hrb
    have hcb_lt_ca : cb < ca := by
      have hp := hb.2.2 (rb - 1) (by omega)
      have hanti := isYoungDiagram_anti ha.1 (r₁ := ra) (r₂ := rb - 1) (by omega)
      rw [ha.2.1]; omega
    let a := ra + 1; let b := cb + 1; let x := rb - ra; let y := ca - cb
    have hx1 : 1 ≤ x := by omega
    have hy1 : 1 ≤ y := by omega
    have hrectA : rectSize ra ca = a * b + a * y := by
      unfold rectSize
      have h1 : ca + 1 = b + y := by omega
      rw [h1, Nat.mul_add]
    have hrectB : rectSize rb cb = a * b + x * b := by
      unfold rectSize
      have h1 : rb + 1 = a + x := by omega
      rw [h1, Nat.add_mul]
    have hunion : a * b + a * y + x * b ≤ n + 1 := by
      let f : Nat → Nat := fun i =>
        if i < ra then ca + 1 else if i = ra then ca else if i < rb then cb + 1 else cb
      have hle_f : ∀ i, i ≤ rb → f i ≤ shapeRowLen mu i := by
        intro i hi; dsimp only [f]
        by_cases h1i : i < ra
        · simp only [h1i, ↓reduceIte]
          have hp := ha.2.2 (ra - 1) (by omega)
          have hanti := isYoungDiagram_anti ha.1 (r₁ := i) (r₂ := ra - 1) (by omega); omega
        · simp only [h1i, ↓reduceIte]
          by_cases h2i : i = ra
          · subst i; simp [ha.2.1]
          · simp only [h2i, ↓reduceIte]
            by_cases h3i : i < rb
            · simp only [h3i, ↓reduceIte]
              have hp := hb.2.2 (rb - 1) (by omega)
              have hanti := isYoungDiagram_anti hb.1 (r₁ := i) (r₂ := rb - 1) (by omega); omega
            · simp only [h3i, ↓reduceIte]
              have hirb : i = rb := by omega
              subst i; rw [hb.2.1]; exact Nat.le_refl _
      have hsum_le := diagramSize_ge_prefix_sum mu rb f hle_f
      have hsplit : ∀ s m p (g : Nat → Nat),
          sumRange s (m + p) g = sumRange s m g + sumRange (s + m) p g := by
        intro s m p g
        induction m generalizing s with
        | zero => simp [sumRange]
        | succ m' ihm =>
            have hmp : m' + 1 + p = (m' + p) + 1 := by omega
            rw [hmp, sumRange, sumRange, ihm (s + 1)]
            have hsm : s + 1 + m' = s + (m' + 1) := by omega
            rw [hsm]; omega
      have hsum_val : sumRange 0 (rb + 1) f + 2 = a * b + a * y + x * b := by
        have hrb_eq : rb + 1 = ra + 1 + (x - 1) + 1 := by omega
        rw [hrb_eq, hsplit 0 (ra + 1 + (x - 1)) 1 f, hsplit 0 (ra + 1) (x - 1) f, hsplit 0 ra 1 f]
        have h1s : sumRange 0 ra f = ra * (ca + 1) := by
          rw [sumRange_congr_basic 0 ra f (fun _ => ca + 1) (fun i _ h2 => by
            dsimp only [f]; simp [show i < ra by omega])]
          exact sumRange_const_basic 0 ra (ca + 1)
        have h2s : sumRange (0 + ra) 1 f = ca := by
          simp only [Nat.zero_add, sumRange, Nat.add_zero, f]; simp [show ¬ (ra < ra) by omega]
        have h3s : sumRange (0 + (ra + 1)) (x - 1) f = (x - 1) * (cb + 1) := by
          rw [sumRange_congr_basic (0 + (ra + 1)) (x - 1) f (fun _ => cb + 1) (fun i _ _ => by
            dsimp only [f]; simp [show ¬ (i < ra) by omega, show i ≠ ra by omega, show i < rb by omega])]
          exact sumRange_const_basic _ (x - 1) (cb + 1)
        have h4s : sumRange (0 + (ra + 1 + (x - 1))) 1 f = cb := by
          have heq : 0 + (ra + 1 + (x - 1)) = rb := by omega
          rw [heq]; simp only [sumRange, Nat.add_zero, f]
          simp [show ¬ (rb < ra) by omega, show rb ≠ ra by omega, show ¬ (rb < rb) by omega]
        rw [h1s, h2s, h3s, h4s]
        have hmul1 : ra * (ca + 1) + ca + 1 = a * b + a * y := by
          have h1 : ca + 1 = b + y := by omega
          have h2 : a * (b + y) = ra * (b + y) + (b + y) := by
            dsimp only [a]; rw [Nat.add_mul, Nat.one_mul]
          rw [Nat.mul_add] at h2; rw [h1]; omega
        have hmul2 : (x - 1) * (cb + 1) + cb + 1 = x * b := by
          have hx_eq : x = (x - 1) + 1 := by omega
          conv => rhs; rw [hx_eq, Nat.add_mul, Nat.one_mul]
          dsimp only [b]; omega
        omega
      omega
    have hxb : x * b ≤ k := by rw [hrectA] at hra; omega
    have hay : a * y ≤ k := by rw [hrectB] at hrb; omega
    have hb_le : b ≤ k := by have := Nat.mul_le_mul_right b hx1; omega
    have ha_le : a ≤ k := by have := Nat.mul_le_mul_left a hy1; omega
    have hab_le : a * b ≤ k * k := Nat.mul_le_mul ha_le hb_le
    rw [hrectA] at hra; omega
  cases Nat.lt_or_gt_of_ne hrne with
  | inl hlt => exact hbound r₁ c₁ r₂ c₂ h1 h2 hlt hrects.1 hrects.2
  | inr hgt => exact hbound r₂ c₂ r₁ c₁ h2 h1 hgt hrects.2 hrects.1

theorem shape_addCellToRow (S : Tableau) (r v : Nat) (hr : r ≤ S.length) :
    shape (addCellToRow S r v) = addCellToDiagram (shape S) r := by
  induction S generalizing r with
  | nil =>
      have hr0 : r = 0 := by simp at hr; omega
      subst hr0; rfl
  | cons _ _ ih =>
      cases r with
      | zero => simp [addCellToRow, addCellToDiagram, shape]
      | succ r' =>
          simp only [addCellToRow, addCellToDiagram, shape, List.map_cons]
          congr 1; exact ih r' (by simp at hr; omega)

theorem entryAt_addCellToRow {S : Tableau} {r c v : Nat}
    (hadd : IsAddableCell (shape S) r c) (i j : Nat) :
    entryAt (addCellToRow S r v) i j =
      if i = r ∧ j = c then some v else entryAt S i j := by
  have hr_le : r ≤ S.length := by
    by_cases hgt : S.length < r
    · have hp := hadd.2.2 (r - 1) (by omega)
      have hz := (isYoungDiagram_zero_iff hadd.1 (r - 1)).mpr (by simp [shape]; omega); omega
    · omega
  have hc_eq := hadd.2.1
  induction S generalizing r i with
  | nil =>
      have hr0 : r = 0 := by simp at hr_le; omega
      subst hr0; simp only [shape, List.map_nil, shapeRowLen] at hc_eq; subst hc_eq
      cases i with
      | zero => cases j <;> simp [addCellToRow, entryAt, listGetOpt]
      | succ _ => simp [addCellToRow, entryAt, listGetOpt]
  | cons row rows ih =>
      cases r with
      | zero =>
          simp only [shape, List.map_cons, shapeRowLen] at hc_eq
          cases i with
          | zero =>
              simp only [addCellToRow, entryAt, listGetOpt]
              by_cases hj : j = c
              · subst j; simp only [true_and, ↓reduceIte]
                simpa [hc_eq, listGetOpt] using listGetOpt_append_right row [v] 0
              · simp only [hj, and_false, ↓reduceIte]
                by_cases hlt : j < row.length
                · exact listGetOpt_append_left row [v] j hlt
                · rw [(listGetOpt_none_iff (row ++ [v]) j).mpr (by simp; omega),
                      (listGetOpt_none_iff row j).mpr (by omega)]
          | succ _ => simp [addCellToRow, entryAt, listGetOpt]
      | succ r' =>
          cases i with
          | zero => simp [addCellToRow, entryAt, listGetOpt]
          | succ i' =>
              have hrest : IsAddableCell (shape rows) r' c :=
                ⟨by cases rows with | nil => trivial | cons _ _ => exact hadd.1.2.2,
                 hadd.2.1, fun k hk => hadd.2.2 (k + 1) (by omega)⟩
              simp only [addCellToRow, entryAt, listGetOpt]
              have hih := ih (r := r') hrest i' (by simp at hr_le; omega) hadd.2.1
              simp only [entryAt] at hih; rw [hih]
              by_cases h1 : i' = r'
              · subst i'; simp
              · simp [h1]

theorem eq_addCellToRow_removeMax {n' r c : Nat} {T : Tableau}
    (hT : IsSYT (n' + 1) T) (hmax : entryAt T r c = some (n' + 1)) :
    IsAddableCell (shape (removeMax (n' + 1) T)) r c ∧
    T = addCellToRow (removeMax (n' + 1) T) r (n' + 1) := by
  have hT0 := removeMax_isSYT hT
  have hRmax : entryAt T r (c + 1) = none := by
    cases h : entryAt T r (c + 1) with
    | none => rfl
    | some e => have := hT.2.2.2.1 r c (n' + 1) e hmax h; have := hT.2.1 r (c + 1) e h; omega
  have hDmax : entryAt T (r + 1) c = none := by
    cases h : entryAt T (r + 1) c with
    | none => rfl
    | some e => have := hT.2.2.2.2 r c (n' + 1) e hmax h; have := hT.2.1 (r + 1) c e h; omega
  have hr : c + 1 = shapeRowLen (shape T) r := by
    have h1 := (entryAt_none_iff T r (c + 1)).mp hRmax; have h2 := entryAt_lt_shapeRowLen hmax; omega
  have hdown : shapeRowLen (shape T) (r + 1) ≤ c := (entryAt_none_iff T (r + 1) c).mp hDmax
  have hrm := removeMax_eq_removeRowLast hT hmax
  have hdec := shapeRowLen_decDiagramRow_of_oc hT.1 r c hr hdown
  have hadd : IsAddableCell (shape (removeMax (n' + 1) T)) r c := by
    rw [hrm, shape_removeRowLast]
    refine ⟨hdec.1, by rw [hdec.2.1 r]; simp, fun r' hr' => ?_⟩
    rw [hdec.2.1 r']; simp only [show r' ≠ r by omega, ↓reduceIte]
    have hanti := isYoungDiagram_anti hT.1 (r₁ := r') (r₂ := r) (by omega); omega
  refine ⟨hadd, ?_⟩
  have hr_le : r ≤ (removeMax (n' + 1) T).length := by
    by_cases hgt : (removeMax (n' + 1) T).length < r
    · have hp := hadd.2.2 (r - 1) (by omega)
      have hz := (isYoungDiagram_zero_iff hT0.1 (r - 1)).mpr (by simp [shape]; omega); omega
    · omega
  apply tableau_ext_of_entryAt hT.1 (by rw [shape_addCellToRow _ r (n' + 1) hr_le]; exact (addCellToDiagram_props hadd).1)
  intro i j
  rw [entryAt_addCellToRow hadd i j, hrm, entryAt_removeRowLast_of_oc hT.1 r c hr hdown i j]
  by_cases h1 : i = r ∧ j = c
  · rcases h1 with ⟨hi, hj⟩; subst i; subst j; simp [hmax]
  · simp [h1]

theorem lemma5_step_and_lifting_impl :
    (∀ k n' T T', 1 ≤ k → k + 1 ≤ n' → IsSYT (n' + 1) T → IsSYT (n' + 1) T' →
      T ≠ T' → EqualMinorSets k T T' →
      EqualMinorSets k (removeMax (n' + 1) T) (removeMax (n' + 1) T') ∧
      (removeMax (n' + 1) T ≠ removeMax (n' + 1) T' ∨
        ∃ r₁ c₁ r₂ c₂,
          removeMax (n' + 1) T = removeMax (n' + 1) T' ∧
          entryAt T r₁ c₁ = some (n' + 1) ∧
          entryAt T' r₂ c₂ = some (n' + 1) ∧
          IsAmbiguousTriple k (n' + 1) (shape (removeMax (n' + 1) T)) r₁ c₁ r₂ c₂)) ∧
    (∀ k n₀, 1 ≤ k → k * k + 2 * k ≤ n₀ + 1 → InjectiveMinorSet k n₀ →
      ∀ n, n₀ ≤ n → InjectiveMinorSet k n) ∧
    (∀ k n', 1 ≤ k → k + 1 ≤ n' → InjectiveMinorSet k n' →
      (∀ mu r₁ c₁ r₂ c₂ S,
        IsAmbiguousTriple k (n' + 1) mu r₁ c₁ r₂ c₂ →
        IsSYT n' S → shape S = mu →
        ¬ EqualMinorSets k (addCellToRow S r₁ (n' + 1)) (addCellToRow S r₂ (n' + 1))) →
      InjectiveMinorSet k (n' + 1)) := by
  have hpart1 : ∀ k n' T T', 1 ≤ k → k + 1 ≤ n' → IsSYT (n' + 1) T → IsSYT (n' + 1) T' →
      T ≠ T' → EqualMinorSets k T T' →
      EqualMinorSets k (removeMax (n' + 1) T) (removeMax (n' + 1) T') ∧
      (removeMax (n' + 1) T ≠ removeMax (n' + 1) T' ∨
        ∃ r₁ c₁ r₂ c₂,
          removeMax (n' + 1) T = removeMax (n' + 1) T' ∧
          entryAt T r₁ c₁ = some (n' + 1) ∧
          entryAt T' r₂ c₂ = some (n' + 1) ∧
          IsAmbiguousTriple k (n' + 1) (shape (removeMax (n' + 1) T)) r₁ c₁ r₂ c₂) := by
    intro k n' T T' hk hkn hT hT' hne heq
    have hrm_eq := lemma1_largest_entry_impl.2.2.2 k (n' + 1) T T' hk (by omega) hT hT' heq
    refine ⟨hrm_eq, ?_⟩
    by_cases hS : removeMax (n' + 1) T = removeMax (n' + 1) T'
    · right
      rcases hT.2.2.1 (n' + 1) (by omega) (Nat.le_refl _) with ⟨r₁, c₁, hmax1, _⟩
      rcases hT'.2.2.1 (n' + 1) (by omega) (Nat.le_refl _) with ⟨r₂, c₂, hmax2, _⟩
      have ha1 := eq_addCellToRow_removeMax hT hmax1
      have ha2 := eq_addCellToRow_removeMax hT' hmax2; rw [← hS] at ha2
      have hcell_ne : r₁ ≠ r₂ ∨ c₁ ≠ c₂ := by
        by_cases hr : r₁ = r₂
        · subst hr; exact False.elim (hne (by rw [ha1.2, ha2.2]))
        · exact Or.inl hr
      have hS_syt := removeMax_isSYT hT
      have hsz : diagramSize (shape (removeMax (n' + 1) T)) + 1 = n' + 1 := by
        have := isSYT_totalCells hS_syt; simp only [totalCells] at this; omega
      have hrl1 : r₁ ≤ (removeMax (n' + 1) T).length := by
        by_cases hgt : (removeMax (n' + 1) T).length < r₁
        · have hp := ha1.1.2.2 (r₁ - 1) (by omega)
          have hz := (isYoungDiagram_zero_iff hS_syt.1 (r₁ - 1)).mpr (by simp [shape]; omega); omega
        · omega
      have hrl2 : r₂ ≤ (removeMax (n' + 1) T).length := by
        by_cases hgt : (removeMax (n' + 1) T).length < r₂
        · have hp := ha2.1.2.2 (r₂ - 1) (by omega)
          have hz := (isYoungDiagram_zero_iff hS_syt.1 (r₂ - 1)).mpr (by simp [shape]; omega); omega
        · omega
      have hsh1 : shape T = addCellToDiagram (shape (removeMax (n' + 1) T)) r₁ := by
        conv => lhs; rw [ha1.2]
        exact shape_addCellToRow _ r₁ (n' + 1) hrl1
      have hsh2 : shape T' = addCellToDiagram (shape (removeMax (n' + 1) T)) r₂ := by
        conv => lhs; rw [ha2.2]
        exact shape_addCellToRow _ r₂ (n' + 1) hrl2
      refine ⟨r₁, c₁, r₂, c₂, hS, hmax1, hmax2, hsz, ha1.1, ha2.1, hcell_ne, fun nu => ?_⟩
      rw [← hsh1, ← hsh2, ← lemma3_minor_shapes_impl k (n' + 1) T (by omega) hT nu,
          ← lemma3_minor_shapes_impl k (n' + 1) T' (by omega) hT' nu]
      exact ⟨fun ⟨U, hU, hs⟩ => ⟨U, (heq U).mp hU, hs⟩, fun ⟨U, hU, hs⟩ => ⟨U, (heq U).mpr hU, hs⟩⟩
    · exact Or.inl hS
  refine ⟨hpart1, ?_, ?_⟩
  · intro k n₀ hk hbound hinj n hn
    have hstep : ∀ d, InjectiveMinorSet k (n₀ + d) := by
      intro d; induction d with
      | zero => simpa using hinj
      | succ d' ih =>
          intro T T' hT hT' heq
          by_cases hTT' : T = T'
          · exact hTT'
          · have hkn : k + 1 ≤ n₀ + d' := by have := Nat.mul_le_mul hk hk; omega
            have hdich := hpart1 k (n₀ + d') T T' hk hkn hT hT' hTT' heq
            rcases hdich.2 with hrm_ne | ⟨r₁, c₁, r₂, c₂, _, _, _, hamb⟩
            · exact False.elim (hrm_ne (ih _ _ (removeMax_isSYT hT) (removeMax_isSYT hT') hdich.1))
            · have hub := (lemma4_ambiguous_triples_impl k (n₀ + d' + 1) _ r₁ c₁ r₂ c₂
                hk (by omega) hamb.1 hamb.2.1 hamb.2.2.1 hamb.2.2.2.1).2 hamb
              omega
    rw [show n = n₀ + (n - n₀) by omega]; exact hstep (n - n₀)
  · intro k n' hk hkn hinj hsep T T' hT hT' heq
    by_cases hTT' : T = T'
    · exact hTT'
    · have hdich := hpart1 k n' T T' hk hkn hT hT' hTT' heq
      rcases hdich.2 with hrm_ne | ⟨r₁, c₁, r₂, c₂, hS, hmax1, hmax2, hamb⟩
      · exact False.elim (hrm_ne (hinj _ _ (removeMax_isSYT hT) (removeMax_isSYT hT') hdich.1))
      · have h1 := (eq_addCellToRow_removeMax hT hmax1).2
        have h2 := (eq_addCellToRow_removeMax hT' hmax2).2; rw [← hS] at h2
        have hnot := hsep (shape (removeMax (n' + 1) T)) r₁ c₁ r₂ c₂ (removeMax (n' + 1) T)
          hamb (removeMax_isSYT hT) rfl
        rw [← h1, ← h2] at hnot; exact False.elim (hnot heq)

end SytHookConjectureRefutation
