/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.Defs

/-!
# Hook Tableaux, Binary `s`-Decks, Refutation of Conjecture 7.2 (arXiv:2307.13161v1), and No Additive Bound

Proves unconditionally in pure core Lean 4 (zero Mathlib, zero `sorry`, zero `native_decide`):
* `lemma8_hook_minor_multiset` (Lemma 8: for nonempty surviving words `u`, `k! F_x(u)` sequence count,
  `F_x(u)` subset count, and `F_x(u) = cnt_x(u) + cnt_x(Ru) + cnt_x(Cu)`);
* `lemma9_padding` (Lemma 9: right-padding invariance of `F_w`);
* `lemma10_kdeck_hook_bridge` (Lemma 10: `F_w(u) = cnt_{zw}(Ru) + cnt_{zw}(Cu)` for every nonempty `u`
  and the binary `s`-deck to hook-minor multiset bridge);
* `theorem5_refute_conjecture_7_2` (Theorem 5: concrete 12-entry pair at `k = 8` and
  refutation of Erickson et al. (arXiv:2307.13161v1) Conjecture 7.2 for every `k ≥ 8`);
* `theorem6_no_additive_multiset_bound` (Theorem 6 + Corollary: Thue–Morse words prove
  no additive bound `n ≥ k + c`, plus sharper `s = 5` (`k ≥ 11`) and OEIS A335892
  `s = 6` (`k ≥ 24`) witnesses).
-/

@[expose] public section

namespace SytHookConjectureRefutation

/-! ### Part A: Structural characterization of `hookTableau` and `IsSYT` -/

/-- Entries in row `0` after `1` produced from a hook word starting at label `next`. -/
def hookRowEntries (next : Nat) : List HookDir → List Nat
  | [] => []
  | HookDir.R :: ws => next :: hookRowEntries (next + 1) ws
  | HookDir.C :: ws => hookRowEntries (next + 1) ws

/-- Entries in column `0` below `1` produced from a hook word starting at label `next`. -/
def hookColEntries (next : Nat) : List HookDir → List Nat
  | [] => []
  | HookDir.R :: ws => hookColEntries (next + 1) ws
  | HookDir.C :: ws => next :: hookColEntries (next + 1) ws

theorem hookTableauAux_eq (next : Nat) (row0 : List Nat) (cols : List (List Nat))
    (w : List HookDir) :
    hookTableauAux next row0 cols w =
      (row0 ++ hookRowEntries next w) :: (cols ++ (hookColEntries next w).map (fun x => [x])) := by
  induction w generalizing next row0 cols with
  | nil => simp [hookTableauAux, hookRowEntries, hookColEntries]
  | cons a ws ih =>
      cases a
      · simp [hookTableauAux, hookRowEntries, hookColEntries, ih, List.append_assoc]
      · simp [hookTableauAux, hookRowEntries, hookColEntries, ih, List.append_assoc]

theorem hookTableau_eq (w : List HookDir) :
    hookTableau w = (1 :: hookRowEntries 2 w) :: (hookColEntries 2 w).map (fun x => [x]) := by
  simpa [hookTableau] using hookTableauAux_eq 2 [1] [] w

theorem hookRowEntries_length_add_hookColEntries_length (next : Nat) (w : List HookDir) :
    (hookRowEntries next w).length + (hookColEntries next w).length = w.length := by
  induction w generalizing next with
  | nil => simp [hookRowEntries, hookColEntries]
  | cons a ws ih =>
      cases a <;> simp [hookRowEntries, hookColEntries] <;> have := ih (next + 1) <;> omega

theorem diagramSize_map_singleton (xs : List Nat) :
    diagramSize ((xs.map (fun x => [x])).map List.length) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, List.length_cons, List.length_nil, diagramSize, ih]
      omega

theorem hookTableau_totalCells (w : List HookDir) :
    totalCells (hookTableau w) = w.length + 1 := by
  rw [totalCells, shape, hookTableau_eq]
  simp only [List.map_cons, List.length_cons, diagramSize]
  rw [diagramSize_map_singleton]
  have h := hookRowEntries_length_add_hookColEntries_length 2 w
  omega

theorem listGetOpt_eq_none_of_ge {α : Type} (xs : List α) (i : Nat) (h : xs.length ≤ i) :
    listGetOpt xs i = none := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
      cases i with
      | zero => simp at h
      | succ i =>
          simp only [List.length_cons] at h
          exact ih i (by omega)

theorem listGetOpt_map {α β : Type} (f : α → β) (xs : List α) (i : Nat) :
    listGetOpt (xs.map f) i = (listGetOpt xs i).map f := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih i

theorem listGetOpt_mem {α : Type} {xs : List α} {i : Nat} {a : α}
    (h : listGetOpt xs i = some a) : a ∈ xs := by
  induction xs generalizing i with
  | nil => cases h
  | cons x xs ih =>
      cases i with
      | zero =>
          simp [listGetOpt] at h
          subst h; exact List.Mem.head _
      | succ i =>
          exact List.Mem.tail _ (ih h)

theorem listGetOpt_length_lt {α : Type} {xs : List α} {i : Nat} {a : α}
    (h : listGetOpt xs i = some a) : i < xs.length := by
  induction xs generalizing i with
  | nil => cases h
  | cons x xs ih =>
      cases i with
      | zero => simp
      | succ i =>
          have := ih h
          simp; omega

theorem listGetOpt_some_of_lt {α : Type} (xs : List α) (i : Nat) (h : i < xs.length) :
    ∃ a, listGetOpt xs i = some a := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
      cases i with
      | zero => exact ⟨x, rfl⟩
      | succ i => exact ih i (by simp at h; omega)

theorem mem_hookRowEntries_bounds {next : Nat} {w : List HookDir} {e : Nat}
    (h : e ∈ hookRowEntries next w) : next ≤ e ∧ e < next + w.length := by
  induction w generalizing next with
  | nil => simp [hookRowEntries] at h
  | cons a ws ih =>
      cases a
      · simp [hookRowEntries] at h
        rcases h with rfl | h
        · simp
        · have := ih h; simp; omega
      · simp [hookRowEntries] at h
        have := ih h; simp; omega

theorem mem_hookColEntries_bounds {next : Nat} {w : List HookDir} {e : Nat}
    (h : e ∈ hookColEntries next w) : next ≤ e ∧ e < next + w.length := by
  induction w generalizing next with
  | nil => simp [hookColEntries] at h
  | cons a ws ih =>
      cases a
      · simp [hookColEntries] at h
        have := ih h; simp; omega
      · simp [hookColEntries] at h
        rcases h with rfl | h
        · simp
        · have := ih h; simp; omega

theorem hookRowEntries_strict_inc {next : Nat} {w : List HookDir} {i : Nat} {e₁ e₂ : Nat}
    (h1 : listGetOpt (hookRowEntries next w) i = some e₁)
    (h2 : listGetOpt (hookRowEntries next w) (i + 1) = some e₂) : e₁ < e₂ := by
  induction w generalizing next i with
  | nil => cases h1
  | cons a ws ih =>
      cases a
      · simp only [hookRowEntries] at h1 h2
        cases i with
        | zero =>
            simp [listGetOpt] at h1
            subst h1
            have hm := mem_hookRowEntries_bounds (listGetOpt_mem h2)
            omega
        | succ i => exact ih h1 h2
      · simp only [hookRowEntries] at h1 h2
        exact ih h1 h2

theorem hookColEntries_strict_inc {next : Nat} {w : List HookDir} {i : Nat} {e₁ e₂ : Nat}
    (h1 : listGetOpt (hookColEntries next w) i = some e₁)
    (h2 : listGetOpt (hookColEntries next w) (i + 1) = some e₂) : e₁ < e₂ := by
  induction w generalizing next i with
  | nil => cases h1
  | cons a ws ih =>
      cases a
      · simp only [hookColEntries] at h1 h2
        exact ih h1 h2
      · simp only [hookColEntries] at h1 h2
        cases i with
        | zero =>
            simp [listGetOpt] at h1
            subst h1
            have hm := mem_hookColEntries_bounds (listGetOpt_mem h2)
            omega
        | succ i => exact ih h1 h2

theorem listGetOpt_strict_inc_inj {xs : List Nat}
    (hinc : ∀ i e₁ e₂, listGetOpt xs i = some e₁ → listGetOpt xs (i + 1) = some e₂ → e₁ < e₂) :
    ∀ i j e₁ e₂, i < j → listGetOpt xs i = some e₁ → listGetOpt xs j = some e₂ → e₁ < e₂ := by
  intro i j e₁ e₂ hij h1 h2
  induction xs generalizing i j e₁ e₂ with
  | nil => cases h1
  | cons x xs ih =>
      cases i with
      | zero =>
          cases j with
          | zero => omega
          | succ j =>
              simp [listGetOpt] at h1
              subst h1
              cases j with
              | zero => exact hinc 0 x e₂ rfl h2
              | succ j =>
                  cases xs with
                  | nil => cases h2
                  | cons y ys =>
                      have h01 : x < y := hinc 0 x y rfl rfl
                      have hy2 : y < e₂ :=
                        ih (fun k a b ha hb => hinc (k + 1) a b ha hb) 0 (j + 1) y e₂ (by omega) rfl h2
                      omega
      | succ i =>
          cases j with
          | zero => omega
          | succ j =>
              exact ih (fun k a b ha hb => hinc (k + 1) a b ha hb) i j e₁ e₂ (by omega) h1 h2

theorem hookEntries_disjoint {next : Nat} {w : List HookDir} {e : Nat}
    (hr : e ∈ hookRowEntries next w) (hc : e ∈ hookColEntries next w) : False := by
  induction w generalizing next with
  | nil => simp [hookRowEntries] at hr
  | cons a ws ih =>
      cases a
      · simp [hookRowEntries, hookColEntries] at hr hc
        rcases hr with rfl | hr
        · have := mem_hookColEntries_bounds hc; omega
        · exact ih hr hc
      · simp [hookRowEntries, hookColEntries] at hr hc
        rcases hc with rfl | hc
        · have := mem_hookRowEntries_bounds hr; omega
        · exact ih hr hc

theorem hookEntries_cover (next : Nat) (w : List HookDir) (m : Nat)
    (hm1 : next ≤ m) (hm2 : m < next + w.length) :
    (∃ c, listGetOpt (hookRowEntries next w) c = some m) ∨
    (∃ r, listGetOpt (hookColEntries next w) r = some m) := by
  induction w generalizing next with
  | nil => simp at hm2; omega
  | cons a ws ih =>
      cases a
      · by_cases hEq : m = next
        · subst hEq; exact Or.inl ⟨0, rfl⟩
        · rcases ih (next + 1) (by omega) (by simp at hm2; omega) with ⟨c, hc⟩ | ⟨r, hr⟩
          · exact Or.inl ⟨c + 1, hc⟩
          · exact Or.inr ⟨r, hr⟩
      · by_cases hEq : m = next
        · subst hEq; exact Or.inr ⟨0, rfl⟩
        · rcases ih (next + 1) (by omega) (by simp at hm2; omega) with ⟨c, hc⟩ | ⟨r, hr⟩
          · exact Or.inl ⟨c, hc⟩
          · exact Or.inr ⟨r + 1, hr⟩

theorem isYoungDiagram_hookShape (a : Nat) (ha : 1 ≤ a) (k : Nat) :
    IsYoungDiagram (a :: List.replicate k 1) := by
  cases k with
  | zero => exact ha
  | succ k =>
      refine ⟨ha, ha, ?_⟩
      induction k with
      | zero => exact Nat.le_refl 1
      | succ k ih => exact ⟨Nat.le_refl 1, Nat.le_refl 1, ih⟩

theorem map_length_map_singleton (xs : List Nat) :
    (xs.map (fun x => [x])).map List.length = List.replicate xs.length 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.replicate_succ, ih]

theorem hookTableau_isSYT (w : List HookDir) :
    IsSYT (w.length + 1) (hookTableau w) := by
  rw [hookTableau_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [shape, List.map_cons, List.length_cons, map_length_map_singleton]
    exact isYoungDiagram_hookShape _ (by omega) _
  · intro r c e h
    cases r with
    | zero =>
        cases c with
        | zero => simp [entryAt, listGetOpt] at h; omega
        | succ c =>
            simp [entryAt, listGetOpt] at h
            have hb := mem_hookRowEntries_bounds (listGetOpt_mem h)
            omega
    | succ r =>
        cases c with
        | zero =>
            simp [entryAt, listGetOpt, listGetOpt_map] at h
            cases hg : listGetOpt (hookColEntries 2 w) r with
            | none => simp [hg] at h
            | some v =>
                simp [hg, listGetOpt] at h
                subst h
                have hb := mem_hookColEntries_bounds (listGetOpt_mem hg)
                omega
        | succ c =>
            simp [entryAt, listGetOpt, listGetOpt_map] at h
            cases hg : listGetOpt (hookColEntries 2 w) r with
            | none => simp [hg] at h
            | some v => simp [hg, listGetOpt] at h
  · intro m hm1 hmn
    have huniq : ∀ r₁ c₁ r₂ c₂,
        entryAt ((1 :: hookRowEntries 2 w) :: (hookColEntries 2 w).map (fun x => [x])) r₁ c₁ = some m →
        entryAt ((1 :: hookRowEntries 2 w) :: (hookColEntries 2 w).map (fun x => [x])) r₂ c₂ = some m →
        r₁ = r₂ ∧ c₁ = c₂ := by
      intro r₁ c₁ r₂ c₂ h1 h2
      have hchar : ∀ r c,
          entryAt ((1 :: hookRowEntries 2 w) :: (hookColEntries 2 w).map (fun x => [x])) r c = some m →
          (r = 0 ∧ c = 0 ∧ m = 1) ∨
          (r = 0 ∧ ∃ c', c = c' + 1 ∧ listGetOpt (hookRowEntries 2 w) c' = some m) ∨
          (c = 0 ∧ ∃ r', r = r' + 1 ∧ listGetOpt (hookColEntries 2 w) r' = some m) := by
        intro r c h
        cases r with
        | zero =>
            cases c with
            | zero => simp [entryAt, listGetOpt] at h; exact Or.inl ⟨rfl, rfl, h.symm⟩
            | succ c' => simp [entryAt, listGetOpt] at h; exact Or.inr (Or.inl ⟨rfl, c', rfl, h⟩)
        | succ r' =>
            cases c with
            | zero =>
                simp [entryAt, listGetOpt, listGetOpt_map] at h
                cases hg : listGetOpt (hookColEntries 2 w) r' with
                | none => simp [hg] at h
                | some v =>
                    simp [hg, listGetOpt] at h; subst h
                    exact Or.inr (Or.inr ⟨rfl, r', rfl, hg⟩)
            | succ c' =>
                simp [entryAt, listGetOpt, listGetOpt_map] at h
                cases hg : listGetOpt (hookColEntries 2 w) r' with
                | none => simp [hg] at h
                | some v => simp [hg, listGetOpt] at h
      rcases hchar r₁ c₁ h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, c₁', rfl, h1r⟩ | ⟨rfl, r₁', rfl, h1c⟩ <;>
      rcases hchar r₂ c₂ h2 with ⟨rfl, rfl, hmeq⟩ | ⟨rfl, c₂', rfl, h2r⟩ | ⟨rfl, r₂', rfl, h2c⟩
      · exact ⟨rfl, rfl⟩
      · have := mem_hookRowEntries_bounds (listGetOpt_mem h2r); omega
      · have := mem_hookColEntries_bounds (listGetOpt_mem h2c); omega
      · have := mem_hookRowEntries_bounds (listGetOpt_mem h1r); omega
      · refine ⟨rfl, congrArg Nat.succ ?_⟩
        by_cases heq : c₁' = c₂'
        · exact heq
        · cases Nat.lt_or_gt_of_ne heq with
          | inl hlt =>
              have := listGetOpt_strict_inc_inj (fun i a b => hookRowEntries_strict_inc) c₁' c₂' m m hlt h1r h2r
              omega
          | inr hgt =>
              have := listGetOpt_strict_inc_inj (fun i a b => hookRowEntries_strict_inc) c₂' c₁' m m hgt h2r h1r
              omega
      · exact False.elim (hookEntries_disjoint (listGetOpt_mem h1r) (listGetOpt_mem h2c))
      · have := mem_hookColEntries_bounds (listGetOpt_mem h1c); omega
      · exact False.elim (hookEntries_disjoint (listGetOpt_mem h2r) (listGetOpt_mem h1c))
      · refine ⟨congrArg Nat.succ ?_, rfl⟩
        by_cases heq : r₁' = r₂'
        · exact heq
        · cases Nat.lt_or_gt_of_ne heq with
          | inl hlt =>
              have := listGetOpt_strict_inc_inj (fun i a b => hookColEntries_strict_inc) r₁' r₂' m m hlt h1c h2c
              omega
          | inr hgt =>
              have := listGetOpt_strict_inc_inj (fun i a b => hookColEntries_strict_inc) r₂' r₁' m m hgt h2c h1c
              omega
    by_cases hm : m = 1
    · subst hm
      exact ⟨0, 0, rfl, fun r' c' h' => (huniq r' c' 0 0 h' rfl)⟩
    · rcases hookEntries_cover 2 w m (by omega) (by omega) with ⟨c, hc⟩ | ⟨r, hr⟩
      · have h0 : entryAt ((1 :: hookRowEntries 2 w) :: (hookColEntries 2 w).map (fun x => [x])) 0 (c + 1) = some m := by
          simp [entryAt, listGetOpt, hc]
        exact ⟨0, c + 1, h0, fun r' c' h' => huniq r' c' 0 (c + 1) h' h0⟩
      · have h0 : entryAt ((1 :: hookRowEntries 2 w) :: (hookColEntries 2 w).map (fun x => [x])) (r + 1) 0 = some m := by
          simp [entryAt, listGetOpt, listGetOpt_map, hr]
        exact ⟨r + 1, 0, h0, fun r' c' h' => huniq r' c' (r + 1) 0 h' h0⟩
  · intro r c e₁ e₂ h1 h2
    cases r with
    | zero =>
        cases c with
        | zero =>
            simp [entryAt, listGetOpt] at h1 h2
            subst h1
            have := mem_hookRowEntries_bounds (listGetOpt_mem h2); omega
        | succ c =>
            simp [entryAt, listGetOpt] at h1 h2
            exact hookRowEntries_strict_inc h1 h2
    | succ r =>
        simp [entryAt, listGetOpt, listGetOpt_map] at h2
        cases hg : listGetOpt (hookColEntries 2 w) r with
        | none => simp [hg] at h2
        | some v => simp [hg, listGetOpt] at h2
  · intro r c e₁ e₂ h1 h2
    cases c with
    | zero =>
        cases r with
        | zero =>
            simp [entryAt, listGetOpt, listGetOpt_map] at h1 h2
            subst h1
            cases hg : listGetOpt (hookColEntries 2 w) 0 with
            | none => simp [hg] at h2
            | some v =>
                simp [hg, listGetOpt] at h2; subst h2
                have := mem_hookColEntries_bounds (listGetOpt_mem hg); omega
        | succ r =>
            simp [entryAt, listGetOpt, listGetOpt_map] at h1 h2
            cases hg1 : listGetOpt (hookColEntries 2 w) r with
            | none => simp [hg1] at h1
            | some v1 =>
                cases hg2 : listGetOpt (hookColEntries 2 w) (r + 1) with
                | none => simp [hg2] at h2
                | some v2 =>
                    simp [hg1, listGetOpt] at h1; subst h1
                    simp [hg2, listGetOpt] at h2; subst h2
                    exact hookColEntries_strict_inc hg1 hg2
    | succ c =>
        simp [entryAt, listGetOpt, listGetOpt_map] at h2
        cases hg : listGetOpt (hookColEntries 2 w) r with
        | none => simp [hg] at h2
        | some v => simp [hg, listGetOpt] at h2

theorem hookRowEntries_injective {next : Nat} {w w' : List HookDir}
    (hlen : w.length = w'.length)
    (hrow : hookRowEntries next w = hookRowEntries next w') : w = w' := by
  induction w generalizing next w' with
  | nil =>
      cases w' with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons a ws ih =>
      cases w' with
      | nil => simp at hlen
      | cons b ws' =>
          cases a <;> cases b
          · simp [hookRowEntries] at hrow
            exact congrArg (HookDir.R :: ·) (ih (by simp at hlen; exact hlen) hrow)
          · simp [hookRowEntries] at hrow
            have hmem : next ∈ hookRowEntries (next + 1) ws' := by rw [← hrow]; exact List.Mem.head _
            have := mem_hookRowEntries_bounds hmem; omega
          · simp [hookRowEntries] at hrow
            have hmem : next ∈ hookRowEntries (next + 1) ws := by rw [hrow]; exact List.Mem.head _
            have := mem_hookRowEntries_bounds hmem; omega
          · simp [hookRowEntries] at hrow
            exact congrArg (HookDir.C :: ·) (ih (by simp at hlen; exact hlen) hrow)

theorem hookTableau_injective {w w' : List HookDir}
    (h : hookTableau w = hookTableau w') : w = w' := by
  have hlen : w.length = w'.length := by
    have h1 := hookTableau_totalCells w
    have h2 := hookTableau_totalCells w'
    rw [h] at h1; omega
  rw [hookTableau_eq, hookTableau_eq] at h
  simp only [List.cons.injEq] at h
  exact hookRowEntries_injective hlen h.1.2

/-! ### Part B: Exact 1-deletion on hook tableaux -/

theorem listSet_length {α : Type} (xs : List α) (i : Nat) (v : α) :
    (listSet xs i v).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ i => simp [listSet, ih]

theorem eraseAt_last {α : Type} (xs : List α) (c : Nat) (h : c + 1 = xs.length) :
    eraseAt xs c = listDropLast xs := by
  induction xs generalizing c with
  | nil => simp at h
  | cons x xs ih =>
      cases xs with
      | nil =>
          have : c = 0 := by simp at h; omega
          subst this; rfl
      | cons y ys =>
          cases c with
          | zero => simp at h
          | succ c =>
              simp only [eraseAt, listDropLast]
              exact congrArg (x :: ·) (ih c (by simp only [List.length_cons] at h ⊢; omega))

theorem eraseAt_listSet_succ {α : Type} (xs : List α) (c : Nat) (v : α)
    (h : listGetOpt xs (c + 1) = some v) :
    eraseAt (listSet xs c v) (c + 1) = eraseAt xs c := by
  induction xs generalizing c with
  | nil => cases h
  | cons x xs ih =>
      cases c with
      | zero =>
          cases xs with
          | nil => cases h
          | cons y ys =>
              simp [listGetOpt] at h
              subst h
              rfl
      | succ c =>
          simp only [listSet, eraseAt]
          exact congrArg (x :: ·) (ih c h)

theorem listDropLast_nonempty {α : Type} (xs : List α) (h : 2 ≤ xs.length) :
    (listDropLast xs).isEmpty = false := by
  cases xs with
  | nil => simp at h
  | cons x xs =>
      cases xs with
      | nil => simp at h
      | cons y ys => rfl

theorem entryAt_hook_row_ge1 (row0 : List Nat) (cols : List Nat) (r c : Nat) (hc : 1 ≤ c) :
    entryAt (row0 :: cols.map (fun x => [x])) (r + 1) c = none := by
  simp only [entryAt, listGetOpt, listGetOpt_map]
  cases listGetOpt cols r with
  | none => rfl
  | some v =>
      cases c with
      | zero => omega
      | succ c => rfl

theorem slideLoop_row0_tail (fuel : Nat) (row0 : List Nat) (cols : List Nat) (c : Nat)
    (hc : 1 ≤ c) (hclt : c < row0.length) (hfuel : row0.length ≤ c + fuel + 1) :
    slideLoop fuel (row0 :: cols.map (fun x => [x])) 0 c =
      eraseAt row0 c :: cols.map (fun x => [x]) := by
  induction fuel generalizing row0 c with
  | zero =>
      have hlast : c + 1 = row0.length := by omega
      simp only [slideLoop, removeRowLast]
      rw [listDropLast_nonempty row0 (by omega)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [eraseAt_last row0 c hlast]
  | succ fuel ih =>
      simp only [slideLoop]
      rw [entryAt_hook_row_ge1 row0 cols 0 c hc]
      by_cases hnext : c + 1 < row0.length
      · rcases listGetOpt_some_of_lt row0 (c + 1) hnext with ⟨vR, hvR⟩
        have he : entryAt (row0 :: cols.map (fun x => [x])) 0 (c + 1) = some vR := hvR
        rw [he]
        simp only [setCell]
        rw [ih (listSet row0 c vR) (c + 1) (by omega) (by rw [listSet_length]; omega)
              (by rw [listSet_length]; omega)]
        rw [eraseAt_listSet_succ row0 c vR hvR]
      · have hlast : c + 1 = row0.length := by omega
        have he : entryAt (row0 :: cols.map (fun x => [x])) 0 (c + 1) = none :=
          listGetOpt_eq_none_of_ge row0 (c + 1) (by omega)
        rw [he]
        simp only [removeRowLast]
        rw [listDropLast_nonempty row0 (by omega)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [eraseAt_last row0 c hlast]

theorem setCell_map_singleton (row0 : List Nat) (cols : List Nat) (r' v : Nat) :
    setCell (row0 :: cols.map (fun x => [x])) (r' + 1) 0 v =
      row0 :: (listSet cols r' v).map (fun x => [x]) := by
  simp only [setCell]
  congr 1
  induction cols generalizing r' with
  | nil => rfl
  | cons x xs ih =>
      cases r' with
      | zero => rfl
      | succ r' =>
          simp only [List.map_cons, setCell, listSet]
          exact congrArg ([x] :: ·) (ih r')

theorem removeRowLast_map_singleton_last (row0 : List Nat) (cols : List Nat) (r' : Nat)
    (hlast : r' + 1 = cols.length) :
    removeRowLast (row0 :: cols.map (fun x => [x])) (r' + 1) =
      row0 :: (eraseAt cols r').map (fun x => [x]) := by
  simp only [removeRowLast]
  congr 1
  induction cols generalizing r' with
  | nil => simp at hlast
  | cons x xs ih =>
      cases r' with
      | zero =>
          cases xs with
          | nil => rfl
          | cons _ _ => simp at hlast
      | succ r' =>
          simp only [List.map_cons, removeRowLast, eraseAt]
          exact congrArg ([x] :: ·) (ih r' (by simp at hlast; omega))

theorem slideLoop_col0_tail (fuel : Nat) (row0 : List Nat) (cols : List Nat) (r' : Nat)
    (hrlt : r' < cols.length) (hfuel : cols.length ≤ r' + fuel + 1) :
    slideLoop fuel (row0 :: cols.map (fun x => [x])) (r' + 1) 0 =
      row0 :: (eraseAt cols r').map (fun x => [x]) := by
  induction fuel generalizing cols r' with
  | zero =>
      have hlast : r' + 1 = cols.length := by omega
      exact removeRowLast_map_singleton_last row0 cols r' hlast
  | succ fuel ih =>
      simp only [slideLoop]
      rw [entryAt_hook_row_ge1 row0 cols r' 1 (by omega)]
      by_cases hnext : r' + 1 < cols.length
      · rcases listGetOpt_some_of_lt cols (r' + 1) hnext with ⟨vD, hvD⟩
        have he : entryAt (row0 :: cols.map (fun x => [x])) (r' + 2) 0 = some vD := by
          simp [entryAt, listGetOpt, listGetOpt_map, hvD]
        rw [he]; dsimp only
        rw [setCell_map_singleton]
        rw [ih (listSet cols r' vD) (r' + 1) (by rw [listSet_length]; omega)
              (by rw [listSet_length]; omega)]
        rw [eraseAt_listSet_succ cols r' vD hvD]
      · have hlast : r' + 1 = cols.length := by omega
        have he : entryAt (row0 :: cols.map (fun x => [x])) (r' + 2) 0 = none := by
          simp [entryAt, listGetOpt, listGetOpt_map, listGetOpt_eq_none_of_ge cols (r' + 1) (by omega)]
        rw [he]
        exact removeRowLast_map_singleton_last row0 cols r' hlast

theorem findInRow_none_of_not_mem (m c : Nat) (row : List Nat) (h : m ∉ row) :
    findInRow m c row = none := by
  induction row generalizing c with
  | nil => rfl
  | cons x xs ih =>
      have hx : x ≠ m := fun heq => h (heq ▸ List.Mem.head _)
      have hxs : m ∉ xs := fun hmem => h (List.Mem.tail _ hmem)
      simp [findInRow, hx, ih (c + 1) hxs]

theorem findInRow_of_listGetOpt_unique (m c0 idx : Nat) (row : List Nat)
    (hget : listGetOpt row idx = some m)
    (huniq : ∀ i, listGetOpt row i = some m → i = idx) :
    findInRow m c0 row = some (c0 + idx) := by
  induction row generalizing c0 idx with
  | nil => cases hget
  | cons x xs ih =>
      cases idx with
      | zero =>
          simp [listGetOpt] at hget
          subst hget
          simp [findInRow]
      | succ idx =>
          have hx : x ≠ m := by
            intro heq
            have := huniq 0 (by simp [listGetOpt, heq])
            omega
          simp only [findInRow, hx, ↓reduceIte]
          have hsub := ih (c0 + 1) idx hget (fun i hi => by
            have := huniq (i + 1) hi; omega)
          rw [hsub]; congr 1; omega

theorem findEntryAux_cols (m r0 idx : Nat) (cols : List Nat)
    (hget : listGetOpt cols idx = some m)
    (huniq : ∀ i, listGetOpt cols i = some m → i = idx) :
    findEntryAux m r0 (cols.map (fun x => [x])) = some (r0 + idx, 0) := by
  induction cols generalizing r0 idx with
  | nil => cases hget
  | cons x xs ih =>
      cases idx with
      | zero =>
          simp [listGetOpt] at hget
          subst hget
          simp [findEntryAux, findInRow]
      | succ idx =>
          have hx : x ≠ m := by
            intro heq
            have := huniq 0 (by simp [listGetOpt, heq])
            omega
          simp only [List.map_cons, findEntryAux, findInRow, hx, ↓reduceIte]
          have hsub := ih (r0 + 1) idx hget (fun i hi => by
            have := huniq (i + 1) hi; omega)
          rw [hsub]; congr 1; exact Prod.ext (by omega) rfl

theorem map_decIfGt_hookRowEntries (next m : Nat) (w : List HookDir) (h : m < next) :
    (hookRowEntries next w).map (decIfGt m) =
      match next with
      | 0 => []
      | n + 1 => hookRowEntries n w := by
  cases next with
  | zero => omega
  | succ n =>
      induction w generalizing n with
      | nil => rfl
      | cons a ws ih =>
          cases a
          · simp only [hookRowEntries, List.map_cons]
            have hd : decIfGt m (n + 1) = n := by simp [decIfGt, h]
            rw [hd, ih (n + 1) (by omega)]
          · simp only [hookRowEntries]
            exact ih (n + 1) (by omega)

theorem map_decIfGt_hookColEntries (next m : Nat) (w : List HookDir) (h : m < next) :
    (hookColEntries next w).map (decIfGt m) =
      match next with
      | 0 => []
      | n + 1 => hookColEntries n w := by
  cases next with
  | zero => omega
  | succ n =>
      induction w generalizing n with
      | nil => rfl
      | cons a ws ih =>
          cases a
          · simp only [hookColEntries]
            exact ih (n + 1) (by omega)
          · simp only [hookColEntries, List.map_cons]
            have hd : decIfGt m (n + 1) = n := by simp [decIfGt, h]
            rw [hd, ih (n + 1) (by omega)]

theorem map_map_singleton (f : Nat → Nat) (xs : List Nat) :
    (xs.map (fun x => [x])).map (fun row => row.map f) = (xs.map f).map (fun x => [x]) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem deleteEntry_hookTableau_one (a : HookDir) (ws : List HookDir) :
    deleteEntry (hookTableau (a :: ws)) 1 = hookTableau ws := by
  have htot := hookTableau_totalCells (a :: ws)
  rw [deleteEntry, htot]
  rw [hookTableau_eq (a :: ws)]
  have hfind : findEntry ((1 :: hookRowEntries 2 (a :: ws)) :: (hookColEntries 2 (a :: ws)).map (fun x => [x])) 1 = some (0, 0) := by
    simp [findEntry, findEntryAux, findInRow]
  rw [hfind]
  cases a
  · simp only [hookRowEntries, hookColEntries]
    have hlen : (2 :: hookRowEntries 3 ws).length + (hookColEntries 3 ws).length = ws.length + 1 := by
      have := hookRowEntries_length_add_hookColEntries_length 3 ws
      simp; omega
    have hstep : slideLoop ((HookDir.R :: ws).length + 1)
        ((1 :: 2 :: hookRowEntries 3 ws) :: (hookColEntries 3 ws).map (fun x => [x])) 0 0 =
        (2 :: hookRowEntries 3 ws) :: (hookColEntries 3 ws).map (fun x => [x]) := by
      rw [List.length_cons, slideLoop]
      have hR : entryAt ((1 :: 2 :: hookRowEntries 3 ws) :: (hookColEntries 3 ws).map (fun x => [x])) 0 1 = some 2 := rfl
      rw [hR]
      cases hD : entryAt ((1 :: 2 :: hookRowEntries 3 ws) :: (hookColEntries 3 ws).map (fun x => [x])) 1 0 with
      | none =>
          dsimp only; simp only [setCell, listSet]
          have hsub := slideLoop_row0_tail (ws.length + 1) (2 :: 2 :: hookRowEntries 3 ws)
            (hookColEntries 3 ws) 1 (by omega) (by simp) (by simp at hlen ⊢; omega)
          simpa [eraseAt] using hsub
      | some vD =>
          have hvD : 3 ≤ vD := by
            simp [entryAt, listGetOpt, listGetOpt_map] at hD
            cases hg : listGetOpt (hookColEntries 3 ws) 0 with
            | none => simp [hg] at hD
            | some x =>
                simp [hg, listGetOpt] at hD; subst hD
                exact (mem_hookColEntries_bounds (listGetOpt_mem hg)).1
          have hlt : 2 < vD := by omega
          dsimp only; simp only [hlt, ↓reduceIte, setCell, listSet]
          have hsub := slideLoop_row0_tail (ws.length + 1) (2 :: 2 :: hookRowEntries 3 ws)
            (hookColEntries 3 ws) 1 (by omega) (by simp) (by simp at hlen ⊢; omega)
          simpa [eraseAt] using hsub
    rw [hstep]
    simp only [List.map_cons, map_map_singleton, hookTableau_eq]
    have hrow := map_decIfGt_hookRowEntries 3 1 ws (by omega)
    have hcol := map_decIfGt_hookColEntries 3 1 ws (by omega)
    simp only at hrow hcol
    rw [hrow, hcol]
    rfl
  · simp only [hookRowEntries, hookColEntries]
    have hlen : (hookRowEntries 3 ws).length + (hookColEntries 3 ws).length = ws.length :=
      hookRowEntries_length_add_hookColEntries_length 3 ws
    have hstep : slideLoop ((HookDir.C :: ws).length + 1)
        ((1 :: hookRowEntries 3 ws) :: (2 :: hookColEntries 3 ws).map (fun x => [x])) 0 0 =
        (2 :: hookRowEntries 3 ws) :: (hookColEntries 3 ws).map (fun x => [x]) := by
      rw [List.length_cons, slideLoop]
      have hD : entryAt ((1 :: hookRowEntries 3 ws) :: (2 :: hookColEntries 3 ws).map (fun x => [x])) 1 0 = some 2 := rfl
      rw [hD]
      cases hR : entryAt ((1 :: hookRowEntries 3 ws) :: (2 :: hookColEntries 3 ws).map (fun x => [x])) 0 1 with
      | none =>
          dsimp only; simp only [setCell, listSet]
          have hsub := slideLoop_col0_tail (ws.length + 1) (2 :: hookRowEntries 3 ws)
            (2 :: hookColEntries 3 ws) 0 (by simp) (by simp; omega)
          simpa [eraseAt] using hsub
      | some vR =>
          have hvR : 3 ≤ vR := by
            simp [entryAt, listGetOpt] at hR
            exact (mem_hookRowEntries_bounds (listGetOpt_mem hR)).1
          have hnotlt : ¬ vR < 2 := by omega
          dsimp only; simp only [hnotlt, ↓reduceIte, setCell, listSet]
          have hsub := slideLoop_col0_tail (ws.length + 1) (2 :: hookRowEntries 3 ws)
            (2 :: hookColEntries 3 ws) 0 (by simp) (by simp; omega)
          simpa [eraseAt] using hsub
    rw [hstep]
    simp only [List.map_cons, map_map_singleton, hookTableau_eq]
    have hrow := map_decIfGt_hookRowEntries 3 1 ws (by omega)
    have hcol := map_decIfGt_hookColEntries 3 1 ws (by omega)
    simp only at hrow hcol
    rw [hrow, hcol]
    rfl

theorem hookRowEntries_erase_at (next idx : Nat) (w : List HookDir) (hidx : idx < w.length) :
    (match listGetOpt w idx with
     | some HookDir.R =>
         ∃ c, listGetOpt (hookRowEntries next w) c = some (next + idx) ∧
           (eraseAt (hookRowEntries next w) c).map (decIfGt (next + idx)) =
             hookRowEntries next (eraseAt w idx) ∧
           (hookColEntries next w).map (decIfGt (next + idx)) =
             hookColEntries next (eraseAt w idx)
     | some HookDir.C =>
         ∃ r, listGetOpt (hookColEntries next w) r = some (next + idx) ∧
           (hookRowEntries next w).map (decIfGt (next + idx)) =
             hookRowEntries next (eraseAt w idx) ∧
           (eraseAt (hookColEntries next w) r).map (decIfGt (next + idx)) =
             hookColEntries next (eraseAt w idx)
     | none => False) := by
  induction w generalizing next idx with
  | nil => simp at hidx
  | cons a ws ih =>
      cases idx with
      | zero =>
          cases a
          · refine ⟨0, rfl, ?_, ?_⟩
            · simp only [Nat.add_zero, hookRowEntries, eraseAt]
              have h := map_decIfGt_hookRowEntries (next + 1) next ws (by omega)
              simpa using h
            · simp only [Nat.add_zero, hookColEntries, eraseAt]
              have h := map_decIfGt_hookColEntries (next + 1) next ws (by omega)
              simpa using h
          · refine ⟨0, rfl, ?_, ?_⟩
            · simp only [Nat.add_zero, hookRowEntries, eraseAt]
              have h := map_decIfGt_hookRowEntries (next + 1) next ws (by omega)
              simpa using h
            · simp only [Nat.add_zero, hookColEntries, eraseAt]
              have h := map_decIfGt_hookColEntries (next + 1) next ws (by omega)
              simpa using h
      | succ idx =>
          have hsub := ih (next + 1) idx (by simp at hidx; omega)
          have heq : next + (idx + 1) = (next + 1) + idx := by omega
          have hdec_next : decIfGt (next + (idx + 1)) next = next := by
            cases next with
            | zero => rfl
            | succ n =>
                have : ¬ (n + 1 + (idx + 1) < n + 1) := by omega
                simp [decIfGt, this]
          rw [heq]
          simp only [listGetOpt]
          cases hg : listGetOpt ws idx with
          | none => simp [hg] at hsub
          | some d =>
              rw [hg] at hsub
              cases d
              · rcases hsub with ⟨c, hget, hrow, hcol⟩
                cases a
                · refine ⟨c + 1, hget, ?_, hcol⟩
                  simp only [hookRowEntries, eraseAt, List.map_cons]
                  rw [← heq, hdec_next, heq, hrow]
                · refine ⟨c, hget, hrow, ?_⟩
                  simp only [hookColEntries, eraseAt, List.map_cons]
                  rw [← heq, hdec_next, heq, hcol]
              · rcases hsub with ⟨r, hget, hrow, hcol⟩
                cases a
                · refine ⟨r, hget, ?_, hcol⟩
                  simp only [hookRowEntries, eraseAt, List.map_cons]
                  rw [← heq, hdec_next, heq, hrow]
                · refine ⟨r + 1, hget, hrow, ?_⟩
                  simp only [hookColEntries, eraseAt, List.map_cons]
                  rw [← heq, hdec_next, heq, hcol]

theorem deleteEntry_hookTableau_ge2 (w : List HookDir) (idx : Nat) (hidx : idx < w.length) :
    deleteEntry (hookTableau w) (idx + 2) = hookTableau (eraseAt w idx) := by
  have htot := hookTableau_totalCells w
  have hlen := hookRowEntries_length_add_hookColEntries_length 2 w
  have hinfo := hookRowEntries_erase_at 2 idx w hidx
  have h2eq : 2 + idx = idx + 2 := by omega
  have hdec1 : decIfGt (idx + 2) 1 = 1 := by
    have : ¬ (idx + 2 < 1) := by omega
    simp [decIfGt, this]
  rw [deleteEntry, htot, hookTableau_eq w]
  cases hg : listGetOpt w idx with
  | none => simp [hg] at hinfo
  | some d =>
      rw [hg] at hinfo
      cases d
      · rcases hinfo with ⟨c, hget, hrow, hcol⟩
        rw [h2eq] at hget hrow hcol
        have hfind : findEntry ((1 :: hookRowEntries 2 w) :: (hookColEntries 2 w).map (fun x => [x])) (idx + 2) = some (0, c + 1) := by
          simp only [findEntry, findEntryAux]
          have hu : ∀ i, listGetOpt (1 :: hookRowEntries 2 w) i = some (idx + 2) → i = c + 1 := by
            intro i hi
            cases i with
            | zero => simp [listGetOpt] at hi
            | succ i =>
                congr 1
                by_cases hne : i = c
                · exact hne
                · cases Nat.lt_or_gt_of_ne hne with
                  | inl hlt =>
                      have := listGetOpt_strict_inc_inj (fun k a b => hookRowEntries_strict_inc) i c (idx + 2) (idx + 2) hlt hi hget
                      omega
                  | inr hgt =>
                      have := listGetOpt_strict_inc_inj (fun k a b => hookRowEntries_strict_inc) c i (idx + 2) (idx + 2) hgt hget hi
                      omega
          have hfr := findInRow_of_listGetOpt_unique (idx + 2) 0 (c + 1) (1 :: hookRowEntries 2 w) hget hu
          simp [hfr]
        rw [hfind]; dsimp only
        have hclt : c < (hookRowEntries 2 w).length := listGetOpt_length_lt hget
        have hslide := slideLoop_row0_tail (w.length + 1) (1 :: hookRowEntries 2 w) (hookColEntries 2 w)
          (c + 1) (by omega) (by simp; omega) (by simp; omega)
        rw [hslide]
        simp only [eraseAt, List.map_cons, map_map_singleton, hookTableau_eq]
        rw [hdec1, hrow, hcol]
      · rcases hinfo with ⟨r, hget, hrow, hcol⟩
        rw [h2eq] at hget hrow hcol
        have hnotrow : idx + 2 ∉ (1 :: hookRowEntries 2 w) := by
          intro hmem
          rcases List.mem_cons.mp hmem with h1 | hmr
          · omega
          · exact hookEntries_disjoint hmr (listGetOpt_mem hget)
        have hfind : findEntry ((1 :: hookRowEntries 2 w) :: (hookColEntries 2 w).map (fun x => [x])) (idx + 2) = some (r + 1, 0) := by
          simp only [findEntry, findEntryAux]
          rw [findInRow_none_of_not_mem (idx + 2) 0 (1 :: hookRowEntries 2 w) hnotrow]
          have hu : ∀ i, listGetOpt (hookColEntries 2 w) i = some (idx + 2) → i = r := by
            intro i hi
            by_cases hne : i = r
            · exact hne
            · cases Nat.lt_or_gt_of_ne hne with
              | inl hlt =>
                  have := listGetOpt_strict_inc_inj (fun k a b => hookColEntries_strict_inc) i r (idx + 2) (idx + 2) hlt hi hget
                  omega
              | inr hgt =>
                  have := listGetOpt_strict_inc_inj (fun k a b => hookColEntries_strict_inc) r i (idx + 2) (idx + 2) hgt hget hi
                  omega
          have hfc := findEntryAux_cols (idx + 2) 1 r (hookColEntries 2 w) hget hu
          dsimp only
          rw [hfc]; congr 1; exact Prod.ext (by omega) rfl
        rw [hfind]; dsimp only
        have hrlt : r < (hookColEntries 2 w).length := listGetOpt_length_lt hget
        have hslide := slideLoop_col0_tail (w.length + 1) (1 :: hookRowEntries 2 w) (hookColEntries 2 w)
          r hrlt (by omega)
        rw [hslide]
        simp only [List.map_cons, map_map_singleton, hookTableau_eq]
        rw [hdec1, hrow, hcol]

theorem eraseAt_length {α : Type} (xs : List α) (i : Nat) (h : i < xs.length) :
    (eraseAt xs i).length + 1 = xs.length := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
      cases i with
      | zero => simp [eraseAt]
      | succ i =>
          have := ih i (by simp at h; omega)
          simp [eraseAt]; omega

theorem isKMinor_hook_is_hook (k : Nat) (x : List HookDir) (hkx : k ≤ x.length)
    (U : Tableau) (h : IsKMinor k (hookTableau x) U) :
    ∃ u : List HookDir, u.length + k = x.length ∧ U = hookTableau u := by
  induction k generalizing x with
  | zero =>
      cases h
      exact ⟨x, by omega, rfl⟩
  | succ k ih =>
      cases h with
      | succ m hm1 hmn hrest =>
          rw [hookTableau_totalCells] at hmn
          cases x with
          | nil => simp at hkx
          | cons a ws =>
              by_cases hm : m = 1
              · subst hm
                rw [deleteEntry_hookTableau_one] at hrest
                rcases ih ws (by simp at hkx; omega) hrest with ⟨u, hlen, rfl⟩
                exact ⟨u, by simp; omega, rfl⟩
              · have hm2 : 2 ≤ m := by omega
                obtain ⟨idx, rfl⟩ : ∃ idx, m = idx + 2 := ⟨m - 2, by omega⟩
                have hidx : idx < (a :: ws).length := by simp at hmn ⊢; omega
                rw [deleteEntry_hookTableau_ge2 (a :: ws) idx hidx] at hrest
                have helen := eraseAt_length (a :: ws) idx hidx
                rcases ih (eraseAt (a :: ws) idx) (by omega) hrest with ⟨u, hlen, rfl⟩
                exact ⟨u, by omega, rfl⟩

/-! ### Part C: Subsequence counting, `weightedFirstSum`, Lemma 10(a), and Lemma 8 -/

theorem weightedFirstSumAux_shift (pos d : Nat) (x u : List HookDir) :
    weightedFirstSumAux (pos + d) x u =
      weightedFirstSumAux pos x u + d * (match u with | [] => 0 | _ :: _ => subseqCount x u) := by
  cases u with
  | nil =>
      induction x generalizing pos with
      | nil => rfl
      | cons _ _ _ => simp [weightedFirstSumAux]
  | cons b vs =>
      induction x generalizing pos with
      | nil => simp [weightedFirstSumAux, subseqCount]
      | cons a xs ih =>
          simp only [weightedFirstSumAux, subseqCount]
          have hstep : pos + d + 1 = (pos + 1) + d := by omega
          rw [hstep, ih (pos + 1)]
          by_cases hab : a = b
          · simp only [hab, ↓reduceIte]
            rw [Nat.add_mul, Nat.mul_add]
            omega
          · simp only [hab, ↓reduceIte, Nat.add_zero]

theorem subseqCount_cons_R_add_C (a : HookDir) (xs u : List HookDir) :
    subseqCount (a :: xs) (HookDir.R :: u) + subseqCount (a :: xs) (HookDir.C :: u) =
      subseqCount xs u + subseqCount xs (HookDir.R :: u) + subseqCount xs (HookDir.C :: u) := by
  cases a <;> simp [subseqCount] <;> omega

theorem weightedFirstSum_eq_cnt_sum (x u : List HookDir) (hu : 1 ≤ u.length) :
    weightedFirstSum x u =
      subseqCount x u + subseqCount x (HookDir.R :: u) + subseqCount x (HookDir.C :: u) := by
  cases u with
  | nil => simp at hu
  | cons b vs =>
      induction x with
      | nil => simp [weightedFirstSum, weightedFirstSumAux, subseqCount]
      | cons a xs ih =>
          simp only [weightedFirstSum, weightedFirstSumAux]
          rw [weightedFirstSumAux_shift 1 1 xs (b :: vs)]
          simp only [Nat.one_mul]
          change weightedFirstSum xs (b :: vs) + subseqCount xs (b :: vs) +
            (if a = b then subseqCount xs vs else 0) = _
          rw [ih]
          have hrc := subseqCount_cons_R_add_C a xs (b :: vs)
          simp only [subseqCount] at hrc ⊢
          omega

theorem lemma10_identity (z : HookDir) (w u : List HookDir) (hu : 1 ≤ u.length) :
    weightedFirstSum w u =
      subseqCount (z :: w) (HookDir.R :: u) + subseqCount (z :: w) (HookDir.C :: u) := by
  rw [weightedFirstSum_eq_cnt_sum w u hu, subseqCount_cons_R_add_C z w u]

theorem sumRange_succ (start count : Nat) (f : Nat → Nat) :
    sumRange start (count + 1) f = f start + sumRange (start + 1) count f := rfl

theorem sumRange_add (start count : Nat) (f g : Nat → Nat) :
    sumRange start count (fun i => f i + g i) =
      sumRange start count f + sumRange start count g := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
      simp only [sumRange, ih]
      omega

theorem sumRange_mul_left (c start count : Nat) (f : Nat → Nat) :
    sumRange start count (fun i => c * f i) = c * sumRange start count f := by
  induction count generalizing start with
  | zero => simp [sumRange]
  | succ count ih =>
      simp only [sumRange, ih, Nat.mul_add]

theorem sumRange_congr (start count : Nat) (f g : Nat → Nat)
    (h : ∀ i, start ≤ i → i < start + count → f i = g i) :
    sumRange start count f = sumRange start count g := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
      simp only [sumRange]
      rw [h start (by omega) (by omega)]
      rw [ih (start + 1) (fun i hi1 hi2 => h i (by omega) (by omega))]

theorem sumRange_shift (start d count : Nat) (f : Nat → Nat) :
    sumRange (start + d) count f = sumRange start count (fun i => f (i + d)) := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
      simp only [sumRange]
      have h1 : start + d + 1 = (start + 1) + d := by omega
      rw [h1, ih (start + 1)]

theorem sumRange_const (start count c : Nat) :
    sumRange start count (fun _ => c) = count * c := by
  induction count generalizing start with
  | zero => simp [sumRange]
  | succ count ih =>
      simp only [sumRange, ih, Nat.succ_mul]
      omega

theorem sumRange_eraseAt_subseqCount (x v : List HookDir) (d : Nat) (h : v.length + d = x.length) :
    sumRange 0 x.length (fun i => subseqCount (eraseAt x i) v) = d * subseqCount x v := by
  induction x generalizing v d with
  | nil =>
      simp only [List.length_nil] at h
      have hd : d = 0 := by omega
      subst hd; simp [sumRange]
  | cons a xs ih =>
      simp only [List.length_cons, sumRange, eraseAt]
      rw [sumRange_shift 0 1 xs.length]
      have hshift : sumRange 0 xs.length (fun i => subseqCount (eraseAt (a :: xs) (i + 1)) v) =
          sumRange 0 xs.length (fun i => subseqCount (a :: eraseAt xs i) v) := by
        apply sumRange_congr
        intro i _ _; rfl
      rw [hshift]
      cases v with
      | nil =>
          simp only [subseqCount, List.length_nil, List.length_cons] at h ⊢
          rw [sumRange_const]
          omega
      | cons b vs =>
          simp only [subseqCount]
          rw [sumRange_add]
          by_cases hd0 : d = 0
          · subst hd0
            simp only [List.length_cons, Nat.add_zero] at h
            have hzero_len : ∀ y u : List HookDir, y.length < u.length → subseqCount y u = 0 := by
              intro y
              induction y with
              | nil => intro u hu; cases u with | nil => simp at hu | cons _ _ => rfl
              | cons c cs ihc =>
                  intro u hu
                  cases u with
                  | nil => simp at hu
                  | cons u0 us =>
                      simp only [subseqCount]
                      have h1 := ihc (u0 :: us) (by simp at hu ⊢; omega)
                      have h2 := ihc us (by simp at hu ⊢; omega)
                      simp [h1, h2]
            have hzero1 : subseqCount xs (b :: vs) = 0 := hzero_len xs (b :: vs) (by simp; omega)
            have hzero2 : sumRange 0 xs.length (fun i => subseqCount (eraseAt xs i) (b :: vs)) = 0 := by
              rw [sumRange_congr 0 xs.length _ (fun _ => 0)]
              · rw [sumRange_const]; simp
              · intro i _ hi
                have hel := eraseAt_length xs i (by omega)
                exact hzero_len _ _ (by simp at h ⊢; omega)
            have hzero3 : sumRange 0 xs.length (fun i => if a = b then subseqCount (eraseAt xs i) vs else 0) = 0 := by
              by_cases hab : a = b
              · simp only [hab, ↓reduceIte]
                have := ih vs 0 (by simp at h ⊢; omega)
                simpa using this
              · simp only [hab, ↓reduceIte, sumRange_const, Nat.mul_zero]
            rw [hzero1, hzero2, hzero3]
            simp
          · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
            have h1 := ih (b :: vs) d' (by simp at h ⊢; omega)
            rw [h1]
            by_cases hab : a = b
            · simp only [hab, ↓reduceIte]
              have h2 := ih vs (d' + 1) (by simp at h ⊢; omega)
              rw [h2]
              rw [Nat.mul_add, Nat.succ_mul, Nat.succ_mul]
              omega
            · simp only [hab, ↓reduceIte, sumRange_const, Nat.mul_zero, Nat.add_zero]
              rw [Nat.succ_mul]
              omega

theorem minorCount_hook (k : Nat) (x u : List HookDir)
    (hu : 1 ≤ u.length) (hlen : u.length + k = x.length) :
    minorCount k (hookTableau x) (hookTableau u) = natFact k * weightedFirstSum x u := by
  induction k generalizing x with
  | zero =>
      simp only [Nat.add_zero] at hlen
      simp only [minorCount, natFact, Nat.one_mul]
      have hcnt_eq : ∀ a b : List HookDir, a.length = b.length →
          subseqCount a b = if a = b then 1 else 0 := by
        intro a
        induction a with
        | nil =>
            intro b hb
            cases b with
            | nil => rfl
            | cons _ _ => simp at hb
        | cons c cs ihc =>
            intro b hb
            cases b with
            | nil => simp at hb
            | cons d ds =>
                have hgt : subseqCount cs (d :: ds) = 0 := by
                  have hzl : ∀ y v : List HookDir, y.length < v.length → subseqCount y v = 0 := by
                    intro y
                    induction y with
                    | nil => intro v hv; cases v with | nil => simp at hv | cons _ _ => rfl
                    | cons e es ihe =>
                        intro v hv
                        cases v with
                        | nil => simp at hv
                        | cons v0 vs =>
                            simp only [subseqCount]
                            rw [ihe (v0 :: vs) (by simp at hv ⊢; omega), ihe vs (by simp at hv ⊢; omega)]
                            simp
                  exact hzl cs (d :: ds) (by simp at hb ⊢; omega)
                simp only [subseqCount, hgt, Nat.zero_add]
                by_cases hcd : c = d
                · subst hcd
                  simp only [↓reduceIte, List.cons.injEq, true_and]
                  exact ihc ds (by simp at hb; omega)
                · simp only [hcd, ↓reduceIte, List.cons.injEq, false_and]
      have hzl : ∀ y v : List HookDir, y.length < v.length → subseqCount y v = 0 := by
        intro y
        induction y with
        | nil => intro v hv; cases v with | nil => simp at hv | cons _ _ => rfl
        | cons e es ihe =>
            intro v hv
            cases v with
            | nil => simp at hv
            | cons v0 vs =>
                simp only [subseqCount]
                rw [ihe (v0 :: vs) (by simp at hv ⊢; omega), ihe vs (by simp at hv ⊢; omega)]
                simp
      rw [weightedFirstSum_eq_cnt_sum x u hu]
      rw [hzl x (HookDir.R :: u) (by simp; omega), hzl x (HookDir.C :: u) (by simp; omega)]
      rw [hcnt_eq x u hlen.symm]
      by_cases hxu : x = u
      · subst hxu; simp
      · have hne : hookTableau x ≠ hookTableau u := fun h => hxu (hookTableau_injective h)
        simp [hxu, hne]
  | succ k ih =>
      cases x with
      | nil => simp at hlen
      | cons a ws =>
          simp only [minorCount, hookTableau_totalCells]
          rw [sumRange]
          rw [deleteEntry_hookTableau_one a ws]
          rw [ih ws (by simp at hlen; omega)]
          rw [sumRange_shift 0 2 (a :: ws).length]
          have hbody : sumRange 0 (a :: ws).length
              (fun i => minorCount k (deleteEntry (hookTableau (a :: ws)) (i + 2)) (hookTableau u)) =
              sumRange 0 (a :: ws).length
              (fun i => natFact k * weightedFirstSum (eraseAt (a :: ws) i) u) := by
            apply sumRange_congr
            intro i _ hi
            have hidx : i < (a :: ws).length := by omega
            rw [deleteEntry_hookTableau_ge2 (a :: ws) i hidx]
            have hel := eraseAt_length (a :: ws) i hidx
            exact ih (eraseAt (a :: ws) i) (by omega)
          rw [hbody, sumRange_mul_left]
          rw [← Nat.mul_add]
          -- Now apply our 3-line algebraic identity!
          rw [lemma10_identity a ws u hu]
          have hsumF : sumRange 0 (a :: ws).length (fun i => weightedFirstSum (eraseAt (a :: ws) i) u) =
              sumRange 0 (a :: ws).length (fun i => subseqCount (eraseAt (a :: ws) i) u) +
              sumRange 0 (a :: ws).length (fun i => subseqCount (eraseAt (a :: ws) i) (HookDir.R :: u)) +
              sumRange 0 (a :: ws).length (fun i => subseqCount (eraseAt (a :: ws) i) (HookDir.C :: u)) := by
            rw [← sumRange_add, ← sumRange_add]
            apply sumRange_congr
            intro i _ _
            exact weightedFirstSum_eq_cnt_sum _ u hu
          rw [hsumF]
          rw [sumRange_eraseAt_subseqCount (a :: ws) u (k + 1) hlen]
          rw [sumRange_eraseAt_subseqCount (a :: ws) (HookDir.R :: u) k (by simp only [List.length_cons] at hlen ⊢; omega)]
          rw [sumRange_eraseAt_subseqCount (a :: ws) (HookDir.C :: u) k (by simp only [List.length_cons] at hlen ⊢; omega)]
          rw [weightedFirstSum_eq_cnt_sum (a :: ws) u hu]
          simp only [natFact]
          have hfact : subseqCount (a :: ws) (HookDir.R :: u) + subseqCount (a :: ws) (HookDir.C :: u) +
              ((k + 1) * subseqCount (a :: ws) u +
                k * subseqCount (a :: ws) (HookDir.R :: u) +
                k * subseqCount (a :: ws) (HookDir.C :: u)) =
              (k + 1) * (subseqCount (a :: ws) u +
                subseqCount (a :: ws) (HookDir.R :: u) +
                subseqCount (a :: ws) (HookDir.C :: u)) := by
            rw [Nat.mul_add, Nat.mul_add, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul]
            omega
          rw [hfact, ← Nat.mul_assoc, Nat.mul_comm (natFact k) (k + 1)]

/-! ### Subset multiset formula for hooks (Remark in Section 3.8) -/

/-- Count occurrences of `v` in `init ++ suf` that use every letter of `suf`. -/
def subseqFixedSuffix (init suf v : List HookDir) : Nat :=
  if v.length < suf.length then 0
  else
    let pre := v.take (v.length - suf.length)
    if pre ++ suf = v then subseqCount init pre else 0

theorem subseqFixedSuffix_nil_suf (init v : List HookDir) :
    subseqFixedSuffix init [] v = subseqCount init v := by
  simp [subseqFixedSuffix]

theorem subseqFixedSuffix_snoc (init : List HookDir) (a : HookDir) (suf v : List HookDir) :
    subseqFixedSuffix (init ++ [a]) suf v =
      subseqFixedSuffix init (a :: suf) v + subseqFixedSuffix init suf v := by
  have hsub_snoc : ∀ x b p, subseqCount (x ++ [b]) p =
      subseqCount x p +
      match p.reverse with
      | [] => 0
      | last :: rpre => if last = b then subseqCount x rpre.reverse else 0 := by
    intro x b p
    induction x generalizing p with
    | nil =>
        cases p with
        | nil => rfl
        | cons p0 ps =>
            cases ps with
            | nil =>
                simp only [List.nil_append, List.reverse_cons, List.reverse_nil, subseqCount, Nat.zero_add]
                by_cases h : b = p0
                · subst h; simp
                · have h' : p0 ≠ b := fun e => h e.symm
                  simp [h, h']
            | cons p1 ps' =>
                simp only [List.nil_append, subseqCount]
                cases hr : (p0 :: p1 :: ps').reverse with
                | nil =>
                    have := congrArg List.length hr; simp at this
                | cons last rpre =>
                    have hrlen : rpre.length = ps'.length + 1 := by
                      have h0 := congrArg List.length hr
                      simp only [List.length_reverse, List.length_cons] at h0
                      omega
                    cases hrr : rpre.reverse with
                    | nil =>
                        have h0 := congrArg List.length hrr
                        simp only [List.length_reverse, List.length_nil] at h0
                        omega
                    | cons _ _ =>
                        dsimp only
                        by_cases h : last = b <;> simp [h, hrr, subseqCount]
    | cons c cs ih =>
        cases p with
        | nil => simp [subseqCount]
        | cons p0 ps =>
            simp only [List.cons_append, subseqCount]
            rw [ih (p0 :: ps)]
            cases ps with
            | nil =>
                simp only [List.reverse_cons, List.reverse_nil, List.nil_append, subseqCount]
                by_cases hcb : c = p0 <;> by_cases hpb : p0 = b <;> simp [hcb, hpb] <;> omega
            | cons p1 ps' =>
                rw [ih (p1 :: ps')]
                cases hr : (p1 :: ps').reverse with
                | nil =>
                    have := congrArg List.length hr; simp at this
                | cons last rpre =>
                    have hr2 : (p0 :: p1 :: ps').reverse = last :: (rpre ++ [p0]) := by
                      rw [List.reverse_cons, hr, List.cons_append]
                    rw [hr2]
                    dsimp only
                    have hrev_back : (rpre ++ [p0]).reverse = p0 :: rpre.reverse := by simp
                    rw [hrev_back]
                    by_cases hlast : last = b <;> by_cases hcp : c = p0 <;>
                      simp [hlast, hcp, subseqCount] <;> omega
  by_cases hlen : v.length < suf.length
  · have hlen2 : v.length < (a :: suf).length := by simp; omega
    simp only [subseqFixedSuffix, hlen, hlen2, ↓reduceIte, Nat.add_zero]
  · simp only [subseqFixedSuffix, hlen, ↓reduceIte]
    by_cases hsplit : v.take (v.length - suf.length) ++ suf = v
    · simp only [hsplit, ↓reduceIte]
      rw [hsub_snoc]
      by_cases hlen2 : v.length < (a :: suf).length
      · have hpre0 : v.take (v.length - suf.length) = [] := by
          have : (v.take (v.length - suf.length)).length = 0 := by
            simp only [List.length_take]; simp only [List.length_cons] at hlen2; omega
          exact List.eq_nil_of_length_eq_zero this
        simp only [hlen2, ↓reduceIte, hpre0, List.reverse_nil, Nat.add_zero, Nat.zero_add]
      · simp only [hlen2, ↓reduceIte]
        have hpre_ne : (v.take (v.length - suf.length)).length ≥ 1 := by
          simp only [List.length_take]; simp only [List.length_cons] at hlen2; omega
        cases hr : (v.take (v.length - suf.length)).reverse with
        | nil =>
            have h0 := congrArg List.length hr
            simp only [List.length_reverse, List.length_nil] at h0
            omega
        | cons last rpre =>
            dsimp only
            have hpre_eq : v.take (v.length - suf.length) = rpre.reverse ++ [last] := by
              have := congrArg List.reverse hr
              simpa using this
            have hrpre_len : rpre.reverse.length = v.length - (a :: suf).length := by
              have h1 := congrArg List.length hpre_eq
              simp only [List.length_append, List.length_singleton, List.length_take] at h1
              simp only [List.length_cons] at hlen2 ⊢
              omega
            have htake2 : v.take (v.length - (a :: suf).length) = rpre.reverse := by
              rw [← hrpre_len]
              conv => lhs; arg 2; rw [← hsplit, hpre_eq, List.append_assoc]
              exact List.take_left
            rw [htake2]
            by_cases hlast : last = a
            · subst hlast
              have hsplit2 : rpre.reverse ++ (last :: suf) = v := by
                rw [← hsplit, hpre_eq, List.append_assoc]; rfl
              simp only [hsplit2, ↓reduceIte]
              omega
            · have hnsplit2 : rpre.reverse ++ (a :: suf) ≠ v := by
                intro heq
                rw [← hsplit, hpre_eq, List.append_assoc] at heq
                have := List.append_cancel_left heq
                simp at this
                exact hlast this.symm
              simp only [hlast, hnsplit2, ↓reduceIte, Nat.add_zero, Nat.zero_add]
    · simp only [hsplit, ↓reduceIte]
      by_cases hlen2 : v.length < (a :: suf).length
      · simp only [hlen2, ↓reduceIte, Nat.add_zero]
      · simp only [hlen2, ↓reduceIte]
        have hnsplit2 : v.take (v.length - (a :: suf).length) ++ (a :: suf) ≠ v := by
          intro heq
          apply hsplit
          have hpre2 : (v.take (v.length - (a :: suf).length) ++ [a]) ++ suf = v := by
            simpa [List.append_assoc] using heq
          have hlen_pre2 : (v.take (v.length - (a :: suf).length) ++ [a]).length = v.length - suf.length := by
            simp only [List.length_append, List.length_singleton, List.length_take]
            simp only [List.length_cons] at hlen2 ⊢
            omega
          have htake1 : v.take (v.length - suf.length) = v.take (v.length - (a :: suf).length) ++ [a] := by
            rw [← hlen_pre2]
            conv => lhs; arg 2; rw [← hpre2]
            exact List.take_left
          rw [htake1, hpre2]
        simp only [hnsplit2, ↓reduceIte, Nat.add_zero]

theorem eraseAt_append_singleton {α : Type} (init suf : List α) (a : α) :
    eraseAt (init ++ (a :: suf)) init.length = init ++ suf := by
  induction init with
  | nil => rfl
  | cons x xs ih => simp [eraseAt, ih]

theorem list_snoc_cases {α : Type} (xs : List α) :
    xs = [] ∨ ∃ init a, xs = init ++ [a] := by
  cases hr : xs.reverse with
  | nil =>
      left
      have := congrArg List.reverse hr; simpa using this
  | cons a rinit =>
      right
      refine ⟨rinit.reverse, a, ?_⟩
      have := congrArg List.reverse hr; simpa using this

theorem subsetMinorCountAux_hook_gen (init suf u : List HookDir) (k : Nat)
    (hu : 1 ≤ u.length) (hlen : u.length + k = init.length + suf.length) :
    subsetMinorCountAux k (init.length + 1) (hookTableau (init ++ suf)) (hookTableau u) =
      subseqFixedSuffix init suf u +
      subseqFixedSuffix init suf (HookDir.R :: u) +
      subseqFixedSuffix init suf (HookDir.C :: u) := by
  induction hn : init.length generalizing init suf k with
  | zero =>
      have hnil : init = [] := List.eq_nil_of_length_eq_zero hn
      subst hnil
      simp only [List.length_nil, List.nil_append, Nat.zero_add] at hlen ⊢
      cases k with
      | zero =>
          simp only [subsetMinorCountAux, Nat.add_zero] at hlen ⊢
          have hR : subseqFixedSuffix [] suf (HookDir.R :: u) = 0 := by
            have h1 : ¬ (HookDir.R :: u).length < suf.length := by simp; omega
            have h2 : (HookDir.R :: u).length - suf.length = 1 := by simp; omega
            simp only [subseqFixedSuffix, h1, ↓reduceIte, h2, List.take_succ_cons, List.take_zero, subseqCount, ite_self]
          have hC : subseqFixedSuffix [] suf (HookDir.C :: u) = 0 := by
            have h1 : ¬ (HookDir.C :: u).length < suf.length := by simp; omega
            have h2 : (HookDir.C :: u).length - suf.length = 1 := by simp; omega
            simp only [subseqFixedSuffix, h1, ↓reduceIte, h2, List.take_succ_cons, List.take_zero, subseqCount, ite_self]
          rw [hR, hC]; simp only [Nat.add_zero]
          have hlt : ¬ u.length < suf.length := by omega
          have hsub0 : u.length - suf.length = 0 := by omega
          simp only [subseqFixedSuffix, hlt, ↓reduceIte, hsub0, List.take_zero, List.nil_append, subseqCount]
          by_cases hsu : suf = u
          · subst hsu; simp
          · have hne : hookTableau suf ≠ hookTableau u := fun h => hsu (hookTableau_injective h)
            simp [hsu, hne]
      | succ k' =>
          cases k' with
          | zero =>
              simp only [subsetMinorCountAux, Nat.zero_add]
              cases suf with
              | nil => simp at hlen
              | cons a ws =>
                  rw [deleteEntry_hookTableau_one a ws]
                  have hltU : u.length < (a :: ws).length := by simp at hlen ⊢; omega
                  have hU0 : subseqFixedSuffix [] (a :: ws) u = 0 := by
                    simp only [subseqFixedSuffix, hltU, ↓reduceIte]
                  have hR0 : ¬ (HookDir.R :: u).length < (a :: ws).length := by simp at hlen ⊢; omega
                  have hC0 : ¬ (HookDir.C :: u).length < (a :: ws).length := by simp at hlen ⊢; omega
                  have hsubR : (HookDir.R :: u).length - (a :: ws).length = 0 := by simp at hlen ⊢; omega
                  have hsubC : (HookDir.C :: u).length - (a :: ws).length = 0 := by simp at hlen ⊢; omega
                  rw [hU0, Nat.zero_add]
                  simp only [subseqFixedSuffix, hR0, hC0, hsubR, hsubC, ↓reduceIte,
                    List.take_zero, List.nil_append, subseqCount]
                  cases a
                  · by_cases hwu : ws = u
                    · subst hwu; simp
                    · have hne : hookTableau ws ≠ hookTableau u := fun h => hwu (hookTableau_injective h)
                      simp [hwu, hne]
                  · by_cases hwu : ws = u
                    · subst hwu; simp
                    · have hne : hookTableau ws ≠ hookTableau u := fun h => hwu (hookTableau_injective h)
                      simp [hwu, hne]
          | succ k'' =>
              simp only [subsetMinorCountAux, Nat.add_zero]
              have hltU : u.length < suf.length := by omega
              have hltR : (HookDir.R :: u).length < suf.length := by simp; omega
              have hltC : (HookDir.C :: u).length < suf.length := by simp; omega
              simp only [subseqFixedSuffix, hltU, hltR, hltC, ↓reduceIte, Nat.add_zero]
  | succ m ih =>
      rcases list_snoc_cases init with rfl | ⟨init0, a, rfl⟩
      · simp at hn
      · have hm : init0.length = m := by simp at hn; exact hn
        rw [← hm]
        cases k with
        | zero =>
            simp only [subsetMinorCountAux]
            have h1 := ih init0 (a :: suf) 0 (by simp at hlen ⊢; omega) hm
            simp only [subsetMinorCountAux] at h1
            have hlen_a : u.length = init0.length + 1 + suf.length := by simp at hlen; omega
            have hzero_v : ∀ v : List HookDir, init0.length + suf.length < v.length →
                subseqFixedSuffix init0 suf v = 0 := by
              intro v hv
              by_cases hlt : v.length < suf.length
              · simp [subseqFixedSuffix, hlt]
              · simp only [subseqFixedSuffix, hlt, ↓reduceIte]
                split
                · have hgt : init0.length < (v.take (v.length - suf.length)).length := by
                    simp [List.length_take]; omega
                  have hzl : ∀ y p : List HookDir, y.length < p.length → subseqCount y p = 0 := by
                    intro y
                    induction y with
                    | nil => intro p hp; cases p with | nil => simp at hp | cons _ _ => rfl
                    | cons e es ihe =>
                        intro p hp
                        cases p with
                        | nil => simp at hp
                        | cons p0 ps =>
                            simp only [subseqCount]
                            rw [ihe (p0 :: ps) (by simp at hp ⊢; omega), ihe ps (by simp at hp ⊢; omega)]
                            simp
                  exact hzl _ _ hgt
                · rfl
            rw [subseqFixedSuffix_snoc, subseqFixedSuffix_snoc, subseqFixedSuffix_snoc]
            rw [hzero_v u (by omega), hzero_v (HookDir.R :: u) (by simp; omega),
                hzero_v (HookDir.C :: u) (by simp; omega)]
            simpa [List.append_assoc] using h1
        | succ k' =>
            rw [subsetMinorCountAux]
            have hdel : deleteEntry (hookTableau ((init0 ++ [a]) ++ suf)) (init0.length + 2) =
                hookTableau (init0 ++ suf) := by
              have hidx : init0.length < (init0 ++ (a :: suf)).length := by simp
              have h1 := deleteEntry_hookTableau_ge2 (init0 ++ (a :: suf)) init0.length hidx
              rw [eraseAt_append_singleton] at h1
              simpa [List.append_assoc] using h1
            rw [hdel]
            have h1 := ih init0 (a :: suf) (k' + 1) (by simp at hlen ⊢; omega) hm
            have h2 := ih init0 suf k' (by simp at hlen ⊢; omega) hm
            rw [← hm] at h1 h2
            have hassoc : (init0 ++ [a]) ++ suf = init0 ++ (a :: suf) := by simp [List.append_assoc]
            rw [hassoc, h1, h2]
            rw [subseqFixedSuffix_snoc, subseqFixedSuffix_snoc, subseqFixedSuffix_snoc]
            omega

theorem subsetMinorCount_hook (k : Nat) (x u : List HookDir)
    (hu : 1 ≤ u.length) (hlen : u.length + k = x.length) :
    subsetMinorCount k (hookTableau x) (hookTableau u) = weightedFirstSum x u := by
  rw [subsetMinorCount, hookTableau_totalCells]
  have h := subsetMinorCountAux_hook_gen x [] u k hu (by simpa using hlen)
  simp only [List.append_nil, subseqFixedSuffix_nil_suf] at h
  rw [h, ← weightedFirstSum_eq_cnt_sum x u hu]

theorem lemma8_hook_minor_multiset (x : List HookDir) (k : Nat)
    (hk : 1 ≤ k) (hkx : k ≤ x.length) :
    IsSYT (x.length + 1) (hookTableau x) ∧
    (∀ U : Tableau, IsKMinor k (hookTableau x) U →
      ∃ u : List HookDir, u.length + k = x.length ∧ U = hookTableau u) ∧
    (∀ u : List HookDir, 1 ≤ u.length → u.length + k = x.length →
      minorCount k (hookTableau x) (hookTableau u) = natFact k * weightedFirstSum x u ∧
      subsetMinorCount k (hookTableau x) (hookTableau u) = weightedFirstSum x u ∧
      weightedFirstSum x u =
        subseqCount x u + subseqCount x (HookDir.R :: u) + subseqCount x (HookDir.C :: u)) := by
  let _ := hk
  refine ⟨hookTableau_isSYT x, fun U hU => isKMinor_hook_is_hook k x hkx U hU, ?_⟩
  intro u hu hlen
  exact ⟨minorCount_hook k x u hu hlen,
         subsetMinorCount_hook k x u hu hlen,
         weightedFirstSum_eq_cnt_sum x u hu⟩

/-! ### Part D: Lemma 9 (Padding), `s`-Deck Downward Closure, and Lemma 10 -/

/-- Sum over all splits `u = u₁ ++ u₂` of `f u₁ * g u₂` (expressed via `u.take i`, `u.drop i`). -/
def splitSum (u : List HookDir) (f g : List HookDir → Nat) : Nat :=
  sumRange 0 (u.length + 1) (fun i => f (u.take i) * g (u.drop i))

theorem subseqCount_append (w s u : List HookDir) :
    subseqCount (w ++ s) u = splitSum u (subseqCount w) (subseqCount s) := by
  induction w generalizing u with
  | nil =>
      simp only [List.nil_append, splitSum]
      rw [sumRange]
      have hrest : sumRange 1 u.length (fun i => subseqCount [] (u.take i) * subseqCount s (u.drop i)) = 0 := by
        rw [sumRange_congr 1 u.length _ (fun _ => 0)]
        · rw [sumRange_const]; simp
        · intro i hi1 hi2
          cases ht : u.take i with
          | nil =>
              have hlen0 := congrArg List.length ht
              simp only [List.length_take, List.length_nil] at hlen0
              omega
          | cons _ _ => simp [subseqCount]
      rw [hrest]; simp [subseqCount]
  | cons a ws ih =>
      cases u with
      | nil => simp [subseqCount, splitSum, sumRange]
      | cons b vs =>
          simp only [List.cons_append, subseqCount, ih (b :: vs), ih vs, splitSum, List.length_cons]
          rw [sumRange_succ 0 (vs.length + 1), sumRange_succ 0 (vs.length + 1)]
          simp only [List.take_zero, List.drop_zero, subseqCount, Nat.one_mul]
          rw [sumRange_shift 0 1 (vs.length + 1), sumRange_shift 0 1 (vs.length + 1)]
          have h2 : sumRange 0 (vs.length + 1)
              (fun i => subseqCount (a :: ws) ((b :: vs).take (i + 1)) * subseqCount s ((b :: vs).drop (i + 1))) =
              sumRange 0 (vs.length + 1)
                (fun i => subseqCount ws (b :: vs.take i) * subseqCount s (vs.drop i)) +
              sumRange 0 (vs.length + 1)
                (fun i => (if a = b then subseqCount ws (vs.take i) else 0) * subseqCount s (vs.drop i)) := by
            rw [← sumRange_add]
            apply sumRange_congr
            intro i _ _
            simp only [List.take_succ_cons, List.drop_succ_cons, subseqCount, Nat.add_mul]
          rw [h2]
          by_cases hab : a = b
          · simp only [hab, ↓reduceIte]
            have h1 : sumRange 0 (vs.length + 1)
                (fun i => subseqCount ws ((b :: vs).take (i + 1)) * subseqCount s ((b :: vs).drop (i + 1))) =
                sumRange 0 (vs.length + 1)
                  (fun i => subseqCount ws (b :: vs.take i) * subseqCount s (vs.drop i)) := by
              apply sumRange_congr; intro i _ _; simp
            rw [h1]; omega
          · simp only [hab, ↓reduceIte, Nat.zero_mul, sumRange_const, Nat.mul_zero, Nat.add_zero]
            have h1 : sumRange 0 (vs.length + 1)
                (fun i => subseqCount ws ((b :: vs).take (i + 1)) * subseqCount s ((b :: vs).drop (i + 1))) =
                sumRange 0 (vs.length + 1)
                  (fun i => subseqCount ws (b :: vs.take i) * subseqCount s (vs.drop i)) := by
              apply sumRange_congr; intro i _ _; simp
            rw [h1]

theorem weightedFirstSum_append (w s u : List HookDir) (hu : 1 ≤ u.length) :
    weightedFirstSum (w ++ s) u =
      sumRange 1 u.length (fun i => weightedFirstSum w (u.take i) * subseqCount s (u.drop i)) +
      w.length * subseqCount s u + weightedFirstSum s u := by
  cases u with
  | nil => simp at hu
  | cons b vs =>
      induction w with
      | nil =>
          simp only [List.nil_append, List.length_nil, Nat.zero_mul, Nat.add_zero]
          have h0 : sumRange 1 (b :: vs).length
              (fun i => weightedFirstSum [] ((b :: vs).take i) * subseqCount s ((b :: vs).drop i)) = 0 := by
            rw [sumRange_congr 1 (b :: vs).length _ (fun _ => 0)]
            · rw [sumRange_const]; simp
            · intro i hi1 _
              cases ht : (b :: vs).take i with
              | nil => simp [weightedFirstSum, weightedFirstSumAux]
              | cons _ _ => simp [weightedFirstSum, weightedFirstSumAux]
          rw [h0, Nat.zero_add]
      | cons a ws ih =>
          simp only [List.cons_append, List.length_cons]
          have hstepL : weightedFirstSum (a :: (ws ++ s)) (b :: vs) =
              weightedFirstSum (ws ++ s) (b :: vs) + subseqCount (ws ++ s) (b :: vs) +
              (if a = b then subseqCount (ws ++ s) vs else 0) := by
            simp only [weightedFirstSum, weightedFirstSumAux]
            rw [weightedFirstSumAux_shift 1 1 (ws ++ s) (b :: vs)]
            simp
          rw [hstepL]
          rw [ih, subseqCount_append ws s (b :: vs), subseqCount_append ws s vs]
          simp only [splitSum, List.length_cons]
          rw [sumRange_succ 0 (vs.length + 1)]
          simp only [List.take_zero, List.drop_zero, subseqCount, Nat.one_mul]
          rw [sumRange_shift 0 1 (vs.length + 1), sumRange_shift 0 1 (vs.length + 1),
              sumRange_shift 0 1 (vs.length + 1)]
          have hexp : sumRange 0 (vs.length + 1)
              (fun i => weightedFirstSum (a :: ws) ((b :: vs).take (i + 1)) * subseqCount s ((b :: vs).drop (i + 1))) =
              sumRange 0 (vs.length + 1)
                (fun i => weightedFirstSum ws (b :: vs.take i) * subseqCount s (vs.drop i)) +
              sumRange 0 (vs.length + 1)
                (fun i => subseqCount ws (b :: vs.take i) * subseqCount s (vs.drop i)) +
              sumRange 0 (vs.length + 1)
                (fun i => (if a = b then subseqCount ws (vs.take i) else 0) * subseqCount s (vs.drop i)) := by
            rw [← sumRange_add, ← sumRange_add]
            apply sumRange_congr
            intro i _ _
            simp only [List.take_succ_cons, List.drop_succ_cons]
            have hstep : weightedFirstSum (a :: ws) (b :: vs.take i) =
                weightedFirstSum ws (b :: vs.take i) + subseqCount ws (b :: vs.take i) +
                (if a = b then subseqCount ws (vs.take i) else 0) := by
              simp only [weightedFirstSum, weightedFirstSumAux]
              rw [weightedFirstSumAux_shift 1 1 ws (b :: vs.take i)]
              simp
            rw [hstep, Nat.add_mul, Nat.add_mul]
          rw [hexp]
          have hsub_ih : sumRange 0 (vs.length + 1)
              (fun i => weightedFirstSum ws ((b :: vs).take (i + 1)) * subseqCount s ((b :: vs).drop (i + 1))) =
              sumRange 0 (vs.length + 1)
                (fun i => weightedFirstSum ws (b :: vs.take i) * subseqCount s (vs.drop i)) := by
            apply sumRange_congr; intro i _ _; simp
          rw [hsub_ih]
          have hsub_cnt : sumRange 0 (vs.length + 1)
              (fun i => subseqCount ws ((b :: vs).take (i + 1)) * subseqCount s ((b :: vs).drop (i + 1))) =
              sumRange 0 (vs.length + 1)
                (fun i => subseqCount ws (b :: vs.take i) * subseqCount s (vs.drop i)) := by
            apply sumRange_congr; intro i _ _; simp
          rw [hsub_cnt]
          by_cases hab : a = b
          · simp only [hab, ↓reduceIte, Nat.succ_mul]
            omega
          · simp only [hab, ↓reduceIte, Nat.zero_mul, sumRange_const, Nat.mul_zero, Nat.succ_mul]
            omega

theorem lemma9_padding (w w' s : List HookDir)
    (hlen : w.length = w'.length) :
    (∀ u : List HookDir, 1 ≤ u.length →
      (∀ j : Nat, 1 ≤ j → j ≤ u.length →
        weightedFirstSum w (u.take j) = weightedFirstSum w' (u.take j)) →
      weightedFirstSum (w ++ s) u = weightedFirstSum (w' ++ s) u) ∧
    (∀ t : Nat,
      (∀ v : List HookDir, 1 ≤ v.length → v.length ≤ t →
        weightedFirstSum w v = weightedFirstSum w' v) →
      ∀ u : List HookDir, 1 ≤ u.length → u.length ≤ t →
        weightedFirstSum (w ++ s) u = weightedFirstSum (w' ++ s) u) := by
  have hpref : ∀ u : List HookDir, 1 ≤ u.length →
      (∀ j : Nat, 1 ≤ j → j ≤ u.length →
        weightedFirstSum w (u.take j) = weightedFirstSum w' (u.take j)) →
      weightedFirstSum (w ++ s) u = weightedFirstSum (w' ++ s) u := by
    intro u hu1 hEqPref
    rw [weightedFirstSum_append w s u hu1, weightedFirstSum_append w' s u hu1, hlen]
    congr 2
    apply sumRange_congr
    intro i hi1 hi2
    rw [hEqPref i hi1 (by omega)]
  refine ⟨hpref, fun t hagree u hu1 hut => hpref u hu1 (fun j hj1 hju => ?_)⟩
  have htlen : (u.take j).length = j := by simp [List.length_take]; omega
  exact hagree (u.take j) (by omega) (by omega)

/-- All binary words of length `n`. -/
def allHookWords : Nat → List (List HookDir)
  | 0 => [[]]
  | n + 1 =>
      let prev := allHookWords n
      prev.map (HookDir.R :: ·) ++ prev.map (HookDir.C :: ·)

/-- Sum of `f y` over `y ∈ ys`. -/
def listSum {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + listSum f xs

theorem listSum_append {α : Type} (f : α → Nat) (xs ys : List α) :
    listSum f (xs ++ ys) = listSum f xs + listSum f ys := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih]; omega

theorem listSum_map {α β : Type} (g : β → Nat) (f : α → β) (xs : List α) :
    listSum g (xs.map f) = listSum (fun a => g (f a)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listSum, ih]

theorem listSum_add {α : Type} (f g : α → Nat) (xs : List α) :
    listSum (fun x => f x + g x) xs = listSum f xs + listSum g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listSum, ih]; omega

theorem listSum_congr {α : Type} (f g : α → Nat) (xs : List α)
    (h : ∀ x, x ∈ xs → f x = g x) : listSum f xs = listSum g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [listSum]
      rw [h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

theorem mem_allHookWords_iff (n : Nat) (y : List HookDir) :
    y ∈ allHookWords n ↔ y.length = n := by
  induction n generalizing y with
  | zero =>
      cases y with
      | nil => simp [allHookWords]
      | cons _ _ => simp [allHookWords]
  | succ n ih =>
      simp only [allHookWords, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨ys, hys, rfl⟩ | ⟨ys, hys, rfl⟩) <;> simp [(ih ys).mp hys]
      · intro hlen
        cases y with
        | nil => simp at hlen
        | cons a ys =>
            have hys : ys ∈ allHookWords n := (ih ys).mpr (by simp at hlen; exact hlen)
            cases a
            · exact Or.inl ⟨ys, hys, rfl⟩
            · exact Or.inr ⟨ys, hys, rfl⟩

theorem listSum_subseqCount_diag (xs u : List HookDir) :
    listSum (fun y => subseqCount y u * subseqCount xs y) (allHookWords u.length) =
      subseqCount xs u := by
  have hdiag : ∀ a b : List HookDir, a.length = b.length →
      subseqCount a b = if a = b then 1 else 0 := by
    intro a
    induction a with
    | nil => intro b hb; cases b with | nil => rfl | cons _ _ => simp at hb
    | cons c cs ihc =>
        intro b hb
        cases b with
        | nil => simp at hb
        | cons d ds =>
            have hzl : ∀ y v : List HookDir, y.length < v.length → subseqCount y v = 0 := by
              intro y
              induction y with
              | nil => intro v hv; cases v with | nil => simp at hv | cons _ _ => rfl
              | cons e es ihe =>
                  intro v hv
                  cases v with
                  | nil => simp at hv
                  | cons v0 vs =>
                      simp only [subseqCount]
                      rw [ihe (v0 :: vs) (by simp at hv ⊢; omega), ihe vs (by simp at hv ⊢; omega)]
                      simp
            have hgt : subseqCount cs (d :: ds) = 0 := hzl cs (d :: ds) (by simp at hb ⊢; omega)
            simp only [subseqCount, hgt, Nat.zero_add]
            by_cases hcd : c = d
            · subst hcd; simp only [↓reduceIte, List.cons.injEq, true_and]; exact ihc ds (by simp at hb; omega)
            · simp only [hcd, ↓reduceIte, List.cons.injEq, false_and]
  have hsingle : ∀ (n : Nat) (u : List HookDir) (f : List HookDir → Nat),
      u.length = n →
      listSum (fun y => (if y = u then 1 else 0) * f y) (allHookWords n) = f u := by
    intro n
    induction n with
    | zero =>
        intro u f hu
        cases u with
        | nil => simp [allHookWords, listSum]
        | cons _ _ => simp at hu
    | succ n ihn =>
        intro u f hu
        cases u with
        | nil => simp at hu
        | cons a us =>
            simp only [allHookWords, listSum_append, listSum_map]
            have hzero_other : ∀ (b : HookDir), b ≠ a →
                listSum (fun y => (if b :: y = a :: us then 1 else 0) * f (b :: y)) (allHookWords n) = 0 := by
              intro b hba
              have : ∀ xs, listSum (fun _ : List HookDir => 0) xs = 0 := by
                intro xs; induction xs with | nil => rfl | cons _ _ ih => simp [listSum, ih]
              rw [listSum_congr _ (fun _ => 0) _ (fun y _ => by simp [hba])]
              exact this _
            cases a
            · rw [hzero_other HookDir.C (by decide), Nat.add_zero]
              have hcongr : listSum (fun y => (if HookDir.R :: y = HookDir.R :: us then 1 else 0) * f (HookDir.R :: y)) (allHookWords n) =
                  listSum (fun y => (if y = us then 1 else 0) * f (HookDir.R :: y)) (allHookWords n) := by
                apply listSum_congr; intro y _; simp
              rw [hcongr]
              exact ihn us (fun y => f (HookDir.R :: y)) (by simp at hu; exact hu)
            · rw [hzero_other HookDir.R (by decide), Nat.zero_add]
              have hcongr : listSum (fun y => (if HookDir.C :: y = HookDir.C :: us then 1 else 0) * f (HookDir.C :: y)) (allHookWords n) =
                  listSum (fun y => (if y = us then 1 else 0) * f (HookDir.C :: y)) (allHookWords n) := by
                apply listSum_congr; intro y _; simp
              rw [hcongr]
              exact ihn us (fun y => f (HookDir.C :: y)) (by simp at hu; exact hu)
  rw [listSum_congr _ (fun y => (if y = u then 1 else 0) * subseqCount xs y) (allHookWords u.length)]
  · exact hsingle u.length u (subseqCount xs) rfl
  · intro y hy
    rw [hdiag y u ((mem_allHookWords_iff u.length y).mp hy)]

theorem deck_step_down_identity (v u : List HookDir) (d : Nat) (h : u.length + d = v.length) :
    listSum (fun y => subseqCount y u * subseqCount v y) (allHookWords (u.length + 1)) =
      d * subseqCount v u := by
  induction v generalizing u d with
  | nil =>
      simp only [List.length_nil] at h
      have hd : d = 0 := by omega
      subst hd
      have h0 : ∀ xs, listSum (fun y => subseqCount y u * subseqCount [] y) xs = 0 → True := fun _ _ => trivial
      rw [listSum_congr _ (fun _ => 0) (allHookWords (u.length + 1))]
      · have hz : ∀ xs : List (List HookDir), listSum (fun _ => 0) xs = 0 := by
          intro xs; induction xs with | nil => rfl | cons _ _ ih => simp [listSum, ih]
        simp [hz]
      · intro y hy
        have hylen := (mem_allHookWords_iff (u.length + 1) y).mp hy
        cases y with
        | nil => simp at hylen
        | cons _ _ => simp [subseqCount]
  | cons a xs ih =>
      simp only [allHookWords, listSum_append, listSum_map]
      have hsplit : ∀ b : HookDir,
          listSum (fun ys => subseqCount (b :: ys) u * subseqCount (a :: xs) (b :: ys)) (allHookWords u.length) =
          listSum (fun ys => subseqCount (b :: ys) u * subseqCount xs (b :: ys)) (allHookWords u.length) +
          if a = b then listSum (fun ys => subseqCount (b :: ys) u * subseqCount xs ys) (allHookWords u.length) else 0 := by
        intro b
        by_cases hab : a = b
        · simp only [hab, ↓reduceIte, subseqCount, Nat.mul_add]
          exact listSum_add _ _ _
        · simp only [hab, ↓reduceIte, subseqCount, Nat.add_zero]
      rw [hsplit HookDir.R, hsplit HookDir.C]
      have hpart1 :
          listSum (fun ys => subseqCount (HookDir.R :: ys) u * subseqCount xs (HookDir.R :: ys)) (allHookWords u.length) +
          listSum (fun ys => subseqCount (HookDir.C :: ys) u * subseqCount xs (HookDir.C :: ys)) (allHookWords u.length) =
          listSum (fun y => subseqCount y u * subseqCount xs y) (allHookWords (u.length + 1)) := by
        simp only [allHookWords, listSum_append, listSum_map]
      have hpart2 :
          (if a = HookDir.R then listSum (fun ys => subseqCount (HookDir.R :: ys) u * subseqCount xs ys) (allHookWords u.length) else 0) +
          (if a = HookDir.C then listSum (fun ys => subseqCount (HookDir.C :: ys) u * subseqCount xs ys) (allHookWords u.length) else 0) =
          listSum (fun ys => subseqCount (a :: ys) u * subseqCount xs ys) (allHookWords u.length) := by
        cases a <;> simp
      have hrearr :
          (listSum (fun ys => subseqCount (HookDir.R :: ys) u * subseqCount xs (HookDir.R :: ys)) (allHookWords u.length) +
            if a = HookDir.R then listSum (fun ys => subseqCount (HookDir.R :: ys) u * subseqCount xs ys) (allHookWords u.length) else 0) +
          (listSum (fun ys => subseqCount (HookDir.C :: ys) u * subseqCount xs (HookDir.C :: ys)) (allHookWords u.length) +
            if a = HookDir.C then listSum (fun ys => subseqCount (HookDir.C :: ys) u * subseqCount xs ys) (allHookWords u.length) else 0) =
          listSum (fun y => subseqCount y u * subseqCount xs y) (allHookWords (u.length + 1)) +
          listSum (fun ys => subseqCount (a :: ys) u * subseqCount xs ys) (allHookWords u.length) := by
        rw [← hpart1, ← hpart2]; omega
      rw [hrearr]
      by_cases hd0 : d = 0
      · subst hd0
        have hlen_xs : xs.length < u.length := by simp at h; omega
        have hzl : ∀ y p : List HookDir, y.length < p.length → subseqCount y p = 0 := by
          intro y
          induction y with
          | nil => intro p hp; cases p with | nil => simp at hp | cons _ _ => rfl
          | cons e es ihe =>
              intro p hp
              cases p with
              | nil => simp at hp
              | cons p0 ps =>
                  simp only [subseqCount]
                  rw [ihe (p0 :: ps) (by simp at hp ⊢; omega), ihe ps (by simp at hp ⊢; omega)]
                  simp
        have hz1 : listSum (fun y => subseqCount y u * subseqCount xs y) (allHookWords (u.length + 1)) = 0 := by
          rw [listSum_congr _ (fun _ => 0) _ (fun y hy => by
            have := (mem_allHookWords_iff (u.length + 1) y).mp hy
            rw [hzl xs y (by omega), Nat.mul_zero])]
          have hz : ∀ ls : List (List HookDir), listSum (fun _ => 0) ls = 0 := by
            intro ls; induction ls with | nil => rfl | cons _ _ i => simp [listSum, i]
          exact hz _
        have hz2 : listSum (fun ys => subseqCount (a :: ys) u * subseqCount xs ys) (allHookWords u.length) = 0 := by
          rw [listSum_congr _ (fun _ => 0) _ (fun ys hys => by
            have := (mem_allHookWords_iff u.length ys).mp hys
            rw [hzl xs ys (by omega), Nat.mul_zero])]
          have hz : ∀ ls : List (List HookDir), listSum (fun _ => 0) ls = 0 := by
            intro ls; induction ls with | nil => rfl | cons _ _ i => simp [listSum, i]
          exact hz _
        rw [hz1, hz2]; simp
      · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        rw [ih u d' (by simp at h; omega)]
        cases u with
        | nil =>
            simp only [List.length_nil, allHookWords, listSum, subseqCount, Nat.mul_one, Nat.add_zero]
        | cons u0 us =>
            have hstep : listSum (fun ys => subseqCount (a :: ys) (u0 :: us) * subseqCount xs ys) (allHookWords (u0 :: us).length) =
                listSum (fun ys => subseqCount ys (u0 :: us) * subseqCount xs ys) (allHookWords (u0 :: us).length) +
                (if a = u0 then listSum (fun ys => subseqCount ys us * subseqCount xs ys) (allHookWords (us.length + 1)) else 0) := by
              by_cases hau : a = u0
              · simp only [hau, ↓reduceIte, subseqCount, Nat.add_mul, List.length_cons]
                exact listSum_add _ _ _
              · simp only [hau, ↓reduceIte, subseqCount, Nat.add_zero]
            rw [hstep, listSum_subseqCount_diag xs (u0 :: us)]
            by_cases hau : a = u0
            · simp only [hau, ↓reduceIte]
              rw [ih us (d' + 1) (by simp at h; omega)]
              simp only [subseqCount, ↓reduceIte, Nat.mul_add, Nat.succ_mul]
              omega
            · simp only [hau, ↓reduceIte, Nat.add_zero, subseqCount, Nat.succ_mul]

theorem sameSDeck_step_down (s : Nat) (v v' : List HookDir)
    (hs : s + 1 ≤ v.length) (hdeck : SameSDeck (s + 1) v v') :
    SameSDeck s v v' := by
  refine ⟨hdeck.1, fun u hu => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d, u.length + (d + 1) = v.length := ⟨v.length - (s + 1), by omega⟩
  have hd' : u.length + (d + 1) = v'.length := by rw [← hdeck.1]; exact hd
  have h1 := deck_step_down_identity v u (d + 1) hd
  have h2 := deck_step_down_identity v' u (d + 1) hd'
  have hsum : listSum (fun y => subseqCount y u * subseqCount v y) (allHookWords (u.length + 1)) =
      listSum (fun y => subseqCount y u * subseqCount v' y) (allHookWords (u.length + 1)) := by
    apply listSum_congr
    intro y hy
    have hylen : y.length = s + 1 := by
      have := (mem_allHookWords_iff (u.length + 1) y).mp hy; omega
    rw [hdeck.2 y hylen]
  rw [h1, h2] at hsum
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d + 1) hsum

theorem sameSDeck_le (r s : Nat) (v v' : List HookDir)
    (hrs : r ≤ s) (hs : s ≤ v.length) (hdeck : SameSDeck s v v') :
    SameSDeck r v v' := by
  induction s with
  | zero =>
      have : r = 0 := by omega
      subst this; exact hdeck
  | succ s ih =>
      by_cases h : r = s + 1
      · subst h; exact hdeck
      · exact ih (by omega) (by omega) (sameSDeck_step_down s v v' hs hdeck)

theorem sameSDeck_tail_ne {s : Nat} {a b : HookDir} {w w' : List HookDir}
    (hs : 1 ≤ s) (hlen : s ≤ (a :: w).length) (hne : a :: w ≠ b :: w')
    (hdeck : SameSDeck s (a :: w) (b :: w')) : w ≠ w' := by
  intro heq
  subst heq
  have hab : a ≠ b := fun h => hne (by subst h; rfl)
  have h1 := sameSDeck_le 1 s (a :: w) (b :: w) hs hlen hdeck
  have hR := h1.2 [HookDir.R] rfl
  cases a <;> cases b
  · exact hab rfl
  · simp [subseqCount] at hR
  · simp [subseqCount] at hR
  · exact hab rfl

theorem sameSDeck_len_gt {s : Nat} {v v' : List HookDir}
    (hs : s ≤ v.length) (hne : v ≠ v') (hdeck : SameSDeck s v v') : s < v.length := by
  rcases Nat.lt_or_eq_of_le hs with hlt | heq
  · exact hlt
  exfalso
  have heq : v.length = s := heq.symm
  have hcnt_self : ∀ x : List HookDir, subseqCount x x = 1 := by
    intro x
    induction x with
    | nil => rfl
    | cons a xs ih =>
        have hzl : ∀ y p : List HookDir, y.length < p.length → subseqCount y p = 0 := by
          intro y
          induction y with
          | nil => intro p hp; cases p with | nil => simp at hp | cons _ _ => rfl
          | cons e es ihe =>
              intro p hp
              cases p with
              | nil => simp at hp
              | cons p0 ps =>
                  simp only [subseqCount]
                  rw [ihe (p0 :: ps) (by simp at hp ⊢; omega), ihe ps (by simp at hp ⊢; omega)]
                  simp
        simp [subseqCount, hzl xs (a :: xs) (by simp), ih]
  have hcnt_eq : ∀ a b : List HookDir, a.length = b.length → subseqCount a b = 1 → a = b := by
    intro a
    induction a with
    | nil => intro b hb _; cases b with | nil => rfl | cons _ _ => simp at hb
    | cons c cs ihc =>
        intro b hb h1
        cases b with
        | nil => simp at hb
        | cons d ds =>
            have hzl : ∀ y p : List HookDir, y.length < p.length → subseqCount y p = 0 := by
              intro y
              induction y with
              | nil => intro p hp; cases p with | nil => simp at hp | cons _ _ => rfl
              | cons e es ihe =>
                  intro p hp
                  cases p with
                  | nil => simp at hp
                  | cons p0 ps =>
                      simp only [subseqCount]
                      rw [ihe (p0 :: ps) (by simp at hp ⊢; omega), ihe ps (by simp at hp ⊢; omega)]
                      simp
            simp only [subseqCount, hzl cs (d :: ds) (by simp at hb ⊢; omega), Nat.zero_add] at h1
            by_cases hcd : c = d
            · subst hcd
              simp only [↓reduceIte] at h1
              exact congrArg (c :: ·) (ihc ds (by simp at hb; omega) h1)
            · simp [hcd] at h1
  have h1 := hdeck.2 v heq
  rw [hcnt_self v] at h1
  exact hne (hcnt_eq v' v (by rw [← hdeck.1]) h1.symm).symm

theorem minorCount_eq_zero_of_not_isKMinor (k : Nat) (T U : Tableau)
    (h : ¬ IsKMinor k T U) : minorCount k T U = 0 := by
  induction k generalizing T with
  | zero =>
      simp only [minorCount]
      by_cases heq : T = U
      · subst heq; exact False.elim (h (IsKMinor.zero T))
      · simp [heq]
  | succ k ih =>
      simp only [minorCount]
      rw [sumRange_congr 1 (totalCells T) _ (fun _ => 0)]
      · rw [sumRange_const]; simp
      · intro m hm1 hmn
        exact ih (deleteEntry T m) (fun hk => h (IsKMinor.succ m hm1 (by omega) hk))

theorem subsetMinorCountAux_hook_eq_zero_of_not_hook (k hi : Nat) (x : List HookDir) (U : Tableau)
    (hhi : hi ≤ x.length + 1) (hkx : k ≤ x.length)
    (hnot : ¬ ∃ u : List HookDir, u.length + k = x.length ∧ U = hookTableau u) :
    subsetMinorCountAux k hi (hookTableau x) U = 0 := by
  induction hi generalizing k x with
  | zero =>
      cases k with
      | zero =>
          simp only [subsetMinorCountAux]
          have hne : hookTableau x ≠ U := fun h => hnot ⟨x, by omega, h.symm⟩
          simp [hne]
      | succ k => rfl
  | succ hi ih =>
      cases k with
      | zero =>
          simp only [subsetMinorCountAux]
          have hne : hookTableau x ≠ U := fun h => hnot ⟨x, by omega, h.symm⟩
          simp [hne]
      | succ k =>
          simp only [subsetMinorCountAux]
          have h1 := ih (k + 1) x (by omega) hkx hnot
          have h2 : subsetMinorCountAux k hi (deleteEntry (hookTableau x) (hi + 1)) U = 0 := by
            cases x with
            | nil => simp at hkx
            | cons a ws =>
                by_cases hhi0 : hi = 0
                · subst hhi0
                  rw [deleteEntry_hookTableau_one a ws]
                  apply ih k ws (by omega) (by simp at hkx; omega)
                  rintro ⟨u, hlen, rfl⟩
                  exact hnot ⟨u, by simp; omega, rfl⟩
                · obtain ⟨idx, rfl⟩ : ∃ idx, hi = idx + 1 := ⟨hi - 1, by omega⟩
                  have hidx : idx < (a :: ws).length := by simp at hhi ⊢; omega
                  rw [deleteEntry_hookTableau_ge2 (a :: ws) idx hidx]
                  have hel := eraseAt_length (a :: ws) idx hidx
                  apply ih k (eraseAt (a :: ws) idx) (by omega) (by omega)
                  rintro ⟨u, hlen, rfl⟩
                  exact hnot ⟨u, by omega, rfl⟩
          rw [h1, h2]

theorem hook_equal_multisets_of_F_eq (w w' : List HookDir) (k m : Nat)
    (hm : 1 ≤ m) (_hk : 1 ≤ k) (hlen : m + k = w.length) (hlen' : w.length = w'.length)
    (hF : ∀ u : List HookDir, u.length = m → weightedFirstSum w u = weightedFirstSum w' u) :
    EqualMinorMultisets k (hookTableau w) (hookTableau w') ∧
    EqualSubsetMultisets k (hookTableau w) (hookTableau w') := by
  have hkx : k ≤ w.length := by omega
  have hkx' : k ≤ w'.length := by omega
  constructor
  · intro U
    by_cases hU : ∃ u : List HookDir, u.length + k = w.length ∧ U = hookTableau u
    · rcases hU with ⟨u, hulen, rfl⟩
      have hum : u.length = m := by omega
      rw [minorCount_hook k w u (by omega) hulen]
      rw [minorCount_hook k w' u (by omega) (by omega)]
      rw [hF u hum]
    · have hU' : ¬ ∃ u : List HookDir, u.length + k = w'.length ∧ U = hookTableau u := by
        rintro ⟨u, hulen, rfl⟩; exact hU ⟨u, by omega, rfl⟩
      rw [minorCount_eq_zero_of_not_isKMinor k (hookTableau w) U (fun h =>
            hU (isKMinor_hook_is_hook k w hkx U h))]
      rw [minorCount_eq_zero_of_not_isKMinor k (hookTableau w') U (fun h =>
            hU' (isKMinor_hook_is_hook k w' hkx' U h))]
  · intro U
    by_cases hU : ∃ u : List HookDir, u.length + k = w.length ∧ U = hookTableau u
    · rcases hU with ⟨u, hulen, rfl⟩
      have hum : u.length = m := by omega
      rw [subsetMinorCount_hook k w u (by omega) hulen]
      rw [subsetMinorCount_hook k w' u (by omega) (by omega)]
      exact hF u hum
    · have hU' : ¬ ∃ u : List HookDir, u.length + k = w'.length ∧ U = hookTableau u := by
        rintro ⟨u, hulen, rfl⟩; exact hU ⟨u, by omega, rfl⟩
      rw [subsetMinorCount, hookTableau_totalCells,
          subsetMinorCountAux_hook_eq_zero_of_not_hook k (w.length + 1) w U (Nat.le_refl _) hkx hU]
      rw [subsetMinorCount, hookTableau_totalCells,
          subsetMinorCountAux_hook_eq_zero_of_not_hook k (w'.length + 1) w' U (Nat.le_refl _) hkx' hU']

theorem lemma10_kdeck_hook_bridge :
    (∀ z : HookDir, ∀ w u : List HookDir, 1 ≤ u.length →
      weightedFirstSum w u =
        subseqCount (z :: w) (HookDir.R :: u) + subseqCount (z :: w) (HookDir.C :: u)) ∧
    (∀ s L k : Nat, ∀ v v' : List HookDir,
      2 ≤ s → s ≤ L → v.length = L → v'.length = L → v ≠ v' →
      SameSDeck s v v' → L ≤ k + s →
      ∃ z z' : HookDir, ∃ w w' : List HookDir,
        v = z :: w ∧ v' = z' :: w' ∧ w ≠ w' ∧
        (∀ u : List HookDir, 1 ≤ u.length → u.length + 1 ≤ s →
          weightedFirstSum w u = weightedFirstSum w' u) ∧
        (∀ pad : List HookDir, w.length + pad.length + 1 = k + s →
          let T := hookTableau (w ++ pad)
          let T' := hookTableau (w' ++ pad)
          IsSYT (k + s) T ∧ IsSYT (k + s) T' ∧ T ≠ T' ∧
          EqualMinorMultisets k T T' ∧ EqualSubsetMultisets k T T')) := by
  refine ⟨lemma10_identity, ?_⟩
  intro s L k v v' hs hsL hv hv' hne hdeck hLks
  have hgt : s < v.length := sameSDeck_len_gt (by omega) hne hdeck
  cases v with
  | nil => simp at hgt
  | cons a w =>
      cases v' with
      | nil => simp at hv' hv; omega
      | cons b w' =>
          have hwne : w ≠ w' := sameSDeck_tail_ne (by omega) (by omega) hne hdeck
          have hwlen : w.length = w'.length := by simp at hv hv'; omega
          have hF : ∀ u : List HookDir, 1 ≤ u.length → u.length + 1 ≤ s →
              weightedFirstSum w u = weightedFirstSum w' u := by
            intro u hu1 hus
            rw [lemma10_identity a w u hu1, lemma10_identity b w' u hu1]
            have hsub := sameSDeck_le (u.length + 1) s (a :: w) (b :: w') hus (by omega) hdeck
            rw [hsub.2 (HookDir.R :: u) (by simp), hsub.2 (HookDir.C :: u) (by simp)]
          refine ⟨a, b, w, w', rfl, rfl, hwne, hF, ?_⟩
          intro pad hpad
          let x := w ++ pad
          let x' := w' ++ pad
          have hxlen : x.length + 1 = k + s := by
            simp only [x, List.length_append]; omega
          have hxlen' : x'.length + 1 = k + s := by
            simp only [x', List.length_append]; omega
          have hxne : x ≠ x' := fun heq => hwne (List.append_cancel_right heq)
          obtain ⟨m, hm⟩ : ∃ m, m + 1 = s := ⟨s - 1, by omega⟩
          have hFx : ∀ u : List HookDir, u.length = m →
              weightedFirstSum x u = weightedFirstSum x' u := by
            intro u hum
            exact (lemma9_padding w w' pad hwlen).2 m (fun u' hu'1 hu'm => hF u' hu'1 (by omega))
              u (by omega) (by omega)
          have hk1 : 1 ≤ k := by simp only [List.length_cons] at hgt hv; omega
          have hms := hook_equal_multisets_of_F_eq x x' k m (by omega) hk1
            (by omega) (by omega) hFx
          refine ⟨?_, ?_, ?_, hms.1, hms.2⟩
          · rw [← hxlen]; exact hookTableau_isSYT x
          · rw [← hxlen']; exact hookTableau_isSYT x'
          · intro heq; exact hxne (hookTableau_injective heq)

/-! ### Part E: Theorem 5 (Refutation of arXiv:2307.13161v1 Conjecture 7.2 for every `k ≥ 8`) -/

/-- Check `SameSDeck s v v'` by boolean evaluation over all `2^s` binary words. -/
def checkSameSDeck (s : Nat) (v v' : List HookDir) : Bool :=
  (v.length == v'.length) &&
  (allHookWords s).all (fun u => subseqCount v u == subseqCount v' u)

theorem sameSDeck_of_check {s : Nat} {v v' : List HookDir}
    (h : checkSameSDeck s v v' = true) : SameSDeck s v v' := by
  simp only [checkSameSDeck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨h.1, fun u hu => ?_⟩
  exact h.2 u ((mem_allHookWords_iff s u).mpr hu)

/-- Explicit 12-letter word `C :: hookWordK8A` with the same 4-deck as `R :: hookWordK8B`. -/
def s4WordA : List HookDir := HookDir.C :: hookWordK8A

/-- Explicit 12-letter word `R :: hookWordK8B` with the same 4-deck as `C :: hookWordK8A`. -/
def s4WordB : List HookDir := HookDir.R :: hookWordK8B

theorem s4Words_sameDeck4 : SameSDeck 4 s4WordA s4WordB :=
  sameSDeck_of_check (by decide)

theorem hookK8_equal_F_upto3 :
    ∀ u : List HookDir, 1 ≤ u.length → u.length ≤ 3 →
      weightedFirstSum hookWordK8A u = weightedFirstSum hookWordK8B u := by
  intro u hu1 hu3
  rw [lemma10_identity HookDir.C hookWordK8A u hu1, lemma10_identity HookDir.R hookWordK8B u hu1]
  have hsub := sameSDeck_le (u.length + 1) 4 s4WordA s4WordB (by omega) (by decide) s4Words_sameDeck4
  change subseqCount s4WordA (HookDir.R :: u) + subseqCount s4WordA (HookDir.C :: u) =
         subseqCount s4WordB (HookDir.R :: u) + subseqCount s4WordB (HookDir.C :: u)
  rw [hsub.2 (HookDir.R :: u) (by simp), hsub.2 (HookDir.C :: u) (by simp)]

theorem isKMinor_of_minorCount_pos (k : Nat) :
    ∀ T U : Tableau, 0 < minorCount k T U → IsKMinor k T U := by
  induction k with
  | zero =>
      intro T U hpos
      simp only [minorCount] at hpos
      by_cases heq : T = U
      · subst heq; exact IsKMinor.zero T
      · simp [heq] at hpos
  | succ k' ih =>
      intro T U hpos
      simp only [minorCount] at hpos
      have hex : ∀ s c (f : Nat → Nat), 0 < sumRange s c f → ∃ m, s ≤ m ∧ m < s + c ∧ 0 < f m := by
        intro s c f
        induction c generalizing s with
        | zero => simp [sumRange]
        | succ c' ihc =>
            simp only [sumRange]
            intro hp
            by_cases h0 : 0 < f s
            · exact ⟨s, Nat.le_refl s, by omega, h0⟩
            · rcases ihc (s + 1) (by omega) with ⟨m, h1, h2, h3⟩
              exact ⟨m, by omega, by omega, h3⟩
      rcases hex 1 (totalCells T) (fun m => minorCount k' (deleteEntry T m) U) hpos with ⟨m, h1, h2, hm⟩
      exact IsKMinor.succ m h1 (by omega) (ih (deleteEntry T m) U hm)

theorem theorem5_refute_conjecture_7_2 :
    (IsSYT 12 hookK8TableauA ∧ IsSYT 12 hookK8TableauB ∧
      hookK8TableauA ≠ hookK8TableauB ∧
      EqualMinorMultisets 8 hookK8TableauA hookK8TableauB ∧
      EqualSubsetMultisets 8 hookK8TableauA hookK8TableauB ∧
      (∀ U : Tableau, IsKMinor 8 hookK8TableauA U ↔
        ∃ u : List HookDir, u.length = 3 ∧ U = hookTableau u) ∧
      subsetMinorCount 8 hookK8TableauA (hookTableau [HookDir.R, HookDir.R, HookDir.R]) = 17 ∧
      subsetMinorCount 8 hookK8TableauA (hookTableau [HookDir.C, HookDir.R, HookDir.R]) = 42 ∧
      subsetMinorCount 8 hookK8TableauA (hookTableau [HookDir.R, HookDir.R, HookDir.C]) = 43 ∧
      subsetMinorCount 8 hookK8TableauA (hookTableau [HookDir.R, HookDir.C, HookDir.R]) = 66 ∧
      subsetMinorCount 8 hookK8TableauA (hookTableau [HookDir.R, HookDir.C, HookDir.C]) = 75 ∧
      subsetMinorCount 8 hookK8TableauA (hookTableau [HookDir.C, HookDir.C, HookDir.C]) = 79 ∧
      subsetMinorCount 8 hookK8TableauA (hookTableau [HookDir.C, HookDir.R, HookDir.C]) = 84 ∧
      subsetMinorCount 8 hookK8TableauA (hookTableau [HookDir.C, HookDir.C, HookDir.R]) = 89 ∧
      (∀ u : List HookDir, u.length = 3 →
        minorCount 8 hookK8TableauA (hookTableau u) =
          natFact 8 * subsetMinorCount 8 hookK8TableauA (hookTableau u)) ∧
      natFact 8 * (17 + 42 + 43 + 66 + 75 + 79 + 84 + 89) = 19958400) ∧
    (∀ s : List HookDir,
      let k := 8 + s.length
      let T := hookTableau (hookWordK8A ++ s)
      let T' := hookTableau (hookWordK8B ++ s)
      IsSYT (k + 4) T ∧ IsSYT (k + 4) T' ∧ T ≠ T' ∧
      EqualMinorMultisets k T T' ∧ EqualSubsetMultisets k T T') ∧
    (∀ k : Nat, 8 ≤ k →
      ¬ InjectiveMinorMultiset k (k + 4) ∧
      ¬ (∀ T T' : Tableau, IsSYT (k + 4) T → IsSYT (k + 4) T' →
        EqualSubsetMultisets k T T' → T = T')) := by
  have hA_eq : hookK8TableauA = hookTableau hookWordK8A := rfl
  have hB_eq : hookK8TableauB = hookTableau hookWordK8B := rfl
  have hL8 := lemma8_hook_minor_multiset hookWordK8A 8 (by omega) (by decide)
  have h8 : EqualMinorMultisets 8 hookK8TableauA hookK8TableauB ∧
      EqualSubsetMultisets 8 hookK8TableauA hookK8TableauB := by
    rw [hA_eq, hB_eq]
    exact hook_equal_multisets_of_F_eq hookWordK8A hookWordK8B 8 3 (by omega) (by omega)
      rfl rfl (fun u hu => hookK8_equal_F_upto3 u (by omega) (by omega))
  have hF_pos : ∀ u : List HookDir, u.length = 3 → 0 < weightedFirstSum hookWordK8A u := by
    intro u hu
    have hchk : (allHookWords 3).all (fun v => decide (0 < weightedFirstSum hookWordK8A v)) = true := by decide
    have hm := (mem_allHookWords_iff 3 u).mpr hu
    exact of_decide_eq_true (List.all_eq_true.mp hchk u hm)
  have hminors : ∀ U : Tableau, IsKMinor 8 hookK8TableauA U ↔
      ∃ u : List HookDir, u.length = 3 ∧ U = hookTableau u := by
    intro U
    constructor
    · intro hkm
      rw [hA_eq] at hkm
      rcases hL8.2.1 U hkm with ⟨u, hulen, rfl⟩
      exact ⟨u, by simp [hookWordK8A] at hulen; omega, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      rw [hA_eq]
      apply isKMinor_of_minorCount_pos
      have hm := (hL8.2.2 u (by omega) (by simp [hookWordK8A]; omega)).1
      rw [hm]
      have hf8 : 0 < natFact 8 := by decide
      have hfp := hF_pos u hu
      exact Nat.mul_pos hf8 hfp
  have hsub_eq : ∀ u : List HookDir, u.length = 3 →
      subsetMinorCount 8 hookK8TableauA (hookTableau u) = weightedFirstSum hookWordK8A u := by
    intro u hu
    rw [hA_eq]
    exact (hL8.2.2 u (by omega) (by simp [hookWordK8A]; omega)).2.1
  have hseq_eq : ∀ u : List HookDir, u.length = 3 →
      minorCount 8 hookK8TableauA (hookTableau u) =
        natFact 8 * subsetMinorCount 8 hookK8TableauA (hookTableau u) := by
    intro u hu
    rw [hsub_eq u hu, hA_eq]
    exact (hL8.2.2 u (by omega) (by simp [hookWordK8A]; omega)).1
  have hpad_all : ∀ s : List HookDir,
      let k := 8 + s.length
      let T := hookTableau (hookWordK8A ++ s)
      let T' := hookTableau (hookWordK8B ++ s)
      IsSYT (k + 4) T ∧ IsSYT (k + 4) T' ∧ T ≠ T' ∧
      EqualMinorMultisets k T T' ∧ EqualSubsetMultisets k T T' := by
    intro s
    have hL10 := lemma10_kdeck_hook_bridge.2 4 12 (8 + s.length) s4WordA s4WordB
      (by omega) (by omega) rfl rfl (by decide) s4Words_sameDeck4 (by omega)
    rcases hL10 with ⟨z, z', w, w', hv, hv', _, _, hpad⟩
    have hwA : w = hookWordK8A := by
      have : z :: w = HookDir.C :: hookWordK8A := hv.symm
      injection this
    have hwB : w' = hookWordK8B := by
      have : z' :: w' = HookDir.R :: hookWordK8B := hv'.symm
      injection this
    subst hwA; subst hwB
    exact hpad s (by simp [hookWordK8A]; omega)
  refine ⟨⟨hookTableau_isSYT hookWordK8A, hookTableau_isSYT hookWordK8B, by decide,
    h8.1, h8.2, hminors,
    by rw [hsub_eq _ rfl]; rfl, by rw [hsub_eq _ rfl]; rfl,
    by rw [hsub_eq _ rfl]; rfl, by rw [hsub_eq _ rfl]; rfl,
    by rw [hsub_eq _ rfl]; rfl, by rw [hsub_eq _ rfl]; rfl,
    by rw [hsub_eq _ rfl]; rfl, by rw [hsub_eq _ rfl]; rfl,
    hseq_eq, rfl⟩, hpad_all, ?_⟩
  intro k hk
  let s := List.replicate (k - 8) HookDir.R
  have hs_len : 8 + s.length = k := by simp [s]; omega
  have hp := hpad_all s
  rw [hs_len] at hp
  rcases hp with ⟨hT, hT', hne, hmm, hsm⟩
  exact ⟨fun hinj => hne (hinj _ _ hT hT' hmm), fun hinj => hne (hinj _ _ hT hT' hsm)⟩

/-! ### Part F: Theorem 6 and Corollary (Thue–Morse and OEIS A335892 witnesses) -/

theorem thueMorse_lengths (j : Nat) :
    (thueMorseA j).length = 2 ^ j ∧ (thueMorseB j).length = 2 ^ j := by
  induction j with
  | zero => simp [thueMorseA, thueMorseB, thueMorsePair]
  | succ j ih =>
      simp only [thueMorseA, thueMorseB, thueMorsePair, List.length_append] at ih ⊢
      have hp : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
      omega

theorem thueMorse_head (j : Nat) :
    listGetOpt (thueMorseA j) 0 = some HookDir.R ∧
    listGetOpt (thueMorseB j) 0 = some HookDir.C := by
  have hget_app : ∀ (x y : List HookDir) (d : HookDir),
      listGetOpt x 0 = some d → listGetOpt (x ++ y) 0 = some d := by
    intro x y d h
    cases x with
    | nil => cases h
    | cons _ _ => exact h
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
      exact ⟨hget_app _ _ _ ih.1, hget_app _ _ _ ih.2⟩

theorem thueMorse_ne (j : Nat) : thueMorseA j ≠ thueMorseB j := by
  intro heq
  have h1 := (thueMorse_head j).1
  have h2 := (thueMorse_head j).2
  rw [heq] at h1
  rw [h1] at h2
  cases h2

theorem pow2_ge_succ (j : Nat) : j + 1 ≤ 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Nat.pow_succ]
      omega

theorem thueMorse_sameSDeck (j : Nat) : SameSDeck j (thueMorseA j) (thueMorseB j) := by
  induction j with
  | zero =>
      refine ⟨rfl, fun u hu => ?_⟩
      cases u with
      | nil => rfl
      | cons _ _ => simp at hu
  | succ j ih =>
      have hlenA := (thueMorse_lengths j).1
      have hlenB := (thueMorse_lengths j).2
      have hlen1 := thueMorse_lengths (j + 1)
      refine ⟨by omega, fun u hu => ?_⟩
      simp only [thueMorseA, thueMorseB, thueMorsePair]
      change subseqCount (thueMorseA j ++ thueMorseB j) u =
             subseqCount (thueMorseB j ++ thueMorseA j) u
      rw [subseqCount_append, subseqCount_append]
      simp only [splitSum, hu]
      -- Peel off i = 0 and i = j + 1
      have hpeel : ∀ (f g : List HookDir → Nat),
          sumRange 0 (j + 2) (fun i => f (u.take i) * g (u.drop i)) =
          f [] * g u +
          sumRange 1 j (fun i => f (u.take i) * g (u.drop i)) +
          f u * g [] := by
        intro f g
        rw [sumRange]
        simp only [List.take_zero, List.drop_zero]
        have hlast : ∀ (start count : Nat) (h : Nat → Nat),
            sumRange start (count + 1) h = sumRange start count h + h (start + count) := by
          intro start count h
          induction count generalizing start with
          | zero => simp [sumRange]
          | succ count ihc =>
              rw [sumRange_succ start (count + 1) h, sumRange_succ start count h]
              rw [ihc (start + 1)]
              have : start + 1 + count = start + (count + 1) := by omega
              rw [this]; omega
        rw [hlast 1 j]
        have hj1 : 1 + j = j + 1 := by omega
        rw [hj1, ← hu, List.take_length, List.drop_length]
        omega
      rw [hpeel (subseqCount (thueMorseA j)) (subseqCount (thueMorseB j))]
      rw [hpeel (subseqCount (thueMorseB j)) (subseqCount (thueMorseA j))]
      simp only [subseqCount, Nat.one_mul, Nat.mul_one]
      have hmid :
          sumRange 1 j (fun i => subseqCount (thueMorseA j) (u.take i) * subseqCount (thueMorseB j) (u.drop i)) =
          sumRange 1 j (fun i => subseqCount (thueMorseB j) (u.take i) * subseqCount (thueMorseA j) (u.drop i)) := by
        apply sumRange_congr
        intro i hi1 hi2
        have hjlen : j ≤ (thueMorseA j).length := by have := pow2_ge_succ j; omega
        have htlen : (u.take i).length = i := by simp [List.length_take]; omega
        have hdlen : (u.drop i).length = j + 1 - i := by simp [List.length_drop]; omega
        have h1 := (sameSDeck_le i j (thueMorseA j) (thueMorseB j) (by omega) hjlen ih).2 (u.take i) htlen
        have h2 := (sameSDeck_le (j + 1 - i) j (thueMorseA j) (thueMorseB j) (by omega) hjlen ih).2 (u.drop i) hdlen
        rw [h1, h2]
      rw [hmid]
      omega

theorem minorCount_hook_eq_of_le (k : Nat) (x x' : List HookDir)
    (hlen : x.length = x'.length) (hk : x.length ≤ k) :
    EqualMinorMultisets k (hookTableau x) (hookTableau x') := by
  induction hn : x.length generalizing x x' k with
  | zero =>
      have hx : x = [] := List.eq_nil_of_length_eq_zero hn
      have hx' : x' = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hx; subst hx'
      intro U; rfl
  | succ m ih =>
      cases k with
      | zero => omega
      | succ k =>
          cases x with
          | nil => simp at hn
          | cons a ws =>
              cases x' with
              | nil => simp at hlen hn
              | cons b ws' =>
                  have hwlen : ws.length = m := by simp at hn; exact hn
                  have hwlen' : ws'.length = m := by simp at hlen hn; omega
                  intro U
                  simp only [minorCount, hookTableau_totalCells]
                  rw [sumRange, sumRange, deleteEntry_hookTableau_one a ws, deleteEntry_hookTableau_one b ws']
                  rw [sumRange_shift 0 2 (a :: ws).length, sumRange_shift 0 2 (b :: ws').length]
                  have h1 : sumRange 0 (a :: ws).length
                      (fun i => minorCount k (deleteEntry (hookTableau (a :: ws)) (i + 2)) U) =
                      sumRange 0 (m + 1) (fun _ => minorCount k (hookTableau ws) U) := by
                    have hl : (a :: ws).length = m + 1 := by simp [hwlen]
                    rw [hl]
                    apply sumRange_congr
                    intro i _ hi
                    have hidx : i < (a :: ws).length := by omega
                    rw [deleteEntry_hookTableau_ge2 (a :: ws) i hidx]
                    have hel := eraseAt_length (a :: ws) i hidx
                    exact ih k (eraseAt (a :: ws) i) ws (by omega) (by omega) (by omega) U
                  have h2 : sumRange 0 (b :: ws').length
                      (fun i => minorCount k (deleteEntry (hookTableau (b :: ws')) (i + 2)) U) =
                      sumRange 0 (m + 1) (fun _ => minorCount k (hookTableau ws) U) := by
                    have hl : (b :: ws').length = m + 1 := by simp [hwlen']
                    rw [hl]
                    apply sumRange_congr
                    intro i _ hi
                    have hidx : i < (b :: ws').length := by omega
                    rw [deleteEntry_hookTableau_ge2 (b :: ws') i hidx]
                    have hel := eraseAt_length (b :: ws') i hidx
                    exact ih k (eraseAt (b :: ws') i) ws (by omega) (by omega) (by omega) U
                  rw [h1, h2]
                  have hhead := ih k ws ws' (by omega) (by omega) hwlen U
                  rw [hhead]

theorem not_injectiveMinorMultiset_of_le_succ (k n : Nat) (hn2 : 2 ≤ n) (hnk : n ≤ k + 1) :
    ¬ InjectiveMinorMultiset k n := by
  intro hinj
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let wR := List.replicate (m + 1) HookDir.R
  let wC := List.replicate (m + 1) HookDir.C
  have hlenR : wR.length + 1 = m + 2 := by simp [wR]
  have hlenC : wC.length + 1 = m + 2 := by simp [wC]
  have hTR : IsSYT (m + 2) (hookTableau wR) := by rw [← hlenR]; exact hookTableau_isSYT wR
  have hTC : IsSYT (m + 2) (hookTableau wC) := by rw [← hlenC]; exact hookTableau_isSYT wC
  have hmm := minorCount_hook_eq_of_le k wR wC (by simp [wR, wC]) (by simp [wR]; omega)
  have heq := hinj (hookTableau wR) (hookTableau wC) hTR hTC hmm
  have hw := hookTableau_injective heq
  have hhead := congrArg (fun l => listGetOpt l 0) hw
  simp [wR, wC, List.replicate_succ, listGetOpt] at hhead

theorem pow2_sub_mono (r s : Nat) (hr : 1 ≤ r) (hrs : r ≤ s) :
    2 ^ r + s ≤ 2 ^ s + r := by
  induction s with
  | zero => omega
  | succ s ih =>
      by_cases h : r = s + 1
      · subst h; omega
      · have h1 := ih (by omega)
        have h2 : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by omega)
        rw [Nat.pow_succ]
        omega

/-- OEIS A335892 length-16 binary pair sharing the same 5-deck (`0 -> R, 1 -> C`). -/
def oeisS5A : List HookDir :=
  [HookDir.R, HookDir.C, HookDir.C, HookDir.C, HookDir.C, HookDir.R, HookDir.R, HookDir.R,
   HookDir.C, HookDir.C, HookDir.C, HookDir.C, HookDir.C, HookDir.R, HookDir.R, HookDir.C]

/-- Second word of the OEIS A335892 length-16 pair sharing the same 5-deck. -/
def oeisS5B : List HookDir :=
  [HookDir.C, HookDir.R, HookDir.R, HookDir.C, HookDir.C, HookDir.C, HookDir.C, HookDir.C,
   HookDir.R, HookDir.R, HookDir.R, HookDir.C, HookDir.C, HookDir.C, HookDir.C, HookDir.R]

/-- OEIS A335892 length-30 binary pair sharing the same 6-deck (`0 -> R, 1 -> C`). -/
def oeisS6A : List HookDir :=
  [HookDir.R, HookDir.C, HookDir.C, HookDir.R, HookDir.R, HookDir.R, HookDir.R, HookDir.R,
   HookDir.C, HookDir.C, HookDir.C, HookDir.R, HookDir.R, HookDir.R, HookDir.R, HookDir.C,
   HookDir.R, HookDir.R, HookDir.R, HookDir.C, HookDir.C, HookDir.C, HookDir.R, HookDir.R,
   HookDir.R, HookDir.R, HookDir.R, HookDir.C, HookDir.C, HookDir.R]

/-- Second word of the OEIS A335892 length-30 pair sharing the same 6-deck. -/
def oeisS6B : List HookDir :=
  [HookDir.C, HookDir.R, HookDir.R, HookDir.R, HookDir.R, HookDir.C, HookDir.C, HookDir.C,
   HookDir.R, HookDir.R, HookDir.R, HookDir.R, HookDir.R, HookDir.C, HookDir.R, HookDir.C,
   HookDir.C, HookDir.R, HookDir.R, HookDir.R, HookDir.R, HookDir.R, HookDir.C, HookDir.C,
   HookDir.C, HookDir.R, HookDir.R, HookDir.R, HookDir.R, HookDir.C]

theorem oeisS5_sameDeck5 : SameSDeck 5 oeisS5A oeisS5B :=
  sameSDeck_of_check (by decide)

theorem oeisS6_sameDeck6 : SameSDeck 6 oeisS6A oeisS6B :=
  sameSDeck_of_check (by decide)

theorem theorem6_no_additive_multiset_bound :
    (∀ j : Nat, 1 ≤ j →
      (thueMorseA j).length = 2 ^ j ∧
      (thueMorseB j).length = 2 ^ j ∧
      thueMorseA j ≠ thueMorseB j ∧
      SameSDeck j (thueMorseA j) (thueMorseB j)) ∧
    (∀ s k n : Nat, 2 ≤ s → 2 ^ s ≤ k + s → 2 ≤ n → n ≤ k + s →
      ¬ InjectiveMinorMultiset k n) ∧
    (¬ ∃ c : Nat, ∀ k n : Nat, 1 ≤ k → k + c ≤ n → InjectiveMinorMultiset k n) ∧
    (∀ k : Nat, 11 ≤ k → ¬ InjectiveMinorMultiset k (k + 5)) ∧
    (∀ k : Nat, 24 ≤ k → ¬ InjectiveMinorMultiset k (k + 6)) := by
  have htm : ∀ j : Nat, 1 ≤ j →
      (thueMorseA j).length = 2 ^ j ∧
      (thueMorseB j).length = 2 ^ j ∧
      thueMorseA j ≠ thueMorseB j ∧
      SameSDeck j (thueMorseA j) (thueMorseB j) := by
    intro j _
    exact ⟨(thueMorse_lengths j).1, (thueMorse_lengths j).2, thueMorse_ne j, thueMorse_sameSDeck j⟩
  have hmain : ∀ s k n : Nat, 2 ≤ s → 2 ^ s ≤ k + s → 2 ≤ n → n ≤ k + s →
      ¬ InjectiveMinorMultiset k n := by
    intro s k n hs hks hn2 hns
    by_cases hsmall : n ≤ k + 1
    · exact not_injectiveMinorMultiset_of_le_succ k n hn2 hsmall
    · obtain ⟨r, rfl⟩ : ∃ r, n = k + r := ⟨n - k, by omega⟩
      have hr2 : 2 ≤ r := by omega
      have hrs : r ≤ s := by omega
      have hmono := pow2_sub_mono r s (by omega) hrs
      have h2r : 2 ^ r ≤ k + r := by omega
      have hpair := lemma10_kdeck_hook_bridge.2 r (2 ^ r) k (thueMorseA r) (thueMorseB r)
        hr2 (by have := pow2_ge_succ r; omega)
        (thueMorse_lengths r).1 (thueMorse_lengths r).2 (thueMorse_ne r)
        (thueMorse_sameSDeck r) h2r
      rcases hpair with ⟨z, z', w, w', hv, _, _, _, hpad⟩
      have hwlen : w.length + 1 = 2 ^ r := by
        have hlenA := (thueMorse_lengths r).1
        rw [hv] at hlenA; simp at hlenA; exact hlenA
      rcases hpad (List.replicate (k + r - 2 ^ r) HookDir.R) (by simp; omega) with ⟨hT, hT', hne, hmm, _⟩
      intro hinj
      exact hne (hinj _ _ hT hT' hmm)
  have hno_c : ¬ ∃ c : Nat, ∀ k n : Nat, 1 ≤ k → k + c ≤ n → InjectiveMinorMultiset k n := by
    rintro ⟨c, hc⟩
    let s := c + 2
    let k := 2 ^ s
    have hk1 : 1 ≤ k := Nat.one_le_pow s 2 (by omega)
    have h1 := hc k (k + s) hk1 (by omega)
    have h2 := hmain s k (k + s) (by omega) (by omega) (by omega) (Nat.le_refl _)
    exact h2 h1
  have hs5 : ∀ k : Nat, 11 ≤ k → ¬ InjectiveMinorMultiset k (k + 5) := by
    intro k hk
    have hpair := lemma10_kdeck_hook_bridge.2 5 16 k oeisS5A oeisS5B
      (by omega) (by omega) rfl rfl (by decide) oeisS5_sameDeck5 (by omega)
    rcases hpair with ⟨z, z', w, w', hv, _, _, _, hpad⟩
    have hwlen : w.length + 1 = 16 := by
      have : (z :: w).length = 16 := by rw [← hv]; rfl
      simpa using this
    rcases hpad (List.replicate (k + 5 - 16) HookDir.R) (by simp; omega) with ⟨hT, hT', hne, hmm, _⟩
    intro hinj; exact hne (hinj _ _ hT hT' hmm)
  have hs6 : ∀ k : Nat, 24 ≤ k → ¬ InjectiveMinorMultiset k (k + 6) := by
    intro k hk
    have hpair := lemma10_kdeck_hook_bridge.2 6 30 k oeisS6A oeisS6B
      (by omega) (by omega) rfl rfl (by decide) oeisS6_sameDeck6 (by omega)
    rcases hpair with ⟨z, z', w, w', hv, _, _, _, hpad⟩
    have hwlen : w.length + 1 = 30 := by
      have : (z :: w).length = 30 := by rw [← hv]; rfl
      simpa using this
    rcases hpad (List.replicate (k + 6 - 30) HookDir.R) (by simp; omega) with ⟨hT, hT', hne, hmm, _⟩
    intro hinj; exact hne (hinj _ _ hT hT' hmm)
  exact ⟨htm, hmain, hno_c, hs5, hs6⟩

end SytHookConjectureRefutation

