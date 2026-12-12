/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.Basic

/-!
# Two-Row Ballot Theory, General Lower Bound `N(k) ≥ 3k`, Propagation, and `k = 4` Sharpness

Pure-kernel Lean 4 proofs (zero Mathlib, zero `sorry`, zero `native_decide`) of:
* **Claim L7 (`lemma7_two_row_deletion`)**: two-row ballot word construction and jeu de taquin
  deletion rule (injectivity and surjectivity of the full bijection are proved separately
  outside `comparator.json` by `ballotTableau_injective_of_isBallot` in this module and
  `MaxLean.exists_ballot_of_twoRow` in `MaxLeanTwoRowEngine.lean`);
* **Claim T4 (`theorem4_general_lower_bound`)**: explicit two-row block-word family of size
  `3k - 1` proving `N(k) ≥ N_2(k) ≥ 3k` for every `k ≥ 2` and non-injectivity on `YT_2(n)`
  and `YT(n)` for every `2 ≤ n ≤ 3k - 1`;
* **Claim T8ab (`theorem8ab_two_row_propagation`)**: two-row injectivity propagation from
  `n₀ ≥ 3k - 1` to all `n ≥ n₀` and sharpness bound;
* **Claim T2a (`theorem2_k4_lower_bound`)**: sharp lower bound `N(4) ≥ 13` via the explicit
  12-entry pair `k4CounterTableauA, k4CounterTableauB`.
-/

@[expose] public section

namespace SytHookConjectureRefutation

/-! ### 1. Ballot Projections, Prefix Counts, and `IsTwoRowSYT` -/

def ballotTop (next : Nat) : List RowDir → List Nat
  | [] => []
  | RowDir.T :: ws => next :: ballotTop (next + 1) ws
  | RowDir.B :: ws => ballotTop (next + 1) ws

def ballotBot (next : Nat) : List RowDir → List Nat
  | [] => []
  | RowDir.T :: ws => ballotBot (next + 1) ws
  | RowDir.B :: ws => next :: ballotBot (next + 1) ws

def countDir (d : RowDir) : List RowDir → Nat
  | [] => 0
  | x :: xs => (if x = d then 1 else 0) + countDir d xs

def insertAt {α : Type} : List α → Nat → α → List α
  | xs, 0, v => v :: xs
  | [], _ + 1, v => [v]
  | x :: xs, i + 1, v => x :: insertAt xs i v

theorem ballotTableauAux_eq (next : Nat) (top bot : List Nat) (w : List RowDir) :
    ballotTableauAux next top bot w =
      let t := top ++ ballotTop next w
      let b := bot ++ ballotBot next w
      if b.isEmpty then (if t.isEmpty then [] else [t]) else [t, b] := by
  induction w generalizing next top bot with
  | nil => simp [ballotTableauAux, ballotTop, ballotBot]
  | cons d ws ih =>
      cases d <;> simp only [ballotTableauAux, ballotTop, ballotBot, ih] <;> simp [List.append_assoc]

theorem ballotTableau_eq (w : List RowDir) :
    ballotTableau w =
      let t := ballotTop 1 w
      let b := ballotBot 1 w
      if b.isEmpty then (if t.isEmpty then [] else [t]) else [t, b] := by
  simpa [ballotTableau] using ballotTableauAux_eq 1 [] [] w

theorem ballotTop_length (next : Nat) (w : List RowDir) :
    (ballotTop next w).length = countDir RowDir.T w := by
  induction w generalizing next with
  | nil => rfl
  | cons d _ ih => cases d <;> simp [ballotTop, countDir, ih]; omega

theorem ballotBot_length (next : Nat) (w : List RowDir) :
    (ballotBot next w).length = countDir RowDir.B w := by
  induction w generalizing next with
  | nil => rfl
  | cons d _ ih => cases d <;> simp [ballotBot, countDir, ih]; omega

theorem countDir_sum (w : List RowDir) :
    countDir RowDir.T w + countDir RowDir.B w = w.length := by
  induction w with
  | nil => rfl
  | cons d _ ih => cases d <;> simp [countDir] <;> omega

theorem countDir_append (d : RowDir) (u v : List RowDir) :
    countDir d (u ++ v) = countDir d u + countDir d v := by
  induction u with
  | nil => simp [countDir]
  | cons _ _ ih => simp [countDir, ih]; omega

theorem isBallotFrom_counts {t b : Nat} {w : List RowDir}
    (hle : b ≤ t) (hb : IsBallotFrom t b w) :
    b + countDir RowDir.B w ≤ t + countDir RowDir.T w := by
  induction w generalizing t b with
  | nil => simp [countDir]; exact hle
  | cons d _ ih =>
      cases d with
      | T =>
          have := ih (t := t + 1) (b := b) (by omega) hb
          simp only [countDir, ↓reduceIte, show RowDir.T ≠ RowDir.B by decide] at this ⊢; omega
      | B =>
          have := ih (t := t) (b := b + 1) (by have := hb.1; omega) hb.2
          simp only [countDir, ↓reduceIte, show RowDir.B ≠ RowDir.T by decide] at this ⊢; omega

theorem isBallot_bot_le_top {w : List RowDir} (hb : IsBallot w) :
    (ballotBot 1 w).length ≤ (ballotTop 1 w).length := by
  rw [ballotBot_length, ballotTop_length]
  have := isBallotFrom_counts (Nat.le_refl 0) hb; omega

theorem isBallotFrom_mono {t₁ b₁ t₂ b₂ : Nat} {w : List RowDir}
    (h : b₂ + t₁ ≤ b₁ + t₂) (hb : IsBallotFrom t₁ b₁ w) :
    IsBallotFrom t₂ b₂ w := by
  induction w generalizing t₁ b₁ t₂ b₂ with
  | nil => trivial
  | cons d _ ih =>
      cases d with
      | T => exact ih (t₁ := t₁ + 1) (b₁ := b₁) (t₂ := t₂ + 1) (b₂ := b₂) (by omega) hb
      | B => exact ⟨by have := hb.1; omega,
                    ih (t₁ := t₁) (b₁ := b₁ + 1) (t₂ := t₂) (b₂ := b₂ + 1) (by omega) hb.2⟩

theorem isBallotFrom_append_iff (t b : Nat) (u v : List RowDir) :
    IsBallotFrom t b (u ++ v) ↔
      IsBallotFrom t b u ∧ IsBallotFrom (t + countDir RowDir.T u) (b + countDir RowDir.B u) v := by
  induction u generalizing t b with
  | nil => simp [IsBallotFrom, countDir]
  | cons d us ih =>
      cases d with
      | T =>
          simp only [List.cons_append, IsBallotFrom, ih, countDir, ↓reduceIte,
            show RowDir.T ≠ RowDir.B by decide, Nat.zero_add]
          rw [show t + 1 + countDir RowDir.T us = t + (1 + countDir RowDir.T us) by omega]
      | B =>
          simp only [List.cons_append, IsBallotFrom, ih, countDir, ↓reduceIte,
            show RowDir.B ≠ RowDir.T by decide, Nat.zero_add]
          rw [show b + 1 + countDir RowDir.B us = b + (1 + countDir RowDir.B us) by omega, and_assoc]

theorem ballotTop_bounds (next : Nat) (w : List RowDir) (c e : Nat)
    (h : listGetOpt (ballotTop next w) c = some e) :
    next ≤ e ∧ e < next + w.length := by
  induction w generalizing next c with
  | nil => simp [ballotTop, listGetOpt] at h
  | cons d _ ih =>
      cases d with
      | T =>
          cases c with
          | zero => simp [ballotTop, listGetOpt] at h; subst h; simp
          | succ c' =>
              simp only [ballotTop, listGetOpt] at h
              have := ih (next + 1) c' h; simp; omega
      | B =>
          simp only [ballotTop] at h
          have := ih (next + 1) c h; simp; omega

theorem ballotBot_bounds (next : Nat) (w : List RowDir) (c e : Nat)
    (h : listGetOpt (ballotBot next w) c = some e) :
    next ≤ e ∧ e < next + w.length := by
  induction w generalizing next c with
  | nil => simp [ballotBot, listGetOpt] at h
  | cons d _ ih =>
      cases d with
      | T =>
          simp only [ballotBot] at h
          have := ih (next + 1) c h; simp; omega
      | B =>
          cases c with
          | zero => simp [ballotBot, listGetOpt] at h; subst h; simp
          | succ c' =>
              simp only [ballotBot, listGetOpt] at h
              have := ih (next + 1) c' h; simp; omega

theorem ballotTop_strict (next : Nat) (w : List RowDir) (c e₁ e₂ : Nat)
    (h1 : listGetOpt (ballotTop next w) c = some e₁)
    (h2 : listGetOpt (ballotTop next w) (c + 1) = some e₂) : e₁ < e₂ := by
  induction w generalizing next c with
  | nil => simp [ballotTop, listGetOpt] at h1
  | cons d ws ih =>
      cases d with
      | T =>
          cases c with
          | zero =>
              simp only [ballotTop, listGetOpt] at h1 h2
              injection h1 with h1'; subst h1'
              have := ballotTop_bounds (next + 1) ws 0 e₂ h2; omega
          | succ c' => exact ih (next + 1) c' h1 h2
      | B => exact ih (next + 1) c h1 h2

theorem ballotBot_strict (next : Nat) (w : List RowDir) (c e₁ e₂ : Nat)
    (h1 : listGetOpt (ballotBot next w) c = some e₁)
    (h2 : listGetOpt (ballotBot next w) (c + 1) = some e₂) : e₁ < e₂ := by
  induction w generalizing next c with
  | nil => simp [ballotBot, listGetOpt] at h1
  | cons d ws ih =>
      cases d with
      | T => exact ih (next + 1) c h1 h2
      | B =>
          cases c with
          | zero =>
              simp only [ballotBot, listGetOpt] at h1 h2
              injection h1 with h1'; subst h1'
              have := ballotBot_bounds (next + 1) ws 0 e₂ h2; omega
          | succ c' => exact ih (next + 1) c' h1 h2

theorem listGetOpt_strict_inj {xs : List Nat}
    (hinc : ∀ c a b, listGetOpt xs c = some a → listGetOpt xs (c + 1) = some b → a < b)
    {i j a b : Nat} (hlt : i < j) (h1 : listGetOpt xs i = some a) (h2 : listGetOpt xs j = some b) :
    a < b := by
  have hstep : ∀ d e, listGetOpt xs (i + d + 1) = some e → a < e := by
    intro d
    induction d with
    | zero => intro e he; exact hinc i a e h1 he
    | succ d' ih =>
        intro e he
        have hlt_len : i + d' + 1 < xs.length := by have := listGetOpt_length_lt he; omega
        rcases (listGetOpt_isSome_iff xs (i + d' + 1)).mpr hlt_len with ⟨em, hem⟩
        have h1' := ih em hem
        have h2' := hinc (i + d' + 1) em e hem he
        omega
  rw [show j = i + (j - i - 1) + 1 by omega] at h2
  exact hstep (j - i - 1) b h2

theorem ballotTop_bot_disjoint (next : Nat) (w : List RowDir) (c₁ c₂ e : Nat)
    (h1 : listGetOpt (ballotTop next w) c₁ = some e)
    (h2 : listGetOpt (ballotBot next w) c₂ = some e) : False := by
  induction w generalizing next c₁ c₂ with
  | nil => simp [ballotTop, listGetOpt] at h1
  | cons d ws ih =>
      cases d with
      | T =>
          cases c₁ with
          | zero =>
              simp only [ballotTop, listGetOpt] at h1; injection h1 with he; subst he
              have := ballotBot_bounds (next + 1) ws c₂ next h2; omega
          | succ c₁' => exact ih (next + 1) c₁' c₂ h1 h2
      | B =>
          cases c₂ with
          | zero =>
              simp only [ballotBot, listGetOpt] at h2; injection h2 with he; subst he
              have := ballotTop_bounds (next + 1) ws c₁ next h1; omega
          | succ c₂' => exact ih (next + 1) c₁ c₂' h1 h2

theorem ballot_entry_rank (next : Nat) (w : List RowDir) (idx : Nat) (h : idx < w.length) :
    (listGetOpt w idx = some RowDir.T →
      listGetOpt (ballotTop next w) (countDir RowDir.T (w.take idx)) = some (next + idx)) ∧
    (listGetOpt w idx = some RowDir.B →
      listGetOpt (ballotBot next w) (countDir RowDir.B (w.take idx)) = some (next + idx)) := by
  induction w generalizing next idx with
  | nil => simp at h
  | cons d ws ih =>
      cases idx with
      | zero =>
          cases d <;> simp [listGetOpt, ballotTop, ballotBot, countDir]
      | succ idx' =>
          have h' : idx' < ws.length := by simp at h; omega
          have hih := ih (next + 1) idx' h'
          have hadd : next + 1 + idx' = next + (idx' + 1) := by omega
          cases d with
          | T =>
              simp only [listGetOpt, List.take_succ_cons, countDir, ↓reduceIte,
                show RowDir.T ≠ RowDir.B by decide, Nat.zero_add, ballotTop, ballotBot]
              refine ⟨fun ht => ?_, fun hb => ?_⟩
              · rw [show 1 + countDir RowDir.T (ws.take idx') = countDir RowDir.T (ws.take idx') + 1 by omega]
                simpa [listGetOpt, hadd] using hih.1 ht
              · simpa [hadd] using hih.2 hb
          | B =>
              simp only [listGetOpt, List.take_succ_cons, countDir, ↓reduceIte,
                show RowDir.B ≠ RowDir.T by decide, Nat.zero_add, ballotTop, ballotBot]
              refine ⟨fun ht => ?_, fun hb => ?_⟩
              · simpa [hadd] using hih.1 ht
              · rw [show 1 + countDir RowDir.B (ws.take idx') = countDir RowDir.B (ws.take idx') + 1 by omega]
                simpa [listGetOpt, hadd] using hih.2 hb

theorem ballot_top_lt_bot_gen (next t b : Nat) (w : List RowDir) (hb : IsBallotFrom t b w) :
    ∀ c e₁ e₂, t ≤ b + c →
      listGetOpt (ballotTop next w) (b + c - t) = some e₁ →
      listGetOpt (ballotBot next w) c = some e₂ →
      e₁ < e₂ := by
  induction w generalizing next t b with
  | nil => intro _ _ _ _ _ h2; simp [ballotBot, listGetOpt] at h2
  | cons d ws ih =>
      cases d with
      | T =>
          intro c e₁ e₂ hle h1 h2
          simp only [ballotBot] at h2
          by_cases heq : b + c = t
          · have hz : b + c - t = 0 := by omega
            rw [hz] at h1; simp only [ballotTop, listGetOpt] at h1
            injection h1 with he1; subst he1
            have := ballotBot_bounds (next + 1) ws c e₂ h2; omega
          · have hsub : b + c - t = (b + c - (t + 1)) + 1 := by omega
            rw [hsub] at h1; simp only [ballotTop, listGetOpt] at h1
            exact ih (next + 1) (t + 1) b hb c e₁ e₂ (by omega) h1 h2
      | B =>
          intro c e₁ e₂ hle h1 h2
          have hblt := hb.1
          cases c with
          | zero => omega
          | succ c' =>
              simp only [ballotTop, ballotBot, listGetOpt] at h1 h2
              have hsub : b + (c' + 1) - t = (b + 1) + c' - t := by omega
              rw [hsub] at h1
              exact ih (next + 1) t (b + 1) hb.2 c' e₁ e₂ (by omega) h1 h2

theorem ballotTableau_isTwoRowSYT (w : List RowDir) (hb : IsBallot w) :
    IsTwoRowSYT w.length (ballotTableau w) := by
  rw [ballotTableau_eq]
  have hble : (ballotBot 1 w).length ≤ (ballotTop 1 w).length := isBallot_bot_le_top hb
  have hsum : (ballotTop 1 w).length + (ballotBot 1 w).length = w.length := by
    rw [ballotTop_length, ballotBot_length]; exact countDir_sum w
  have hentry : ∀ r c, entryAt
      (if (ballotBot 1 w).isEmpty then (if (ballotTop 1 w).isEmpty then [] else [ballotTop 1 w])
       else [ballotTop 1 w, ballotBot 1 w]) r c =
      match r with
      | 0 => listGetOpt (ballotTop 1 w) c
      | 1 => listGetOpt (ballotBot 1 w) c
      | _ + 2 => none := by
    intro r c
    cases hbot : ballotBot 1 w with
    | nil =>
        cases htop : ballotTop 1 w with
        | nil => cases r with | zero => simp [entryAt, listGetOpt] | succ r' => cases r' <;> simp [entryAt, listGetOpt]
        | cons _ _ => cases r with | zero => simp [entryAt, listGetOpt] | succ r' => cases r' <;> simp [entryAt, listGetOpt]
    | cons _ _ => cases r with | zero => simp [entryAt, listGetOpt] | succ r' => cases r' <;> simp [entryAt, listGetOpt]
  have hlen2 : (if (ballotBot 1 w).isEmpty then (if (ballotTop 1 w).isEmpty then [] else [ballotTop 1 w])
      else [ballotTop 1 w, ballotBot 1 w]).length ≤ 2 := by
    cases ballotBot 1 w <;> cases ballotTop 1 w <;> simp
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hlen2⟩
  · cases hbot : ballotBot 1 w with
    | nil =>
        cases htop : ballotTop 1 w with
        | nil => simp [shape, IsYoungDiagram]
        | cons _ _ => simp [shape, IsYoungDiagram]
    | cons b bs =>
        cases htop : ballotTop 1 w with
        | nil => rw [hbot, htop] at hble; simp at hble
        | cons t ts =>
            rw [hbot, htop] at hble
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, shape, List.map_cons,
              List.map_nil, IsYoungDiagram, List.length_cons] at hble ⊢
            omega
  · intro r c e he; rw [hentry] at he
    cases r with
    | zero => have := ballotTop_bounds 1 w c e he; omega
    | succ r' => cases r' with | zero => have := ballotBot_bounds 1 w c e he; omega | succ _ => simp at he
  · intro m hm1 hmn
    have hidx : m - 1 < w.length := by omega
    have hrank := ballot_entry_rank 1 w (m - 1) hidx
    have hm_eq : 1 + (m - 1) = m := by omega
    cases hgetw : listGetOpt w (m - 1) with
    | none => have := (listGetOpt_none_iff w (m - 1)).mp hgetw; omega
    | some d =>
        cases d with
        | T =>
            have htopm := hrank.1 hgetw; rw [hm_eq] at htopm
            refine ⟨0, countDir RowDir.T (w.take (m - 1)), by rw [hentry]; exact htopm, ?_⟩
            intro r' c' h'; rw [hentry] at h'
            cases r' with
            | zero =>
                refine ⟨rfl, ?_⟩
                by_cases hne : c' = countDir RowDir.T (w.take (m - 1))
                · exact hne
                · cases Nat.lt_or_gt_of_ne hne with
                  | inl hlt => have := listGetOpt_strict_inj (ballotTop_strict 1 w) hlt h' htopm; omega
                  | inr hgt => have := listGetOpt_strict_inj (ballotTop_strict 1 w) hgt htopm h'; omega
            | succ r'' =>
                cases r'' with
                | zero => exact False.elim (ballotTop_bot_disjoint 1 w _ c' m htopm h')
                | succ _ => simp at h'
        | B =>
            have hbotm := hrank.2 hgetw; rw [hm_eq] at hbotm
            refine ⟨1, countDir RowDir.B (w.take (m - 1)), by rw [hentry]; exact hbotm, ?_⟩
            intro r' c' h'; rw [hentry] at h'
            cases r' with
            | zero => exact False.elim (ballotTop_bot_disjoint 1 w c' _ m h' hbotm)
            | succ r'' =>
                cases r'' with
                | zero =>
                    refine ⟨rfl, ?_⟩
                    by_cases hne : c' = countDir RowDir.B (w.take (m - 1))
                    · exact hne
                    · cases Nat.lt_or_gt_of_ne hne with
                      | inl hlt => have := listGetOpt_strict_inj (ballotBot_strict 1 w) hlt h' hbotm; omega
                      | inr hgt => have := listGetOpt_strict_inj (ballotBot_strict 1 w) hgt hbotm h'; omega
                | succ _ => simp at h'
  · intro r c e₁ e₂ h1 h2; rw [hentry] at h1 h2
    cases r with
    | zero => exact ballotTop_strict 1 w c e₁ e₂ h1 h2
    | succ r' => cases r' with | zero => exact ballotBot_strict 1 w c e₁ e₂ h1 h2 | succ _ => simp at h1
  · intro r c e₁ e₂ h1 h2; rw [hentry] at h1 h2
    cases r with
    | zero => exact ballot_top_lt_bot_gen 1 0 0 w hb c e₁ e₂ (Nat.zero_le _) (by simpa using h1) h2
    | succ r' => cases r' <;> simp at h2

/-! ### 2. Two-Row `slideLoop`, `flipFirstNeg`, and Claim L7 (`lemma7_two_row_deletion`) -/

def findLift (top bot : List Nat) (fuel c : Nat) : Option Nat :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
      match listGetOpt bot c with
      | none => none
      | some bv =>
          match listGetOpt top c with
          | none => some c
          | some tv => if tv < bv then findLift top bot fuel' (c + 1) else some c

theorem listGetOpt_eraseAt_lt {α : Type} (xs : List α) (i j : Nat) (h : j < i) :
    listGetOpt (eraseAt xs i) j = listGetOpt xs j := by
  induction xs generalizing i j with
  | nil => rfl
  | cons _ _ ih =>
      cases i with
      | zero => omega
      | succ i' =>
          cases j with
          | zero => rfl
          | succ j' => exact ih i' j' (by omega)

theorem listGetOpt_eraseAt_ge {α : Type} (xs : List α) (i j : Nat) (h : i ≤ j) :
    listGetOpt (eraseAt xs i) j = listGetOpt xs (j + 1) := by
  induction xs generalizing i j with
  | nil => rfl
  | cons _ _ ih =>
      cases i with
      | zero => rfl
      | succ i' =>
          cases j with
          | zero => omega
          | succ j' => exact ih i' j' (by omega)

theorem eraseAt_length_basic {α : Type} (xs : List α) (i : Nat) (h : i < xs.length) :
    (eraseAt xs i).length + 1 = xs.length := by
  induction xs generalizing i with
  | nil => simp at h
  | cons _ _ ih =>
      cases i with
      | zero => simp [eraseAt]
      | succ i' => simp only [eraseAt, List.length_cons]; have := ih i' (by simp at h; omega); omega

theorem eraseAt_map_comm {α β : Type} (f : α → β) (xs : List α) (i : Nat) :
    (eraseAt xs i).map f = eraseAt (xs.map f) i := by
  induction xs generalizing i with
  | nil => rfl
  | cons _ _ ih => cases i <;> simp [eraseAt, ih]

theorem insertAt_map_comm {α β : Type} (f : α → β) (xs : List α) (i : Nat) (v : α) :
    (insertAt xs i v).map f = insertAt (xs.map f) i (f v) := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons _ _ ih => cases i <;> simp [insertAt, ih]

theorem listSet_eraseAt_shift {α : Type} (xs : List α) (c : Nat) (v : α)
    (h1 : c + 1 < xs.length) (hv : listGetOpt xs (c + 1) = some v) :
    eraseAt (listSet xs c v) (c + 1) = eraseAt xs c := by
  induction xs generalizing c with
  | nil => simp at h1
  | cons a rest ih =>
      cases c with
      | zero =>
          cases rest with
          | nil => simp at h1
          | cons b bs => simp [listGetOpt] at hv; subst hv; rfl
      | succ c' =>
          simp only [listSet, eraseAt]
          congr 1; exact ih c' (by simp at h1; omega) hv

theorem listDropLast_eq_eraseAt_last {α : Type} (xs : List α) (c : Nat) (h : c + 1 = xs.length) :
    listDropLast xs = eraseAt xs c := by
  induction xs generalizing c with
  | nil => simp at h
  | cons _ as ih =>
      cases as with
      | nil => cases c with | zero => rfl | succ _ => simp at h
      | cons _ _ =>
          cases c with
          | zero => simp at h
          | succ c' => simp only [listDropLast, eraseAt]; congr 1; exact ih c' (by simp at h ⊢; omega)

theorem listSet_eq_insertAt_eraseAt {α : Type} (xs : List α) (c : Nat) (v : α) (h : c < xs.length) :
    listSet xs c v = insertAt (eraseAt xs c) c v := by
  induction xs generalizing c with
  | nil => simp at h
  | cons _ _ ih =>
      cases c with
      | zero => simp [listSet, eraseAt, insertAt]
      | succ c' => simp only [listSet, eraseAt, insertAt]; congr 1; exact ih c' (by simp at h; omega)

theorem slideLoop_single_row (fuel c : Nat) (top : List Nat)
    (hc : c < top.length) (hfuel : top.length ≤ c + fuel) :
    slideLoop fuel [top] 0 c =
      let t' := eraseAt top c
      if t'.isEmpty then [] else [t'] := by
  induction fuel generalizing c top with
  | zero => omega
  | succ fuel' ih =>
      simp only [slideLoop]
      have hD : entryAt [top] 1 c = none := rfl
      rw [hD]
      cases hR : entryAt [top] 0 (c + 1) with
      | none =>
          simp only [entryAt, listGetOpt] at hR
          have hge := (listGetOpt_none_iff top (c + 1)).mp hR
          have hdl := listDropLast_eq_eraseAt_last top c (by omega)
          simp [removeRowLast, hdl]
      | some vR =>
          simp only [entryAt, listGetOpt] at hR
          have hlt := listGetOpt_length_lt hR
          have hlen := listSet_length top c vR
          have hres := ih (c + 1) (listSet top c vR) (by omega) (by omega)
          simp only [setCell] at hres ⊢
          rw [hres, listSet_eraseAt_shift top c vR hlt hR]

theorem slideLoop_row1 (fuel c : Nat) (top bot : List Nat)
    (hc : c < bot.length) (hfuel : bot.length ≤ c + fuel) :
    slideLoop fuel [top, bot] 1 c =
      let b' := eraseAt bot c
      if b'.isEmpty then [top] else [top, b'] := by
  induction fuel generalizing c bot with
  | zero => omega
  | succ fuel' ih =>
      simp only [slideLoop]
      have hD : entryAt [top, bot] 2 c = none := rfl
      rw [hD]
      cases hR : entryAt [top, bot] 1 (c + 1) with
      | none =>
          simp only [entryAt, listGetOpt] at hR
          have hge := (listGetOpt_none_iff bot (c + 1)).mp hR
          have hdl := listDropLast_eq_eraseAt_last bot c (by omega)
          cases hbe : (eraseAt bot c).isEmpty <;> simp [removeRowLast, hdl, hbe]
      | some vR =>
          simp only [entryAt, listGetOpt] at hR
          have hlt := listGetOpt_length_lt hR
          have hlen := listSet_length bot c vR
          have hres := ih (c + 1) (listSet bot c vR) (by omega) (by omega)
          simp only [setCell] at hres ⊢
          rw [hres, listSet_eraseAt_shift bot c vR hlt hR]

theorem slideLoop_row0_twoRow (fuel c : Nat) (top bot : List Nat)
    (hbot_ne : bot ≠ []) (hc : c < top.length) (hfuel : top.length + bot.length ≤ c + fuel) :
    slideLoop fuel [top, bot] 0 c =
      let top' := eraseAt top c
      match findLift top' bot fuel c with
      | none => [top', bot]
      | some j =>
          match listGetOpt bot j with
          | none => [top', bot]
          | some bv =>
              let tNew := insertAt top' j bv
              let bNew := eraseAt bot j
              if bNew.isEmpty then [tNew] else [tNew, bNew] := by
  induction fuel generalizing c top with
  | zero => omega
  | succ fuel' ih =>
      simp only [slideLoop, findLift]
      have htop_c : listGetOpt (eraseAt top c) c = listGetOpt top (c + 1) :=
        listGetOpt_eraseAt_ge top c c (Nat.le_refl c)
      cases hD : listGetOpt bot c with
      | none =>
          simp only [entryAt, listGetOpt]
          rw [hD]
          cases hR : listGetOpt top (c + 1) with
          | none =>
              have hge := (listGetOpt_none_iff top (c + 1)).mp hR
              have hdl := listDropLast_eq_eraseAt_last top c (by omega)
              have hbot_ge := (listGetOpt_none_iff bot c).mp hD
              have hne : (eraseAt top c).isEmpty = false := by
                cases ht : eraseAt top c with
                | nil =>
                    have hlen := eraseAt_length_basic top c hc
                    rw [ht] at hlen; simp at hlen
                    have hc0 : c = 0 := by omega
                    subst hc0; simp at hbot_ge
                    cases bot with | nil => exact False.elim (hbot_ne rfl) | cons _ _ => simp at hbot_ge
                | cons _ _ => rfl
              simp [removeRowLast, hdl, hne]
          | some vR =>
              have hlt := listGetOpt_length_lt hR
              have hlen := listSet_length top c vR
              have hshift := listSet_eraseAt_shift top c vR hlt hR
              have hres := ih (c + 1) (listSet top c vR) (by omega) (by omega)
              simp only [setCell] at hres ⊢
              rw [hres, hshift]
              have hnone : findLift (eraseAt top c) bot fuel' (c + 1) = none := by
                have hbot_ge := (listGetOpt_none_iff bot c).mp hD
                cases fuel' with
                | zero => rfl
                | succ _ =>
                    simp only [findLift]
                    rw [(listGetOpt_none_iff bot (c + 1)).mpr (by omega)]
              rw [hnone]
      | some bv =>
          simp only [entryAt, listGetOpt]
          rw [hD, htop_c]
          cases hR : listGetOpt top (c + 1) with
          | none =>
              have hblt := listGetOpt_length_lt hD
              simp only [setCell]
              rw [slideLoop_row1 fuel' c (listSet top c bv) bot hblt (by omega)]
              simp only [hD, listSet_eq_insertAt_eraseAt top c bv hc]
          | some tv =>
              by_cases hlt : tv < bv
              · simp only [hlt, ↓reduceIte, setCell]
                have htlt := listGetOpt_length_lt hR
                have hlen := listSet_length top c tv
                have hshift := listSet_eraseAt_shift top c tv htlt hR
                have hres := ih (c + 1) (listSet top c tv) (by omega) (by omega)
                rw [hres, hshift]
              · simp only [hlt, ↓reduceIte, setCell]
                have hblt := listGetOpt_length_lt hD
                rw [slideLoop_row1 fuel' c (listSet top c bv) bot hblt (by omega)]
                simp only [hD, listSet_eq_insertAt_eraseAt top c bv hc]

theorem findLift_ge_eq_of_prefix_lt (top bot : List Nat) (fuel₁ fuel₂ c₀ : Nat)
    (hf1 : bot.length ≤ fuel₁) (hf2 : bot.length ≤ c₀ + fuel₂)
    (hpre : ∀ j, j < c₀ → ∀ bv, listGetOpt bot j = some bv →
      ∃ tv, listGetOpt top j = some tv ∧ tv < bv) :
    findLift top bot fuel₁ 0 = findLift top bot fuel₂ c₀ := by
  have hgen : ∀ c₀ k f₁ f₂, bot.length ≤ k + f₁ → bot.length ≤ k + c₀ + f₂ →
      (∀ j, k ≤ j → j < k + c₀ → ∀ bv, listGetOpt bot j = some bv →
        ∃ tv, listGetOpt top j = some tv ∧ tv < bv) →
      findLift top bot f₁ k = findLift top bot f₂ (k + c₀) := by
    intro c₀
    induction c₀ with
    | zero =>
        intro k f₁ f₂ hf1' hf2' _
        have heq_fuel : ∀ m a b, bot.length ≤ m + a → bot.length ≤ m + b →
            findLift top bot a m = findLift top bot b m := by
          intro m a b
          induction a generalizing m b with
          | zero =>
              intro ha _
              cases b with
              | zero => rfl
              | succ _ => simp only [findLift]; rw [(listGetOpt_none_iff bot m).mpr (by omega)]
          | succ a' iha =>
              intro ha hb
              cases b with
              | zero => simp only [findLift]; rw [(listGetOpt_none_iff bot m).mpr (by omega)]
              | succ b' =>
                  simp only [findLift]
                  cases listGetOpt bot m with
                  | none => rfl
                  | some bv =>
                      cases listGetOpt top m with
                      | none => rfl
                      | some tv =>
                          by_cases hlt : tv < bv
                          · simp only [hlt, ↓reduceIte]; exact iha (m + 1) b' (by omega) (by omega)
                          · simp only [hlt, ↓reduceIte]
        simpa using heq_fuel k f₁ f₂ hf1' (by simpa using hf2')
    | succ c₀' ihc =>
        intro k f₁ f₂ hf1' hf2' hpre'
        cases f₁ with
        | zero =>
            have hge : bot.length ≤ k := by omega
            cases f₂ with
            | zero => rfl
            | succ _ =>
                simp only [findLift]
                rw [(listGetOpt_none_iff bot (k + (c₀' + 1))).mpr (by omega)]
        | succ f₁' =>
            simp only [findLift]
            cases hb : listGetOpt bot k with
            | none =>
                have hge := (listGetOpt_none_iff bot k).mp hb
                cases f₂ with
                | zero => rfl
                | succ _ =>
                    simp only [findLift]
                    rw [(listGetOpt_none_iff bot (k + (c₀' + 1))).mpr (by omega)]
            | some bv =>
                rcases hpre' k (Nat.le_refl _) (by omega) bv hb with ⟨tv, htv, hlt⟩
                rw [htv]; simp only [hlt, ↓reduceIte]
                have hstep := ihc (k + 1) f₁' f₂ (by omega) (by omega)
                  (fun j hj1 hj2 => hpre' j (by omega) (by omega))
                rw [show k + 1 + c₀' = k + (c₀' + 1) by omega] at hstep
                exact hstep
  simpa using hgen c₀ 0 fuel₁ fuel₂ (by simpa using hf1) (by simpa using hf2)
    (fun j _ hj2 => hpre j (by simpa using hj2))

theorem findLift_map_mono (f : Nat → Nat) (top bot : List Nat) (fuel c : Nat)
    (hmono : ∀ i j a b, listGetOpt top i = some a → listGetOpt bot j = some b → (f a < f b ↔ a < b)) :
    findLift (top.map f) (bot.map f) fuel c = findLift top bot fuel c := by
  induction fuel generalizing c with
  | zero => rfl
  | succ fuel' ih =>
      simp only [findLift, listGetOpt_map]
      cases hb : listGetOpt bot c with
      | none => rfl
      | some bv =>
          cases ht : listGetOpt top c with
          | none => rfl
          | some tv =>
              simp only [Option.map_some, hmono c c tv bv ht hb]
              split
              · exact ih (c + 1)
              · rfl

theorem ballotTop_eraseAt (next : Nat) (w : List RowDir) (idx : Nat) (h : idx < w.length) :
    (listGetOpt w idx = some RowDir.B →
      ballotTop next (eraseAt w idx) = (ballotTop next w).map (decIfGt (next + idx))) ∧
    (listGetOpt w idx = some RowDir.T →
      ballotTop next (eraseAt w idx) = (eraseAt (ballotTop next w) (countDir RowDir.T (w.take idx))).map (decIfGt (next + idx))) := by
  induction w generalizing next idx with
  | nil => simp at h
  | cons d ws ih =>
      have htop_shift : ∀ m (u : List RowDir),
          (ballotTop (m + 1) u).map (decIfGt m) = ballotTop m u := by
        intro m u
        have hstep : ∀ k (ys : List RowDir), (ballotTop (k + 1) ys).map (fun v => v - 1) = ballotTop k ys := by
          intro k ys; induction ys generalizing k with
          | nil => rfl
          | cons g gs ihg => cases g <;> simp [ballotTop, ihg]
        have hdec : ∀ (xs : List Nat), (∀ x ∈ xs, m < x) → xs.map (decIfGt m) = xs.map (fun v => v - 1) := by
          intro xs hlt; induction xs with
          | nil => rfl
          | cons a as iha =>
              have ha := hlt a (List.mem_cons_self ..)
              simp only [List.map_cons]; congr 1
              · cases a with | zero => omega | succ _ => simp only [decIfGt]; split <;> omega
              · exact iha (fun x hx => hlt x (List.mem_cons_of_mem a hx))
        rw [hdec (ballotTop (m + 1) u) (fun x hx => by
          rcases (mem_iff_listGetOpt _ x).mp hx with ⟨j, hj⟩
          have := ballotTop_bounds (m + 1) u j x hj; omega)]
        exact hstep m u
      cases idx with
      | zero =>
          cases d with
          | B =>
              simp only [listGetOpt, eraseAt, ballotTop, List.take_zero, countDir, Nat.add_zero]
              exact ⟨fun _ => (htop_shift next ws).symm, fun hc => by simp at hc⟩
          | T =>
              simp only [listGetOpt, eraseAt, ballotTop, List.take_zero, countDir, Nat.add_zero]
              exact ⟨fun hc => by simp at hc, fun _ => (htop_shift next ws).symm⟩
      | succ idx' =>
          have h' : idx' < ws.length := by simp at h; omega
          have hih := ih (next + 1) idx' h'
          have hadd : next + 1 + idx' = next + (idx' + 1) := by omega
          have hdec_next : decIfGt (next + (idx' + 1)) next = next := by
            cases next with | zero => rfl | succ _ => simp only [decIfGt]; split <;> omega
          cases d with
          | B =>
              simp only [listGetOpt, eraseAt, ballotTop, List.take_succ_cons, countDir,
                show RowDir.B ≠ RowDir.T by decide, ↓reduceIte, Nat.zero_add]
              exact ⟨fun hb => by rw [hih.1 hb, hadd], fun ht => by rw [hih.2 ht, hadd]⟩
          | T =>
              simp only [listGetOpt, eraseAt, ballotTop, List.take_succ_cons, countDir, ↓reduceIte]
              refine ⟨fun hb => ?_, fun ht => ?_⟩
              · simp only [List.map_cons, hdec_next]; congr 1; rw [hih.1 hb, hadd]
              · rw [show 1 + countDir RowDir.T (ws.take idx') = countDir RowDir.T (ws.take idx') + 1 by omega]
                simp only [eraseAt, List.map_cons, hdec_next]; congr 1; rw [hih.2 ht, hadd]

theorem ballotBot_eraseAt (next : Nat) (w : List RowDir) (idx : Nat) (h : idx < w.length) :
    (listGetOpt w idx = some RowDir.T →
      ballotBot next (eraseAt w idx) = (ballotBot next w).map (decIfGt (next + idx))) ∧
    (listGetOpt w idx = some RowDir.B →
      ballotBot next (eraseAt w idx) = (eraseAt (ballotBot next w) (countDir RowDir.B (w.take idx))).map (decIfGt (next + idx))) := by
  induction w generalizing next idx with
  | nil => simp at h
  | cons d ws ih =>
      have hbot_shift : ∀ m (u : List RowDir),
          (ballotBot (m + 1) u).map (decIfGt m) = ballotBot m u := by
        intro m u
        have hstep : ∀ k (ys : List RowDir), (ballotBot (k + 1) ys).map (fun v => v - 1) = ballotBot k ys := by
          intro k ys; induction ys generalizing k with
          | nil => rfl
          | cons g gs ihg => cases g <;> simp [ballotBot, ihg]
        have hdec : ∀ (xs : List Nat), (∀ x ∈ xs, m < x) → xs.map (decIfGt m) = xs.map (fun v => v - 1) := by
          intro xs hlt; induction xs with
          | nil => rfl
          | cons a as iha =>
              have ha := hlt a (List.mem_cons_self ..)
              simp only [List.map_cons]; congr 1
              · cases a with | zero => omega | succ _ => simp only [decIfGt]; split <;> omega
              · exact iha (fun x hx => hlt x (List.mem_cons_of_mem a hx))
        rw [hdec (ballotBot (m + 1) u) (fun x hx => by
          rcases (mem_iff_listGetOpt _ x).mp hx with ⟨j, hj⟩
          have := ballotBot_bounds (m + 1) u j x hj; omega)]
        exact hstep m u
      cases idx with
      | zero =>
          cases d with
          | T =>
              simp only [listGetOpt, eraseAt, ballotBot, List.take_zero, countDir, Nat.add_zero]
              exact ⟨fun _ => (hbot_shift next ws).symm, fun hc => by simp at hc⟩
          | B =>
              simp only [listGetOpt, eraseAt, ballotBot, List.take_zero, countDir, Nat.add_zero]
              exact ⟨fun hc => by simp at hc, fun _ => (hbot_shift next ws).symm⟩
      | succ idx' =>
          have h' : idx' < ws.length := by simp at h; omega
          have hih := ih (next + 1) idx' h'
          have hadd : next + 1 + idx' = next + (idx' + 1) := by omega
          have hdec_next : decIfGt (next + (idx' + 1)) next = next := by
            cases next with | zero => rfl | succ _ => simp only [decIfGt]; split <;> omega
          cases d with
          | T =>
              simp only [listGetOpt, eraseAt, ballotBot, List.take_succ_cons, countDir,
                show RowDir.T ≠ RowDir.B by decide, ↓reduceIte, Nat.zero_add]
              exact ⟨fun ht => by rw [hih.1 ht, hadd], fun hb => by rw [hih.2 hb, hadd]⟩
          | B =>
              simp only [listGetOpt, eraseAt, ballotBot, List.take_succ_cons, countDir, ↓reduceIte]
              refine ⟨fun ht => ?_, fun hb => ?_⟩
              · simp only [List.map_cons, hdec_next]; congr 1; rw [hih.1 ht, hadd]
              · rw [show 1 + countDir RowDir.B (ws.take idx') = countDir RowDir.B (ws.take idx') + 1 by omega]
                simp only [eraseAt, List.map_cons, hdec_next]; congr 1; rw [hih.2 hb, hadd]

theorem isBallotFrom_eraseAt (t b : Nat) (w : List RowDir) (idx : Nat) (h : idx < w.length)
    (hb : IsBallotFrom t b w) :
    (listGetOpt w idx = some RowDir.B → IsBallotFrom t b (eraseAt w idx)) ∧
    (listGetOpt w idx = some RowDir.T → IsBallotFrom (t + 1) b (eraseAt w idx)) := by
  induction w generalizing t b idx with
  | nil => simp at h
  | cons d ws ih =>
      cases idx with
      | zero =>
          cases d with
          | B =>
              simp only [listGetOpt, eraseAt]
              exact ⟨fun _ => isBallotFrom_mono (by omega) hb.2, fun hc => by simp at hc⟩
          | T =>
              simp only [listGetOpt, eraseAt]
              exact ⟨fun hc => by simp at hc, fun _ => hb⟩
      | succ idx' =>
          have h' : idx' < ws.length := by simp at h; omega
          cases d with
          | T =>
              have hih := ih (t + 1) b idx' h' hb
              simp only [listGetOpt, eraseAt, IsBallotFrom]
              exact ⟨fun hB => hih.1 hB, fun hT => hih.2 hT⟩
          | B =>
              have hih := ih t (b + 1) idx' h' hb.2
              simp only [listGetOpt, eraseAt, IsBallotFrom]
              exact ⟨fun hB => ⟨hb.1, hih.1 hB⟩, fun hT => ⟨by have := hb.1; omega, hih.2 hT⟩⟩

theorem isBallotFrom_flipFirstNeg (t b : Nat) (w : List RowDir)
    (hle : b ≤ t) (hb : IsBallotFrom (t + 1) b w) :
    IsBallotFrom t b (flipFirstNeg t b w) := by
  induction w generalizing t b with
  | nil => trivial
  | cons d ws ih =>
      cases d with
      | T => exact ih (t + 1) b (by omega) hb
      | B =>
          simp only [flipFirstNeg]
          by_cases heq : b = t
          · subst b; simp only [↓reduceIte, IsBallotFrom]
            exact isBallotFrom_mono (by omega) hb.2
          · simp only [heq, ↓reduceIte, IsBallotFrom]
            exact ⟨by omega, ih t (b + 1) (by omega) hb.2⟩

theorem flipFirstNeg_effect (next t b fuel : Nat) (w : List RowDir)
    (hle : b ≤ t) (hb : IsBallotFrom (t + 1) b w) (hfuel : (ballotBot next w).length ≤ fuel) :
    let top := ballotTop next w
    let bot := ballotBot next w
    (t = b →
      match findLift top bot fuel 0 with
      | none =>
          ballotTop next (flipFirstNeg t b w) = top ∧
          ballotBot next (flipFirstNeg t b w) = bot
      | some j =>
          match listGetOpt bot j with
          | none =>
              ballotTop next (flipFirstNeg t b w) = top ∧
              ballotBot next (flipFirstNeg t b w) = bot
          | some bv =>
              ballotTop next (flipFirstNeg t b w) = insertAt top j bv ∧
              ballotBot next (flipFirstNeg t b w) = eraseAt bot j) ∧
    (b < t →
      ∀ prefTop : List Nat,
        prefTop.length + b = t →
        (∀ x ∈ prefTop, x < next) →
        match findLift (prefTop ++ top) bot fuel 0 with
        | none =>
            ballotTop next (flipFirstNeg t b w) = top ∧
            ballotBot next (flipFirstNeg t b w) = bot
        | some j =>
            match listGetOpt bot j with
            | none =>
                ballotTop next (flipFirstNeg t b w) = top ∧
                ballotBot next (flipFirstNeg t b w) = bot
            | some bv =>
                prefTop.length ≤ j ∧
                ballotTop next (flipFirstNeg t b w) = insertAt top (j - prefTop.length) bv ∧
                ballotBot next (flipFirstNeg t b w) = eraseAt bot j) := by
  have hmain : ∀ (prefTop : List Nat),
      prefTop.length + b = t →
      (∀ x ∈ prefTop, x < next) →
      match findLift (prefTop ++ ballotTop next w) (ballotBot next w) fuel 0 with
      | none =>
          ballotTop next (flipFirstNeg t b w) = ballotTop next w ∧
          ballotBot next (flipFirstNeg t b w) = ballotBot next w
      | some j =>
          match listGetOpt (ballotBot next w) j with
          | none =>
              ballotTop next (flipFirstNeg t b w) = ballotTop next w ∧
              ballotBot next (flipFirstNeg t b w) = ballotBot next w
          | some bv =>
              prefTop.length ≤ j ∧
              ballotTop next (flipFirstNeg t b w) = insertAt (ballotTop next w) (j - prefTop.length) bv ∧
              ballotBot next (flipFirstNeg t b w) = eraseAt (ballotBot next w) j := by
    induction w generalizing next t b fuel with
    | nil =>
        intro prefTop _ _
        cases fuel <;> simp [ballotTop, ballotBot, flipFirstNeg, findLift, listGetOpt]
    | cons d ws ih =>
        intro prefTop hplen hplt
        cases d with
        | T =>
            have hih := ih (next + 1) (t + 1) b fuel (by omega) hb hfuel (prefTop ++ [next])
              (by simp; omega) (fun x hx => by
                rcases List.mem_append.mp hx with h1 | h2
                · have := hplt x h1; omega
                · simp at h2; omega)
            have hassoc : (prefTop ++ [next]) ++ ballotTop (next + 1) ws =
                prefTop ++ ballotTop next (RowDir.T :: ws) := by
              simp [ballotTop, List.append_assoc]
            rw [hassoc] at hih
            simp only [flipFirstNeg, ballotTop, ballotBot] at hih ⊢
            cases hfl : findLift (prefTop ++ next :: ballotTop (next + 1) ws) (ballotBot (next + 1) ws) fuel 0 with
            | none => rw [hfl] at hih; dsimp only at hih ⊢; exact ⟨by rw [hih.1], hih.2⟩
            | some j =>
                rw [hfl] at hih; dsimp only at hih ⊢
                cases hget : listGetOpt (ballotBot (next + 1) ws) j with
                | none => rw [hget] at hih; dsimp only at hih ⊢; exact ⟨by rw [hih.1], hih.2⟩
                | some bv =>
                    rw [hget] at hih; dsimp only at hih ⊢
                    rcases hih with ⟨hjge, htopeq, hboteq⟩
                    simp only [List.length_append, List.length_singleton] at hjge htopeq
                    refine ⟨by omega, ?_, hboteq⟩
                    rw [show j - prefTop.length = (j - (prefTop.length + 1)) + 1 by omega]
                    simp only [insertAt, htopeq]
        | B =>
            simp only [flipFirstNeg, ballotTop, ballotBot]
            cases fuel with
            | zero => simp [ballotBot] at hfuel
            | succ fuel' =>
                simp only [findLift, listGetOpt]
                by_cases hbt : b = t
                · subst b
                  have hpnil : prefTop = [] := by
                    cases prefTop with | nil => rfl | cons _ _ => simp at hplen
                  subst hpnil
                  simp only [List.nil_append, List.length_nil, ↓reduceIte,
                    ballotTop, ballotBot]
                  cases ht0 : listGetOpt (ballotTop (next + 1) ws) 0 with
                  | none => dsimp only; simp [listGetOpt, insertAt, eraseAt]
                  | some tv =>
                      dsimp only
                      have hlt := ballotTop_bounds (next + 1) ws 0 tv ht0
                      have hnot : ¬ (tv < next) := by omega
                      simp [hnot, listGetOpt, insertAt, eraseAt]
                · simp only [hbt, ↓reduceIte]
                  cases prefTop with
                  | nil => simp at hplen; omega
                  | cons p ps =>
                      simp only [List.cons_append, listGetOpt]
                      have hp_lt : p < next := hplt p (List.mem_cons_self ..)
                      simp only [hp_lt, ↓reduceIte]
                      have hshift_fl : ∀ f k (top1 bot1 : List Nat),
                          findLift (p :: top1) (next :: bot1) f (k + 1) =
                            (findLift top1 bot1 f k).map (· + 1) := by
                        intro f
                        induction f with
                        | zero => intro _ _ _; rfl
                        | succ f' ihf =>
                            intro k top1 bot1
                            simp only [findLift, listGetOpt]
                            cases listGetOpt bot1 k with
                            | none => rfl
                            | some bv =>
                                cases listGetOpt top1 k with
                                | none => rfl
                                | some tv =>
                                    by_cases hlt : tv < bv
                                    · simp only [hlt, ↓reduceIte]; exact ihf (k + 1) top1 bot1
                                    · simp only [hlt, ↓reduceIte]; rfl
                      rw [hshift_fl fuel' 0 (ps ++ ballotTop (next + 1) ws) (ballotBot (next + 1) ws)]
                      have hih := ih (next + 1) t (b + 1) fuel' (by omega) hb.2
                        (by simp [ballotBot] at hfuel; omega) ps (by simp at hplen; omega)
                        (fun x hx => by have := hplt x (List.mem_cons_of_mem p hx); omega)
                      cases hfl : findLift (ps ++ ballotTop (next + 1) ws) (ballotBot (next + 1) ws) fuel' 0 with
                      | none =>
                          rw [hfl] at hih; dsimp only at hih
                          simp only [Option.map_none]
                          exact ⟨hih.1, by simp [ballotBot, hih.2]⟩
                      | some j' =>
                          rw [hfl] at hih; dsimp only at hih
                          simp only [Option.map_some, listGetOpt]
                          cases hget : listGetOpt (ballotBot (next + 1) ws) j' with
                          | none =>
                              rw [hget] at hih; dsimp only at hih
                              exact ⟨hih.1, by simp [ballotBot, hih.2]⟩
                          | some bv =>
                              rw [hget] at hih; dsimp only at hih
                              rcases hih with ⟨hjge, htopeq, hboteq⟩
                              simp only [List.length_cons, ballotTop, ballotBot, eraseAt]
                              refine ⟨by omega, ?_, by rw [hboteq]⟩
                              rw [show j' + 1 - (ps.length + 1) = j' - ps.length by omega]
                              exact htopeq
  refine ⟨fun htb => ?_, fun _ prefTop hplen hplt => hmain prefTop hplen hplt⟩
  have h0 := hmain [] (by simp [htb]) (fun _ h => by simp at h)
  simpa using h0

theorem lemma7_two_row_deletion (w : List RowDir) (hb : IsBallot w) :
    IsTwoRowSYT w.length (ballotTableau w) ∧
    (∀ idx, idx < w.length →
      IsBallot (ballotDelete w idx) ∧
      deleteEntry (ballotTableau w) (idx + 1) = ballotTableau (ballotDelete w idx)) := by
  have hsyt := ballotTableau_isTwoRowSYT w hb
  refine ⟨hsyt, fun idx hidx => ?_⟩
  have htc : totalCells (ballotTableau w) = w.length := isSYT_totalCells hsyt.1
  have hrank := ballot_entry_rank 1 w idx hidx
  have hble := isBallot_bot_le_top hb
  have hsum : (ballotTop 1 w).length + (ballotBot 1 w).length = w.length := by
    rw [ballotTop_length, ballotBot_length]; exact countDir_sum w
  have herase_bal := isBallotFrom_eraseAt 0 0 w idx hidx hb
  have hte := ballotTop_eraseAt 1 w idx hidx
  have hbe := ballotBot_eraseAt 1 w idx hidx
  cases hgetw : listGetOpt w idx with
  | none => have := (listGetOpt_none_iff w idx).mp hgetw; omega
  | some d =>
      cases d with
      | B =>
          have hdel_def : ballotDelete w idx = eraseAt w idx := by simp [ballotDelete, hgetw]
          rw [hdel_def]
          have hbal' : IsBallot (eraseAt w idx) := herase_bal.1 hgetw
          refine ⟨hbal', ?_⟩
          have hbot_eq := hrank.2 hgetw
          have hbot_ne : (ballotBot 1 w).isEmpty = false := by
            cases h : ballotBot 1 w with
            | nil => rw [h] at hbot_eq; simp [listGetOpt] at hbot_eq
            | cons _ _ => rfl
          have hbtab : ballotTableau w = [ballotTop 1 w, ballotBot 1 w] := by
            rw [ballotTableau_eq]; simp [hbot_ne]
          have hentry : entryAt (ballotTableau w) 1 (countDir RowDir.B (w.take idx)) = some (idx + 1) := by
            rw [hbtab]; simp only [entryAt, listGetOpt]; rw [show 1 + idx = idx + 1 by omega] at hbot_eq; exact hbot_eq
          have hfind := findEntry_of_isSYT hsyt.1 hentry
          simp only [deleteEntry, hfind, htc]
          rw [hbtab]
          have hclt := listGetOpt_length_lt hbot_eq
          rw [slideLoop_row1 w.length (countDir RowDir.B (w.take idx)) (ballotTop 1 w) (ballotBot 1 w) hclt (by omega)]
          rw [ballotTableau_eq, hte.1 hgetw, hbe.2 hgetw, show 1 + idx = idx + 1 by omega]
          cases hne : (eraseAt (ballotBot 1 w) (countDir RowDir.B (w.take idx))).isEmpty with
          | true =>
              have hnil : eraseAt (ballotBot 1 w) (countDir RowDir.B (w.take idx)) = [] := by
                cases h : eraseAt (ballotBot 1 w) (countDir RowDir.B (w.take idx)) with
                | nil => rfl | cons _ _ => rw [h] at hne; simp at hne
              have htop_ne : ((ballotTop 1 w).map (decIfGt (idx + 1))).isEmpty = false := by
                cases h : ballotTop 1 w with
                | nil => rw [h] at hble; simp at hble; rw [hble] at hclt; simp at hclt
                | cons _ _ => rfl
              simp [hnil, htop_ne]
          | false =>
              have hcons : ∃ a as, eraseAt (ballotBot 1 w) (countDir RowDir.B (w.take idx)) = a :: as := by
                cases h : eraseAt (ballotBot 1 w) (countDir RowDir.B (w.take idx)) with
                | nil => rw [h] at hne; simp at hne | cons a as => exact ⟨a, as, rfl⟩
              rcases hcons with ⟨a, as, heq⟩
              simp [heq]
      | T =>
          have hdel_def : ballotDelete w idx = flipFirstNeg 0 0 (eraseAt w idx) := by simp [ballotDelete, hgetw]
          rw [hdel_def]
          have hbal1 : IsBallotFrom 1 0 (eraseAt w idx) := herase_bal.2 hgetw
          have hbal' : IsBallot (flipFirstNeg 0 0 (eraseAt w idx)) :=
            isBallotFrom_flipFirstNeg 0 0 (eraseAt w idx) (Nat.le_refl 0) hbal1
          refine ⟨hbal', ?_⟩
          have htop_eq := hrank.1 hgetw
          have hclt := listGetOpt_length_lt htop_eq
          have htop_ne : (ballotTop 1 w).isEmpty = false := by
            cases h : ballotTop 1 w with
            | nil => rw [h] at htop_eq; simp [listGetOpt] at htop_eq | cons _ _ => rfl
          let c0 := countDir RowDir.T (w.take idx)
          have htop_eq' : listGetOpt (ballotTop 1 w) c0 = some (idx + 1) := by
            simpa [c0, Nat.add_comm] using htop_eq
          have hentry : entryAt (ballotTableau w) 0 c0 = some (idx + 1) := by
            rw [ballotTableau_eq]
            cases hbot : ballotBot 1 w with
            | nil => simp [htop_ne, entryAt, listGetOpt, htop_eq']
            | cons _ _ => simp [entryAt, listGetOpt, htop_eq']
          have hfind := findEntry_of_isSYT hsyt.1 hentry
          simp only [deleteEntry, hfind, htc]
          have htop_er : ballotTop 1 (eraseAt w idx) = (eraseAt (ballotTop 1 w) c0).map (decIfGt (idx + 1)) := by
            simpa [c0, Nat.add_comm] using hte.2 hgetw
          have hbot_er : ballotBot 1 (eraseAt w idx) = (ballotBot 1 w).map (decIfGt (idx + 1)) := by
            simpa [Nat.add_comm] using hbe.1 hgetw
          have hmono : ∀ i j a b,
              listGetOpt (eraseAt (ballotTop 1 w) c0) i = some a →
              listGetOpt (ballotBot 1 w) j = some b →
              (decIfGt (idx + 1) a < decIfGt (idx + 1) b ↔ a < b) := by
            intro i j a b ha hb'
            have ha_ne : a ≠ idx + 1 := by
              by_cases hilt : i < c0
              · rw [listGetOpt_eraseAt_lt _ _ _ hilt] at ha
                have := listGetOpt_strict_inj (ballotTop_strict 1 w) hilt ha htop_eq'; omega
              · rw [listGetOpt_eraseAt_ge _ _ _ (by omega)] at ha
                have := listGetOpt_strict_inj (ballotTop_strict 1 w) (by omega) htop_eq' ha; omega
            have hb_ne : b ≠ idx + 1 := fun heq => by
              subst heq; exact ballotTop_bot_disjoint 1 w c0 j (idx + 1) htop_eq' hb'
            exact decIfGt_lt_iff (idx + 1) a b ha_ne hb_ne
          have hpre_lt : ∀ j, j < c0 → ∀ bv, listGetOpt (ballotBot 1 w) j = some bv →
              ∃ tv, listGetOpt (eraseAt (ballotTop 1 w) c0) j = some tv ∧ tv < bv := by
            intro j hj bv hbv
            have hj_lt : j < (ballotTop 1 w).length := by omega
            rcases (listGetOpt_isSome_iff _ j).mpr hj_lt with ⟨tv, htv⟩
            refine ⟨tv, by rw [listGetOpt_eraseAt_lt _ _ _ hj]; exact htv, ?_⟩
            exact ballot_top_lt_bot_gen 1 0 0 w hb j tv bv (Nat.zero_le _) (by simpa using htv) hbv
          have hfl_eq : findLift (ballotTop 1 (eraseAt w idx)) (ballotBot 1 (eraseAt w idx)) w.length 0 =
              findLift (eraseAt (ballotTop 1 w) c0) (ballotBot 1 w) w.length c0 := by
            rw [htop_er, hbot_er, findLift_map_mono (decIfGt (idx + 1)) _ _ w.length 0 hmono]
            exact findLift_ge_eq_of_prefix_lt (eraseAt (ballotTop 1 w) c0) (ballotBot 1 w)
              w.length w.length c0 (by omega) (by omega) hpre_lt
          have heff := (flipFirstNeg_effect 1 0 0 w.length (eraseAt w idx) (Nat.le_refl 0) hbal1
            (by rw [hbot_er, List.length_map]; omega)).1 rfl
          rw [hfl_eq] at heff
          rw [ballotTableau_eq, ballotTableau_eq]
          cases hbot : ballotBot 1 w with
          | nil =>
              simp only [List.isEmpty_nil, ↓reduceIte, htop_ne, Bool.false_eq_true]
              rw [slideLoop_single_row w.length c0 (ballotTop 1 w) hclt (by omega)]
              have hfl_none : findLift (eraseAt (ballotTop 1 w) c0) [] w.length c0 = none := by
                cases w.length <;> simp [findLift, listGetOpt]
              rw [hbot, hfl_none] at heff
              rw [heff.1, heff.2, htop_er, hbot_er, hbot]
              simp only [List.map_nil, List.isEmpty_nil, ↓reduceIte]
              cases eraseAt (ballotTop 1 w) c0 <;> simp
          | cons b0 bs =>
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
              rw [slideLoop_row0_twoRow w.length c0 (ballotTop 1 w) (b0 :: bs) (by simp) hclt
                (by rw [← hbot]; omega)]
              rw [← hbot]
              dsimp only
              cases hfl : findLift (eraseAt (ballotTop 1 w) c0) (ballotBot 1 w) w.length c0 with
              | none =>
                  rw [hfl] at heff; dsimp only at heff ⊢
                  rw [heff.1, heff.2, htop_er, hbot_er]
                  simp [hbot]
              | some j =>
                  rw [hfl] at heff; dsimp only at heff ⊢
                  cases hgetb : listGetOpt (ballotBot 1 w) j with
                  | none =>
                      dsimp only
                      simp only [hbot_er, listGetOpt_map, hgetb, Option.map_none] at heff
                      rw [heff.1, heff.2, htop_er]
                      simp [hbot]
                  | some bv =>
                      dsimp only
                      simp only [hbot_er, listGetOpt_map, hgetb, Option.map_some] at heff
                      rw [heff.1, heff.2, htop_er]
                      have hins_ne : ∀ (xs : List Nat) (i v : Nat), (insertAt xs i v).isEmpty = false := by
                        intro xs i v; cases xs <;> cases i <;> rfl
                      rw [← insertAt_map_comm, ← eraseAt_map_comm]
                      simp only [List.isEmpty_map, hins_ne, Bool.false_eq_true, ↓reduceIte]
                      cases hbe : eraseAt (ballotBot 1 w) j <;> simp

/-! ### 3. Word-Level `k`-Minors, Block-Word Moves, and Claim T4 (`theorem4_general_lower_bound`) -/

inductive IsWordKMinor : Nat → List RowDir → List RowDir → Prop
  | zero (w : List RowDir) : IsWordKMinor 0 w w
  | succ {k : Nat} {w u : List RowDir} (idx : Nat) (hidx : idx < w.length)
      (h : IsWordKMinor k (ballotDelete w idx) u) :
      IsWordKMinor (k + 1) w u

theorem isWordKMinor_trans {j d : Nat} {w v u : List RowDir}
    (h1 : IsWordKMinor j w v) (h2 : IsWordKMinor d v u) : IsWordKMinor (j + d) w u := by
  induction h1 with
  | zero _ => simpa using h2
  | @succ k' _ _ idx hidx _ ih =>
      rw [show k' + 1 + d = (k' + d) + 1 by omega]
      exact IsWordKMinor.succ idx hidx (ih h2)

theorem isKMinor_ballot_iff (k : Nat) (w : List RowDir) (hb : IsBallot w) (U : Tableau) :
    IsKMinor k (ballotTableau w) U ↔ ∃ u, IsWordKMinor k w u ∧ U = ballotTableau u := by
  induction k generalizing w with
  | zero =>
      constructor
      · intro h; cases h; exact ⟨w, IsWordKMinor.zero w, rfl⟩
      · rintro ⟨u, hu, rfl⟩; cases hu; exact IsKMinor.zero _
  | succ k' ih =>
      have hsyt := (lemma7_two_row_deletion w hb).1
      have htc : totalCells (ballotTableau w) = w.length := isSYT_totalCells hsyt.1
      constructor
      · intro h
        cases h with
        | succ m hm1 hmn hrest =>
            rw [htc] at hmn
            have hidx : m - 1 < w.length := by omega
            have h7 := (lemma7_two_row_deletion w hb).2 (m - 1) hidx
            rw [show m - 1 + 1 = m by omega] at h7
            rw [h7.2] at hrest
            rcases (ih (ballotDelete w (m - 1)) h7.1).mp hrest with ⟨u, hu, rfl⟩
            exact ⟨u, IsWordKMinor.succ (m - 1) hidx hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        cases hu with
        | succ idx hidx hrest =>
            have h7 := (lemma7_two_row_deletion w hb).2 idx hidx
            have hmid := (ih (ballotDelete w idx) h7.1).mpr ⟨u, hrest, rfl⟩
            rw [← h7.2] at hmid
            exact IsKMinor.succ (idx + 1) (by omega) (by omega) hmid

theorem countDir_replicate (d e : RowDir) (m : Nat) :
    countDir d (List.replicate m e) = if e = d then m else 0 := by
  induction m with
  | zero => simp [countDir]
  | succ m' ih =>
      rw [List.replicate_succ]; simp only [countDir, ih]
      split <;> omega

theorem isBallotFrom_replicate_T (t b m : Nat) : IsBallotFrom t b (List.replicate m RowDir.T) := by
  induction m generalizing t with
  | zero => trivial
  | succ m' ih => rw [List.replicate_succ]; exact ih (t + 1)

theorem isBallotFrom_replicate_B (t b m : Nat) (h : b + m ≤ t) :
    IsBallotFrom t b (List.replicate m RowDir.B) := by
  induction m generalizing b with
  | zero => trivial
  | succ m' ih => rw [List.replicate_succ]; exact ⟨by omega, ih (b + 1) (by omega)⟩

theorem isBallot_blockWord (a b c : Nat) (hba : b ≤ a) : IsBallot (blockWord a b c) := by
  unfold IsBallot blockWord
  rw [isBallotFrom_append_iff, isBallotFrom_append_iff]
  refine ⟨⟨isBallotFrom_replicate_T 0 0 a, ?_⟩, isBallotFrom_replicate_T _ _ c⟩
  simp only [countDir_replicate, ↓reduceIte, show RowDir.T ≠ RowDir.B by decide, Nat.zero_add]
  exact isBallotFrom_replicate_B a 0 b (by omega)

theorem flipFirstNeg_replicate_T (t b m : Nat) (suf : List RowDir) :
    flipFirstNeg t b (List.replicate m RowDir.T ++ suf) =
      List.replicate m RowDir.T ++ flipFirstNeg (t + m) b suf := by
  induction m generalizing t with
  | zero => simp
  | succ m' ih =>
      rw [List.replicate_succ, List.cons_append, flipFirstNeg, ih (t + 1)]
      simp only [List.cons_append]
      rw [show t + 1 + m' = t + (m' + 1) by omega]

theorem flipFirstNeg_replicate_B_lt (t b m : Nat) (suf : List RowDir) (h : b + m ≤ t) :
    flipFirstNeg t b (List.replicate m RowDir.B ++ suf) =
      List.replicate m RowDir.B ++ flipFirstNeg t (b + m) suf := by
  induction m generalizing b with
  | zero => simp
  | succ m' ih =>
      rw [List.replicate_succ, List.cons_append, flipFirstNeg]
      have hne : b ≠ t := by omega
      simp only [hne, ↓reduceIte, ih (b + 1) (by omega), List.cons_append]
      rw [show b + 1 + m' = b + (m' + 1) by omega]

theorem flipFirstNeg_of_isBallot (t b : Nat) (w : List RowDir) (hb : IsBallotFrom t b w) :
    flipFirstNeg t b w = w := by
  induction w generalizing t b with
  | nil => rfl
  | cons d ws ih =>
      cases d with
      | T => simp only [flipFirstNeg, ih (t + 1) b hb]
      | B =>
          have hne : b ≠ t := by have := hb.1; omega
          simp only [flipFirstNeg, hne, ↓reduceIte, ih t (b + 1) hb.2]

theorem eraseAt_replicate {α : Type} (m : Nat) (x : α) (i : Nat) (h : i < m) :
    eraseAt (List.replicate m x) i = List.replicate (m - 1) x := by
  induction m generalizing i with
  | zero => omega
  | succ m' ih =>
      rw [List.replicate_succ]
      cases i with
      | zero => simp [eraseAt]
      | succ i' =>
          cases m' with
          | zero => omega
          | succ m'' =>
              simp only [eraseAt, ih i' (by omega), Nat.add_sub_cancel]
              rw [List.replicate_succ]

theorem eraseAt_append_left {α : Type} (u v : List α) (i : Nat) (h : i < u.length) :
    eraseAt (u ++ v) i = eraseAt u i ++ v := by
  induction u generalizing i with
  | nil => simp at h
  | cons _ _ ih =>
      cases i with
      | zero => rfl
      | succ i' => simp only [List.cons_append, eraseAt, ih i' (by simp at h; omega)]

theorem eraseAt_append_right {α : Type} (u v : List α) (i : Nat) (h : u.length ≤ i) :
    eraseAt (u ++ v) i = u ++ eraseAt v (i - u.length) := by
  induction u generalizing i with
  | nil => simp
  | cons _ us ih =>
      cases i with
      | zero => simp at h
      | succ i' =>
          simp only [List.cons_append, eraseAt, List.length_cons]
          congr 1
          rw [show i' + 1 - (us.length + 1) = i' - us.length by omega]
          exact ih i' (by simp at h; omega)

theorem listGetOpt_replicate {α : Type} (m : Nat) (x : α) (i : Nat) (h : i < m) :
    listGetOpt (List.replicate m x) i = some x := by
  induction m generalizing i with
  | zero => omega
  | succ m' ih =>
      rw [List.replicate_succ]
      cases i with
      | zero => rfl
      | succ i' => exact ih i' (by omega)

theorem replicate_add {α : Type} (m n : Nat) (x : α) :
    List.replicate (m + n) x = List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => simp
  | succ m' ih =>
      rw [show m' + 1 + n = (m' + n) + 1 by omega, List.replicate_succ, List.replicate_succ,
          List.cons_append, ih]

theorem blockWord_b0 (a c : Nat) : blockWord a 0 c = blockWord (a + c) 0 0 := by
  unfold blockWord
  simp only [List.replicate_zero, List.append_nil, replicate_add]

theorem blockWord_delete_step (a b c idx : Nat) (hba : b ≤ a) (hidx : idx < (blockWord a b c).length) :
    (b = 0 ∧ ballotDelete (blockWord a b c) idx = blockWord (a + c - 1) 0 0) ∨
    (1 ≤ b ∧ (
      (b < a ∧ ballotDelete (blockWord a b c) idx = blockWord (a - 1) b c) ∨
      ballotDelete (blockWord a b c) idx = blockWord a (b - 1) c ∨
      (1 ≤ c ∧ ballotDelete (blockWord a b c) idx = blockWord a b (c - 1)) ∨
      (b = a ∧ ballotDelete (blockWord a b c) idx = blockWord (a - 1) (b - 1) (c + 1)))) := by
  have hlen : (blockWord a b c).length = a + b + c := by unfold blockWord; simp; omega
  by_cases hb0 : b = 0
  · left; refine ⟨hb0, ?_⟩
    subst b; rw [blockWord_b0]
    have hidx' : idx < a + c := by omega
    have hg : listGetOpt (blockWord (a + c) 0 0) idx = some RowDir.T := by
      unfold blockWord; simp only [List.replicate_zero, List.append_nil]
      exact listGetOpt_replicate (a + c) RowDir.T idx hidx'
    simp only [ballotDelete, hg]
    unfold blockWord; simp only [List.replicate_zero, List.append_nil]
    rw [eraseAt_replicate (a + c) RowDir.T idx hidx']
    exact flipFirstNeg_of_isBallot 0 0 _ (isBallotFrom_replicate_T 0 0 _)
  · right; refine ⟨by omega, ?_⟩
    by_cases h1 : idx < a
    · have hg : listGetOpt (blockWord a b c) idx = some RowDir.T := by
        unfold blockWord
        rw [List.append_assoc, listGetOpt_append_left _ _ idx (by simp; omega)]
        exact listGetOpt_replicate a RowDir.T idx h1
      have her : eraseAt (blockWord a b c) idx = blockWord (a - 1) b c := by
        unfold blockWord
        rw [List.append_assoc, eraseAt_append_left _ _ idx (by simp; omega),
            eraseAt_replicate a RowDir.T idx h1, List.append_assoc]
      simp only [ballotDelete, hg, her]
      by_cases hlt : b < a
      · left; refine ⟨hlt, flipFirstNeg_of_isBallot 0 0 _ (isBallot_blockWord (a - 1) b c (by omega))⟩
      · right; right; right
        have hba_eq : b = a := by omega
        refine ⟨hba_eq, ?_⟩
        unfold blockWord
        rw [List.append_assoc, flipFirstNeg_replicate_T 0 0 (a - 1)]
        have hb_split : List.replicate b RowDir.B = List.replicate (b - 1) RowDir.B ++ [RowDir.B] := by
          rw [show b = (b - 1) + 1 by omega, replicate_add]; rfl
        rw [hb_split, List.append_assoc, flipFirstNeg_replicate_B_lt (0 + (a - 1)) 0 (b - 1) _ (by omega)]
        simp only [List.cons_append, List.nil_append, flipFirstNeg, Nat.zero_add,
          show b - 1 = a - 1 by omega, ↓reduceIte]
        rw [show c + 1 = 1 + c by omega, replicate_add]
        simp [List.append_assoc]
    · by_cases h2 : idx < a + b
      · have hg : listGetOpt (blockWord a b c) idx = some RowDir.B := by
          unfold blockWord
          rw [List.append_assoc, show idx = (List.replicate a RowDir.T).length + (idx - a) by simp; omega,
              listGetOpt_append_right, listGetOpt_append_left _ _ (idx - a) (by simp; omega)]
          exact listGetOpt_replicate b RowDir.B (idx - a) (by omega)
        have her : eraseAt (blockWord a b c) idx = blockWord a (b - 1) c := by
          unfold blockWord
          rw [List.append_assoc, eraseAt_append_right _ _ idx (by simp; omega),
              List.length_replicate, eraseAt_append_left _ _ (idx - a) (by simp; omega),
              eraseAt_replicate b RowDir.B (idx - a) (by omega), List.append_assoc]
        right; left; simp [ballotDelete, hg, her]
      · have hc1 : 1 ≤ c := by omega
        have hg : listGetOpt (blockWord a b c) idx = some RowDir.T := by
          unfold blockWord
          rw [show idx = (List.replicate a RowDir.T ++ List.replicate b RowDir.B).length + (idx - (a + b)) by simp; omega,
              listGetOpt_append_right]
          exact listGetOpt_replicate c RowDir.T (idx - (a + b)) (by omega)
        have her : eraseAt (blockWord a b c) idx = blockWord a b (c - 1) := by
          unfold blockWord
          rw [eraseAt_append_right _ _ idx (by simp; omega),
              List.length_append, List.length_replicate, List.length_replicate,
              eraseAt_replicate c RowDir.T (idx - (a + b)) (by omega)]
        right; right; left
        refine ⟨hc1, ?_⟩
        simp only [ballotDelete, hg, her]
        exact flipFirstNeg_of_isBallot 0 0 _ (isBallot_blockWord a b (c - 1) hba)

theorem blockWord_move_A (a b c : Nat) (hba : b < a) :
    IsWordKMinor 1 (blockWord a b c) (blockWord (a - 1) b c) := by
  have h0 : 0 < (blockWord a b c).length := by unfold blockWord; simp; omega
  have hg : listGetOpt (blockWord a b c) 0 = some RowDir.T := by
    unfold blockWord; rw [List.append_assoc, listGetOpt_append_left _ _ 0 (by simp; omega)]
    exact listGetOpt_replicate a RowDir.T 0 (by omega)
  have her : eraseAt (blockWord a b c) 0 = blockWord (a - 1) b c := by
    unfold blockWord; rw [List.append_assoc, eraseAt_append_left _ _ 0 (by simp; omega),
      eraseAt_replicate a RowDir.T 0 (by omega), List.append_assoc]
  have hdel : ballotDelete (blockWord a b c) 0 = blockWord (a - 1) b c := by
    simp only [ballotDelete, hg, her]
    exact flipFirstNeg_of_isBallot 0 0 _ (isBallot_blockWord (a - 1) b c (by omega))
  exact IsWordKMinor.succ 0 h0 (by rw [hdel]; exact IsWordKMinor.zero _)

theorem blockWord_move_C (a b c : Nat) (hb1 : 1 ≤ b) :
    IsWordKMinor 1 (blockWord a b c) (blockWord a (b - 1) c) := by
  have ha : a < (blockWord a b c).length := by unfold blockWord; simp; omega
  have hg : listGetOpt (blockWord a b c) a = some RowDir.B := by
    unfold blockWord
    rw [List.append_assoc]
    have ha0 : a = (List.replicate a RowDir.T).length + 0 := by simp
    conv => lhs; arg 2; rw [ha0]
    rw [listGetOpt_append_right, listGetOpt_append_left _ _ 0 (by simp; omega)]
    exact listGetOpt_replicate b RowDir.B 0 (by omega)
  have her : eraseAt (blockWord a b c) a = blockWord a (b - 1) c := by
    unfold blockWord
    rw [List.append_assoc, eraseAt_append_right _ _ a (by simp),
        List.length_replicate, Nat.sub_self, eraseAt_append_left _ _ 0 (by simp; omega),
        eraseAt_replicate b RowDir.B 0 (by omega), List.append_assoc]
  exact IsWordKMinor.succ a ha (by simp [ballotDelete, hg, her]; exact IsWordKMinor.zero _)

theorem blockWord_move_D (a b c : Nat) (hba : b ≤ a) (hc1 : 1 ≤ c) :
    IsWordKMinor 1 (blockWord a b c) (blockWord a b (c - 1)) := by
  have hab : a + b < (blockWord a b c).length := by unfold blockWord; simp; omega
  have hg : listGetOpt (blockWord a b c) (a + b) = some RowDir.T := by
    unfold blockWord
    have hab0 : a + b = (List.replicate a RowDir.T ++ List.replicate b RowDir.B).length + 0 := by simp
    conv => lhs; arg 2; rw [hab0]
    rw [listGetOpt_append_right]
    exact listGetOpt_replicate c RowDir.T 0 (by omega)
  have her : eraseAt (blockWord a b c) (a + b) = blockWord a b (c - 1) := by
    unfold blockWord
    rw [eraseAt_append_right _ _ (a + b) (by simp),
        List.length_append, List.length_replicate, List.length_replicate, Nat.sub_self,
        eraseAt_replicate c RowDir.T 0 (by omega)]
  have hdel : ballotDelete (blockWord a b c) (a + b) = blockWord a b (c - 1) := by
    simp only [ballotDelete, hg, her]
    exact flipFirstNeg_of_isBallot 0 0 _ (isBallot_blockWord a b (c - 1) hba)
  exact IsWordKMinor.succ (a + b) hab (by rw [hdel]; exact IsWordKMinor.zero _)

theorem blockWord_move_E (a c : Nat) (ha1 : 1 ≤ a) :
    IsWordKMinor 1 (blockWord a a c) (blockWord (a - 1) (a - 1) (c + 1)) := by
  have h0 : 0 < (blockWord a a c).length := by unfold blockWord; simp; omega
  have hg : listGetOpt (blockWord a a c) 0 = some RowDir.T := by
    unfold blockWord; rw [List.append_assoc, listGetOpt_append_left _ _ 0 (by simp; omega)]
    exact listGetOpt_replicate a RowDir.T 0 (by omega)
  have her : eraseAt (blockWord a a c) 0 = blockWord (a - 1) a c := by
    unfold blockWord; rw [List.append_assoc, eraseAt_append_left _ _ 0 (by simp; omega),
      eraseAt_replicate a RowDir.T 0 (by omega), List.append_assoc]
  have hdel : ballotDelete (blockWord a a c) 0 = blockWord (a - 1) (a - 1) (c + 1) := by
    simp only [ballotDelete, hg, her]
    unfold blockWord
    rw [List.append_assoc, flipFirstNeg_replicate_T 0 0 (a - 1)]
    have hb_split : List.replicate a RowDir.B = List.replicate (a - 1) RowDir.B ++ [RowDir.B] := by
      rw [show a = (a - 1) + 1 by omega, replicate_add]; rfl
    rw [hb_split, List.append_assoc, flipFirstNeg_replicate_B_lt (0 + (a - 1)) 0 (a - 1) _ (by omega)]
    simp only [List.cons_append, List.nil_append, flipFirstNeg, Nat.zero_add, ↓reduceIte]
    rw [show c + 1 = 1 + c by omega, replicate_add]; simp [List.append_assoc]
  exact IsWordKMinor.succ 0 h0 (by rw [hdel]; exact IsWordKMinor.zero _)

theorem blockWord_moves_A (d a b c : Nat) (hba : b ≤ a) :
    IsWordKMinor d (blockWord (a + d) b c) (blockWord a b c) := by
  induction d generalizing a with
  | zero => simp; exact IsWordKMinor.zero _
  | succ d' ih =>
      have h1 := blockWord_move_A (a + (d' + 1)) b c (by omega)
      rw [show a + (d' + 1) - 1 = a + d' by omega] at h1
      have htot := isWordKMinor_trans h1 (ih a hba)
      rwa [show 1 + d' = d' + 1 by omega] at htot

theorem blockWord_moves_C (d a b c : Nat) :
    IsWordKMinor d (blockWord a (b + d) c) (blockWord a b c) := by
  induction d generalizing b with
  | zero => simp; exact IsWordKMinor.zero _
  | succ d' ih =>
      have h1 := blockWord_move_C a (b + (d' + 1)) c (by omega)
      rw [show b + (d' + 1) - 1 = b + d' by omega] at h1
      have htot := isWordKMinor_trans h1 (ih b)
      rwa [show 1 + d' = d' + 1 by omega] at htot

theorem blockWord_moves_D (d a b c : Nat) (hba : b ≤ a) :
    IsWordKMinor d (blockWord a b (c + d)) (blockWord a b c) := by
  induction d generalizing c with
  | zero => simp; exact IsWordKMinor.zero _
  | succ d' ih =>
      have h1 := blockWord_move_D a b (c + (d' + 1)) hba (by omega)
      rw [show c + (d' + 1) - 1 = c + d' by omega] at h1
      have htot := isWordKMinor_trans h1 (ih c)
      rwa [show 1 + d' = d' + 1 by omega] at htot

theorem blockWord_moves_E (d a c : Nat) :
    IsWordKMinor d (blockWord (a + d) (a + d) c) (blockWord a a (c + d)) := by
  induction d generalizing a c with
  | zero => simp; exact IsWordKMinor.zero _
  | succ d' ih =>
      have h1 := blockWord_move_E (a + (d' + 1)) c (by omega)
      rw [show a + (d' + 1) - 1 = a + d' by omega] at h1
      have h2 := ih a (c + 1)
      have htot := isWordKMinor_trans h1 h2
      rw [show 1 + d' = d' + 1 by omega, show c + 1 + d' = c + (d' + 1) by omega] at htot
      exact htot

theorem blockWord_kminor_invariant (t x₀ y₀ z₀ : Nat) (hyx : y₀ ≤ x₀) (u : List RowDir)
    (hu : IsWordKMinor t (blockWord x₀ y₀ z₀) u) :
    (u = blockWord (x₀ + y₀ + z₀ - t) 0 0) ∨
    (∃ a b c, u = blockWord a b c ∧ a + b + c + t = x₀ + y₀ + z₀ ∧
      1 ≤ b ∧ b ≤ a ∧ a ≤ x₀) := by
  induction t generalizing x₀ y₀ z₀ with
  | zero =>
      cases hu
      by_cases hy0 : y₀ = 0
      · left; subst y₀; simp [blockWord_b0]
      · right; exact ⟨x₀, y₀, z₀, rfl, by omega, by omega, hyx, Nat.le_refl _⟩
  | succ t' ih =>
      cases hu with
      | succ idx hidx hrest =>
          rcases blockWord_delete_step x₀ y₀ z₀ idx hyx hidx with
            ⟨hy0, hdel⟩ | ⟨hy1, ⟨hlt, hdel⟩ | hdel | ⟨hz1, hdel⟩ | ⟨heq, hdel⟩⟩
          · rw [hdel] at hrest
            have hallT : ∀ m k v, IsWordKMinor k (blockWord m 0 0) v → v = blockWord (m - k) 0 0 := by
              intro m k
              induction k generalizing m with
              | zero => intro v hv; cases hv; simp
              | succ k'' ihk =>
                  intro v hv; cases hv with
                  | succ i hi hr =>
                      rcases blockWord_delete_step m 0 0 i (Nat.zero_le _) hi with ⟨_, hd⟩ | ⟨h0, _⟩
                      · rw [hd] at hr; have := ihk (m + 0 - 1) v hr
                        rw [show m + 0 - 1 - k'' = m - (k'' + 1) by omega] at this; exact this
                      · omega
            left; have := hallT (x₀ + z₀ - 1) t' u hrest
            rw [show x₀ + z₀ - 1 - t' = x₀ + y₀ + z₀ - (t' + 1) by omega] at this; exact this
          · rw [hdel] at hrest
            rcases ih (x₀ - 1) y₀ z₀ (by omega) hrest with h1 | ⟨a, b, c, rfl, hsum, hb1, hba, ha⟩
            · left; rw [show x₀ + y₀ + z₀ - (t' + 1) = x₀ - 1 + y₀ + z₀ - t' by omega]; exact h1
            · right; exact ⟨a, b, c, rfl, by omega, hb1, hba, by omega⟩
          · rw [hdel] at hrest
            rcases ih x₀ (y₀ - 1) z₀ (by omega) hrest with h1 | ⟨a, b, c, rfl, hsum, hb1, hba, ha⟩
            · left; rw [show x₀ + y₀ + z₀ - (t' + 1) = x₀ + (y₀ - 1) + z₀ - t' by omega]; exact h1
            · right; exact ⟨a, b, c, rfl, by omega, hb1, hba, by omega⟩
          · rw [hdel] at hrest
            rcases ih x₀ y₀ (z₀ - 1) hyx hrest with h1 | ⟨a, b, c, rfl, hsum, hb1, hba, ha⟩
            · left; rw [show x₀ + y₀ + z₀ - (t' + 1) = x₀ + y₀ + (z₀ - 1) - t' by omega]; exact h1
            · right; exact ⟨a, b, c, rfl, by omega, hb1, hba, by omega⟩
          · rw [hdel] at hrest
            rcases ih (x₀ - 1) (y₀ - 1) (z₀ + 1) (by omega) hrest with h1 | ⟨a, b, c, rfl, hsum, hb1, hba, ha⟩
            · left; rw [show x₀ + y₀ + z₀ - (t' + 1) = x₀ - 1 + (y₀ - 1) + (z₀ + 1) - t' by omega]; exact h1
            · right; exact ⟨a, b, c, rfl, by omega, hb1, hba, by omega⟩

theorem blockWord_reach_thm4 (k' x₀ y₀ z₀ : Nat)
    (hx₀ : x₀ = k' + 3)
    (hsum₀ : x₀ + y₀ + z₀ = 3 * k' + 5)
    (hy₀_lo : k' + 1 ≤ y₀) (hy₀_hi : y₀ ≤ k' + 2) :
    ∀ U, IsKMinor (k' + 2) (ballotTableau (blockWord x₀ y₀ z₀)) U ↔ InThm4Set k' U := by
  have hyx : y₀ ≤ x₀ := by omega
  have hbal := isBallot_blockWord x₀ y₀ z₀ hyx
  intro U
  rw [isKMinor_ballot_iff (k' + 2) (blockWord x₀ y₀ z₀) hbal U]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rcases blockWord_kminor_invariant (k' + 2) x₀ y₀ z₀ hyx u hu with rfl | ⟨a, b, c, rfl, hsum, hb1, hba, ha⟩
    · left; rw [show x₀ + y₀ + z₀ - (k' + 2) = 2 * k' + 3 by omega]
    · right
      refine ⟨a, b, c, rfl, by omega, hb1, hba, ?_⟩
      by_cases h1 : a ≤ k' + 1
      · exact Or.inl h1
      · by_cases h2 : a = k' + 2
        · exact Or.inr (Or.inl ⟨h2, by omega⟩)
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · intro hU
    rcases hU with rfl | ⟨a, b, c, rfl, hsum, hb1, hba, hcases⟩
    · refine ⟨blockWord (2 * k' + 3) 0 0, ?_, rfl⟩
      have hC := blockWord_moves_C y₀ x₀ 0 z₀
      simp only [Nat.zero_add] at hC
      rw [blockWord_b0] at hC
      have hA := blockWord_moves_A (k' + 2 - y₀) (2 * k' + 3) 0 0 (Nat.zero_le _)
      rw [show 2 * k' + 3 + (k' + 2 - y₀) = x₀ + z₀ by omega] at hA
      have htot := isWordKMinor_trans hC hA
      rw [show y₀ + (k' + 2 - y₀) = k' + 2 by omega] at htot
      exact htot
    · refine ⟨blockWord a b c, ?_, rfl⟩
      have ha_le : a ≤ k' + 3 := by rcases hcases with h | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      have hb_le : b ≤ k' + 1 := by rcases hcases with h | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      by_cases hcz : c ≤ z₀
      · have h1 := blockWord_moves_C (y₀ - b) x₀ b z₀
        rw [show b + (y₀ - b) = y₀ by omega] at h1
        have h2 := blockWord_moves_A (x₀ - a) a b z₀ hba
        rw [show a + (x₀ - a) = x₀ by omega] at h2
        have h3 := blockWord_moves_D (z₀ - c) a b c hba
        rw [show c + (z₀ - c) = z₀ by omega] at h3
        have htot := isWordKMinor_trans (isWordKMinor_trans h1 h2) h3
        rw [show y₀ - b + (x₀ - a) + (z₀ - c) = k' + 2 by omega] at htot
        exact htot
      · let e := c - z₀
        have he1 : 1 ≤ e := by omega
        have hae_le_y : a + e ≤ y₀ := by omega
        have hae_le_x : a + e ≤ x₀ := by omega
        have h1 := blockWord_moves_C (y₀ - (a + e)) x₀ (a + e) z₀
        rw [show a + e + (y₀ - (a + e)) = y₀ by omega] at h1
        have h2 := blockWord_moves_A (x₀ - (a + e)) (a + e) (a + e) z₀ (Nat.le_refl _)
        rw [show a + e + (x₀ - (a + e)) = x₀ by omega] at h2
        have h3 := blockWord_moves_E e a z₀
        rw [show z₀ + e = c by omega] at h3
        have h4 := blockWord_moves_C (a - b) a b c
        rw [show b + (a - b) = a by omega] at h4
        have htot := isWordKMinor_trans (isWordKMinor_trans (isWordKMinor_trans h1 h2) h3) h4
        rw [show y₀ - (a + e) + (x₀ - (a + e)) + e + (a - b) = k' + 2 by omega] at htot
        exact htot

theorem ballotTableau_injective_of_isBallot {w₁ w₂ : List RowDir}
    (hb1 : IsBallot w₁) (hb2 : IsBallot w₂) (h : ballotTableau w₁ = ballotTableau w₂) :
    w₁ = w₂ := by
  have h1 := ballotTableau_isTwoRowSYT w₁ hb1
  have h2 := ballotTableau_isTwoRowSYT w₂ hb2
  have hlen : w₁.length = w₂.length := by
    have := isSYT_totalCells h1.1; have := isSYT_totalCells h2.1; rw [h] at *; omega
  apply listGetOpt_ext
  intro idx
  by_cases hlt : idx < w₁.length
  · have hr1 := ballot_entry_rank 1 w₁ idx hlt
    have hr2 := ballot_entry_rank 1 w₂ idx (by omega)
    cases g1 : listGetOpt w₁ idx with
    | none => have := (listGetOpt_none_iff w₁ idx).mp g1; omega
    | some d1 =>
        cases g2 : listGetOpt w₂ idx with
        | none => have := (listGetOpt_none_iff w₂ idx).mp g2; omega
        | some d2 =>
            cases d1 with
            | T =>
                cases d2 with
                | T => rfl
                | B =>
                    have ht1 := hr1.1 g1; have hb2' := hr2.2 g2
                    have hmem1 : entryAt (ballotTableau w₁) 0 (countDir RowDir.T (w₁.take idx)) = some (1 + idx) := by
                      rw [ballotTableau_eq]
                      have hne : (ballotTop 1 w₁).isEmpty = false := by
                        cases ht : ballotTop 1 w₁ with | nil => rw [ht] at ht1; simp [listGetOpt] at ht1 | cons _ _ => rfl
                      cases ballotBot 1 w₁ <;> simp [hne, entryAt, listGetOpt, ht1]
                    have hmem2 : entryAt (ballotTableau w₂) 1 (countDir RowDir.B (w₂.take idx)) = some (1 + idx) := by
                      rw [ballotTableau_eq]
                      have hne : (ballotBot 1 w₂).isEmpty = false := by
                        cases hb' : ballotBot 1 w₂ with | nil => rw [hb'] at hb2'; simp [listGetOpt] at hb2' | cons _ _ => rfl
                      simp [hne, entryAt, listGetOpt, hb2']
                    rw [h] at hmem1
                    rcases h2.1.2.2.1 (1 + idx) (by omega) (by omega) with ⟨_, _, _, hu⟩
                    have := hu _ _ hmem1; have := hu _ _ hmem2; omega
            | B =>
                cases d2 with
                | B => rfl
                | T =>
                    have hb1' := hr1.2 g1; have ht2 := hr2.1 g2
                    have hmem1 : entryAt (ballotTableau w₁) 1 (countDir RowDir.B (w₁.take idx)) = some (1 + idx) := by
                      rw [ballotTableau_eq]
                      have hne : (ballotBot 1 w₁).isEmpty = false := by
                        cases hb' : ballotBot 1 w₁ with | nil => rw [hb'] at hb1'; simp [listGetOpt] at hb1' | cons _ _ => rfl
                      simp [hne, entryAt, listGetOpt, hb1']
                    have hmem2 : entryAt (ballotTableau w₂) 0 (countDir RowDir.T (w₂.take idx)) = some (1 + idx) := by
                      rw [ballotTableau_eq]
                      have hne : (ballotTop 1 w₂).isEmpty = false := by
                        cases ht : ballotTop 1 w₂ with | nil => rw [ht] at ht2; simp [listGetOpt] at ht2 | cons _ _ => rfl
                      cases ballotBot 1 w₂ <;> simp [hne, entryAt, listGetOpt, ht2]
                    rw [h] at hmem1
                    rcases h2.1.2.2.1 (1 + idx) (by omega) (by omega) with ⟨_, _, _, hu⟩
                    have := hu _ _ hmem1; have := hu _ _ hmem2; omega
  · rw [(listGetOpt_none_iff w₁ idx).mpr (by omega), (listGetOpt_none_iff w₂ idx).mpr (by omega)]

theorem removeMax_twoRow {n' : Nat} {T : Tableau} (h : IsTwoRowSYT (n' + 1) T) :
    IsTwoRowSYT n' (removeMax (n' + 1) T) := by
  refine ⟨removeMax_isSYT h.1, ?_⟩
  have hle : ∀ (L : Tableau), (removeMax (n' + 1) L).length ≤ L.length := by
    intro L; induction L with
    | nil => simp [removeMax]
    | cons row _ ih =>
        unfold removeMax at ih ⊢
        simp only [List.map_cons, List.filter_cons]
        cases (!(row.filter (fun v => v != n' + 1)).isEmpty) <;> simp <;> omega
  exact Nat.le_trans (hle T) h.2

theorem listGetOpt_take_lt {α : Type} (xs : List α) (a j : Nat) (hj : j < a) :
    listGetOpt (xs.take a) j = listGetOpt xs j := by
  induction xs generalizing a j with
  | nil => cases a <;> rfl
  | cons _ _ ih =>
      cases a with
      | zero => omega
      | succ a' =>
          cases j with
          | zero => rfl
          | succ j' => exact ih a' j' (by omega)

theorem removeMax_ballot_dropLast (w : List RowDir) (d : RowDir)
    (hb : IsBallot (w ++ [d])) :
    removeMax (w.length + 1) (ballotTableau (w ++ [d])) = ballotTableau w := by
  have hb0 : IsBallot w := ((isBallotFrom_append_iff 0 0 w [d]).mp hb).1
  have hsyt := ballotTableau_isTwoRowSYT (w ++ [d]) hb
  have hlen : (w ++ [d]).length = w.length + 1 := by simp
  rw [hlen] at hsyt
  have hrm_syt := removeMax_isSYT hsyt.1
  have h0_syt := ballotTableau_isTwoRowSYT w hb0
  have htop_app : ∀ m u v, ballotTop m (u ++ v) = ballotTop m u ++ ballotTop (m + u.length) v := by
    intro m u v; induction u generalizing m with
    | nil => simp [ballotTop]
    | cons e es ihe =>
        cases e <;> simp only [List.cons_append, ballotTop, List.length_cons, ihe (m + 1),
          show m + 1 + es.length = m + (es.length + 1) by omega]
  have hbot_app : ∀ m u v, ballotBot m (u ++ v) = ballotBot m u ++ ballotBot (m + u.length) v := by
    intro m u v; induction u generalizing m with
    | nil => simp [ballotBot]
    | cons e es ihe =>
        cases e <;> simp only [List.cons_append, ballotBot, List.length_cons, ihe (m + 1),
          show m + 1 + es.length = m + (es.length + 1) by omega]
  apply tableau_ext_of_entryAt hrm_syt.1 h0_syt.1.1
  intro r c
  cases d with
  | T =>
      have htop_end : ballotTop 1 (w ++ [RowDir.T]) = ballotTop 1 w ++ [w.length + 1] := by
        rw [htop_app]; simp [ballotTop, Nat.add_comm]
      have hbot_end : ballotBot 1 (w ++ [RowDir.T]) = ballotBot 1 w := by
        rw [hbot_app]; simp [ballotBot]
      have hmax : entryAt (ballotTableau (w ++ [RowDir.T])) 0 (ballotTop 1 w).length = some (w.length + 1) := by
        rw [ballotTableau_eq, htop_end, hbot_end]
        have hne : (ballotTop 1 w ++ [w.length + 1]).isEmpty = false := by
          cases ballotTop 1 w <;> simp
        cases ballotBot 1 w <;> simp [hne, entryAt, listGetOpt] <;>
          simpa [listGetOpt] using listGetOpt_append_right (ballotTop 1 w) [w.length + 1] 0
      rw [removeMax_eq_removeRowLast hsyt.1 hmax]
      have hhr : (ballotTop 1 w).length + 1 = shapeRowLen (shape (ballotTableau (w ++ [RowDir.T]))) 0 := by
        rw [ballotTableau_eq, htop_end, hbot_end]
        have hne : (ballotTop 1 w ++ [w.length + 1]).isEmpty = false := by cases ballotTop 1 w <;> simp
        cases ballotBot 1 w <;> simp [hne, shape, shapeRowLen]
      have hdown : shapeRowLen (shape (ballotTableau (w ++ [RowDir.T]))) 1 ≤ (ballotTop 1 w).length := by
        rw [ballotTableau_eq, htop_end, hbot_end]
        have hne : (ballotTop 1 w ++ [w.length + 1]).isEmpty = false := by cases ballotTop 1 w <;> simp
        have hle := isBallot_bot_le_top hb0
        cases hbot : ballotBot 1 w with
        | nil => simp [hne, shape, shapeRowLen]
        | cons _ _ => rw [hbot] at hle; simp [shape, shapeRowLen]; exact hle
      rw [entryAt_removeRowLast_of_oc hsyt.1.1 0 (ballotTop 1 w).length hhr hdown r c]
      rw [ballotTableau_eq, ballotTableau_eq, htop_end, hbot_end]
      have hne : (ballotTop 1 w ++ [w.length + 1]).isEmpty = false := by cases ballotTop 1 w <;> simp
      cases r with
      | zero =>
          by_cases hc : c = (ballotTop 1 w).length
          · subst c; simp only [true_and, ↓reduceIte]
            cases ballotBot 1 w <;> cases htop : ballotTop 1 w <;> simp [entryAt, listGetOpt]
            · exact ((listGetOpt_none_iff _ _).mpr (Nat.le_refl _)).symm
            · exact ((listGetOpt_none_iff _ _).mpr (Nat.le_refl _)).symm
          · simp only [hc, and_false, ↓reduceIte]
            by_cases hlt : c < (ballotTop 1 w).length
            · have hne0 : (ballotTop 1 w).isEmpty = false := by
                cases h : ballotTop 1 w with | nil => rw [h] at hlt; simp at hlt | cons _ _ => rfl
              cases ballotBot 1 w <;> simp [hne, hne0, entryAt, listGetOpt, listGetOpt_append_left _ _ c hlt]
            · cases ballotBot 1 w <;> cases htop : ballotTop 1 w <;> simp [entryAt, listGetOpt]
              · exact (listGetOpt_none_iff _ c).mpr (by rw [htop] at hlt hc; simp at hlt hc ⊢; omega)
              · rw [(listGetOpt_none_iff _ c).mpr (by rw [htop] at hlt hc; simp at hlt hc ⊢; omega),
                    (listGetOpt_none_iff _ c).mpr (by rw [htop] at hlt hc; simp at hlt hc ⊢; omega)]
              · exact (listGetOpt_none_iff _ c).mpr (by rw [htop] at hlt hc; simp at hlt hc ⊢; omega)
              · rw [(listGetOpt_none_iff _ c).mpr (by rw [htop] at hlt hc; simp at hlt hc ⊢; omega),
                    (listGetOpt_none_iff _ c).mpr (by rw [htop] at hlt hc; simp at hlt hc ⊢; omega)]
      | succ r' =>
          simp only [Nat.add_one_ne_zero, false_and, ↓reduceIte]
          cases hbot : ballotBot 1 w with
          | nil => cases ballotTop 1 w <;> cases r' <;> simp [entryAt, listGetOpt]
          | cons _ _ => cases r' <;> simp [entryAt, listGetOpt]
  | B =>
      have htop_end : ballotTop 1 (w ++ [RowDir.B]) = ballotTop 1 w := by
        rw [htop_app]; simp [ballotTop]
      have hbot_end : ballotBot 1 (w ++ [RowDir.B]) = ballotBot 1 w ++ [w.length + 1] := by
        rw [hbot_app]; simp [ballotBot, Nat.add_comm]
      have hneB : (ballotBot 1 w ++ [w.length + 1]).isEmpty = false := by cases ballotBot 1 w <;> simp
      have hmax : entryAt (ballotTableau (w ++ [RowDir.B])) 1 (ballotBot 1 w).length = some (w.length + 1) := by
        rw [ballotTableau_eq, htop_end, hbot_end]
        simp only [hneB, Bool.false_eq_true, ↓reduceIte, entryAt, listGetOpt]
        simpa [listGetOpt] using listGetOpt_append_right (ballotBot 1 w) [w.length + 1] 0
      rw [removeMax_eq_removeRowLast hsyt.1 hmax]
      have hhr : (ballotBot 1 w).length + 1 = shapeRowLen (shape (ballotTableau (w ++ [RowDir.B]))) 1 := by
        rw [ballotTableau_eq, htop_end, hbot_end]; simp [hneB, shape, shapeRowLen]
      have hdown : shapeRowLen (shape (ballotTableau (w ++ [RowDir.B]))) 2 ≤ (ballotBot 1 w).length := by
        rw [ballotTableau_eq, htop_end, hbot_end]; simp [hneB, shape, shapeRowLen]
      rw [entryAt_removeRowLast_of_oc hsyt.1.1 1 (ballotBot 1 w).length hhr hdown r c]
      rw [ballotTableau_eq, ballotTableau_eq, htop_end, hbot_end]
      simp only [hneB, Bool.false_eq_true, ↓reduceIte]
      have htop_ne : (ballotTop 1 w).isEmpty = false := by
        have hle := isBallot_bot_le_top hb; rw [htop_end, hbot_end] at hle
        cases h : ballotTop 1 w with | nil => rw [h] at hle; simp at hle | cons _ _ => rfl
      cases r with
      | zero =>
          simp only [show ¬ (0 = 1 ∧ c = (ballotBot 1 w).length) by omega, ↓reduceIte]
          cases ballotBot 1 w <;> simp [htop_ne, entryAt, listGetOpt]
      | succ r' =>
          cases r' with
          | zero =>
              by_cases hc : c = (ballotBot 1 w).length
              · subst c; simp only [true_and, ↓reduceIte]
                cases hbot : ballotBot 1 w with
                | nil => simp [htop_ne, entryAt, listGetOpt]
                | cons _ _ => simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, entryAt, listGetOpt]
                              exact ((listGetOpt_none_iff _ _).mpr (Nat.le_refl _)).symm
              · simp only [hc, and_false, ↓reduceIte]
                by_cases hlt : c < (ballotBot 1 w).length
                · cases hbot : ballotBot 1 w with
                  | nil => rw [hbot] at hlt; simp at hlt
                  | cons _ _ =>
                      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, entryAt, listGetOpt]
                      exact listGetOpt_append_left _ [w.length + 1] c (by rw [← hbot]; exact hlt)
                · cases hbot : ballotBot 1 w with
                  | nil =>
                      simp only [List.isEmpty_nil, ↓reduceIte, htop_ne, Bool.false_eq_true, entryAt, listGetOpt]
                      exact (listGetOpt_none_iff [w.length + 1] c).mpr (by rw [hbot] at hc; simp at hc ⊢; omega)
                  | cons _ _ =>
                      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, entryAt, listGetOpt]
                      rw [(listGetOpt_none_iff _ c).mpr (by rw [hbot] at hlt hc; simp at hlt hc ⊢; omega),
                          (listGetOpt_none_iff _ c).mpr (by rw [hbot] at hlt hc; simp at hlt hc ⊢; omega)]
          | succ r'' =>
              simp only [show ¬ (r'' + 2 = 1 ∧ c = (ballotBot 1 w).length) by omega, ↓reduceIte]
              cases ballotBot 1 w <;> simp [htop_ne, entryAt, listGetOpt]

theorem equalMinorSets_prefix_drop {k : Nat} (d : Nat) (w₁ w₂ : List RowDir)
    (hb1 : IsBallot w₁) (hb2 : IsBallot w₂)
    (hlen1 : w₁.length = w₂.length) (hk : 1 ≤ k) (hkn : k + 2 + d ≤ w₁.length)
    (heq : EqualMinorSets k (ballotTableau w₁) (ballotTableau w₂)) :
    IsBallot (w₁.take (w₁.length - d)) ∧
    IsBallot (w₂.take (w₂.length - d)) ∧
    EqualMinorSets k (ballotTableau (w₁.take (w₁.length - d))) (ballotTableau (w₂.take (w₂.length - d))) := by
  induction d with
  | zero => simp [hb1, hb2, heq]
  | succ d' ih =>
      rcases ih (by omega) with ⟨hb1', hb2', heq'⟩
      have hsplit : ∀ (w : List RowDir) (m : Nat), m + 1 ≤ w.length →
          ∃ e, w.take (m + 1) = w.take m ++ [e] := by
        intro w m hm
        rcases (listGetOpt_isSome_iff w m).mpr (by omega) with ⟨e, he⟩
        refine ⟨e, ?_⟩
        apply listGetOpt_ext; intro i
        by_cases h1 : i < m
        · rw [listGetOpt_append_left _ _ i (by simp [List.length_take]; omega),
              listGetOpt_take_lt w (m + 1) i (by omega), listGetOpt_take_lt w m i h1]
        · by_cases h2 : i = m
          · subst i
            rw [listGetOpt_take_lt w (m + 1) m (by omega), he]
            have hlen_m : (w.take m).length = m := by simp [List.length_take]; omega
            conv => rhs; arg 2; rw [← hlen_m]
            simpa [listGetOpt] using (listGetOpt_append_right (w.take m) [e] 0).symm
          · rw [(listGetOpt_none_iff _ i).mpr (by simp [List.length_take]; omega),
                (listGetOpt_none_iff _ i).mpr (by simp [List.length_take]; omega)]
      rcases hsplit w₁ (w₁.length - (d' + 1)) (by omega) with ⟨e1, hsp1⟩
      rcases hsplit w₂ (w₂.length - (d' + 1)) (by omega) with ⟨e2, hsp2⟩
      rw [show w₁.length - (d' + 1) + 1 = w₁.length - d' by omega] at hsp1
      rw [show w₂.length - (d' + 1) + 1 = w₂.length - d' by omega] at hsp2
      rw [hsp1] at hb1' heq'; rw [hsp2] at hb2' heq'
      have hb1'' := ((isBallotFrom_append_iff 0 0 _ [e1]).mp hb1').1
      have hb2'' := ((isBallotFrom_append_iff 0 0 _ [e2]).mp hb2').1
      refine ⟨hb1'', hb2'', ?_⟩
      have hsz1 : (w₁.take (w₁.length - (d' + 1))).length + 1 = w₁.length - d' := by simp [List.length_take]; omega
      have hsz2 : (w₂.take (w₂.length - (d' + 1))).length + 1 = w₁.length - d' := by simp [List.length_take]; omega
      have hsyt1 := (ballotTableau_isTwoRowSYT _ hb1').1
      have hsyt2 := (ballotTableau_isTwoRowSYT _ hb2').1
      simp only [List.length_append, List.length_singleton, hsz1, hsz2] at hsyt1 hsyt2
      have hrm := lemma1_largest_entry.2.2.2 k (w₁.length - d') _ _ hk (by omega) hsyt1 hsyt2 heq'
      have hrm1 := removeMax_ballot_dropLast (w₁.take (w₁.length - (d' + 1))) e1 hb1'
      have hrm2 := removeMax_ballot_dropLast (w₂.take (w₂.length - (d' + 1))) e2 hb2'
      rw [hsz1] at hrm1; rw [hsz2] at hrm2
      rw [hrm1, hrm2] at hrm
      exact hrm

/-! Computable deduplicated two-row `k`-minor word list (used for `n=4`, `n=6`, and `k=4, n=12`). -/

def memWord (x : List RowDir) : List (List RowDir) → Bool
  | [] => false
  | y :: ys => if x == y then true else memWord x ys

def insertWordDedup (x : List RowDir) (acc : List (List RowDir)) : List (List RowDir) :=
  if memWord x acc then acc else x :: acc

def mergeDedup (acc : List (List RowDir)) : List (List RowDir) → List (List RowDir)
  | [] => acc
  | x :: xs => mergeDedup (insertWordDedup x acc) xs

def ballotMinors1Aux (w : List RowDir) : Nat → List (List RowDir) → List (List RowDir)
  | 0, acc => acc
  | i + 1, acc => ballotMinors1Aux w i (insertWordDedup (ballotDelete w i) acc)

def ballotWordMinorsStep (ws : List (List RowDir)) (acc : List (List RowDir)) : List (List RowDir) :=
  match ws with
  | [] => acc
  | w :: rest => ballotWordMinorsStep rest (ballotMinors1Aux w w.length acc)

def ballotWordMinors : Nat → List RowDir → List (List RowDir)
  | 0, w => [w]
  | k + 1, w => ballotWordMinorsStep (ballotWordMinors k w) []

def sameWordSet (xs ys : List (List RowDir)) : Bool :=
  xs.all (fun x => memWord x ys) && ys.all (fun y => memWord y xs)

theorem memWord_eq_true_iff (x : List RowDir) (xs : List (List RowDir)) :
    memWord x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [memWord]
  | cons y ys ih =>
      simp only [memWord, List.mem_cons]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hbeq : (x == y) = false := by simp [hxy]
        simp [hbeq, ih, hxy]

theorem mem_insertWordDedup (x u : List RowDir) (acc : List (List RowDir)) :
    u ∈ insertWordDedup x acc ↔ u = x ∨ u ∈ acc := by
  unfold insertWordDedup
  cases h : memWord x acc with
  | true =>
      simp only [↓reduceIte]
      have hx : x ∈ acc := (memWord_eq_true_iff x acc).mp h
      exact ⟨Or.inr, fun hu => Or.elim hu (fun hux => hux ▸ hx) id⟩
  | false => simp

theorem mem_ballotMinors1Aux (w u : List RowDir) (m : Nat) (acc : List (List RowDir)) :
    u ∈ ballotMinors1Aux w m acc ↔
      (∃ idx, idx < m ∧ ballotDelete w idx = u) ∨ u ∈ acc := by
  induction m generalizing acc with
  | zero => simp [ballotMinors1Aux]
  | succ m' ih =>
      simp only [ballotMinors1Aux, ih, mem_insertWordDedup]
      constructor
      · rintro (⟨idx, hlt, heq⟩ | rfl | hacc)
        · exact Or.inl ⟨idx, by omega, heq⟩
        · exact Or.inl ⟨m', by omega, rfl⟩
        · exact Or.inr hacc
      · rintro (⟨idx, hlt, heq⟩ | hacc)
        · by_cases hm : idx = m'
          · subst hm; exact Or.inr (Or.inl heq.symm)
          · exact Or.inl ⟨idx, by omega, heq⟩
        · exact Or.inr (Or.inr hacc)

theorem mem_ballotWordMinorsStep (ws : List (List RowDir)) (acc : List (List RowDir)) (u : List RowDir) :
    u ∈ ballotWordMinorsStep ws acc ↔
      (∃ v, v ∈ ws ∧ ∃ idx, idx < v.length ∧ ballotDelete v idx = u) ∨ u ∈ acc := by
  induction ws generalizing acc with
  | nil => simp [ballotWordMinorsStep]
  | cons w rest ih =>
      simp only [ballotWordMinorsStep, ih, mem_ballotMinors1Aux, List.mem_cons]
      constructor
      · rintro (⟨v, hv, idx, hidx, heq⟩ | ⟨idx, hidx, heq⟩ | hacc)
        · exact Or.inl ⟨v, Or.inr hv, idx, hidx, heq⟩
        · exact Or.inl ⟨w, Or.inl rfl, idx, hidx, heq⟩
        · exact Or.inr hacc
      · rintro (⟨v, rfl | hv, idx, hidx, heq⟩ | hacc)
        · exact Or.inr (Or.inl ⟨idx, hidx, heq⟩)
        · exact Or.inl ⟨v, hv, idx, hidx, heq⟩
        · exact Or.inr (Or.inr hacc)

theorem mem_ballotWordMinors_iff (k : Nat) (w u : List RowDir) :
    u ∈ ballotWordMinors k w ↔ IsWordKMinor k w u := by
  induction k generalizing u with
  | zero =>
      simp only [ballotWordMinors, List.mem_singleton]
      exact ⟨fun h => h ▸ IsWordKMinor.zero w, fun h => by cases h; rfl⟩
  | succ k' ih =>
      simp only [ballotWordMinors, mem_ballotWordMinorsStep, ih, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨v, hv, idx, hidx, rfl⟩
        exact isWordKMinor_trans hv (IsWordKMinor.succ idx hidx (IsWordKMinor.zero _))
      · intro h
        have hsplit : ∀ a b (x z : List RowDir), IsWordKMinor (a + b) x z →
            ∃ y, IsWordKMinor a x y ∧ IsWordKMinor b y z := by
          intro a b; induction a with
          | zero => intro x z hz; exact ⟨x, IsWordKMinor.zero x, by simpa using hz⟩
          | succ a' iha =>
              intro x z hz
              rw [show a' + 1 + b = (a' + b) + 1 by omega] at hz
              cases hz with
              | succ idx hidx hr =>
                  rcases iha _ z hr with ⟨y, hy1, hy2⟩
                  exact ⟨y, IsWordKMinor.succ idx hidx hy1, hy2⟩
        rcases hsplit k' 1 w u h with ⟨v, hv1, hv2⟩
        cases hv2 with
        | succ idx hidx h0 => cases h0; exact ⟨v, hv1, idx, hidx, rfl⟩

theorem equalMinorSets_of_sameWordSet (k : Nat) (w₁ w₂ : List RowDir)
    (hb1 : IsBallot w₁) (hb2 : IsBallot w₂)
    (hsame : sameWordSet (ballotWordMinors k w₁) (ballotWordMinors k w₂) = true) :
    EqualMinorSets k (ballotTableau w₁) (ballotTableau w₂) := by
  simp only [sameWordSet, Bool.and_eq_true, List.all_eq_true, memWord_eq_true_iff] at hsame
  intro U
  rw [isKMinor_ballot_iff k w₁ hb1 U, isKMinor_ballot_iff k w₂ hb2 U]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, (mem_ballotWordMinors_iff k w₂ u).mp (hsame.1 u ((mem_ballotWordMinors_iff k w₁ u).mpr hu)), rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, (mem_ballotWordMinors_iff k w₁ u).mp (hsame.2 u ((mem_ballotWordMinors_iff k w₂ u).mpr hu)), rfl⟩

def twoRowN4A : List RowDir := [RowDir.T, RowDir.T, RowDir.B, RowDir.B]
def twoRowN4B : List RowDir := [RowDir.T, RowDir.B, RowDir.T, RowDir.B]
def twoRowN6A : List RowDir := [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B]
def twoRowN6B : List RowDir := [RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B]

theorem twoRowN4_same : sameWordSet (ballotWordMinors 1 twoRowN4A) (ballotWordMinors 1 twoRowN4B) = true := by
  decide

theorem twoRowN6_same : sameWordSet (ballotWordMinors 2 twoRowN6A) (ballotWordMinors 2 twoRowN6B) = true := by
  decide

theorem isKMinor_of_k_ge_n {k n : Nat} {T U : Tableau} (hT : IsSYT n T) :
    (k = n → (IsKMinor k T U ↔ U = [])) ∧
    (n < k → ¬ IsKMinor k T U) := by
  have h1 : ∀ m (X Y : Tableau), IsSYT m X → (IsKMinor m X Y ↔ Y = []) := by
    intro m
    induction m with
    | zero =>
        intro X Y hX
        have hXnil : X = [] := by
          have htc := isSYT_totalCells hX
          cases X with
          | nil => rfl
          | cons row _ =>
              have hp := isYoungDiagram_pos hX.1 0 (by simp [shape])
              simp only [totalCells, shape, List.map_cons, diagramSize] at htc
              simp only [shape, List.map_cons, shapeRowLen] at hp
              omega
        subst hXnil
        exact ⟨fun h => by cases h; rfl, fun h => h ▸ IsKMinor.zero []⟩
    | succ m' ihm =>
        intro X Y hX
        have htc := isSYT_totalCells hX
        constructor
        · intro h
          cases h with
          | succ idx h1 h2 hr =>
              rw [htc] at h2
              exact (ihm _ Y (deleteEntry_isSYT_and_shape hX h1 h2).1).mp hr
        · rintro rfl
          have hdel := (deleteEntry_isSYT_and_shape hX (m := 1) (Nat.le_refl 1) (by omega)).1
          exact IsKMinor.succ 1 (Nat.le_refl 1) (by omega) ((ihm _ [] hdel).mpr rfl)
  refine ⟨fun hkn => hkn ▸ h1 n T U hT, fun hgt hU => ?_⟩
  have hsp := isKMinor_split (j := n) (d := k - n) (by rw [show n + (k - n) = k by omega]; exact hU)
  rcases hsp with ⟨V, hV1, hV2⟩
  have hVnil : V = [] := (h1 n T V hT).mp hV1
  subst hVnil
  have hpos : ∃ d', k - n = d' + 1 := ⟨k - n - 1, by omega⟩
  rcases hpos with ⟨d', hd'⟩
  rw [hd'] at hV2
  cases hV2 with
  | succ m hm1 hmn _ => simp [totalCells, shape, diagramSize] at hmn; omega

theorem isSYT_one_unique {U : Tableau} (h : IsSYT 1 U) : U = [[1]] := by
  have htc := isSYT_totalCells h
  rcases h.2.2.1 1 (Nat.le_refl 1) (Nat.le_refl 1) with ⟨r, c, hget, _⟩
  have hlt := cell_coord_sum_lt_diagramSize h.1 r c (entryAt_lt_shapeRowLen hget)
  simp only [totalCells] at htc
  have hr0 : r = 0 := by omega
  have hc0 : c = 0 := by omega
  subst hr0; subst hc0
  cases U with
  | nil => simp [entryAt, listGetOpt] at hget
  | cons row rows =>
      cases rows with
      | cons r2 _ =>
          have hp1 := isYoungDiagram_pos h.1 0 (by simp [shape])
          have hp2 := isYoungDiagram_pos h.1 1 (by simp [shape])
          simp [shape, diagramSize, shapeRowLen] at htc hp1 hp2; omega
      | nil =>
          cases row with
          | nil => simp [entryAt, listGetOpt] at hget
          | cons a as =>
              cases as with
              | cons _ _ => simp [shape, diagramSize] at htc
              | nil => simp [entryAt, listGetOpt] at hget; subst hget; rfl

theorem not_inj_twoRow_of_le_k_plus_1 {k n : Nat} (_hk : 1 ≤ k) (hn : 2 ≤ n) (hlek : n ≤ k + 1) :
    ¬ InjectiveTwoRowMinorSet k n := by
  let w₁ := blockWord n 0 0
  let w₂ := [RowDir.T, RowDir.B] ++ List.replicate (n - 2) RowDir.T
  have hb1 : IsBallot w₁ := isBallot_blockWord n 0 0 (Nat.zero_le _)
  have hb2 : IsBallot w₂ := by
    unfold IsBallot w₂
    rw [isBallotFrom_append_iff]
    exact ⟨⟨by omega, trivial⟩, isBallotFrom_replicate_T _ _ _⟩
  have hl1 : w₁.length = n := by unfold w₁ blockWord; simp
  have hl2 : w₂.length = n := by unfold w₂; simp; omega
  have hs1 : IsTwoRowSYT n (ballotTableau w₁) := by rw [← hl1]; exact ballotTableau_isTwoRowSYT w₁ hb1
  have hs2 : IsTwoRowSYT n (ballotTableau w₂) := by rw [← hl2]; exact ballotTableau_isTwoRowSYT w₂ hb2
  have hne : ballotTableau w₁ ≠ ballotTableau w₂ := fun heq => by
    have hw := ballotTableau_injective_of_isBallot hb1 hb2 heq
    have h1 : listGetOpt w₁ 1 = some RowDir.T := by
      unfold w₁ blockWord; simp only [List.replicate_zero, List.append_nil]
      exact listGetOpt_replicate n RowDir.T 1 (by omega)
    have h2 : listGetOpt w₂ 1 = some RowDir.B := rfl
    rw [hw] at h1; rw [h1] at h2; simp at h2
  intro hinj
  apply hne
  apply hinj _ _ hs1 hs2
  intro U
  by_cases hkn : k = n
  · rw [(isKMinor_of_k_ge_n hs1.1).1 hkn, (isKMinor_of_k_ge_n hs2.1).1 hkn]
  · by_cases hgt : n < k
    · exact ⟨fun h => False.elim ((isKMinor_of_k_ge_n hs1.1).2 hgt h),
             fun h => False.elim ((isKMinor_of_k_ge_n hs2.1).2 hgt h)⟩
    · have hneq : n = k + 1 := by omega
      have hall1 : ∀ X, IsSYT (k + 1) X → (IsKMinor k X U ↔ U = [[1]]) := by
        intro X hX
        constructor
        · intro hU; exact isSYT_one_unique (isKMinor_isSYT (q := 1) (by omega) hX hU)
        · rintro rfl
          have hex : ∀ m (Y : Tableau), IsSYT (m + 1) Y → ∃ Z, IsKMinor m Y Z := by
            intro m; induction m with
            | zero => intro Y _; exact ⟨Y, IsKMinor.zero Y⟩
            | succ m' ihm =>
                intro Y hY
                have htc := isSYT_totalCells hY
                have hdel := (deleteEntry_isSYT_and_shape hY (m := 1) (Nat.le_refl 1) (by omega)).1
                rcases ihm _ hdel with ⟨Z, hZ⟩
                exact ⟨Z, IsKMinor.succ 1 (Nat.le_refl 1) (by omega) hZ⟩
          rcases hex k X hX with ⟨Z, hZ⟩
          have hZ1 := isSYT_one_unique (isKMinor_isSYT (q := 1) (by omega) hX hZ)
          rwa [← hZ1]
      rw [hneq] at hs1 hs2
      rw [hall1 _ hs1.1, hall1 _ hs2.1]

theorem not_inj_twoRow_range (k₀ n : Nat) (hk0 : 2 ≤ k₀) (hlo : 2 * k₀ + 1 ≤ n) (hhi : n + 1 ≤ 3 * k₀) :
    ∃ T T', IsTwoRowSYT n T ∧ IsTwoRowSYT n T' ∧ T ≠ T' ∧ EqualMinorSets k₀ T T' := by
  let k' := k₀ - 2
  have hk_eq : k' + 2 = k₀ := by omega
  let w := blockWord (k' + 3) (k' + 1) (k' + 1)
  let w' := blockWord (k' + 3) (k' + 2) k'
  have hb := isBallot_blockWord (k' + 3) (k' + 1) (k' + 1) (by omega)
  have hb' := isBallot_blockWord (k' + 3) (k' + 2) k' (by omega)
  have hlw : w.length = 3 * k' + 5 := by unfold w blockWord; simp; omega
  have hlw' : w'.length = 3 * k' + 5 := by unfold w' blockWord; simp; omega
  have heq_top : EqualMinorSets (k' + 2) (ballotTableau w) (ballotTableau w') := fun U => by
    rw [blockWord_reach_thm4 k' (k' + 3) (k' + 1) (k' + 1) rfl (by omega) (by omega) (by omega),
        blockWord_reach_thm4 k' (k' + 3) (k' + 2) k' rfl (by omega) (by omega) (by omega)]
  let d := 3 * k' + 5 - n
  have hdrop := equalMinorSets_prefix_drop d w w' hb hb' (by omega) (by omega) (by omega) heq_top
  have hl1 : (w.take (w.length - d)).length = n := by simp [List.length_take]; omega
  have hl2 : (w'.take (w'.length - d)).length = n := by simp [List.length_take]; omega
  refine ⟨ballotTableau (w.take (w.length - d)), ballotTableau (w'.take (w'.length - d)),
          by rw [← hl1]; exact ballotTableau_isTwoRowSYT _ hdrop.1,
          by rw [← hl2]; exact ballotTableau_isTwoRowSYT _ hdrop.2.1, ?_, by rw [← hk_eq]; exact hdrop.2.2⟩
  intro heq
  have hweq := ballotTableau_injective_of_isBallot hdrop.1 hdrop.2.1 heq
  let pos := 2 * k' + 4
  have hpos_lt : pos < w.length - d := by omega
  have hp1 : listGetOpt (w.take (w.length - d)) pos = some RowDir.T := by
    rw [listGetOpt_take_lt w (w.length - d) pos hpos_lt]
    unfold w blockWord
    rw [show pos = (List.replicate (k' + 3) RowDir.T ++ List.replicate (k' + 1) RowDir.B).length + 0 by simp; omega,
        listGetOpt_append_right]
    exact listGetOpt_replicate (k' + 1) RowDir.T 0 (by omega)
  have hp2 : listGetOpt (w'.take (w'.length - d)) pos = some RowDir.B := by
    rw [listGetOpt_take_lt w' (w'.length - d) pos (by omega)]
    unfold w' blockWord
    rw [List.append_assoc, show pos = (List.replicate (k' + 3) RowDir.T).length + (k' + 1) by simp; omega,
        listGetOpt_append_right, listGetOpt_append_left _ _ (k' + 1) (by simp)]
    exact listGetOpt_replicate (k' + 2) RowDir.B (k' + 1) (by omega)
  rw [hweq] at hp1; rw [hp1] at hp2; simp at hp2

theorem not_inj_twoRow_all (k n : Nat) (hk : 2 ≤ k) (hn : 2 ≤ n) (hhi : n + 1 ≤ 3 * k) :
    ¬ InjectiveTwoRowMinorSet k n := by
  by_cases hsmall : n ≤ k + 1
  · exact not_inj_twoRow_of_le_k_plus_1 (by omega) hn hsmall
  · by_cases htop : 2 * k + 1 ≤ n
    · rcases not_inj_twoRow_range k n hk htop hhi with ⟨T, T', hT, hT', hne, heq⟩
      intro hinj; exact hne (hinj T T' hT hT' heq)
    · by_cases hn4 : n = 4
      · subst n
        have hbA : IsBallot twoRowN4A := by simp [IsBallot, IsBallotFrom, twoRowN4A]
        have hbB : IsBallot twoRowN4B := by simp [IsBallot, IsBallotFrom, twoRowN4B]
        have h1 := ballotTableau_isTwoRowSYT twoRowN4A hbA
        have h2 := ballotTableau_isTwoRowSYT twoRowN4B hbB
        have heq1 := equalMinorSets_of_sameWordSet 1 twoRowN4A twoRowN4B hbA hbB twoRowN4_same
        have heqk := (lemma2_monotone_in_k 1 k 4 _ _ (Nat.le_refl 1) (by omega) (by omega) h1.1 h2.1).1 heq1
        have hne : ballotTableau twoRowN4A ≠ ballotTableau twoRowN4B := by decide
        intro hinj; exact hne (hinj _ _ h1 h2 heqk)
      · by_cases hn5 : n = 5
        · subst n
          rcases not_inj_twoRow_range 2 5 (Nat.le_refl 2) (by omega) (by omega) with ⟨T, T', hT, hT', hne, heq2⟩
          have heqk := (lemma2_monotone_in_k 2 k 5 T T' (by omega) hk (by omega) hT.1 hT'.1).1 heq2
          intro hinj; exact hne (hinj T T' hT hT' heqk)
        · by_cases hn6 : n = 6
          · subst n
            have hbA : IsBallot twoRowN6A := by simp [IsBallot, IsBallotFrom, twoRowN6A]
            have hbB : IsBallot twoRowN6B := by simp [IsBallot, IsBallotFrom, twoRowN6B]
            have h1 := ballotTableau_isTwoRowSYT twoRowN6A hbA
            have h2 := ballotTableau_isTwoRowSYT twoRowN6B hbB
            have heq2 := equalMinorSets_of_sameWordSet 2 twoRowN6A twoRowN6B hbA hbB twoRowN6_same
            have heqk := (lemma2_monotone_in_k 2 k 6 _ _ (by omega) hk (by omega) h1.1 h2.1).1 heq2
            have hne : ballotTableau twoRowN6A ≠ ballotTableau twoRowN6B := by decide
            intro hinj; exact hne (hinj _ _ h1 h2 heqk)
          · have hn7 : 7 ≤ n := by omega
            let k₀ := if n % 2 = 1 then (n - 1) / 2 else n / 2 - 1
            have hk0_ge : 2 ≤ k₀ := by dsimp only [k₀]; split <;> omega
            have hk0_le : k₀ ≤ k := by dsimp only [k₀]; split <;> omega
            have hlo : 2 * k₀ + 1 ≤ n := by dsimp only [k₀]; split <;> omega
            have hhi' : n + 1 ≤ 3 * k₀ := by dsimp only [k₀]; split <;> omega
            rcases not_inj_twoRow_range k₀ n hk0_ge hlo hhi' with ⟨T, T', hT, hT', hne, heq0⟩
            have heqk := (lemma2_monotone_in_k k₀ k n T T' (by omega) hk0_le (by omega) hT.1 hT'.1).1 heq0
            intro hinj; exact hne (hinj T T' hT hT' heqk)

theorem listNodup_pairwise_ne {α : Type} {L : List α} (hnd : ListNodup L) :
    ∀ i j x y, i < j → listGetOpt L i = some x → listGetOpt L j = some y → x ≠ y := by
  induction L with
  | nil => intro i _ _ _ _ hi; simp [listGetOpt] at hi
  | cons a rest ih =>
      intro i j x y hij hi hj
      cases i with
      | zero =>
          simp [listGetOpt] at hi; subst x
          cases j with
          | zero => omega
          | succ j' =>
              simp [listGetOpt] at hj
              intro heq; subst heq
              exact hnd.1 ((mem_iff_listGetOpt rest a).mpr ⟨j', hj⟩)
      | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
              exact ih hnd.2 i' j' x y (by omega) hi hj

theorem listNodup_append {α : Type} {xs ys : List α} (hx : ListNodup xs) (hy : ListNodup ys)
    (hdisj : ∀ a, a ∈ xs → a ∉ ys) : ListNodup (xs ++ ys) := by
  induction xs with
  | nil => simpa using hy
  | cons a rest ih =>
      refine ⟨?_, ih hx.2 (fun b hb => hdisj b (List.mem_cons_of_mem a hb))⟩
      change ¬ a ∈ rest ++ ys
      rw [List.mem_append]; rintro (h | h)
      · exact hx.1 h
      · exact hdisj a (List.mem_cons_self ..) h

theorem listNodup_map_of_inj {α β : Type} {f : α → β} {xs : List α}
    (hnd : ListNodup xs) (hinj : ∀ a b, a ∈ xs → b ∈ xs → f a = f b → a = b) :
    ListNodup (xs.map f) := by
  induction xs with
  | nil => trivial
  | cons a rest ih =>
      refine ⟨?_, ih hnd.2 (fun x y hx hy => hinj x y (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy))⟩
      rw [List.mem_map]; rintro ⟨b, hb, hfab⟩
      have heq := hinj b a (List.mem_cons_of_mem a hb) (List.mem_cons_self ..) hfab
      subst heq; exact hnd.1 hb

theorem listNodup_range1Aux (s c : Nat) : ListNodup (range1Aux s c) := by
  induction c generalizing s with
  | zero => trivial
  | succ c' ih =>
      refine ⟨?_, ih (s + 1)⟩
      intro hm
      have := (mem_range1Aux (s + 1) c' s).mp hm; omega

theorem blockWord_params_inj {a₁ b₁ c₁ a₂ b₂ c₂ : Nat} (hb1 : 1 ≤ b₁) (hb2 : 1 ≤ b₂)
    (heq : blockWord a₁ b₁ c₁ = blockWord a₂ b₂ c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have hcb : countDir RowDir.B (blockWord a₁ b₁ c₁) = countDir RowDir.B (blockWord a₂ b₂ c₂) :=
    congrArg (countDir RowDir.B) heq
  simp [blockWord, countDir_append, countDir_replicate] at hcb
  have hb : b₁ = b₂ := by omega
  have hget : ∀ a b c i, i < a → listGetOpt (blockWord a b c) i = some RowDir.T := by
    intro a b c i hi
    unfold blockWord
    rw [listGetOpt_append_left _ _ i (by simp; omega), listGetOpt_append_left _ _ i (by simp; omega)]
    exact listGetOpt_replicate a RowDir.T i hi
  have hgetB : ∀ a b c, 1 ≤ b → listGetOpt (blockWord a b c) a = some RowDir.B := by
    intro a b c hbp
    unfold blockWord
    rw [listGetOpt_append_left _ _ a (by simp; omega)]
    have h1 := listGetOpt_append_right (List.replicate a RowDir.T) (List.replicate b RowDir.B) 0
    simp only [List.length_replicate, Nat.add_zero] at h1
    rw [h1]; exact listGetOpt_replicate b RowDir.B 0 (by omega)
  have ha : a₁ = a₂ := by
    by_cases h1 : a₁ < a₂
    · have g1 := hgetB a₁ b₁ c₁ hb1
      have g2 := hget a₂ b₂ c₂ a₁ h1
      rw [heq] at g1; rw [g1] at g2; cases g2
    · by_cases h2 : a₂ < a₁
      · have g1 := hget a₁ b₁ c₁ a₂ h2
        have g2 := hgetB a₂ b₂ c₂ hb2
        rw [heq] at g1; rw [g1] at g2; cases g2
      · omega
  have hlen := congrArg List.length heq
  simp only [blockWord, List.length_append, List.length_replicate] at hlen
  exact ⟨ha, hb, by omega⟩

def thm4TriPairs : Nat → List (Nat × Nat)
  | 0 => []
  | m + 1 => thm4TriPairs m ++ (range1Aux 1 (m + 1)).map (fun b => (m + 1, b))

theorem thm4TriPairs_props (m : Nat) :
    2 * (thm4TriPairs m).length = m * (m + 1) ∧
    ListNodup (thm4TriPairs m) ∧
    (∀ p, p ∈ thm4TriPairs m ↔ 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ m) := by
  induction m with
  | zero =>
      refine ⟨rfl, trivial, fun p => by simp [thm4TriPairs]; omega⟩
  | succ m' ih =>
      have hrlen : ∀ s c, (range1Aux s c).length = c := by
        intro s c; induction c generalizing s with
        | zero => rfl | succ c' ihc => simp [range1Aux, ihc]
      have hlen : 2 * (thm4TriPairs (m' + 1)).length = (m' + 1) * (m' + 2) := by
        simp only [thm4TriPairs, List.length_append, List.length_map, hrlen]
        have hih := ih.1
        have hmul : (m' + 1) * (m' + 2) = m' * (m' + 1) + 2 * (m' + 1) := by
          rw [Nat.mul_add, Nat.add_mul, Nat.mul_add]; omega
        omega
      have hnd : ListNodup (thm4TriPairs (m' + 1)) := by
        apply listNodup_append ih.2.1
        · exact listNodup_map_of_inj (listNodup_range1Aux 1 (m' + 1)) (fun _ _ _ _ h => by injection h)
        · intro p hp hm
          rw [List.mem_map] at hm
          rcases hm with ⟨b, _, rfl⟩
          have := (ih.2.2 (m' + 1, b)).mp hp; omega
      refine ⟨hlen, hnd, fun p => ?_⟩
      simp only [thm4TriPairs, List.mem_append, ih.2.2, List.mem_map, mem_range1Aux]
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨b, ⟨h1, h2⟩, rfl⟩)
        · exact ⟨h1, h2, by omega⟩
        · exact ⟨h1, by omega, Nat.le_refl _⟩
      · rintro ⟨h1, h2, h3⟩
        by_cases hlt : p.1 ≤ m'
        · left; exact ⟨h1, h2, hlt⟩
        · right; exact ⟨p.2, ⟨h1, by omega⟩, Prod.ext (by omega) rfl⟩

def thm4Pairs (k' : Nat) : List (Nat × Nat) :=
  thm4TriPairs (k' + 1) ++
  (range1Aux 1 (k' + 1)).map (fun b => (k' + 2, b)) ++
  (range1Aux 1 k').map (fun b => (k' + 3, b))

def thm4List (k' : Nat) : List Tableau :=
  ballotTableau (blockWord (2 * k' + 3) 0 0) ::
  (thm4Pairs k').map (fun p => ballotTableau (blockWord p.1 p.2 (2 * k' + 3 - p.1 - p.2)))

theorem thm4List_props (k' : Nat) :
    2 * (thm4List k').length = (k' + 6) * (k' + 1) ∧
    (∀ i j T₁ T₂, i < j → listGetOpt (thm4List k') i = some T₁ →
      listGetOpt (thm4List k') j = some T₂ → T₁ ≠ T₂) ∧
    (∀ U, InThm4Set k' U ↔ U ∈ thm4List k') := by
  have hrlen : ∀ s c, (range1Aux s c).length = c := by
    intro s c; induction c generalizing s with
    | zero => rfl | succ c' ihc => simp [range1Aux, ihc]
  have htri := thm4TriPairs_props (k' + 1)
  have hlen : 2 * (thm4List k').length = (k' + 6) * (k' + 1) := by
    simp only [thm4List, thm4Pairs, List.length_cons, List.length_map, List.length_append, hrlen]
    have htri1 : 2 * (thm4TriPairs (k' + 1)).length = (k' + 1) * (k' + 2) := htri.1
    have hm1 : (k' + 6) * (k' + 1) = (k' + 1) * (k' + 2) + 4 * k' + 4 := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    omega
  have hp_mem : ∀ p, p ∈ thm4Pairs k' ↔
      1 ≤ p.2 ∧ p.2 ≤ p.1 ∧
      (p.1 ≤ k' + 1 ∨ (p.1 = k' + 2 ∧ p.2 ≤ k' + 1) ∨ (p.1 = k' + 3 ∧ p.2 ≤ k')) := by
    intro p
    simp only [thm4Pairs, List.mem_append, htri.2.2, List.mem_map, mem_range1Aux]
    constructor
    · rintro ((⟨h1, h2, h3⟩ | ⟨b, ⟨h1, h2⟩, rfl⟩) | ⟨b, ⟨h1, h2⟩, rfl⟩)
      · exact ⟨h1, h2, Or.inl h3⟩
      · exact ⟨h1, by omega, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩
      · exact ⟨h1, by omega, Or.inr (Or.inr ⟨rfl, by omega⟩)⟩
    · rintro ⟨h1, h2, h3 | ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
      · exact Or.inl (Or.inl ⟨h1, h2, h3⟩)
      · exact Or.inl (Or.inr ⟨p.2, ⟨h1, by omega⟩, Prod.ext ha.symm rfl⟩)
      · exact Or.inr ⟨p.2, ⟨h1, by omega⟩, Prod.ext ha.symm rfl⟩
  have hp_nd : ListNodup (thm4Pairs k') := by
    apply listNodup_append
    · apply listNodup_append htri.2.1
      · exact listNodup_map_of_inj (listNodup_range1Aux 1 (k' + 1)) (fun _ _ _ _ h => by injection h)
      · intro p hp hm; rw [List.mem_map] at hm; rcases hm with ⟨b, _, rfl⟩
        have := (htri.2.2 (k' + 2, b)).mp hp; omega
    · exact listNodup_map_of_inj (listNodup_range1Aux 1 k') (fun _ _ _ _ h => by injection h)
    · intro p hp hm; rw [List.mem_map] at hm; rcases hm with ⟨b, _, rfl⟩
      simp only [List.mem_append, htri.2.2, List.mem_map] at hp
      rcases hp with h | ⟨b', _, heq⟩
      · omega
      · injection heq; omega
  have hnd : ListNodup (thm4List k') := by
    refine ⟨?_, ?_⟩
    · rw [List.mem_map]
      rintro ⟨p, hp, heq⟩
      rcases (hp_mem p).mp hp with ⟨hb1, hba, _⟩
      have hbal0 := isBallot_blockWord (2 * k' + 3) 0 0 (by omega)
      have hbal1 := isBallot_blockWord p.1 p.2 (2 * k' + 3 - p.1 - p.2) hba
      have hweq := ballotTableau_injective_of_isBallot hbal1 hbal0 heq
      have hcb := congrArg (countDir RowDir.B) hweq
      simp [blockWord, countDir_append, countDir_replicate] at hcb; omega
    · apply listNodup_map_of_inj hp_nd
      intro p q hp hq heq
      rcases (hp_mem p).mp hp with ⟨hpb1, hpba, _⟩
      rcases (hp_mem q).mp hq with ⟨hqb1, hqba, _⟩
      have hweq := ballotTableau_injective_of_isBallot
        (isBallot_blockWord p.1 p.2 _ hpba) (isBallot_blockWord q.1 q.2 _ hqba) heq
      rcases blockWord_params_inj hpb1 hqb1 hweq with ⟨ha, hb, _⟩
      exact Prod.ext ha hb
  refine ⟨hlen, listNodup_pairwise_ne hnd, fun U => ?_⟩
  simp only [InThm4Set, thm4List, List.mem_cons, List.mem_map, hp_mem]
  constructor
  · rintro (rfl | ⟨a, b, c, rfl, hsum, hb1, hba, hcond⟩)
    · exact Or.inl rfl
    · right
      refine ⟨(a, b), ⟨hb1, hba, hcond⟩, ?_⟩
      rw [show 2 * k' + 3 - a - b = c by omega]
  · rintro (rfl | ⟨⟨a, b⟩, ⟨hb1, hba, hcond⟩, rfl⟩)
    · exact Or.inl rfl
    · right
      have hle : a + b ≤ 2 * k' + 3 := by rcases hcond with h | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega
      exact ⟨a, b, 2 * k' + 3 - a - b, rfl, by omega, hb1, hba, hcond⟩

theorem theorem4_general_lower_bound :
    (∀ k' : Nat,
      let w := blockWord (k' + 3) (k' + 1) (k' + 1)
      let w' := blockWord (k' + 3) (k' + 2) k'
      IsTwoRowSYT (3 * k' + 5) (ballotTableau w) ∧
      IsTwoRowSYT (3 * k' + 5) (ballotTableau w') ∧
      ballotTableau w ≠ ballotTableau w' ∧
      (∀ U, IsKMinor (k' + 2) (ballotTableau w) U ↔ InThm4Set k' U) ∧
      (∀ U, IsKMinor (k' + 2) (ballotTableau w') U ↔ InThm4Set k' U) ∧
      (∃ L : List Tableau,
        2 * L.length = (k' + 6) * (k' + 1) ∧
        (∀ i j T₁ T₂, i < j → listGetOpt L i = some T₁ → listGetOpt L j = some T₂ → T₁ ≠ T₂) ∧
        (∀ U, InThm4Set k' U ↔ U ∈ L))) ∧
    (∀ k n : Nat, 2 ≤ k → 2 ≤ n → n + 1 ≤ 3 * k →
      ¬ InjectiveTwoRowMinorSet k n ∧ ¬ InjectiveMinorSet k n) := by
  constructor
  · intro k'
    let w := blockWord (k' + 3) (k' + 1) (k' + 1)
    let w' := blockWord (k' + 3) (k' + 2) k'
    have hb := isBallot_blockWord (k' + 3) (k' + 1) (k' + 1) (by omega)
    have hb' := isBallot_blockWord (k' + 3) (k' + 2) k' (by omega)
    have hlw : w.length = 3 * k' + 5 := by unfold w blockWord; simp; omega
    have hlw' : w'.length = 3 * k' + 5 := by unfold w' blockWord; simp; omega
    refine ⟨by rw [← hlw]; exact ballotTableau_isTwoRowSYT w hb,
            by rw [← hlw']; exact ballotTableau_isTwoRowSYT w' hb', ?_,
            blockWord_reach_thm4 k' (k' + 3) (k' + 1) (k' + 1) rfl (by omega) (by omega) (by omega),
            blockWord_reach_thm4 k' (k' + 3) (k' + 2) k' rfl (by omega) (by omega) (by omega),
            ⟨thm4List k', thm4List_props k'⟩⟩
    intro heq
    have hweq := ballotTableau_injective_of_isBallot hb hb' heq
    have hc1 : countDir RowDir.B w = k' + 1 := by
      unfold w blockWord; simp [countDir_append, countDir_replicate]
    have hc2 : countDir RowDir.B w' = k' + 2 := by
      unfold w' blockWord; simp [countDir_append, countDir_replicate]
    dsimp only [w] at hc1; dsimp only [w'] at hc2
    rw [hweq] at hc1; omega
  · intro k n hk hn hhi
    have h2 := not_inj_twoRow_all k n hk hn hhi
    exact ⟨h2, fun hinj => h2 (fun T T' hT hT' heq => hinj T T' hT.1 hT'.1 heq)⟩

/-! ### 4. Claim T8ab (`theorem8ab_two_row_propagation`) and Claim T2a (`theorem2_k4_lower_bound`) -/

theorem theorem8ab_two_row_propagation :
    (∀ k n₀ : Nat, 2 ≤ k → 3 * k ≤ n₀ + 1 → InjectiveTwoRowMinorSet k n₀ →
      ∀ n : Nat, n₀ ≤ n → InjectiveTwoRowMinorSet k n) ∧
    (∀ k n : Nat, 2 ≤ k → 2 ≤ n → n + 1 ≤ 3 * k →
      ¬ InjectiveTwoRowMinorSet k n) := by
  refine ⟨?_, fun k n hk hn hhi => not_inj_twoRow_all k n hk hn hhi⟩
  intro k n₀ hk hbound hinj n hn
  have hstep : ∀ d, InjectiveTwoRowMinorSet k (n₀ + d) := by
    intro d; induction d with
    | zero => simpa using hinj
    | succ d' ih =>
        intro T T' hT hT' heq
        by_cases hTT' : T = T'
        · exact hTT'
        · have hdich := lemma5_step_and_lifting.1 k (n₀ + d') T T' (by omega) (by omega) hT.1 hT'.1 hTT' heq
          rcases hdich.2 with hrm_ne | ⟨r₁, c₁, r₂, c₂, _, hmax1, hmax2, hamb⟩
          · exact False.elim (hrm_ne (ih _ _ (removeMax_twoRow hT) (removeMax_twoRow hT') hdich.1))
          · have hr1 : r₁ ≤ 1 := by
              have hlt := entryAt_lt_shapeRowLen hmax1
              have hpos : shapeRowLen (shape T) r₁ ≠ 0 := by omega
              have hlen : r₁ < (shape T).length := by
                by_cases h : r₁ < (shape T).length
                · exact h
                · have := (isYoungDiagram_zero_iff hT.1.1 r₁).mpr (by omega); omega
              have := hT.2; simp [shape] at hlen; omega
            have hr2 : r₂ ≤ 1 := by
              have hlt := entryAt_lt_shapeRowLen hmax2
              have hlen : r₂ < (shape T').length := by
                by_cases h : r₂ < (shape T').length
                · exact h
                · have := (isYoungDiagram_zero_iff hT'.1.1 r₂).mpr (by omega); omega
              have := hT'.2; simp [shape] at hlen; omega
            have hrects := (lemma4_ambiguous_triples k (n₀ + d' + 1) _ r₁ c₁ r₂ c₂
              (by omega) (by omega) hamb.1 hamb.2.1 hamb.2.2.1 hamb.2.2.2.1).1.mp hamb
            have hS2 : (removeMax (n₀ + d' + 1) T).length ≤ 2 := (removeMax_twoRow hT).2
            have hmu_sum : diagramSize (shape (removeMax (n₀ + d' + 1) T)) =
                shapeRowLen (shape (removeMax (n₀ + d' + 1) T)) 0 +
                shapeRowLen (shape (removeMax (n₀ + d' + 1) T)) 1 := by
              cases hS : removeMax (n₀ + d' + 1) T with
              | nil => simp [shape, diagramSize, shapeRowLen]
              | cons r0 rs =>
                  cases rs with
                  | nil => simp [shape, diagramSize, shapeRowLen]
                  | cons r1 rs' =>
                      cases rs' with
                      | nil => simp [shape, diagramSize, shapeRowLen]
                      | cons _ _ => rw [hS] at hS2; simp at hS2
            have hrne : r₁ ≠ r₂ := fun h => by
              subst h; have := hamb.2.1.2.1; have := hamb.2.2.1.2.1
              cases hamb.2.2.2.1 with | inl h1 => exact h1 rfl | inr h2 => omega
            have hc_sum : c₁ + c₂ = n₀ + d' := by
              have hsz := hamb.1
              have hc1 := hamb.2.1.2.1; have hc2 := hamb.2.2.1.2.1
              rw [hmu_sum] at hsz
              have hcases : (r₁ = 0 ∧ r₂ = 1) ∨ (r₁ = 1 ∧ r₂ = 0) := by omega
              rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
            have hcases : (r₁ = 0 ∧ r₂ = 1) ∨ (r₁ = 1 ∧ r₂ = 0) := by omega
            rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp only [rectSize] at hrects; omega
            · simp only [rectSize] at hrects; omega
  rw [show n = n₀ + (n - n₀) by omega]; exact hstep (n - n₀)

def k4WordA : List RowDir :=
  [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B,
   RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T]

def k4WordB : List RowDir :=
  [RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B,
   RowDir.T, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T]

theorem k4WordA_tab : ballotTableau k4WordA = k4CounterTableauA := rfl
theorem k4WordB_tab : ballotTableau k4WordB = k4CounterTableauB := rfl

def decodeWord : Nat → Nat → List RowDir
  | 0, _ => []
  | m + 1, bits => (if bits % 2 = 1 then RowDir.B else RowDir.T) :: decodeWord m (bits / 2)

def closedUnder1 (src dst : List (List RowDir)) : Bool :=
  src.all (fun w => (range1Aux 0 w.length).all (fun i => memWord (ballotDelete w i) dst))

def checkWitness4 (w0 : List RowDir) (t : List RowDir × Nat × Nat × Nat × Nat) : Bool :=
  let (tgt, i1, i2, i3, i4) := t
  let w1 := ballotDelete w0 i1
  let w2 := ballotDelete w1 i2
  let w3 := ballotDelete w2 i3
  let w4 := ballotDelete w3 i4
  decide (i1 < w0.length) && decide (i2 < w1.length) &&
  decide (i3 < w2.length) && decide (i4 < w3.length) && (w4 == tgt)

theorem isWordKMinor_of_closedUnder1 {src dst : List (List RowDir)}
    (hc : closedUnder1 src dst = true) {w u : List RowDir} (hw : w ∈ src) (hu : IsWordKMinor 1 w u) :
    u ∈ dst := by
  simp only [closedUnder1, List.all_eq_true, memWord_eq_true_iff] at hc
  cases hu with
  | succ idx hidx h0 =>
      cases h0
      exact hc w hw idx ((mem_range1Aux 0 w.length idx).mpr ⟨Nat.zero_le _, by omega⟩)

theorem isWordKMinor4_of_checkWitness4 {w0 tgt : List RowDir} {i1 i2 i3 i4 : Nat}
    (hc : checkWitness4 w0 (tgt, i1, i2, i3, i4) = true) :
    IsWordKMinor 4 w0 tgt := by
  simp only [checkWitness4, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  rcases hc with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, heq⟩
  subst heq
  exact IsWordKMinor.succ i1 h1 (IsWordKMinor.succ i2 h2
    (IsWordKMinor.succ i3 h3 (IsWordKMinor.succ i4 h4 (IsWordKMinor.zero _))))

def k4S1A : List (List RowDir) :=
  [300, 556, 652, 658, 660, 684, 812, 1324].map (decodeWord 11)
def k4S2A : List (List RowDir) :=
  [44, 140, 146, 148, 172, 268, 274, 276, 300, 322, 324, 328, 330, 332, 338, 340,
   396, 402, 404, 556, 652, 658, 660, 684, 812].map (decodeWord 10)
def k4S3A : List (List RowDir) :=
  [12, 18, 20, 44, 66, 68, 72, 74, 76, 82, 84, 130, 132, 136, 138, 140, 146, 148,
   160, 162, 164, 168, 170, 172, 178, 180, 194, 196, 200, 202, 204, 210, 212, 268,
   274, 276, 300, 322, 324, 328, 330, 332, 338, 340, 396, 402, 404].map (decodeWord 9)
def k4S1B : List (List RowDir) :=
  [298, 554, 650, 658, 660, 682, 810, 1322].map (decodeWord 11)
def k4S2B : List (List RowDir) :=
  [42, 138, 146, 148, 170, 266, 274, 276, 298, 322, 324, 328, 330, 332, 338, 340,
   394, 402, 404, 554, 650, 658, 660, 682, 810].map (decodeWord 10)
def k4S3B : List (List RowDir) :=
  [10, 18, 20, 42, 66, 68, 72, 74, 76, 82, 84, 130, 132, 136, 138, 140, 146, 148,
   160, 162, 164, 168, 170, 172, 178, 180, 194, 196, 200, 202, 204, 210, 212, 266,
   274, 276, 298, 322, 324, 328, 330, 332, 338, 340, 394, 402, 404].map (decodeWord 9)
def k4Tgt : List (List RowDir) :=
  [2, 4, 8, 10, 12, 18, 20, 32, 34, 36, 40, 42, 44, 50, 52, 64, 66, 68, 72, 74, 76,
   80, 82, 84, 88, 96, 98, 100, 104, 130, 132, 136, 138, 140, 146, 148, 160, 162,
   164, 168, 170, 172, 178, 180, 194, 196, 200, 202, 204, 210, 212].map (decodeWord 8)

def k4WitA : List (List RowDir × Nat × Nat × Nat × Nat) :=
  [(2,0,4,6,7), (4,2,4,6,7), (8,0,0,6,7), (10,0,2,6,7), (12,2,3,6,7), (18,0,5,6,7),
   (20,2,5,6,7), (32,0,0,3,7), (34,0,2,2,7), (36,0,0,0,7), (40,0,0,4,7), (42,0,2,4,6),
   (44,2,3,4,6), (50,0,5,5,6), (52,2,5,5,6), (64,0,0,3,5), (66,0,2,2,5), (68,0,0,0,5),
   (72,0,0,4,5), (74,0,2,4,4), (76,2,3,4,4), (80,0,0,0,2), (82,0,0,0,0), (84,0,0,0,3),
   (88,0,0,4,4), (96,0,0,3,6), (98,0,2,2,6), (100,0,0,0,6), (104,0,0,4,6), (130,0,4,6,8),
   (132,2,4,6,8), (136,0,0,6,8), (138,0,2,6,8), (140,2,3,6,8), (146,0,5,6,8), (148,2,5,6,8),
   (160,0,0,3,8), (162,0,2,2,8), (164,0,0,0,8), (168,0,0,4,8), (170,0,2,4,8), (172,2,3,4,8),
   (178,0,5,5,8), (180,2,5,5,8), (194,0,4,7,8), (196,2,4,7,8), (200,0,0,7,8), (202,0,2,7,8),
   (204,2,3,7,8), (210,0,5,7,8), (212,2,5,7,8)].map (fun (c,a,b,d,e) => (decodeWord 8 c, a, b, d, e))

def k4WitB : List (List RowDir × Nat × Nat × Nat × Nat) :=
  [(2,2,4,6,7), (4,0,4,6,7), (8,0,2,6,7), (10,0,0,6,7), (12,0,3,6,7), (18,2,5,6,7),
   (20,0,5,6,7), (32,0,2,3,7), (34,0,0,2,7), (36,0,0,0,7), (40,0,2,4,7), (42,0,0,4,6),
   (44,0,3,4,6), (50,2,5,5,6), (52,0,5,5,6), (64,0,2,3,5), (66,0,0,2,5), (68,0,0,0,5),
   (72,0,2,4,5), (74,0,0,4,4), (76,0,3,4,4), (80,0,0,0,2), (82,0,0,0,0), (84,0,0,0,3),
   (88,0,2,4,4), (96,0,2,3,6), (98,0,0,2,6), (100,0,0,0,6), (104,0,2,4,6), (130,2,4,6,8),
   (132,0,4,6,8), (136,0,2,6,8), (138,0,0,6,8), (140,0,3,6,8), (146,2,5,6,8), (148,0,5,6,8),
   (160,0,2,3,8), (162,0,0,2,8), (164,0,0,0,8), (168,0,2,4,8), (170,0,0,4,8), (172,0,3,4,8),
   (178,2,5,5,8), (180,0,5,5,8), (194,2,4,7,8), (196,0,4,7,8), (200,0,2,7,8), (202,0,0,7,8),
   (204,0,3,7,8), (210,2,5,7,8), (212,0,5,7,8)].map (fun (c,a,b,d,e) => (decodeWord 8 c, a, b, d, e))

theorem k4_clA1 : closedUnder1 [k4WordA] k4S1A = true := by decide
theorem k4_clA2 : closedUnder1 k4S1A k4S2A = true := by decide
theorem k4_clA3 : closedUnder1 k4S2A k4S3A = true := by decide
theorem k4_clA4 : closedUnder1 k4S3A k4Tgt = true := by decide
theorem k4_clB1 : closedUnder1 [k4WordB] k4S1B = true := by decide
theorem k4_clB2 : closedUnder1 k4S1B k4S2B = true := by decide
theorem k4_clB3 : closedUnder1 k4S2B k4S3B = true := by decide
theorem k4_clB4 : closedUnder1 k4S3B k4Tgt = true := by decide
theorem k4_witA_ok : k4WitA.all (checkWitness4 k4WordA) = true := by decide
theorem k4_witB_ok : k4WitB.all (checkWitness4 k4WordB) = true := by decide
theorem k4_witA_cov : k4WitA.map Prod.fst = k4Tgt := rfl
theorem k4_witB_cov : k4WitB.map Prod.fst = k4Tgt := rfl

theorem k4_word_minor_iff (w0 : List RowDir) (S1 S2 S3 : List (List RowDir))
    (wit : List (List RowDir × Nat × Nat × Nat × Nat))
    (hc1 : closedUnder1 [w0] S1 = true) (hc2 : closedUnder1 S1 S2 = true)
    (hc3 : closedUnder1 S2 S3 = true) (hc4 : closedUnder1 S3 k4Tgt = true)
    (hwit : wit.all (checkWitness4 w0) = true) (hcov : wit.map Prod.fst = k4Tgt) (u : List RowDir) :
    IsWordKMinor 4 w0 u ↔ u ∈ k4Tgt := by
  constructor
  · intro h
    cases h with | succ i1 h1 r1 =>
    cases r1 with | succ i2 h2 r2 =>
    cases r2 with | succ i3 h3 r3 =>
    cases r3 with | succ i4 h4 r4 =>
    cases r4
    have m1 := isWordKMinor_of_closedUnder1 hc1 (List.mem_cons_self ..) (IsWordKMinor.succ i1 h1 (IsWordKMinor.zero _))
    have m2 := isWordKMinor_of_closedUnder1 hc2 m1 (IsWordKMinor.succ i2 h2 (IsWordKMinor.zero _))
    have m3 := isWordKMinor_of_closedUnder1 hc3 m2 (IsWordKMinor.succ i3 h3 (IsWordKMinor.zero _))
    exact isWordKMinor_of_closedUnder1 hc4 m3 (IsWordKMinor.succ i4 h4 (IsWordKMinor.zero _))
  · intro hu
    rw [← hcov] at hu
    rcases List.mem_map.mp hu with ⟨⟨tgt, i1, i2, i3, i4⟩, hmem, rfl⟩
    simp only [List.all_eq_true] at hwit
    exact isWordKMinor4_of_checkWitness4 (hwit _ hmem)

def isBallotFromBool (t b : Nat) : List RowDir → Bool
  | [] => true
  | RowDir.T :: ws => isBallotFromBool (t + 1) b ws
  | RowDir.B :: ws => decide (b < t) && isBallotFromBool t (b + 1) ws

theorem isBallotFrom_of_bool (t b : Nat) (w : List RowDir)
    (h : isBallotFromBool t b w = true) : IsBallotFrom t b w := by
  induction w generalizing t b with
  | nil => trivial
  | cons d ws ih =>
      cases d with
      | T => exact ih (t + 1) b h
      | B =>
          simp only [isBallotFromBool, Bool.and_eq_true, decide_eq_true_eq] at h
          exact ⟨h.1, ih t (b + 1) h.2⟩

def listNodupWords : List (List RowDir) → Bool
  | [] => true
  | x :: xs => !(memWord x xs) && listNodupWords xs

theorem listNodup_of_listNodupWords {xs : List (List RowDir)}
    (h : listNodupWords xs = true) : ListNodup xs := by
  induction xs with
  | nil => trivial
  | cons a rest ih =>
      simp only [listNodupWords, Bool.and_eq_true, Bool.not_eq_true'] at h
      refine ⟨fun hm => ?_, ih h.2⟩
      have ht := (memWord_eq_true_iff a rest).mpr hm
      rw [ht] at h; cases h.1

theorem equalMinorSets_of_le_k_plus_1 {k n : Nat} {T₁ T₂ : Tableau}
    (hn : 1 ≤ n) (hlek : n ≤ k + 1) (h1 : IsSYT n T₁) (h2 : IsSYT n T₂) :
    EqualMinorSets k T₁ T₂ := by
  by_cases hkn : k + 1 = n
  · intro U
    have hdel : ∀ T, IsSYT (k + 1) T → (IsKMinor k T U ↔ U = [[1]]) := by
      intro T hT
      constructor
      · intro hkm; exact isSYT_one_unique (isKMinor_isSYT (by omega) hT hkm)
      · rintro rfl
        have hex : ∀ m V, IsSYT (m + 1) V → ∃ W, IsKMinor m V W := by
          intro m; induction m with
          | zero => intro V _; exact ⟨V, IsKMinor.zero V⟩
          | succ m' ihm =>
              intro V hV
              have hV' := (deleteEntry_isSYT_and_shape hV (Nat.le_refl 1) (by omega)).1
              rcases ihm (deleteEntry V 1) hV' with ⟨W, hW⟩
              have htc := isSYT_totalCells hV
              exact ⟨W, IsKMinor.succ 1 (Nat.le_refl 1) (by omega) hW⟩
        rcases hex k T hT with ⟨W, hW⟩
        have hW1 := isSYT_one_unique (isKMinor_isSYT (by omega) hT hW)
        rwa [hW1] at hW
    subst hkn
    rw [hdel T₁ h1, hdel T₂ h2]
  · intro U
    by_cases hkeq : k = n
    · rw [(isKMinor_of_k_ge_n h1).1 hkeq, (isKMinor_of_k_ge_n h2).1 hkeq]
    · have h1f := (isKMinor_of_k_ge_n (k := k) (U := U) h1).2 (by omega)
      have h2f := (isKMinor_of_k_ge_n (k := k) (U := U) h2).2 (by omega)
      exact ⟨fun h => absurd h h1f, fun h => absurd h h2f⟩

theorem k4Tgt_ballot : k4Tgt.all (isBallotFromBool 0 0) = true := by decide
theorem k4Tgt_nodup : listNodupWords k4Tgt = true := by decide

theorem theorem2_k4_lower_bound :
    IsSYT 12 k4CounterTableauA ∧ IsSYT 12 k4CounterTableauB ∧
    k4CounterTableauA ≠ k4CounterTableauB ∧
    EqualMinorSets 4 k4CounterTableauA k4CounterTableauB ∧
    (∃ L : List Tableau, L.length = 51 ∧
      (∀ i j T₁ T₂, i < j → listGetOpt L i = some T₁ → listGetOpt L j = some T₂ → T₁ ≠ T₂) ∧
      (∀ U, IsKMinor 4 k4CounterTableauA U ↔ U ∈ L)) ∧
    (∀ n : Nat, 4 ≤ n → n ≤ 12 →
      IsSYT n (prefixTableau n k4CounterTableauA) ∧
      IsSYT n (prefixTableau n k4CounterTableauB) ∧
      prefixTableau n k4CounterTableauA ≠ prefixTableau n k4CounterTableauB ∧
      EqualMinorSets 4 (prefixTableau n k4CounterTableauA) (prefixTableau n k4CounterTableauB)) ∧
    ∀ n : Nat, 2 ≤ n → n ≤ 12 → ¬ InjectiveMinorSet 4 n := by
  have hbA : IsBallot k4WordA := by simp [IsBallot, IsBallotFrom, k4WordA]
  have hbB : IsBallot k4WordB := by simp [IsBallot, IsBallotFrom, k4WordB]
  have hA : IsSYT 12 k4CounterTableauA := by
    rw [← k4WordA_tab]; exact (ballotTableau_isTwoRowSYT k4WordA hbA).1
  have hB : IsSYT 12 k4CounterTableauB := by
    rw [← k4WordB_tab]; exact (ballotTableau_isTwoRowSYT k4WordB hbB).1
  have hne : k4CounterTableauA ≠ k4CounterTableauB := by decide
  have hminA : ∀ U, IsKMinor 4 k4CounterTableauA U ↔ U ∈ k4Tgt.map ballotTableau := by
    intro U
    rw [← k4WordA_tab, isKMinor_ballot_iff 4 k4WordA hbA U, List.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, (k4_word_minor_iff k4WordA k4S1A k4S2A k4S3A k4WitA
        k4_clA1 k4_clA2 k4_clA3 k4_clA4 k4_witA_ok k4_witA_cov u).mp hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, (k4_word_minor_iff k4WordA k4S1A k4S2A k4S3A k4WitA
        k4_clA1 k4_clA2 k4_clA3 k4_clA4 k4_witA_ok k4_witA_cov u).mpr hu, rfl⟩
  have heq : EqualMinorSets 4 k4CounterTableauA k4CounterTableauB := by
    rw [← k4WordA_tab, ← k4WordB_tab]
    intro U
    rw [isKMinor_ballot_iff 4 k4WordA hbA U, isKMinor_ballot_iff 4 k4WordB hbB U]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have h1 := (k4_word_minor_iff k4WordA k4S1A k4S2A k4S3A k4WitA
        k4_clA1 k4_clA2 k4_clA3 k4_clA4 k4_witA_ok k4_witA_cov u).mp hu
      exact ⟨u, (k4_word_minor_iff k4WordB k4S1B k4S2B k4S3B k4WitB
        k4_clB1 k4_clB2 k4_clB3 k4_clB4 k4_witB_ok k4_witB_cov u).mpr h1, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      have h1 := (k4_word_minor_iff k4WordB k4S1B k4S2B k4S3B k4WitB
        k4_clB1 k4_clB2 k4_clB3 k4_clB4 k4_witB_ok k4_witB_cov u).mp hu
      exact ⟨u, (k4_word_minor_iff k4WordA k4S1A k4S2A k4S3A k4WitA
        k4_clA1 k4_clA2 k4_clA3 k4_clA4 k4_witA_ok k4_witA_cov u).mpr h1, rfl⟩
  have hL_nd : ListNodup (k4Tgt.map ballotTableau) := by
    apply listNodup_map_of_inj (listNodup_of_listNodupWords k4Tgt_nodup)
    intro a b ha hb htab
    exact ballotTableau_injective_of_isBallot
      (isBallotFrom_of_bool 0 0 a (List.all_eq_true.mp k4Tgt_ballot a ha))
      (isBallotFrom_of_bool 0 0 b (List.all_eq_true.mp k4Tgt_ballot b hb)) htab
  have hpref : ∀ n : Nat, 4 ≤ n → n ≤ 12 →
      IsSYT n (prefixTableau n k4CounterTableauA) ∧
      IsSYT n (prefixTableau n k4CounterTableauB) ∧
      prefixTableau n k4CounterTableauA ≠ prefixTableau n k4CounterTableauB ∧
      EqualMinorSets 4 (prefixTableau n k4CounterTableauA) (prefixTableau n k4CounterTableauB) := by
    intro n hn4 hn12
    have hcases : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
    have hstep_ge6 : ∀ d : Nat, d ≤ 6 →
        prefixTableau (12 - d) k4CounterTableauA = ballotTableau (k4WordA.take (k4WordA.length - d)) →
        prefixTableau (12 - d) k4CounterTableauB = ballotTableau (k4WordB.take (k4WordB.length - d)) →
        prefixTableau (12 - d) k4CounterTableauA ≠ prefixTableau (12 - d) k4CounterTableauB →
        IsSYT (12 - d) (prefixTableau (12 - d) k4CounterTableauA) ∧
        IsSYT (12 - d) (prefixTableau (12 - d) k4CounterTableauB) ∧
        prefixTableau (12 - d) k4CounterTableauA ≠ prefixTableau (12 - d) k4CounterTableauB ∧
        EqualMinorSets 4 (prefixTableau (12 - d) k4CounterTableauA) (prefixTableau (12 - d) k4CounterTableauB) := by
      intro d hd hpa hpb hne'
      have hdrop := equalMinorSets_prefix_drop (k := 4) d k4WordA k4WordB hbA hbB rfl (by omega)
        (by change 4 + 2 + d ≤ 12; omega) (by rw [k4WordA_tab, k4WordB_tab]; exact heq)
      rcases hdrop with ⟨hb1, hb2, heq'⟩
      have hl1 : (k4WordA.take (k4WordA.length - d)).length = 12 - d := by
        change (k4WordA.take (12 - d)).length = 12 - d; rw [List.length_take]; change min (12 - d) 12 = 12 - d; omega
      have hl2 : (k4WordB.take (k4WordB.length - d)).length = 12 - d := by
        change (k4WordB.take (12 - d)).length = 12 - d; rw [List.length_take]; change min (12 - d) 12 = 12 - d; omega
      rw [hpa, hpb]
      exact ⟨by rw [← hl1]; exact (ballotTableau_isTwoRowSYT _ hb1).1,
             by rw [← hl2]; exact (ballotTableau_isTwoRowSYT _ hb2).1,
             by rwa [← hpa, ← hpb], heq'⟩
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hA4 : IsSYT 4 (prefixTableau 4 k4CounterTableauA) :=
        (ballotTableau_isTwoRowSYT (k4WordA.take 4) (by simp [k4WordA, IsBallot, IsBallotFrom])).1
      have hB4 : IsSYT 4 (prefixTableau 4 k4CounterTableauB) :=
        (ballotTableau_isTwoRowSYT (k4WordB.take 4) (by simp [k4WordB, IsBallot, IsBallotFrom])).1
      exact ⟨hA4, hB4, by decide, equalMinorSets_of_le_k_plus_1 (by omega) (by omega) hA4 hB4⟩
    · have hA5 : IsSYT 5 (prefixTableau 5 k4CounterTableauA) :=
        (ballotTableau_isTwoRowSYT (k4WordA.take 5) (by simp [k4WordA, IsBallot, IsBallotFrom])).1
      have hB5 : IsSYT 5 (prefixTableau 5 k4CounterTableauB) :=
        (ballotTableau_isTwoRowSYT (k4WordB.take 5) (by simp [k4WordB, IsBallot, IsBallotFrom])).1
      exact ⟨hA5, hB5, by decide, equalMinorSets_of_le_k_plus_1 (by omega) (by omega) hA5 hB5⟩
    · exact hstep_ge6 6 (by omega) rfl rfl (by decide)
    · exact hstep_ge6 5 (by omega) rfl rfl (by decide)
    · exact hstep_ge6 4 (by omega) rfl rfl (by decide)
    · exact hstep_ge6 3 (by omega) rfl rfl (by decide)
    · exact hstep_ge6 2 (by omega) rfl rfl (by decide)
    · exact hstep_ge6 1 (by omega) rfl rfl (by decide)
    · exact ⟨hA, hB, hne, heq⟩
  refine ⟨hA, hB, hne, heq, ⟨k4Tgt.map ballotTableau, rfl, listNodup_pairwise_ne hL_nd, hminA⟩, hpref, fun n hn1 hn2 => ?_⟩
  by_cases hn12 : n = 12
  · subst n; intro hinj; exact hne (hinj _ _ hA hB heq)
  · exact (theorem4_general_lower_bound.2 4 n (by omega) hn1 (by omega)).2

end SytHookConjectureRefutation
