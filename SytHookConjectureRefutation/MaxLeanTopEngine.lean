/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache-2.0 license.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.Defs
public import SytHookConjectureRefutation.Basic
public import SytHookConjectureRefutation.Hooks
public import SytHookConjectureRefutation.TwoRow
public import SytHookConjectureRefutation.TopPart

/-!
# General Adaptive `TopTree` Engine and Complete Ambiguous-Triple Enumerator

Pure core Lean 4 (zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only)
infrastructure for certifying separation of ambiguous triples `(mu, (r₁, c₁), (r₂, c₂))`
via Lemma 6 (`lemma6_top_part_invariance`):
* `allPartitions`: complete enumeration of Young diagrams of size `s`;
* `addableCells`: complete enumeration of addable cells `(r, c)` of a diagram `mu`;
* `allAmbigTriples`: complete enumeration of all ordered ambiguous triples (`r₁ < r₂`) for `(k, n)`;
* `TopTree` & `checkTopTree`: adaptive-depth top-part separation tree using explicit `k`-step
  witness paths on the reachable side and exact `topStepsList` exclusion on the unreachable side;
* `all_triples_separated_of_certs`: lifts a verified certificate list over `allAmbigTriples k n`
  to the exact universal separation hypothesis required by `lemma5_step_and_lifting`.
-/

@[expose] public section

namespace SytHookConjectureRefutation.MaxLean

open SytHookConjectureRefutation

/-! ### 1. TopState Equality, `topStepsList` Membership, and Witness-Path Soundness -/

theorem beqTopState_iff (a b : TopState) : beqTopState a b = true ↔ a = b := by
  cases a; cases b; simp [beqTopState]

theorem memTopState_iff (x : TopState) (xs : List TopState) :
    memTopState x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [memTopState]
  | cons y ys ih =>
      simp only [memTopState, List.mem_cons]
      cases h : beqTopState x y with
      | true => rw [(beqTopState_iff x y).mp h]; simp
      | false =>
          have hne : x ≠ y := fun heq => by
            subst heq; rw [(beqTopState_iff x x).mpr rfl] at h; cases h
          simp [ih, hne]

theorem mem_dedupTopStates_iff (xs : List TopState) (x : TopState) :
    x ∈ dedupTopStates xs ↔ x ∈ xs := by
  induction xs generalizing x with
  | nil => simp [dedupTopStates]
  | cons y ys ih =>
      simp only [dedupTopStates, List.mem_cons]
      cases hm : memTopState y (dedupTopStates ys) with
      | true =>
          have hy : y ∈ ys := (ih y).mp ((memTopState_iff y _).mp hm)
          simp only [↓reduceIte, ih x]
          exact ⟨Or.inr, fun h => h.elim (fun he => he ▸ hy) id⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih x]

theorem mem_topStepsList_mono {k : Nat} {xs ys : List TopState}
    (hsub : ∀ s ∈ xs, s ∈ ys) :
    ∀ t ∈ topStepsList k xs, t ∈ topStepsList k ys := by
  induction k generalizing xs ys with
  | zero =>
      intro t ht
      rw [topStepsList, mem_dedupTopStates_iff] at ht ⊢
      exact hsub t ht
  | succ k' ih =>
      intro t ht
      simp only [topStepsList] at ht ⊢
      refine ih (fun s hs => ?_) t ht
      rw [mem_dedupTopStates_iff, List.mem_flatMap] at hs ⊢
      rcases hs with ⟨a, ha, h1⟩
      exact ⟨a, hsub a ha, h1⟩

theorem mem_topStepsList_step {k : Nat} {st s t : TopState}
    (h1 : s ∈ topSteps1 st) (h2 : t ∈ topStepsList k [s]) :
    t ∈ topStepsList (k + 1) [st] := by
  simp only [topStepsList]
  refine mem_topStepsList_mono (fun x hx => ?_) t h2
  simp only [List.mem_singleton] at hx; subst hx
  rw [mem_dedupTopStates_iff, List.mem_flatMap]
  exact ⟨st, List.mem_singleton.mpr rfl, h1⟩

theorem topStepsList_succ_right (k : Nat) (sts : List TopState) (t : TopState) :
    t ∈ topStepsList (k + 1) sts ↔
    ∃ s ∈ topStepsList k sts, t ∈ topSteps1 s := by
  induction k generalizing sts with
  | zero =>
      simp only [topStepsList, mem_dedupTopStates_iff, List.mem_flatMap]
  | succ k' ih =>
      simp only [topStepsList]
      exact ih (dedupTopStates (sts.flatMap topSteps1))

/-- Follow an explicit sequence of 0-based step indices in `topSteps1`. -/
def followTopPath : List Nat → TopState → Option TopState
  | [], st => some st
  | idx :: rest, st =>
      match listGetOpt (topSteps1 st) idx with
      | none => none
      | some st' => followTopPath rest st'

/-- Fast witness-path check proving `InTopQ k m st w`. -/
def checkTopPath (k m : Nat) (st : TopState) (path : List Nat) (w : TopState) : Bool :=
  decide (path.length = k) &&
  match followTopPath path st with
  | none => false
  | some stEnd => beqTopState (cutTopState m stEnd) w

/-- Elementwise-`≤` subsequence check on diagrams: coincides with `∀ i, wLam[i] ≤ sLam[i]` on
all Young diagrams, and is preserved backwards across `decDiagramRow` on arbitrary `List Nat`! -/
def shapeSubseqLe : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
      if a ≤ b then shapeSubseqLe as bs else shapeSubseqLe (a :: as) bs

/-- Check whether marked cell `src` can reach `dst` in at most `rem` up-or-left 1-cell slides. -/
def cellCanReach (rem : Nat) (src dst : Nat × Nat) : Bool :=
  decide (dst.1 ≤ src.1) && decide (dst.2 ≤ src.2) &&
  decide ((src.1 - dst.1) + (src.2 - dst.2) ≤ rem)

/-- Greedy order-preserving subsequence reachability check from `sMk` to `wMk` in `rem` steps. -/
def markedCanReach (rem : Nat) : List (Nat × Nat) → List (Nat × Nat) → Bool
  | _, [] => true
  | [], _ :: _ => false
  | s :: ss, w :: ws =>
      if cellCanReach rem s w then markedCanReach rem ss ws
      else markedCanReach rem ss (w :: ws)

/-- Pruned reachability filter: `s` can only reach `w` in `rem` `topSteps1` steps if
`shapeSubseqLe w.lam s.lam` and `markedCanReach rem s.marked w.marked`. -/
def canTopReach (rem : Nat) (s w : TopState) : Bool :=
  shapeSubseqLe w.lam s.lam && markedCanReach rem s.marked w.marked

/-- Pruned multi-step `noTopReach` over a deduplicated frontier `sts` with `rem` steps left. -/
def noTopReachList : Nat → Nat → List TopState → TopState → Bool
  | 0, m, sts, w => sts.all fun s => !beqTopState (cutTopState m s) w
  | 1, m, sts, w =>
      sts.all fun s =>
        if canTopReach 1 s w then
          (topSteps1 s).all fun s' => !beqTopState (cutTopState m s') w
        else true
  | k + 2, m, sts, w =>
      let active := sts.filter fun s => canTopReach (k + 2) s w
      let nxt := dedupTopStates ((active.flatMap topSteps1).filter fun s' => canTopReach (k + 1) s' w)
      noTopReachList (k + 1) m nxt w

/-- Pruned exact exclusion check proving `¬ InTopQ k m st w`. -/
def noTopReach (k m : Nat) (st w : TopState) : Bool :=
  noTopReachList k m [st] w

theorem shapeSubseqLe_refl (l : List Nat) : shapeSubseqLe l l = true := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [shapeSubseqLe, ih]

theorem shapeSubseqLe_mono_both :
    ∀ (s : List Nat),
      (∀ a as, shapeSubseqLe (a :: as) s = true → shapeSubseqLe as s = true) ∧
      (∀ b w, shapeSubseqLe w s = true → shapeSubseqLe w (b :: s) = true) := by
  intro s; induction s with
  | nil =>
      refine ⟨fun _ _ h => (by cases h), fun _ w h => ?_⟩
      cases w with | nil => rfl | cons _ _ => cases h
  | cons x xs ih =>
      have h1 : ∀ a as, shapeSubseqLe (a :: as) (x :: xs) = true → shapeSubseqLe as (x :: xs) = true := by
        intro a as h
        simp only [shapeSubseqLe] at h
        split at h
        · exact ih.2 x as h
        · exact ih.2 x as (ih.1 a as h)
      refine ⟨h1, fun b w h => ?_⟩
      cases w with
      | nil => rfl
      | cons a as =>
          simp only [shapeSubseqLe]
          split
          · exact h1 a as h
          · exact h

theorem shapeSubseqLe_mono_head {x y : Nat} (hxy : x ≤ y) (w s : List Nat)
    (h : shapeSubseqLe w (x :: s) = true) : shapeSubseqLe w (y :: s) = true := by
  cases w with
  | nil => rfl
  | cons a as =>
      simp only [shapeSubseqLe] at h ⊢
      by_cases hax : a ≤ x
      · simp only [hax, ↓reduceIte] at h
        have hay : a ≤ y := Nat.le_trans hax hxy
        simp only [hay, ↓reduceIte]; exact h
      · simp only [hax, ↓reduceIte] at h
        split
        · exact (shapeSubseqLe_mono_both s).1 a as h
        · exact h

theorem shapeSubseqLe_decDiagramRow (lam : List Nat) (r : Nat) (w : List Nat)
    (h : shapeSubseqLe w (decDiagramRow lam r) = true) :
    shapeSubseqLe w lam = true := by
  induction lam generalizing r w with
  | nil => exact h
  | cons a rest ih =>
      cases r with
      | zero =>
          cases a with
          | zero => exact (shapeSubseqLe_mono_both rest).2 0 w h
          | succ a' =>
              cases a' with
              | zero => exact (shapeSubseqLe_mono_both rest).2 1 w h
              | succ a'' => exact shapeSubseqLe_mono_head (by omega) w rest h
      | succ r' =>
          cases w with
          | nil => rfl
          | cons x xs =>
              simp only [decDiagramRow, shapeSubseqLe] at h ⊢
              split at h
              · rename_i hxa; simp only [hxa, ↓reduceIte]; exact ih r' xs h
              · rename_i hxa; simp only [hxa, ↓reduceIte]; exact ih r' (x :: xs) h

theorem markedCanReach_refl (rem : Nat) (l : List (Nat × Nat)) :
    markedCanReach rem l l = true := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
      have hc : cellCanReach rem p p = true := by simp [cellCanReach]
      simp [markedCanReach, hc, ih]

theorem markedCanReach_mono_both (rem : Nat) :
    ∀ (ss : List (Nat × Nat)),
      (∀ w ws, markedCanReach rem ss (w :: ws) = true → markedCanReach rem ss ws = true) ∧
      (∀ s ws, markedCanReach rem ss ws = true → markedCanReach rem (s :: ss) ws = true) := by
  intro ss; induction ss with
  | nil =>
      refine ⟨fun _ _ h => (by cases h), fun _ ws h => ?_⟩
      cases ws with | nil => rfl | cons _ _ => cases h
  | cons s0 ss' ih =>
      have h1 : ∀ w ws, markedCanReach rem (s0 :: ss') (w :: ws) = true →
          markedCanReach rem (s0 :: ss') ws = true := by
        intro w ws h
        simp only [markedCanReach] at h
        split at h
        · exact ih.2 s0 ws h
        · exact ih.2 s0 ws (ih.1 w ws h)
      refine ⟨h1, fun s ws h => ?_⟩
      cases ws with
      | nil => rfl
      | cons w ws' =>
          simp only [markedCanReach]
          split
          · exact h1 w ws' h
          · exact h

theorem markedCanReach_append_left (rem : Nat) (pre suf : List (Nat × Nat)) :
    markedCanReach rem (pre ++ suf) suf = true := by
  induction pre with
  | nil => exact markedCanReach_refl rem suf
  | cons p ps ih => exact (markedCanReach_mono_both rem (ps ++ suf)).2 p suf ih

theorem markedCanReach_cutTopState (m : Nat) (mk : List (Nat × Nat)) :
    markedCanReach 0 mk (mk.reverse.take m).reverse = true := by
  have hsplit : mk = (mk.reverse.drop m).reverse ++ (mk.reverse.take m).reverse := by
    rw [← List.reverse_append, List.take_append_drop, List.reverse_reverse]
  have h := markedCanReach_append_left 0 (mk.reverse.drop m).reverse (mk.reverse.take m).reverse
  rwa [← hsplit] at h

theorem markedCanReach_of_eraseAt (rem idx : Nat) (mk ws : List (Nat × Nat))
    (h : markedCanReach rem (eraseAt mk idx) ws = true) :
    markedCanReach rem mk ws = true := by
  induction mk generalizing idx ws with
  | nil => exact h
  | cons x xs ih =>
      cases idx with
      | zero => exact (markedCanReach_mono_both rem xs).2 x ws h
      | succ idx' =>
          cases ws with
          | nil => rfl
          | cons w ws' =>
              simp only [eraseAt, markedCanReach] at h ⊢
              split at h
              · rename_i hc; simp only [hc]; exact ih idx' ws' h
              · rename_i hc; simp only [hc]; exact ih idx' (w :: ws') h

def CellMovedAtMost1 (old new : Nat × Nat) : Prop :=
  new = old ∨ (new.1 + 1 = old.1 ∧ new.2 = old.2) ∨ (new.1 = old.1 ∧ new.2 + 1 = old.2)

theorem cellCanReach_step {rem : Nat} {p q w : Nat × Nat}
    (hm : CellMovedAtMost1 p q) (hc : cellCanReach rem q w = true) :
    cellCanReach (rem + 1) p w = true := by
  simp only [cellCanReach, Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
  rcases hm with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

theorem markedCanReach_of_step1 (rem : Nat) :
    ∀ (mk1 mk2 ws : List (Nat × Nat)),
      mk2.length = mk1.length →
      (∀ idx p q, listGetOpt mk1 idx = some p → listGetOpt mk2 idx = some q → CellMovedAtMost1 p q) →
      markedCanReach rem mk2 ws = true →
      markedCanReach (rem + 1) mk1 ws = true := by
  intro mk1; induction mk1 with
  | nil =>
      intro mk2 ws hlen _ h
      cases mk2 with
      | nil => cases ws with | nil => rfl | cons _ _ => cases h
      | cons _ _ => simp at hlen
  | cons p ps ih =>
      intro mk2 ws hlen hcell h
      cases mk2 with
      | nil => simp at hlen
      | cons q qs =>
          have hlen' : qs.length = ps.length := by simp at hlen; omega
          have hcell' : ∀ idx a b, listGetOpt ps idx = some a → listGetOpt qs idx = some b →
              CellMovedAtMost1 a b := fun idx a b ha hb => hcell (idx + 1) a b ha hb
          have hpq : CellMovedAtMost1 p q := hcell 0 p q rfl rfl
          cases ws with
          | nil => rfl
          | cons w ws' =>
              simp only [markedCanReach] at h
              split at h
              · rename_i hcw
                simp only [markedCanReach, cellCanReach_step hpq hcw, ↓reduceIte]
                exact ih qs ws' hlen' hcell' h
              · exact (markedCanReach_mono_both (rem + 1) ps).2 p (w :: ws')
                  (ih qs (w :: ws') hlen' hcell' h)

theorem replaceCell_length (old new : Nat × Nat) (mk : List (Nat × Nat)) :
    (replaceCell old new mk).length = mk.length := by
  induction mk with
  | nil => rfl
  | cons p ps ih => simp [replaceCell, ih]

theorem listGetOpt_replaceCell (old new : Nat × Nat) (mk : List (Nat × Nat)) (idx : Nat) (p : Nat × Nat)
    (h : listGetOpt mk idx = some p) :
    listGetOpt (replaceCell old new mk) idx = some (if p = old then new else p) := by
  induction mk generalizing idx with
  | nil => cases h
  | cons x xs ih =>
      cases idx with
      | zero => simp [listGetOpt] at h; subst h; simp [replaceCell, listGetOpt]
      | succ idx' => simp only [replaceCell, listGetOpt]; exact ih idx' h

theorem topSlideLoop_props :
    ∀ (fuel : Nat) (lam : List Nat) (mk : List (Nat × Nat)) (r c : Nat),
      (∀ w, shapeSubseqLe w (topSlideLoop fuel lam mk r c).lam = true → shapeSubseqLe w lam = true) ∧
      (topSlideLoop fuel lam mk r c).marked.length = mk.length ∧
      (∀ idx p, listGetOpt mk idx = some p →
        ∃ q, listGetOpt (topSlideLoop fuel lam mk r c).marked idx = some q ∧
          (p.1 + p.2 ≤ r + c → q = p) ∧
          CellMovedAtMost1 p q) := by
  intro fuel; induction fuel with
  | zero =>
      intro lam mk r c
      exact ⟨fun w h => shapeSubseqLe_decDiagramRow lam r w h, rfl,
             fun idx p h => ⟨p, h, fun _ => rfl, Or.inl rfl⟩⟩
  | succ fuel' ih =>
      intro lam mk r c
      have hstepR :
          (∀ w, shapeSubseqLe w (topSlideLoop fuel' lam (replaceCell (r, c + 1) (r, c) mk) r (c + 1)).lam = true →
            shapeSubseqLe w lam = true) ∧
          (topSlideLoop fuel' lam (replaceCell (r, c + 1) (r, c) mk) r (c + 1)).marked.length = mk.length ∧
          (∀ idx p, listGetOpt mk idx = some p →
            ∃ q, listGetOpt (topSlideLoop fuel' lam (replaceCell (r, c + 1) (r, c) mk) r (c + 1)).marked idx = some q ∧
              (p.1 + p.2 ≤ r + c → q = p) ∧ CellMovedAtMost1 p q) := by
        have hrec := ih lam (replaceCell (r, c + 1) (r, c) mk) r (c + 1)
        refine ⟨hrec.1, by rw [hrec.2.1, replaceCell_length], fun idx p hp => ?_⟩
        have hp1 := listGetOpt_replaceCell (r, c + 1) (r, c) mk idx p hp
        rcases hrec.2.2 idx _ hp1 with ⟨q, hq, hfix, hmov⟩
        refine ⟨q, hq, ?_, ?_⟩
        · intro hle
          have hne : p ≠ (r, c + 1) := by intro he; rw [he] at hle; simp at hle; omega
          simp only [hne, ↓reduceIte] at hfix
          exact hfix (by omega)
        · by_cases he : p = (r, c + 1)
          · simp only [he, ↓reduceIte] at hfix
            have hqeq : q = (r, c) := hfix (by simp)
            rw [hqeq, he]; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · simp only [he, ↓reduceIte] at hmov; exact hmov
      have hstepD :
          (∀ w, shapeSubseqLe w (topSlideLoop fuel' lam (replaceCell (r + 1, c) (r, c) mk) (r + 1) c).lam = true →
            shapeSubseqLe w lam = true) ∧
          (topSlideLoop fuel' lam (replaceCell (r + 1, c) (r, c) mk) (r + 1) c).marked.length = mk.length ∧
          (∀ idx p, listGetOpt mk idx = some p →
            ∃ q, listGetOpt (topSlideLoop fuel' lam (replaceCell (r + 1, c) (r, c) mk) (r + 1) c).marked idx = some q ∧
              (p.1 + p.2 ≤ r + c → q = p) ∧ CellMovedAtMost1 p q) := by
        have hrec := ih lam (replaceCell (r + 1, c) (r, c) mk) (r + 1) c
        refine ⟨hrec.1, by rw [hrec.2.1, replaceCell_length], fun idx p hp => ?_⟩
        have hp1 := listGetOpt_replaceCell (r + 1, c) (r, c) mk idx p hp
        rcases hrec.2.2 idx _ hp1 with ⟨q, hq, hfix, hmov⟩
        refine ⟨q, hq, ?_, ?_⟩
        · intro hle
          have hne : p ≠ (r + 1, c) := by intro he; rw [he] at hle; simp at hle; omega
          simp only [hne, ↓reduceIte] at hfix
          exact hfix (by omega)
        · by_cases he : p = (r + 1, c)
          · simp only [he, ↓reduceIte] at hfix
            have hqeq : q = (r, c) := hfix (by simp)
            rw [hqeq, he]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · simp only [he, ↓reduceIte] at hmov; exact hmov
      simp only [topSlideLoop]
      split
      · exact ⟨fun w h => shapeSubseqLe_decDiagramRow lam r w h, rfl,
               fun idx p h => ⟨p, h, fun _ => rfl, Or.inl rfl⟩⟩
      · exact hstepR
      · exact hstepD
      · split
        · exact hstepR
        · exact hstepD

theorem canTopReach_of_topSteps1 {rem : Nat} {s s' w : TopState}
    (h1 : s' ∈ topSteps1 s) (hcan : canTopReach rem s' w = true) :
    canTopReach (rem + 1) s w = true := by
  have hmk_del : ∀ (idx : Nat) (cells : List (Nat × Nat)),
      s' ∈ markedDeletionSteps s idx cells →
      canTopReach (rem + 1) s w = true := by
    intro idx cells; induction cells generalizing idx with
    | nil => intro hm; cases hm
    | cons p rest ih =>
        rcases p with ⟨r, c⟩
        intro hm
        simp only [markedDeletionSteps, List.mem_cons] at hm
        rcases hm with rfl | hrest
        · have hp := topSlideLoop_props (diagramSize s.lam) s.lam (eraseAt s.marked idx) r c
          simp only [canTopReach, Bool.and_eq_true] at hcan ⊢
          refine ⟨hp.1 w.lam hcan.1, ?_⟩
          apply markedCanReach_of_eraseAt (rem + 1) idx s.marked w.marked
          refine markedCanReach_of_step1 rem (eraseAt s.marked idx) _ w.marked hp.2.1 ?_ hcan.2
          intro j a b ha hb
          rcases hp.2.2 j a ha with ⟨q, hq, _, hmov⟩
          rw [hq] at hb; injection hb with hqb; rwa [← hqb]
        · exact ih (idx + 1) hrest
  have hunm : ∀ (cells : List (Nat × Nat)),
      s' ∈ unmarkedOCSteps s cells →
      canTopReach (rem + 1) s w = true := by
    intro cells; induction cells with
    | nil => intro hm; cases hm
    | cons p rest ih =>
        rcases p with ⟨r, c⟩
        intro hm
        simp only [unmarkedOCSteps] at hm
        split at hm
        · rcases List.mem_cons.mp hm with rfl | hrest
          · have hp := topSlideLoop_props (diagramSize s.lam) s.lam s.marked r c
            simp only [canTopReach, Bool.and_eq_true] at hcan ⊢
            refine ⟨hp.1 w.lam hcan.1, ?_⟩
            refine markedCanReach_of_step1 rem s.marked _ w.marked hp.2.1 ?_ hcan.2
            intro j a b ha hb
            rcases hp.2.2 j a ha with ⟨q, hq, _, hmov⟩
            rw [hq] at hb; injection hb with hqb; rwa [← hqb]
          · exact ih hrest
        · exact ih hm
  unfold topSteps1 at h1
  rw [mem_dedupTopStates_iff, List.mem_append] at h1
  rcases h1 with hA | hB
  · exact hmk_del 0 s.marked hA
  · exact hunm (diagramCellsAux 0 s.lam) hB

theorem canTopReach_of_topStepsList :
    ∀ (k m : Nat) (s sEnd w : TopState),
      sEnd ∈ topStepsList k [s] → cutTopState m sEnd = w →
      canTopReach k s w = true := by
  intro k; induction k with
  | zero =>
      intro m s sEnd w hmem hcut
      simp only [topStepsList, mem_dedupTopStates_iff, List.mem_singleton] at hmem
      subst hmem; subst hcut
      simp only [canTopReach, cutTopState, Bool.and_eq_true]
      exact ⟨shapeSubseqLe_refl sEnd.lam, markedCanReach_cutTopState m sEnd.marked⟩
  | succ k' ih =>
      intro m s sEnd w hmem hcut
      simp only [topStepsList] at hmem
      have hstep : ∃ s1 ∈ topSteps1 s, sEnd ∈ topStepsList k' [s1] := by
        clear ih hcut
        have hgen : ∀ (n : Nat) (xs : List TopState),
            sEnd ∈ topStepsList n xs → ∃ x ∈ xs, sEnd ∈ topStepsList n [x] := by
          intro n; induction n with
          | zero =>
              intro xs hm
              rw [topStepsList, mem_dedupTopStates_iff] at hm
              exact ⟨sEnd, hm, by simp [topStepsList, mem_dedupTopStates_iff]⟩
          | succ n' ihn =>
              intro xs hm
              rcases ihn _ hm with ⟨y, hy, hyEnd⟩
              rw [mem_dedupTopStates_iff, List.mem_flatMap] at hy
              rcases hy with ⟨x, hx, hxy⟩
              exact ⟨x, hx, mem_topStepsList_step hxy hyEnd⟩
        rcases hgen k' _ hmem with ⟨s1, hs1, h1End⟩
        rw [mem_dedupTopStates_iff, List.mem_flatMap] at hs1
        rcases hs1 with ⟨a, ha, h1⟩
        simp only [List.mem_singleton] at ha; subst ha
        exact ⟨s1, h1, h1End⟩
      rcases hstep with ⟨s1, hs1, h1End⟩
      exact canTopReach_of_topSteps1 hs1 (ih m s1 sEnd w h1End hcut)

theorem noTopReachList_sound :
    ∀ (k m : Nat) (sts : List TopState) (w : TopState),
      noTopReachList k m sts w = true →
      ∀ s ∈ sts, ∀ sEnd ∈ topStepsList k [s], cutTopState m sEnd ≠ w := by
  intro k; induction k with
  | zero =>
      intro m sts w hchk s hs sEnd hmem hcut
      simp only [topStepsList, mem_dedupTopStates_iff, List.mem_singleton] at hmem; subst hmem
      simp only [noTopReachList, List.all_eq_true, Bool.not_eq_true'] at hchk
      have hnb := hchk sEnd hs
      rw [(beqTopState_iff _ _).mpr hcut] at hnb; cases hnb
  | succ k' ih =>
      cases k' with
      | zero =>
          intro m sts w hchk s hs sEnd hmem hcut
          have hcan : canTopReach 1 s w = true := canTopReach_of_topStepsList 1 m s sEnd w hmem hcut
          simp only [noTopReachList, List.all_eq_true] at hchk
          have hs_chk := hchk s hs
          simp only [hcan, ↓reduceIte, List.all_eq_true, Bool.not_eq_true'] at hs_chk
          rcases (topStepsList_succ_right 0 [s] sEnd).mp hmem with ⟨s0, hs0, h1⟩
          simp only [topStepsList, mem_dedupTopStates_iff, List.mem_singleton] at hs0; subst hs0
          have hnb := hs_chk sEnd h1
          rw [(beqTopState_iff _ _).mpr hcut] at hnb; cases hnb
      | succ k'' =>
          intro m sts w hchk s hs sEnd hmem hcut
          have hcan : canTopReach (k'' + 2) s w = true :=
            canTopReach_of_topStepsList (k'' + 2) m s sEnd w hmem hcut
          have hstep : ∃ s1 ∈ topSteps1 s, sEnd ∈ topStepsList (k'' + 1) [s1] := by
            have hgen : ∀ (n : Nat) (xs : List TopState),
                sEnd ∈ topStepsList n xs → ∃ x ∈ xs, sEnd ∈ topStepsList n [x] := by
              intro n; induction n with
              | zero =>
                  intro xs hm
                  rw [topStepsList, mem_dedupTopStates_iff] at hm
                  exact ⟨sEnd, hm, by simp [topStepsList, mem_dedupTopStates_iff]⟩
              | succ n' ihn =>
                  intro xs hm
                  rcases ihn _ hm with ⟨y, hy, hyEnd⟩
                  rw [mem_dedupTopStates_iff, List.mem_flatMap] at hy
                  rcases hy with ⟨x, hx, hxy⟩
                  exact ⟨x, hx, mem_topStepsList_step hxy hyEnd⟩
            simp only [topStepsList] at hmem
            rcases hgen (k'' + 1) _ hmem with ⟨s1, hs1, h1End⟩
            rw [mem_dedupTopStates_iff, List.mem_flatMap] at hs1
            rcases hs1 with ⟨a, ha, h1⟩
            simp only [List.mem_singleton] at ha; subst ha
            exact ⟨s1, h1, h1End⟩
          rcases hstep with ⟨s1, hs1, h1End⟩
          have hcan1 : canTopReach (k'' + 1) s1 w = true :=
            canTopReach_of_topStepsList (k'' + 1) m s1 sEnd w h1End hcut
          simp only [noTopReachList] at hchk
          have hs1_mem : s1 ∈ dedupTopStates (((sts.filter fun x => canTopReach (k'' + 2) x w).flatMap topSteps1).filter
              fun x' => canTopReach (k'' + 1) x' w) := by
            rw [mem_dedupTopStates_iff, List.mem_filter, List.mem_flatMap]
            exact ⟨⟨s, List.mem_filter.mpr ⟨hs, hcan⟩, hs1⟩, hcan1⟩
          exact ih m _ w hchk s1 hs1_mem sEnd h1End hcut

theorem mem_topStepsList_of_followTopPath {path : List Nat} {st stEnd : TopState}
    (h : followTopPath path st = some stEnd) :
    stEnd ∈ topStepsList path.length [st] := by
  induction path generalizing st with
  | nil =>
      simp only [followTopPath, Option.some.injEq] at h; subst h
      simp [topStepsList, mem_dedupTopStates_iff]
  | cons idx rest ih =>
      simp only [followTopPath] at h
      cases hg : listGetOpt (topSteps1 st) idx with
      | none => rw [hg] at h; cases h
      | some st' =>
          rw [hg] at h
          have hmem1 : st' ∈ topSteps1 st := (mem_iff_listGetOpt _ _).mpr ⟨idx, hg⟩
          exact mem_topStepsList_step hmem1 (ih h)

theorem inTopQ_of_checkTopPath {k m : Nat} {st w : TopState} {path : List Nat}
    (hc : checkTopPath k m st path w = true) :
    InTopQ k m st w := by
  simp only [checkTopPath, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨hlen, hfol⟩
  cases hf : followTopPath path st with
  | none => rw [hf] at hfol; cases hfol
  | some stEnd =>
      rw [hf] at hfol
      have hcut := (beqTopState_iff _ _).mp hfol
      have hmem := mem_topStepsList_of_followTopPath hf
      rw [hlen] at hmem
      unfold InTopQ topReachCutList
      rw [mem_dedupTopStates_iff, List.mem_map]
      exact ⟨stEnd, hmem, hcut⟩

theorem not_inTopQ_of_noTopReach {k m : Nat} {st w : TopState}
    (hc : noTopReach k m st w = true) :
    ¬ InTopQ k m st w := by
  intro hin
  unfold InTopQ topReachCutList at hin
  rw [mem_dedupTopStates_iff, List.mem_map] at hin
  rcases hin with ⟨sEnd, hmem, hcut⟩
  exact noTopReachList_sound k m [st] w hc st (List.mem_singleton.mpr rfl) sEnd hmem hcut

/-! ### 2. Outer Corners, `addCellToRow` Top-Part Glue, and Adaptive `TopTree` -/

def outerCornersAux' (r : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | a :: rest =>
      (if shapeRowLen rest 0 < a then [(r, a - 1)] else []) ++ outerCornersAux' (r + 1) rest

def outerCorners' (lam : List Nat) : List (Nat × Nat) :=
  outerCornersAux' 0 lam

theorem mem_outerCornersAux' {base r c : Nat} {lam : List Nat}
    (hge : base ≤ r) (hc : c + 1 = shapeRowLen lam (r - base))
    (hnext : shapeRowLen lam (r - base + 1) ≤ c) :
    (r, c) ∈ outerCornersAux' base lam := by
  induction lam generalizing base with
  | nil => simp [shapeRowLen] at hc
  | cons a rest ih =>
      simp only [outerCornersAux', List.mem_append]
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
        exact ih (by omega) (by simpa [shapeRowLen] using hc) (by simpa [shapeRowLen] using hnext)

theorem max_outerCorner_and_shape {m r c : Nat} {T : Tableau} (hT : IsSYT (m + 1) T)
    (hget : entryAt T r c = some (m + 1)) :
    (r, c) ∈ outerCorners' (shape T) ∧
    shape (removeMax (m + 1) T) = decDiagramRow (shape T) r ∧
    ∀ i j, entryAt (removeMax (m + 1) T) i j =
      if i = r ∧ j = c then none else entryAt T i j := by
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
  have hrm := removeMax_eq_removeRowLast hT hget
  refine ⟨mem_outerCornersAux' (Nat.zero_le r) (by simpa using hoc_c) (by simpa using hoc_d),
    by rw [hrm, shape_removeRowLast], fun i j => by
      rw [hrm]; exact entryAt_removeRowLast_of_oc hT.1 r c hoc_c hoc_d i j⟩

theorem addCellToRow_isSYT_gen {n' r c : Nat} {S : Tableau}
    (hS : IsSYT n' S) (hadd : IsAddableCell (shape S) r c) :
    IsSYT (n' + 1) (addCellToRow S r (n' + 1)) ∧
    shape (addCellToRow S r (n' + 1)) = addCellToDiagram (shape S) r := by
  have hr_le : r ≤ S.length := by
    by_cases hgt : S.length < r
    · have hp := hadd.2.2 (r - 1) (by omega)
      have hz := (isYoungDiagram_zero_iff hS.1 (r - 1)).mpr (by simp [shape]; omega); omega
    · omega
  have hsh_add : shape (addCellToRow S r (n' + 1)) = addCellToDiagram (shape S) r :=
    shape_addCellToRow S r (n' + 1) hr_le
  have hadd_p := addCellToDiagram_props hadd
  have hent := fun i j => entryAt_addCellToRow (S := S) (r := r) (c := c) (v := n' + 1) hadd i j
  refine ⟨⟨by rw [hsh_add]; exact hadd_p.1, ?_, ?_, ?_, ?_⟩, hsh_add⟩
  · intro i j e he
    rw [hent] at he
    by_cases hhit : i = r ∧ j = c
    · simp only [hhit] at he; injection he with hv; omega
    · simp only [hhit, ↓reduceIte] at he
      have hb := hS.2.1 i j e he; omega
  · intro v hv1 hvn
    by_cases hv : v = n' + 1
    · subst hv
      refine ⟨r, c, by rw [hent]; simp, fun i j hij => ?_⟩
      rw [hent] at hij
      by_cases hhit : i = r ∧ j = c
      · exact hhit
      · simp only [hhit, ↓reduceIte] at hij
        have hb := hS.2.1 i j (n' + 1) hij; omega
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
      have hnone : entryAt S r (c + 1) = none :=
        (entryAt_none_iff S r (c + 1)).mpr (by have := hadd.2.1; omega)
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
        have hanti := isYoungDiagram_anti_step hS.1 r
        have := hadd.2.1; omega
      simp [hnone] at h2
    · simp only [hhit1, ↓reduceIte] at h1
      by_cases hhit2 : i + 1 = r ∧ j = c
      · simp only [hhit2] at h2; injection h2 with hv2
        have hb := hS.2.1 i j e₁ h1; omega
      · simp only [hhit2, ↓reduceIte] at h2
        exact hS.2.2.2.2 i j e₁ e₂ h1 h2

theorem collectMarkedCells_congr {T₁ T₂ : Tableau} (start count : Nat)
    (h : ∀ m, start ≤ m → m < start + count → findEntry T₁ m = findEntry T₂ m) :
    collectMarkedCells T₁ start count = collectMarkedCells T₂ start count := by
  induction count generalizing start with
  | zero => rfl
  | succ c' ih =>
      simp only [collectMarkedCells, h start (Nat.le_refl _) (by omega)]
      have hrec := ih (start + 1) (fun m h1 h2 => h m (by omega) (by omega))
      cases findEntry T₂ start <;> simp [hrec]

theorem collectMarkedCells_snoc_add {n' r c : Nat} {S : Tableau}
    (hS : IsSYT n' S) (hadd : IsAddableCell (shape S) r c)
    (u d : Nat) (hud : u + d = n') :
    collectMarkedCells (addCellToRow S r (n' + 1)) (u + 1) (d + 1) =
      collectMarkedCells S (u + 1) d ++ [(r, c)] := by
  have hT := (addCellToRow_isSYT_gen hS hadd).1
  have hent := fun i j => entryAt_addCellToRow (S := S) (r := r) (c := c) (v := n' + 1) hadd i j
  have hsplit : ∀ T s a, collectMarkedCells T s (a + 1) =
      collectMarkedCells T s a ++ collectMarkedCells T (s + a) 1 := by
    intro T s a; induction a generalizing s with
    | zero => simp [collectMarkedCells]
    | succ a' ih =>
        rw [show a' + 1 + 1 = (a' + 1) + 1 by omega]
        conv => lhs; unfold collectMarkedCells
        conv => rhs; arg 1; unfold collectMarkedCells
        have hrec := ih (s + 1)
        rw [show s + 1 + a' = s + (a' + 1) by omega] at hrec
        cases findEntry T s with
        | none => exact hrec
        | some rc => exact congrArg (rc :: ·) hrec
  rw [hsplit]
  have hpref : collectMarkedCells (addCellToRow S r (n' + 1)) (u + 1) d =
      collectMarkedCells S (u + 1) d := by
    apply collectMarkedCells_congr
    intro m h1 h2
    rcases hS.2.2.1 m (by omega) (by omega) with ⟨i0, j0, hg0, _⟩
    have hne0 : ¬ (i0 = r ∧ j0 = c) := fun ⟨ha, hb⟩ => by
      subst ha; subst hb; have := entryAt_lt_shapeRowLen hg0; have := hadd.2.1; omega
    have hgT : entryAt (addCellToRow S r (n' + 1)) i0 j0 = some m := by
      rw [hent]; simp [hne0, hg0]
    rw [findEntry_of_isSYT hT hgT, findEntry_of_isSYT hS hg0]
  have hlast : collectMarkedCells (addCellToRow S r (n' + 1)) (u + 1 + d) 1 = [(r, c)] := by
    have hfind : findEntry (addCellToRow S r (n' + 1)) (n' + 1) = some (r, c) :=
      findEntry_of_isSYT hT (by rw [hent]; simp)
    rw [show u + 1 + d = n' + 1 by omega]
    simp [collectMarkedCells, hfind]
  rw [hpref, hlast]

/-- Adaptive separation tree for an ambiguous triple `(mu, c₁, c₂)`. -/
inductive TopTree where
  | leaf (isA : Bool) (w : TopState) (path : List Nat)
  | branch (children : List ((Nat × Nat) × TopTree))

/-- Look up a child tree for outer corner `rc`. -/
def lookupTopChild (rc : Nat × Nat) : List ((Nat × Nat) × TopTree) → Option TopTree
  | [] => none
  | (p, tr) :: rest => if p = rc then some tr else lookupTopChild rc rest

/-- Verify a `TopTree` for `(k, lamA, lamB, c₁, c₂)` with structural fuel `fuel`,
current residual diagram `curLam`, and accumulated marked suffix `suffixMk` of length `d`. -/
def checkTopTree (k : Nat) (lamA lamB : List Nat) (c₁ c₂ : Nat × Nat) :
    Nat → List Nat → List (Nat × Nat) → Nat → TopTree → Bool
  | _, _, suffixMk, d, .leaf isA w path =>
      if k ≤ d then
        let m := d + 1 - k
        let stA : TopState := { lam := lamA, marked := suffixMk ++ [c₁] }
        let stB : TopState := { lam := lamB, marked := suffixMk ++ [c₂] }
        if isA then checkTopPath k m stA path w && noTopReach k m stB w
        else checkTopPath k m stB path w && noTopReach k m stA w
      else false
  | 0, _, _, _, .branch _ => false
  | fuel + 1, curLam, suffixMk, d, .branch children =>
      !(curLam.isEmpty) &&
      (outerCorners' curLam).all fun rc =>
        match lookupTopChild rc children with
        | none => false
        | some sub =>
            checkTopTree k lamA lamB c₁ c₂ fuel (decDiagramRow curLam rc.1) (rc :: suffixMk) (d + 1) sub

theorem topTree_separates_aux (k : Nat) (hk : 1 ≤ k)
    {n' r₁ c₁ r₂ c₂ : Nat} {mu : List Nat}
    (hadd1 : IsAddableCell mu r₁ c₁) (hadd2 : IsAddableCell mu r₂ c₂)
    {S : Tableau} (hS : IsSYT n' S) (hshS : shape S = mu) :
    ∀ (fuel u d : Nat) (Scur : Tableau) (suffixMk : List (Nat × Nat)) (tree : TopTree),
      u + d = n' →
      IsSYT u Scur →
      (∀ i j e, e ≤ u → (entryAt Scur i j = some e ↔ entryAt S i j = some e)) →
      collectMarkedCells S (u + 1) d = suffixMk →
      checkTopTree k (addCellToDiagram mu r₁) (addCellToDiagram mu r₂) (r₁, c₁) (r₂, c₂)
        fuel (shape Scur) suffixMk d tree = true →
      ¬ EqualMinorSets k (addCellToRow S r₁ (n' + 1)) (addCellToRow S r₂ (n' + 1)) := by
  intro fuel
  induction fuel with
  | zero =>
      intro u d Scur suffixMk tree hud _ _ hcm hchk
      cases tree with
      | branch _ => simp [checkTopTree] at hchk
      | leaf isA w path =>
          simp only [checkTopTree] at hchk
          split at hchk
          · rename_i hkd
            have hA := addCellToRow_isSYT_gen hS (hshS.symm ▸ hadd1)
            have hB := addCellToRow_isSYT_gen hS (hshS.symm ▸ hadd2)
            have hshA : shape (addCellToRow S r₁ (n' + 1)) = addCellToDiagram mu r₁ := by
              rw [hA.2, hshS]
            have hshB : shape (addCellToRow S r₂ (n' + 1)) = addCellToDiagram mu r₂ := by
              rw [hB.2, hshS]
            have hcmA : topPartFrom u (d + 1 - k + k) (addCellToRow S r₁ (n' + 1)) =
                { lam := addCellToDiagram mu r₁, marked := suffixMk ++ [(r₁, c₁)] } := by
              simp only [topPartFrom, hshA]
              congr 1
              rw [show d + 1 - k + k = d + 1 by omega,
                  collectMarkedCells_snoc_add hS (hshS.symm ▸ hadd1) u d hud, hcm]
            have hcmB : topPartFrom u (d + 1 - k + k) (addCellToRow S r₂ (n' + 1)) =
                { lam := addCellToDiagram mu r₂, marked := suffixMk ++ [(r₂, c₂)] } := by
              simp only [topPartFrom, hshB]
              congr 1
              rw [show d + 1 - k + k = d + 1 by omega,
                  collectMarkedCells_snoc_add hS (hshS.symm ▸ hadd2) u d hud, hcm]
            have hL6 := (lemma6_top_part_invariance u (d + 1 - k) k (n' + 1)
              (addCellToRow S r₁ (n' + 1)) (by omega) hk (by omega) hA.1).2
              (addCellToRow S r₂ (n' + 1)) hB.1
            rw [hcmA, hcmB] at hL6
            apply hL6
            cases isA with
            | true =>
                simp only [↓reduceIte, Bool.and_eq_true] at hchk
                exact ⟨w, ⟨fun _ => not_inTopQ_of_noTopReach hchk.2,
                           fun _ => inTopQ_of_checkTopPath hchk.1⟩⟩
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
                exact ⟨w, ⟨fun h => absurd h (not_inTopQ_of_noTopReach hchk.2),
                           fun h => absurd (inTopQ_of_checkTopPath hchk.1) h⟩⟩
          · cases hchk
  | succ fuel' ih =>
      intro u d Scur suffixMk tree hud hScur hmatch hcm hchk
      cases tree with
      | leaf isA w path =>
          simp only [checkTopTree] at hchk
          split at hchk
          · rename_i hkd
            have hA := addCellToRow_isSYT_gen hS (hshS.symm ▸ hadd1)
            have hB := addCellToRow_isSYT_gen hS (hshS.symm ▸ hadd2)
            have hshA : shape (addCellToRow S r₁ (n' + 1)) = addCellToDiagram mu r₁ := by
              rw [hA.2, hshS]
            have hshB : shape (addCellToRow S r₂ (n' + 1)) = addCellToDiagram mu r₂ := by
              rw [hB.2, hshS]
            have hcmA : topPartFrom u (d + 1 - k + k) (addCellToRow S r₁ (n' + 1)) =
                { lam := addCellToDiagram mu r₁, marked := suffixMk ++ [(r₁, c₁)] } := by
              simp only [topPartFrom, hshA]
              congr 1
              rw [show d + 1 - k + k = d + 1 by omega,
                  collectMarkedCells_snoc_add hS (hshS.symm ▸ hadd1) u d hud, hcm]
            have hcmB : topPartFrom u (d + 1 - k + k) (addCellToRow S r₂ (n' + 1)) =
                { lam := addCellToDiagram mu r₂, marked := suffixMk ++ [(r₂, c₂)] } := by
              simp only [topPartFrom, hshB]
              congr 1
              rw [show d + 1 - k + k = d + 1 by omega,
                  collectMarkedCells_snoc_add hS (hshS.symm ▸ hadd2) u d hud, hcm]
            have hL6 := (lemma6_top_part_invariance u (d + 1 - k) k (n' + 1)
              (addCellToRow S r₁ (n' + 1)) (by omega) hk (by omega) hA.1).2
              (addCellToRow S r₂ (n' + 1)) hB.1
            rw [hcmA, hcmB] at hL6
            apply hL6
            cases isA with
            | true =>
                simp only [↓reduceIte, Bool.and_eq_true] at hchk
                exact ⟨w, ⟨fun _ => not_inTopQ_of_noTopReach hchk.2,
                           fun _ => inTopQ_of_checkTopPath hchk.1⟩⟩
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
                exact ⟨w, ⟨fun h => absurd h (not_inTopQ_of_noTopReach hchk.2),
                           fun h => absurd (inTopQ_of_checkTopPath hchk.1) h⟩⟩
          · cases hchk
      | branch children =>
          simp only [checkTopTree, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hchk
          rcases hchk with ⟨hneEmpty, hall⟩
          have huPos : 1 ≤ u := by
            cases u with
            | zero =>
                exfalso
                have htc := isSYT_totalCells hScur
                cases hsc : Scur with
                | nil => rw [hsc] at hneEmpty; simp [shape] at hneEmpty
                | cons r0 rs =>
                    have hY := hScur.1; rw [hsc] at hY htc
                    have hpos : 1 ≤ r0.length := by
                      cases rs with
                      | nil => simpa [shape, IsYoungDiagram] using hY
                      | cons _ _ => simp only [shape, List.map_cons, IsYoungDiagram] at hY; exact hY.1
                    simp only [totalCells, shape, List.map_cons, diagramSize] at htc; omega
            | succ _ => omega
          have hu_eq : u = (u - 1) + 1 := by omega
          have hScur' : IsSYT ((u - 1) + 1) Scur := by rwa [← hu_eq]
          rcases hScur'.2.2.1 u (by omega) (by omega) with ⟨rm, cm, hgetm, _⟩
          have hoc := max_outerCorner_and_shape hScur' (by rwa [← hu_eq])
          have hrc_chk := hall (rm, cm) hoc.1
          cases hlu : lookupTopChild (rm, cm) children with
          | none => rw [hlu] at hrc_chk; cases hrc_chk
          | some sub =>
              rw [hlu] at hrc_chk
              have hSnext : IsSYT (u - 1) (removeMax u Scur) := by
                have := removeMax_isSYT hScur'; rwa [← hu_eq] at this
              have hsh_next : shape (removeMax u Scur) = decDiagramRow (shape Scur) rm := by
                have := hoc.2.1; rwa [← hu_eq] at this
              have hmatch_next : ∀ i j e, e ≤ u - 1 →
                  (entryAt (removeMax u Scur) i j = some e ↔ entryAt S i j = some e) := by
                intro i j e he
                have hrm := hoc.2.2 i j
                rw [← hu_eq] at hrm
                rw [hrm]
                by_cases hhit : i = rm ∧ j = cm
                · rcases hhit with ⟨hi_eq, hj_eq⟩
                  subst hi_eq; subst hj_eq
                  simp only [true_and, ↓reduceIte, reduceCtorEq, false_iff]
                  intro hSe
                  have hce := (hmatch i j e (by omega)).mpr hSe
                  rw [hgetm] at hce; injection hce; omega
                · simp only [hhit, ↓reduceIte]
                  exact hmatch i j e (by omega)
              have hfind_u : findEntry S u = some (rm, cm) :=
                findEntry_of_isSYT hS ((hmatch rm cm u (Nat.le_refl u)).mp hgetm)
              have hcm_next : collectMarkedCells S (u - 1 + 1) (d + 1) = (rm, cm) :: suffixMk := by
                rw [show u - 1 + 1 = u by omega]
                simp only [collectMarkedCells, hfind_u, hcm]
              rw [← hsh_next] at hrc_chk
              exact ih (u - 1) (d + 1) (removeMax u Scur)
                ((rm, cm) :: suffixMk) sub (by omega) hSnext hmatch_next hcm_next hrc_chk

/-- Soundness of a single `TopTree` certificate for an ambiguous triple `(mu, (r₁, c₁), (r₂, c₂))`. -/
theorem triple_separated_of_topTree {k n' r₁ c₁ r₂ c₂ : Nat} {mu : List Nat}
    (hk : 1 ≤ k) (hadd1 : IsAddableCell mu r₁ c₁) (hadd2 : IsAddableCell mu r₂ c₂)
    (tree : TopTree)
    (hchk : checkTopTree k (addCellToDiagram mu r₁) (addCellToDiagram mu r₂) (r₁, c₁) (r₂, c₂)
      (diagramSize mu) mu [] 0 tree = true) :
    ∀ S, IsSYT n' S → shape S = mu →
      ¬ EqualMinorSets k (addCellToRow S r₁ (n' + 1)) (addCellToRow S r₂ (n' + 1)) := by
  intro S hS hshS
  exact topTree_separates_aux k hk hadd1 hadd2 hS hshS (diagramSize mu) n' 0 S [] tree (by omega) hS
    (fun _ _ _ _ => Iff.rfl) rfl (by rwa [hshS])

/-! ### 3. Complete Partition and Ambiguous-Triple Enumerator -/

def rangeDown : Nat → List Nat
  | 0 => []
  | k + 1 => (k + 1) :: rangeDown k

theorem mem_rangeDown_iff (hi p : Nat) : p ∈ rangeDown hi ↔ 1 ≤ p ∧ p ≤ hi := by
  induction hi with
  | zero => simp only [rangeDown, List.not_mem_nil, false_iff]; omega
  | succ h ih => simp only [rangeDown, List.mem_cons, ih]; omega

def allPartitionsAux : Nat → Nat → Nat → List (List Nat)
  | _, _, 0 => [[]]
  | 0, _, _ + 1 => []
  | fuel + 1, maxPart, s + 1 =>
      (rangeDown (min maxPart (s + 1))).flatMap fun p =>
        (allPartitionsAux fuel p (s + 1 - p)).map (p :: ·)

def allPartitions (s : Nat) : List (List Nat) :=
  allPartitionsAux s s s

theorem mem_allPartitionsAux_of_isYoungDiagram :
    ∀ (fuel s maxPart : Nat) (lam : List Nat),
      s ≤ fuel → IsYoungDiagram lam → diagramSize lam = s → shapeRowLen lam 0 ≤ maxPart →
      lam ∈ allPartitionsAux fuel maxPart s := by
  intro fuel
  induction fuel with
  | zero =>
      intro s maxPart lam hsf hyd hsz _
      have hs0 : s = 0 := by omega
      subst hs0
      cases lam with
      | nil => simp [allPartitionsAux]
      | cons a rest =>
          have hpos : 1 ≤ a := by
            cases rest with | nil => exact hyd | cons _ _ => exact hyd.1
          simp [diagramSize] at hsz; omega
  | succ fuel' ih =>
      intro s maxPart lam hsf hyd hsz hmax
      cases s with
      | zero =>
          cases lam with
          | nil => simp [allPartitionsAux]
          | cons a rest =>
              have hpos : 1 ≤ a := by
                cases rest with | nil => exact hyd | cons _ _ => exact hyd.1
              simp [diagramSize] at hsz; omega
      | succ s' =>
          cases lam with
          | nil => simp [diagramSize] at hsz
          | cons a rest =>
              have hpos : 1 ≤ a := by
                cases rest with | nil => exact hyd | cons _ _ => exact hyd.1
              have hrest_yd : IsYoungDiagram rest := by
                cases rest with | nil => trivial | cons _ _ => exact hyd.2.2
              have hrest_le : shapeRowLen rest 0 ≤ a := by
                cases rest with
                | nil => simp [shapeRowLen]
                | cons b _ => simpa [shapeRowLen] using hyd.2.1
              have hrest_sz : diagramSize rest = s' + 1 - a := by simp [diagramSize] at hsz; omega
              simp only [allPartitionsAux, List.mem_flatMap, List.mem_map]
              refine ⟨a, (mem_rangeDown_iff _ a).mpr ⟨hpos, ?_⟩, rest, ?_, rfl⟩
              · simp [shapeRowLen] at hmax; simp [diagramSize] at hsz; omega
              · exact ih (s' + 1 - a) a rest (by omega) hrest_yd hrest_sz hrest_le

theorem mem_allPartitions_of_isYoungDiagram {s : Nat} {lam : List Nat}
    (hyd : IsYoungDiagram lam) (hsz : diagramSize lam = s) :
    lam ∈ allPartitions s :=
  mem_allPartitionsAux_of_isYoungDiagram s s s lam (Nat.le_refl s) hyd hsz (by
    rw [← hsz]; exact diagramSize_ge_row lam 0)

def addableCellsAux (prevLen r : Nat) : List Nat → List (Nat × Nat)
  | [] => [(r, 0)]
  | a :: rest => (if a < prevLen then [(r, a)] else []) ++ addableCellsAux a (r + 1) rest

def addableCells : List Nat → List (Nat × Nat)
  | [] => [(0, 0)]
  | a :: rest => (0, a) :: addableCellsAux a 1 rest

theorem mem_addableCellsAux {prevLen base r c : Nat} {lam : List Nat}
    (hge : base ≤ r) (hc : c = shapeRowLen lam (r - base))
    (hprev : ∀ i, i + 1 = r - base → c < shapeRowLen lam i)
    (hzero : r = base → c < prevLen) :
    (r, c) ∈ addableCellsAux prevLen base lam := by
  induction lam generalizing prevLen base with
  | nil =>
      simp only [addableCellsAux, List.mem_singleton]
      have hr : r = base := by
        by_cases h : r = base
        · exact h
        · have hp := hprev (r - base - 1) (by omega)
          simp [shapeRowLen] at hp
      subst hr; simp [shapeRowLen] at hc; exact Prod.ext rfl hc
  | cons a rest ih =>
      simp only [addableCellsAux, List.mem_append]
      by_cases hr : r = base
      · subst hr
        have hc' : c = a := by simpa [shapeRowLen] using hc
        have hlt : a < prevLen := by rw [← hc']; exact hzero rfl
        left; simp only [hlt, ↓reduceIte, List.mem_singleton]
        exact Prod.ext rfl hc'
      · right
        have hsub : r - base = (r - (base + 1)) + 1 := by omega
        rw [hsub] at hc
        refine ih (by omega) (by simpa [shapeRowLen] using hc) (fun i hi => ?_) (fun hrb => ?_)
        · have hp := hprev (i + 1) (by omega)
          simpa [shapeRowLen] using hp
        · have hp := hprev 0 (by omega)
          simpa [shapeRowLen] using hp

theorem mem_addableCells_of_isAddableCell {mu : List Nat} {r c : Nat}
    (h : IsAddableCell mu r c) :
    (r, c) ∈ addableCells mu := by
  rcases h with ⟨_, hc, hprev⟩
  cases mu with
  | nil =>
      simp only [addableCells, List.mem_singleton]
      have hr0 : r = 0 := by
        by_cases h0 : r = 0
        · exact h0
        · have hp := hprev (r - 1) (by omega); simp [shapeRowLen] at hp
      subst hr0; simp [shapeRowLen] at hc; exact Prod.ext rfl hc
  | cons a rest =>
      simp only [addableCells, List.mem_cons]
      cases r with
      | zero => left; simp [shapeRowLen] at hc; exact Prod.ext rfl hc
      | succ r' =>
          right
          refine mem_addableCellsAux (by omega) (by simpa [shapeRowLen] using hc) (fun i hi => ?_) (fun hr1 => ?_)
          · have hp := hprev (i + 1) (by omega); simpa [shapeRowLen] using hp
          · have hp := hprev 0 (by omega); simpa [shapeRowLen] using hp

/-- Ordered pairs from a list (preserving list order). -/
def orderedPairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ orderedPairs xs

theorem mem_orderedPairs_of_indices {α : Type} {xs : List α} {i j : Nat} {a b : α}
    (hij : i < j) (hi : listGetOpt xs i = some a) (hj : listGetOpt xs j = some b) :
    (a, b) ∈ orderedPairs xs := by
  induction xs generalizing i j with
  | nil => cases hi
  | cons x rest ih =>
      simp only [orderedPairs, List.mem_append, List.mem_map]
      cases i with
      | zero =>
          simp [listGetOpt] at hi; subst hi
          cases j with
          | zero => omega
          | succ j' =>
              left; exact ⟨b, (mem_iff_listGetOpt rest b).mpr ⟨j', hj⟩, rfl⟩
      | succ i' =>
          cases j with
          | zero => omega
          | succ j' => right; exact ih (by omega) hi hj

theorem addableCellsAux_strict_row (prevLen base : Nat) (lam : List Nat) :
    (∀ p ∈ addableCellsAux prevLen base lam, base ≤ p.1) ∧
    (∀ i j p q, i < j →
      listGetOpt (addableCellsAux prevLen base lam) i = some p →
      listGetOpt (addableCellsAux prevLen base lam) j = some q → p.1 < q.1) := by
  induction lam generalizing prevLen base with
  | nil =>
      refine ⟨fun p hp => by simp [addableCellsAux] at hp; rw [hp]; exact Nat.le_refl _,
              fun i j p q hij hi hj => ?_⟩
      cases i <;> cases j <;> simp [addableCellsAux, listGetOpt] at hij hi hj
  | cons a rest ih =>
      have hrec := ih a (base + 1)
      simp only [addableCellsAux]
      by_cases hlt : a < prevLen
      · simp only [hlt, ↓reduceIte, List.singleton_append]
        refine ⟨fun p hp => ?_, fun i j p q hij hi hj => ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hm
          · exact Nat.le_refl _
          · have := hrec.1 p hm; omega
        · cases i with
          | zero =>
              simp [listGetOpt] at hi; subst hi
              cases j with
              | zero => omega
              | succ j' =>
                  have hq := hrec.1 q ((mem_iff_listGetOpt _ q).mpr ⟨j', hj⟩)
                  dsimp only; omega
          | succ i' =>
              cases j with
              | zero => omega
              | succ j' => exact hrec.2 i' j' p q (by omega) hi hj
      · simp only [hlt, ↓reduceIte, List.nil_append]
        exact ⟨fun p hp => by have := hrec.1 p hp; omega, hrec.2⟩

theorem addableCells_strict_row (mu : List Nat) :
    ∀ i j p q, i < j →
      listGetOpt (addableCells mu) i = some p →
      listGetOpt (addableCells mu) j = some q → p.1 < q.1 := by
  cases mu with
  | nil =>
      intro i j p q hij hi hj
      cases i <;> cases j <;> simp [addableCells, listGetOpt] at hij hi hj
  | cons a rest =>
      have hrec := addableCellsAux_strict_row a 1 rest
      intro i j p q hij hi hj
      cases i with
      | zero =>
          simp [addableCells, listGetOpt] at hi; subst hi
          cases j with
          | zero => omega
          | succ j' =>
              have hq := hrec.1 q ((mem_iff_listGetOpt _ q).mpr ⟨j', hj⟩)
              dsimp only; omega
      | succ i' =>
          cases j with
          | zero => omega
          | succ j' => exact hrec.2 i' j' p q (by omega) hi hj

/-- Complete list of all ordered (`r₁ < r₂`) ambiguous triples for `(k, n)`. -/
def allAmbigTriples (k n : Nat) : List (List Nat × (Nat × Nat) × (Nat × Nat)) :=
  (allPartitions (n - 1)).flatMap fun mu =>
    ((orderedPairs (addableCells mu)).filter fun p =>
      decide (n < rectSize p.1.1 p.1.2 + k) && decide (n < rectSize p.2.1 p.2.2 + k)).map
      fun p => (mu, p.1, p.2)

theorem mem_allAmbigTriples_of_isAmbiguousTriple {k n : Nat} {mu : List Nat} {r₁ c₁ r₂ c₂ : Nat}
    (hk : 1 ≤ k) (hkn : k < n) (hlt : r₁ < r₂)
    (hamb : IsAmbiguousTriple k n mu r₁ c₁ r₂ c₂) :
    (mu, (r₁, c₁), (r₂, c₂)) ∈ allAmbigTriples k n := by
  rcases hamb with ⟨hsz, h1, h2, hne, hD⟩
  have hcrit := (lemma4_ambiguous_triples k n mu r₁ c₁ r₂ c₂ hk hkn hsz h1 h2 hne).1.mp
    ⟨hsz, h1, h2, hne, hD⟩
  have hmu : mu ∈ allPartitions (n - 1) :=
    mem_allPartitions_of_isYoungDiagram h1.1 (by omega)
  have hm1 := (mem_iff_listGetOpt (addableCells mu) (r₁, c₁)).mp (mem_addableCells_of_isAddableCell h1)
  have hm2 := (mem_iff_listGetOpt (addableCells mu) (r₂, c₂)).mp (mem_addableCells_of_isAddableCell h2)
  rcases hm1 with ⟨i, hi⟩
  rcases hm2 with ⟨j, hj⟩
  have hij : i < j := by
    by_cases h : i < j
    · exact h
    · by_cases heq : i = j
      · subst heq; rw [hi] at hj; injection hj with hpair; injection hpair; omega
      · have hgt := addableCells_strict_row mu j i (r₂, c₂) (r₁, c₁) (by omega) hj hi
        dsimp only at hgt; omega
  have hpair : ((r₁, c₁), (r₂, c₂)) ∈ orderedPairs (addableCells mu) :=
    mem_orderedPairs_of_indices hij hi hj
  simp only [allAmbigTriples, List.mem_flatMap, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨mu, hmu, ((r₁, c₁), (r₂, c₂)), ⟨hpair, hcrit⟩, rfl⟩

/-- Certificate entry for one ambiguous triple. -/
abbrev TripleCert := (List Nat × (Nat × Nat) × (Nat × Nat)) × TopTree

def checkTripleCert (k : Nat) (entry : TripleCert) : Bool :=
  let (mu, c₁, c₂) := entry.1
  checkTopTree k (addCellToDiagram mu c₁.1) (addCellToDiagram mu c₂.1) c₁ c₂
    (diagramSize mu) mu [] 0 entry.2

/-- Master theorem: if `certs` covers `allAmbigTriples k (n' + 1)` and every entry passes
`checkTripleCert k`, then EVERY ambiguous triple at `(k, n' + 1)` is separated. -/
theorem all_triples_separated_of_certs {k n' : Nat} (hk : 1 ≤ k) (hkn : k ≤ n')
    (certs : List TripleCert)
    (hcov : certs.map Prod.fst = allAmbigTriples k (n' + 1))
    (hok : certs.all (checkTripleCert k) = true) :
    ∀ mu r₁ c₁ r₂ c₂ S,
      IsAmbiguousTriple k (n' + 1) mu r₁ c₁ r₂ c₂ →
      IsSYT n' S → shape S = mu →
      ¬ EqualMinorSets k (addCellToRow S r₁ (n' + 1)) (addCellToRow S r₂ (n' + 1)) := by
  have hord : ∀ mu r₁ c₁ r₂ c₂ S,
      r₁ < r₂ →
      IsAmbiguousTriple k (n' + 1) mu r₁ c₁ r₂ c₂ →
      IsSYT n' S → shape S = mu →
      ¬ EqualMinorSets k (addCellToRow S r₁ (n' + 1)) (addCellToRow S r₂ (n' + 1)) := by
    intro mu r₁ c₁ r₂ c₂ S hlt hamb hS hshS
    have hmem := mem_allAmbigTriples_of_isAmbiguousTriple hk (by omega) hlt hamb
    rw [← hcov, List.mem_map] at hmem
    rcases hmem with ⟨⟨key, tr⟩, hcert_mem, hkey⟩
    dsimp only at hkey; subst hkey
    have hchk := List.all_eq_true.mp hok _ hcert_mem
    exact triple_separated_of_topTree hk hamb.2.1 hamb.2.2.1 tr hchk S hS hshS
  intro mu r₁ c₁ r₂ c₂ S hamb hS hshS
  by_cases hlt : r₁ < r₂
  · exact hord mu r₁ c₁ r₂ c₂ S hlt hamb hS hshS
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
      exact hord mu r₂ c₂ r₁ c₁ S (by omega) hamb_sym hS hshS (fun U => (heqM U).symm)

end SytHookConjectureRefutation.MaxLean
