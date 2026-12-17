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
import SytHookConjectureRefutation.MaxLeanSYTWord -- build-order serialization (prevents runner OOM)

/-!
# Pure-Kernel Two-Row `LTrie` Engine and Exact Thresholds `N_2(2)`, `N_2(3)`, `N_2(4)`

Unconditionally proves in pure core Lean 4 (zero Mathlib, zero `sorry`, zero `native_decide`,
standard axioms `propext`, `Classical.choice`, `Quot.sound` only):
* `exists_ballot_of_twoRow`: completeness of the ballot-word encoding of `YT_2(n)`;
* `twoRow_injective_of_ltrie`: soundness of the bottom-up `LTrie` dynamic-programming engine
  computing exact `k`-minor sets as `Nat` bitmasks over all ballot words of length `n - k`;
* `twoRow_k2_threshold`: `∀ n ≥ 2, InjectiveTwoRowMinorSet 2 n ↔ 8 ≤ n` (`N_2(2) = 8`);
* `twoRow_k3_threshold`: `∀ n ≥ 2, InjectiveTwoRowMinorSet 3 n ↔ 11 ≤ n` (`N_2(3) = 11`);
* `twoRow_k4_threshold`: `∀ n ≥ 2, InjectiveTwoRowMinorSet 4 n ↔ 13 ≤ n` (`N_2(4) = 13`);
* `twoRow_threshold_of_base`: exact threshold reduction `N_2(k) = 3k` from `YT_2(3k)`.
-/

@[expose] public section

namespace SytHookConjectureRefutation.MaxLean

open SytHookConjectureRefutation

/-! ### 1. Completeness of the Ballot-Word Encoding of `YT_2(n)` -/

theorem ballotTop_append (m : Nat) (u v : List RowDir) :
    ballotTop m (u ++ v) = ballotTop m u ++ ballotTop (m + u.length) v := by
  induction u generalizing m with
  | nil => simp [ballotTop]
  | cons e es ihe =>
      cases e <;> simp only [List.cons_append, ballotTop, List.length_cons, ihe (m + 1),
        show m + 1 + es.length = m + (es.length + 1) by omega]

theorem ballotBot_append (m : Nat) (u v : List RowDir) :
    ballotBot m (u ++ v) = ballotBot m u ++ ballotBot (m + u.length) v := by
  induction u generalizing m with
  | nil => simp [ballotBot]
  | cons e es ihe =>
      cases e <;> simp only [List.cons_append, ballotBot, List.length_cons, ihe (m + 1),
        show m + 1 + es.length = m + (es.length + 1) by omega]

theorem ballotTableau_append_T (w : List RowDir) :
    ballotTableau (w ++ [RowDir.T]) = addCellToRow (ballotTableau w) 0 (w.length + 1) := by
  rw [ballotTableau_eq, ballotTableau_eq, ballotTop_append, ballotBot_append]
  simp only [ballotTop, ballotBot, List.append_nil, Nat.add_comm 1 w.length]
  cases ballotTop 1 w <;> cases ballotBot 1 w <;> simp [addCellToRow]

theorem ballotTableau_append_B (w : List RowDir) (ht : ballotTop 1 w ≠ []) :
    ballotTableau (w ++ [RowDir.B]) = addCellToRow (ballotTableau w) 1 (w.length + 1) := by
  rw [ballotTableau_eq, ballotTableau_eq, ballotTop_append, ballotBot_append]
  simp only [ballotTop, ballotBot, List.append_nil, Nat.add_comm 1 w.length]
  cases htop : ballotTop 1 w with
  | nil => exact absurd htop ht
  | cons a as => cases ballotBot 1 w <;> simp [addCellToRow]

theorem eq_nil_of_isSYT_zero {T : Tableau} (hT : IsSYT 0 T) : T = [] := by
  have htc := isSYT_totalCells hT
  cases T with
  | nil => rfl
  | cons row rest =>
      exfalso
      have hY := hT.1
      have hpos : 1 ≤ row.length := by
        cases rest with
        | nil => simpa [shape, IsYoungDiagram] using hY
        | cons r2 rs => simp only [shape, List.map_cons, IsYoungDiagram] at hY; exact hY.1
      simp only [totalCells, shape, List.map_cons, diagramSize] at htc
      omega

theorem shapeRowLen_ballot_zero (w : List RowDir) :
    shapeRowLen (shape (ballotTableau w)) 0 = countDir RowDir.T w := by
  rw [ballotTableau_eq, ← ballotTop_length 1 w]
  cases ballotTop 1 w <;> cases ballotBot 1 w <;> simp [shape, shapeRowLen]

theorem shapeRowLen_ballot_one (w : List RowDir) :
    shapeRowLen (shape (ballotTableau w)) 1 = countDir RowDir.B w := by
  rw [ballotTableau_eq, ← ballotBot_length 1 w]
  cases ballotTop 1 w <;> cases ballotBot 1 w <;> simp [shape, shapeRowLen]

theorem exists_ballot_of_twoRow : ∀ (n : Nat) (T : Tableau), IsTwoRowSYT n T →
    ∃ w : List RowDir, IsBallot w ∧ w.length = n ∧ T = ballotTableau w
  | 0, T, h => ⟨[], trivial, rfl, by rw [eq_nil_of_isSYT_zero h.1]; rfl⟩
  | n' + 1, T, h => by
      obtain ⟨r, c, hrc, _⟩ := h.1.2.2.1 (n' + 1) (by omega) (Nat.le_refl _)
      obtain ⟨hadd, hT⟩ := eq_addCellToRow_removeMax h.1 hrc
      obtain ⟨w, hb, hlen, hS⟩ := exists_ballot_of_twoRow n' _ (removeMax_twoRow h)
      have hr : r < 2 := by
        unfold entryAt at hrc
        cases hg : listGetOpt T r with
        | none => rw [hg] at hrc; cases hrc
        | some _ =>
            have : ¬ T.length ≤ r := fun hle => by
              rw [(listGetOpt_none_iff T r).mpr hle] at hg; cases hg
            have := h.2; omega
      rw [hS] at hT hadd
      have hsum := countDir_sum w
      have hbt := isBallot_bot_le_top hb
      by_cases hr0 : r = 0
      · subst hr0
        refine ⟨w ++ [RowDir.T], ?_, by simp [hlen], ?_⟩
        · exact (isBallotFrom_append_iff 0 0 w [RowDir.T]).mpr ⟨hb, trivial⟩
        · rw [ballotTableau_append_T, hlen]; exact hT
      · have hr1 : r = 1 := by omega
        subst hr1
        have hc1 := hadd.2.1
        have hc0 := hadd.2.2 0 rfl
        rw [shapeRowLen_ballot_one] at hc1
        rw [shapeRowLen_ballot_zero] at hc0
        have hlt : countDir RowDir.B w < countDir RowDir.T w := by omega
        have hne : ballotTop 1 w ≠ [] := by
          intro hnil
          have := ballotTop_length 1 w
          rw [hnil] at this; simp at this; omega
        refine ⟨w ++ [RowDir.B], ?_, by simp [hlen], ?_⟩
        · refine (isBallotFrom_append_iff 0 0 w [RowDir.B]).mpr ⟨hb, ?_⟩
          simp only [IsBallotFrom, Nat.zero_add]
          exact ⟨hlt, trivial⟩
        · rw [ballotTableau_append_B w hne, hlen]; exact hT

theorem isBallot_of_isWordKMinor {k : Nat} {w u : List RowDir} (hb : IsBallot w)
    (h : IsWordKMinor k w u) : IsBallot u := by
  induction h with
  | zero => exact hb
  | succ idx hidx _ ih => exact ih ((lemma7_two_row_deletion _ hb).2 idx hidx).1

theorem length_ballotDelete (w : List RowDir) (idx : Nat) (hidx : idx < w.length) :
    (ballotDelete w idx).length + 1 = w.length := by
  have her : ∀ (xs : List RowDir) (i : Nat), i < xs.length → (eraseAt xs i).length + 1 = xs.length := by
    intro xs; induction xs with
    | nil => intro _ h; simp at h
    | cons _ _ ih =>
        intro i hi; cases i with
        | zero => simp [eraseAt]
        | succ i' => simp only [eraseAt, List.length_cons]; have := ih i' (by simp at hi; omega); omega
  have hflip : ∀ t b (xs : List RowDir), (flipFirstNeg t b xs).length = xs.length := by
    intro t b xs; induction xs generalizing t b with
    | nil => rfl
    | cons d _ ih =>
        cases d with
        | T => simp [flipFirstNeg, ih]
        | B => simp only [flipFirstNeg]; split <;> simp [ih]
  unfold ballotDelete
  cases hg : listGetOpt w idx with
  | none => have := (listGetOpt_none_iff w idx).mp hg; omega
  | some d => cases d with
    | B => exact her w idx hidx
    | T => rw [hflip]; exact her w idx hidx

theorem length_of_isWordKMinor {k : Nat} {w u : List RowDir} (h : IsWordKMinor k w u) :
    u.length + k = w.length := by
  induction h with
  | zero => omega
  | succ idx hidx _ ih =>
      have := length_ballotDelete _ idx hidx
      omega

theorem wordMinor_iff_of_equalMinorSets {k : Nat} {w₁ w₂ : List RowDir}
    (hb1 : IsBallot w₁) (hb2 : IsBallot w₂)
    (heq : EqualMinorSets k (ballotTableau w₁) (ballotTableau w₂)) (u : List RowDir) :
    IsWordKMinor k w₁ u ↔ IsWordKMinor k w₂ u := by
  have dir : ∀ {a b : List RowDir}, IsBallot a → IsBallot b →
      (∀ U, IsKMinor k (ballotTableau a) U → IsKMinor k (ballotTableau b) U) →
      IsWordKMinor k a u → IsWordKMinor k b u := by
    intro a b ha hb' himp hu
    have hU := himp _ ((isKMinor_ballot_iff k a ha _).mpr ⟨u, hu, rfl⟩)
    obtain ⟨u', hu', hEq⟩ := (isKMinor_ballot_iff k b hb' _).mp hU
    have hbu := isBallot_of_isWordKMinor ha hu
    have hbu' := isBallot_of_isWordKMinor hb' hu'
    rw [ballotTableau_injective_of_isBallot hbu hbu' hEq]
    exact hu'
  exact ⟨dir hb1 hb2 (fun U => (heq U).mp), dir hb2 hb1 (fun U => (heq U).mpr)⟩

/-! ### 2. `LTrie` Data Structure, Bitmask DP, and Pure-Kernel Soundness -/

/-- Binary trie over ballot words of fixed length, storing a `Nat` bitmask at every leaf. -/
inductive LTrie where
  | empty
  | leaf (v : Nat)
  | node (t b : LTrie)

/-- Look up the bitmask of word `w` in `tr`. -/
def LTrie.get : List RowDir → LTrie → Nat
  | [], .leaf v => v
  | RowDir.T :: ws, .node lt _ => lt.get ws
  | RowDir.B :: ws, .node _ lb => lb.get ws
  | _, _ => 0

/-- Descend into the subtrie of `tr` indexed by prefix `p`. -/
def LTrie.sub : List RowDir → LTrie → LTrie
  | [], tr => tr
  | RowDir.T :: ps, .node lt _ => lt.sub ps
  | RowDir.B :: ps, .node _ lb => lb.sub ps
  | _, _ => .empty

/-- Fused lookup of `flipFirstNeg t b ws` in `tr` without allocating an intermediate list. -/
def LTrie.getFlip (t b : Nat) : List RowDir → LTrie → Nat
  | [], .leaf v => v
  | RowDir.T :: ws, .node lt _ => lt.getFlip (t + 1) b ws
  | RowDir.B :: ws, .node lt lb =>
      if b == t then lt.get ws else lb.getFlip t (b + 1) ws
  | _, _ => 0

/-- Single-pass bitwise OR of `prev.get (ballotDelete w i)` over all run-starts `i` of `w`,
descending `curTrie = prev.sub pref` alongside the prefix `pref`. -/
def unionOnTrie (curTrie : LTrie) (t b : Nat) (prevB : Bool) : List RowDir → Nat → Nat
  | [], acc => acc
  | RowDir.B :: ws, acc =>
      let acc' := if prevB then acc else acc ||| curTrie.get ws
      match curTrie with
      | .node _ lb => unionOnTrie lb t (b + 1) true ws acc'
      | _ => acc'
  | RowDir.T :: ws, acc =>
      let acc' := if !prevB then acc else acc ||| curTrie.getFlip t b ws
      match curTrie with
      | .node lt _ => unionOnTrie lt (t + 1) b false ws acc'
      | _ => acc'

/-- Build the base trie for all ballot words of length `rem` from state `(t, b)`,
assigning distinct single-bit masks `1 <<< idx`. -/
def buildBase : Nat → Nat → Nat → Nat → LTrie × Nat
  | 0, _, _, idx => (.leaf (1 <<< idx), idx + 1)
  | rem + 1, t, b, idx =>
      let (lt, idx1) := buildBase rem (t + 1) b idx
      if b < t then
        let (lb, idx2) := buildBase rem t (b + 1) idx1
        (.node lt lb, idx2)
      else (.node lt .empty, idx1)

/-- Build the next-layer trie of depth `rem` by uniting 1-deletions from `prev`. -/
def buildNext (prev : LTrie) : Nat → Nat → Nat → List RowDir → LTrie
  | 0, _, _, revW => .leaf (unionOnTrie prev 0 0 true revW.reverse 0)
  | rem + 1, t, b, revW =>
      let lt := buildNext prev rem (t + 1) b (RowDir.T :: revW)
      let lb := if b < t then buildNext prev rem t (b + 1) (RowDir.B :: revW) else .empty
      .node lt lb

/-- Iterate `buildNext` `k` times from base size `n₀` to reach size `n₀ + k`. -/
def buildLayer (n₀ : Nat) : Nat → LTrie
  | 0 => (buildBase n₀ 0 0 0).1
  | k + 1 => buildNext (buildLayer n₀ k) (n₀ + k + 1) 0 0 []

/-- Collect all leaf values of a trie into a list. -/
def collectTrie : LTrie → List Nat → List Nat
  | .empty, acc => acc
  | .leaf v, acc => v :: acc
  | .node lt lb, acc => collectTrie lt (collectTrie lb acc)

/-- Fuel-bounded merge of two sorted `Nat` lists (structurally recursive for fast kernel reduction). -/
def mergeNat : Nat → List Nat → List Nat → List Nat
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
      if x ≤ y then x :: mergeNat fuel xs (y :: ys) else y :: mergeNat fuel (x :: xs) ys

def sortPairs : List (List Nat) → List (List Nat)
  | [] => []
  | [x] => [x]
  | x :: y :: rest => mergeNat (x.length + y.length) x y :: sortPairs rest

def mergeSortAux : Nat → List (List Nat) → List Nat
  | 0, xs => xs.flatten
  | _ + 1, [] => []
  | _ + 1, [x] => x
  | fuel + 1, xs => mergeSortAux fuel (sortPairs xs)

def sortNats (xs : List Nat) : List Nat :=
  mergeSortAux 24 (xs.map (fun x => [x]))

/-- Check that a list of `Nat`s is strictly increasing (hence duplicate-free). -/
def strictlyInc : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x < y) && strictlyInc (y :: rest)

/-- Top-level pure-kernel injectivity check for `M_k` on `YT_2(n₀ + k)`. -/
def checkTwoRowInjective (n₀ k : Nat) : Bool :=
  strictlyInc (sortNats (collectTrie (buildLayer n₀ k) []))

/-! ### 3. Soundness Proofs for `LTrie`, `unionOnTrie`, `buildLayer`, and `sortNats` -/

theorem ltrie_sub_empty (p : List RowDir) : LTrie.empty.sub p = LTrie.empty := by
  cases p with
  | nil => rfl
  | cons d _ => cases d <;> rfl

theorem ltrie_sub_append (a b : List RowDir) (tr : LTrie) :
    tr.sub (a ++ b) = (tr.sub a).sub b := by
  induction a generalizing tr with
  | nil => rfl
  | cons x xs iha =>
      cases x <;> cases tr <;> simp [LTrie.sub, ltrie_sub_empty, iha]

theorem ltrie_sub_get (p u : List RowDir) (tr : LTrie) :
    (tr.sub p).get u = tr.get (p ++ u) := by
  induction p generalizing tr with
  | nil => rfl
  | cons d ps ih =>
      cases d <;> cases tr <;> simp [LTrie.sub, LTrie.get, ih]

theorem ltrie_getFlip_eq (t b : Nat) (ws : List RowDir) (tr : LTrie) :
    tr.getFlip t b ws = tr.get (flipFirstNeg t b ws) := by
  induction ws generalizing t b tr with
  | nil => cases tr <;> rfl
  | cons d ws' ih =>
      cases d with
      | T =>
          cases tr with
          | empty => rfl
          | leaf _ => rfl
          | node lt lb => simp only [LTrie.getFlip, flipFirstNeg, LTrie.get, ih]
      | B =>
          cases tr with
          | empty => simp only [LTrie.getFlip, flipFirstNeg]; split <;> rfl
          | leaf _ => simp only [LTrie.getFlip, flipFirstNeg]; split <;> rfl
          | node lt lb =>
              simp only [LTrie.getFlip, flipFirstNeg]
              by_cases h : b = t
              · simp [h, LTrie.get]
              · simp [h, LTrie.get, ih]

theorem flipFirstNeg_append_of_isBallot (t b : Nat) (pref suf : List RowDir)
    (hb : IsBallotFrom t b pref) :
    flipFirstNeg t b (pref ++ suf) =
      pref ++ flipFirstNeg (t + countDir RowDir.T pref) (b + countDir RowDir.B pref) suf := by
  induction pref generalizing t b with
  | nil => simp [countDir]
  | cons d ps ih =>
      cases d with
      | T =>
          simp only [List.cons_append, flipFirstNeg, countDir, ↓reduceIte,
            show RowDir.T ≠ RowDir.B by decide, Nat.zero_add]
          rw [ih (t + 1) b hb, show t + 1 + countDir RowDir.T ps = t + (1 + countDir RowDir.T ps) by omega]
      | B =>
          have hne : b ≠ t := by have := hb.1; omega
          simp only [List.cons_append, flipFirstNeg, hne, ↓reduceIte, countDir,
            show RowDir.B ≠ RowDir.T by decide, Nat.zero_add]
          rw [ih t (b + 1) hb.2, show b + 1 + countDir RowDir.B ps = b + (1 + countDir RowDir.B ps) by omega]

theorem eraseAt_adj_eq {α : Type} (pref suf : List α) (d : α) :
    eraseAt (pref ++ d :: d :: suf) (pref.length + 1) =
    eraseAt (pref ++ d :: d :: suf) pref.length := by
  induction pref with
  | nil => rfl
  | cons x ps ih =>
      simp only [List.cons_append, List.length_cons, eraseAt]
      exact congrArg (x :: ·) ih

theorem ballotDelete_adj_eq (pref suf : List RowDir) (d : RowDir) :
    ballotDelete (pref ++ d :: d :: suf) (pref.length + 1) =
    ballotDelete (pref ++ d :: d :: suf) pref.length := by
  have hg1 : listGetOpt (pref ++ d :: d :: suf) pref.length = some d := by
    simpa [listGetOpt] using listGetOpt_append_right pref (d :: d :: suf) 0
  have hg2 : listGetOpt (pref ++ d :: d :: suf) (pref.length + 1) = some d :=
    listGetOpt_append_right pref (d :: d :: suf) 1
  simp only [ballotDelete, hg1, hg2, eraseAt_adj_eq]

/-- Structural invariant: `tr` has exact ballot-tree shape of depth `d` from `(t, b)`. -/
def HasBallotShape : Nat → Nat → Nat → LTrie → Prop
  | 0, t, b, .leaf _ => b ≤ t
  | d + 1, t, b, .node lt lb =>
      HasBallotShape d (t + 1) b lt ∧
      (if b < t then HasBallotShape d t (b + 1) lb else lb = .empty)
  | _, _, _, _ => False

theorem buildBase_shape (d t b idx : Nat) (hle : b ≤ t) :
    HasBallotShape d t b (buildBase d t b idx).1 := by
  induction d generalizing t b idx with
  | zero => exact hle
  | succ d' ih =>
      simp only [buildBase]
      by_cases h : b < t
      · simp only [h, ↓reduceIte, HasBallotShape]
        exact ⟨ih (t + 1) b idx (by omega), ih t (b + 1) _ (by omega)⟩
      · simp only [h, ↓reduceIte, HasBallotShape]
        exact ⟨ih (t + 1) b idx (by omega), trivial⟩

theorem buildNext_shape (prev : LTrie) (d t b : Nat) (revW : List RowDir) (hle : b ≤ t) :
    HasBallotShape d t b (buildNext prev d t b revW) := by
  induction d generalizing t b revW with
  | zero => exact hle
  | succ d' ih =>
      simp only [buildNext, HasBallotShape]
      refine ⟨ih (t + 1) b _ (by omega), ?_⟩
      by_cases h : b < t
      · simp only [h, ↓reduceIte]; exact ih t (b + 1) _ (by omega)
      · simp [h]

theorem buildLayer_shape (n₀ k : Nat) :
    HasBallotShape (n₀ + k) 0 0 (buildLayer n₀ k) := by
  cases k with
  | zero => exact buildBase_shape n₀ 0 0 0 (Nat.le_refl 0)
  | succ k' => exact buildNext_shape _ (n₀ + k' + 1) 0 0 [] (Nat.le_refl 0)

theorem hasBallotShape_sub {d t b : Nat} {tr : LTrie} (hs : HasBallotShape d t b tr)
    (pref : List RowDir) (hb : IsBallotFrom t b pref) (hlen : pref.length ≤ d) :
    HasBallotShape (d - pref.length) (t + countDir RowDir.T pref) (b + countDir RowDir.B pref)
      (tr.sub pref) := by
  induction pref generalizing d t b tr with
  | nil => simpa [LTrie.sub, countDir] using hs
  | cons x ps ih =>
      cases d with
      | zero => simp at hlen
      | succ d' =>
          cases tr with
          | empty => exact False.elim hs
          | leaf _ => exact False.elim hs
          | node lt lb =>
              cases x with
              | T =>
                  have hsub := ih hs.1 hb (by simp at hlen; omega)
                  simp only [LTrie.sub, List.length_cons, countDir, ↓reduceIte,
                    show RowDir.T ≠ RowDir.B by decide, Nat.zero_add]
                  rw [show d' + 1 - (ps.length + 1) = d' - ps.length by omega,
                      show t + (1 + countDir RowDir.T ps) = t + 1 + countDir RowDir.T ps by omega]
                  exact hsub
              | B =>
                  have hlt : b < t := hb.1
                  have hlb : HasBallotShape d' t (b + 1) lb := by
                    have h2 := hs.2; simp only [hlt, ↓reduceIte] at h2; exact h2
                  have hsub := ih hlb hb.2 (by simp at hlen; omega)
                  simp only [LTrie.sub, List.length_cons, countDir, ↓reduceIte,
                    show RowDir.B ≠ RowDir.T by decide, Nat.zero_add]
                  rw [show d' + 1 - (ps.length + 1) = d' - ps.length by omega,
                      show b + (1 + countDir RowDir.B ps) = b + 1 + countDir RowDir.B ps by omega]
                  exact hsub

theorem buildNext_get (prev : LTrie) (d t b : Nat) (revW w : List RowDir)
    (hb : IsBallotFrom t b w) (hlen : w.length = d) :
    (buildNext prev d t b revW).get w =
      unionOnTrie prev 0 0 true (revW.reverse ++ w) 0 := by
  induction d generalizing t b revW w with
  | zero =>
      cases w with
      | nil => simp [buildNext, LTrie.get]
      | cons _ _ => simp at hlen
  | succ d' ih =>
      cases w with
      | nil => simp at hlen
      | cons x ws =>
          cases x with
          | T =>
              simp only [buildNext, LTrie.get]
              rw [ih (t + 1) b (RowDir.T :: revW) ws hb (by simp at hlen; omega)]
              simp [List.append_assoc]
          | B =>
              have hlt : b < t := hb.1
              simp only [buildNext, hlt, ↓reduceIte, LTrie.get]
              rw [ih t (b + 1) (RowDir.B :: revW) ws hb.2 (by simp at hlen; omega)]
              simp [List.append_assoc]

/-- Exact bit characterization of `unionOnTrie` over any suffix `suf` following a ballot prefix `pref`. -/
theorem testBit_unionOnTrie (prev : LTrie) (n' : Nat) (hsh : HasBallotShape n' 0 0 prev)
    (pref suf : List RowDir) (prevB : Bool) (acc : Nat) (bit : Nat)
    (hb : IsBallot (pref ++ suf))
    (hlen : pref.length + suf.length = n' + 1)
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
    (unionOnTrie (prev.sub pref) (countDir RowDir.T pref) (countDir RowDir.B pref) prevB suf acc).testBit bit = true ↔
    acc.testBit bit = true ∨
      ∃ j, j < suf.length ∧
        (prev.get (ballotDelete (pref ++ suf) (pref.length + j))).testBit bit = true := by
  induction suf generalizing pref prevB acc with
  | nil =>
      simp [unionOnTrie]
  | cons d ws ih =>
      have hbal_split := (isBallotFrom_append_iff 0 0 pref (d :: ws)).mp hb
      have hb_pref : IsBallot pref := hbal_split.1
      have hg : listGetOpt (pref ++ d :: ws) pref.length = some d := by
        simpa [listGetOpt] using listGetOpt_append_right pref (d :: ws) 0
      have her : eraseAt (pref ++ d :: ws) pref.length = pref ++ ws := by
        rw [eraseAt_append_right pref (d :: ws) pref.length (Nat.le_refl _), Nat.sub_self]; rfl
      -- Split cleanly on `d` at the top so no dependent `match d` motives arise
      cases d with
      | B =>
          have hcur_val : (prev.sub pref).get ws = prev.get (ballotDelete (pref ++ RowDir.B :: ws) pref.length) := by
            simp only [ballotDelete, hg, her]
            exact ltrie_sub_get pref ws prev
          let stepBit := if prevB then acc else acc ||| (prev.sub pref).get ws
          have hstep_iff : stepBit.testBit bit = true ↔
              acc.testBit bit = true ∨
                (prev.get (ballotDelete (pref ++ RowDir.B :: ws) pref.length)).testBit bit = true := by
            dsimp only [stepBit]
            cases hpb : prevB with
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, hcur_val]
            | true =>
                simp only [↓reduceIte]
                constructor
                · intro h; exact Or.inl h
                · rintro (h | h)
                  · exact h
                  · cases hrev : pref.reverse with
                    | nil =>
                        have hp0 : pref = [] := List.reverse_eq_nil_iff.mp hrev
                        subst hp0
                        have := hbal_split.2.1; simp [countDir] at this
                    | cons last rest =>
                        have hlastB : last = RowDir.B := by
                          rw [hrev] at hprevB; cases last with
                          | B => rfl | T => rw [hpb] at hprevB; cases hprevB
                        subst hlastB
                        have hps : pref = rest.reverse ++ [RowDir.B] := by
                          have := congrArg List.reverse hrev; simpa using this
                        rw [hrev] at hacc_prev
                        apply hacc_prev
                        have hadj := ballotDelete_adj_eq rest.reverse ws RowDir.B
                        have hlen_r : rest.reverse.length = pref.length - 1 := by
                          rw [hps]; simp
                        have hcat : rest.reverse ++ RowDir.B :: RowDir.B :: ws = pref ++ RowDir.B :: ws := by
                          rw [hps, List.append_assoc]; rfl
                        rw [hcat, hlen_r] at hadj
                        have hpos : 1 ≤ pref.length := by rw [hps]; simp
                        rw [show pref.length - 1 + 1 = pref.length by omega] at hadj
                        rwa [← hadj]
          cases ws with
          | nil =>
              have hunion_eq : unionOnTrie (prev.sub pref) (countDir RowDir.T pref) (countDir RowDir.B pref) prevB [RowDir.B] acc = stepBit := by
                cases hsub : prev.sub pref <;> simp [unionOnTrie, stepBit, hsub]
              rw [hunion_eq, hstep_iff]
              constructor
              · rintro (h | h)
                · exact Or.inl h
                · exact Or.inr ⟨0, by simp, by simpa using h⟩
              · rintro (h | ⟨j, hj, hdel⟩)
                · exact Or.inl h
                · have hj0 : j = 0 := by simp at hj; omega
                  subst hj0; exact Or.inr (by simpa using hdel)
          | cons d2 ws2 =>
              have hplen_lt : pref.length < n' := by simp at hlen; omega
              have hsub_sh := hasBallotShape_sub hsh pref hb_pref (by omega)
              have hdiff : n' - pref.length = (n' - pref.length - 1) + 1 := by omega
              rw [hdiff] at hsub_sh
              cases hsub_eq : prev.sub pref with
              | empty => rw [hsub_eq] at hsub_sh; exact False.elim hsub_sh
              | leaf _ => rw [hsub_eq] at hsub_sh; exact False.elim hsub_sh
              | node lt lb =>
                  have hsub_ext : prev.sub (pref ++ [RowDir.B]) = lb := by
                    rw [ltrie_sub_append, hsub_eq]; rfl
                  have hcat_ws : (pref ++ [RowDir.B]) ++ (d2 :: ws2) = pref ++ RowDir.B :: d2 :: ws2 := by
                    simp [List.append_assoc]
                  have hih_res := ih (pref ++ [RowDir.B]) true stepBit
                    (by rwa [hcat_ws]) (by simp at hlen ⊢; omega) (by simp)
                    (by
                      rw [List.reverse_append]; simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
                      intro hdel
                      rw [hcat_ws] at hdel
                      have hlen1 : (pref ++ [RowDir.B]).length - 1 = pref.length := by simp
                      rw [hlen1] at hdel
                      exact hstep_iff.mpr (Or.inr hdel))
                  rw [hsub_ext, hcat_ws] at hih_res
                  have hcntT : countDir RowDir.T (pref ++ [RowDir.B]) = countDir RowDir.T pref := by
                    rw [countDir_append]; simp [countDir]
                  have hcntB : countDir RowDir.B (pref ++ [RowDir.B]) = countDir RowDir.B pref + 1 := by
                    rw [countDir_append]; simp [countDir]
                  rw [hcntT, hcntB] at hih_res
                  have hunion_step : unionOnTrie (lt.node lb) (countDir RowDir.T pref) (countDir RowDir.B pref)
                      prevB (RowDir.B :: d2 :: ws2) acc =
                      unionOnTrie lb (countDir RowDir.T pref) (countDir RowDir.B pref + 1) true (d2 :: ws2) stepBit := by
                    simp [unionOnTrie, stepBit, hsub_eq]
                  rw [hunion_step, hih_res, hstep_iff]
                  constructor
                  · rintro ((ha | h0) | ⟨j, hj, hdel⟩)
                    · exact Or.inl ha
                    · exact Or.inr ⟨0, by simp, by simpa using h0⟩
                    · exact Or.inr ⟨j + 1, by simp at hj ⊢; omega,
                        by simpa [show pref.length + (j + 1) = pref.length + 1 + j by omega] using hdel⟩
                  · rintro (ha | ⟨j, hj, hdel⟩)
                    · exact Or.inl (Or.inl ha)
                    · cases j with
                      | zero => exact Or.inl (Or.inr (by simpa using hdel))
                      | succ j' =>
                          exact Or.inr ⟨j', by simp at hj ⊢; omega,
                            by simpa [show pref.length + 1 + j' = pref.length + (j' + 1) by omega] using hdel⟩
      | T =>
          have hcur_val : (prev.sub pref).getFlip (countDir RowDir.T pref) (countDir RowDir.B pref) ws =
              prev.get (ballotDelete (pref ++ RowDir.T :: ws) pref.length) := by
            simp only [ballotDelete, hg, her]
            rw [show flipFirstNeg 0 0 (pref ++ ws) = pref ++ flipFirstNeg (countDir RowDir.T pref) (countDir RowDir.B pref) ws by
              simpa using flipFirstNeg_append_of_isBallot 0 0 pref ws hb_pref]
            rw [ltrie_getFlip_eq, ltrie_sub_get]
          let stepBit := if !prevB then acc else acc ||| (prev.sub pref).getFlip (countDir RowDir.T pref) (countDir RowDir.B pref) ws
          have hstep_iff : stepBit.testBit bit = true ↔
              acc.testBit bit = true ∨
                (prev.get (ballotDelete (pref ++ RowDir.T :: ws) pref.length)).testBit bit = true := by
            dsimp only [stepBit]
            cases hpb : prevB with
            | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, hcur_val]
            | false =>
                simp only [Bool.not_false, ↓reduceIte]
                constructor
                · intro h; exact Or.inl h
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
                        rw [hrev] at hacc_prev
                        apply hacc_prev
                        have hadj := ballotDelete_adj_eq rest.reverse ws RowDir.T
                        have hlen_r : rest.reverse.length = pref.length - 1 := by
                          rw [hps]; simp
                        have hcat : rest.reverse ++ RowDir.T :: RowDir.T :: ws = pref ++ RowDir.T :: ws := by
                          rw [hps, List.append_assoc]; rfl
                        rw [hcat, hlen_r] at hadj
                        have hpos : 1 ≤ pref.length := by rw [hps]; simp
                        rw [show pref.length - 1 + 1 = pref.length by omega] at hadj
                        rwa [← hadj]
          cases ws with
          | nil =>
              have hunion_eq : unionOnTrie (prev.sub pref) (countDir RowDir.T pref) (countDir RowDir.B pref) prevB [RowDir.T] acc = stepBit := by
                cases hsub : prev.sub pref <;> simp [unionOnTrie, stepBit, hsub]
              rw [hunion_eq, hstep_iff]
              constructor
              · rintro (h | h)
                · exact Or.inl h
                · exact Or.inr ⟨0, by simp, by simpa using h⟩
              · rintro (h | ⟨j, hj, hdel⟩)
                · exact Or.inl h
                · have hj0 : j = 0 := by simp at hj; omega
                  subst hj0; exact Or.inr (by simpa using hdel)
          | cons d2 ws2 =>
              have hplen_lt : pref.length < n' := by simp at hlen; omega
              have hsub_sh := hasBallotShape_sub hsh pref hb_pref (by omega)
              have hdiff : n' - pref.length = (n' - pref.length - 1) + 1 := by omega
              rw [hdiff] at hsub_sh
              cases hsub_eq : prev.sub pref with
              | empty => rw [hsub_eq] at hsub_sh; exact False.elim hsub_sh
              | leaf _ => rw [hsub_eq] at hsub_sh; exact False.elim hsub_sh
              | node lt lb =>
                  have hsub_ext : prev.sub (pref ++ [RowDir.T]) = lt := by
                    rw [ltrie_sub_append, hsub_eq]; rfl
                  have hcat_ws : (pref ++ [RowDir.T]) ++ (d2 :: ws2) = pref ++ RowDir.T :: d2 :: ws2 := by
                    simp [List.append_assoc]
                  have hih_res := ih (pref ++ [RowDir.T]) false stepBit
                    (by rwa [hcat_ws]) (by simp at hlen ⊢; omega) (by simp)
                    (by
                      rw [List.reverse_append]; simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
                      intro hdel
                      rw [hcat_ws] at hdel
                      have hlen1 : (pref ++ [RowDir.T]).length - 1 = pref.length := by simp
                      rw [hlen1] at hdel
                      exact hstep_iff.mpr (Or.inr hdel))
                  rw [hsub_ext, hcat_ws] at hih_res
                  have hcntT : countDir RowDir.T (pref ++ [RowDir.T]) = countDir RowDir.T pref + 1 := by
                    rw [countDir_append]; simp [countDir]
                  have hcntB : countDir RowDir.B (pref ++ [RowDir.T]) = countDir RowDir.B pref := by
                    rw [countDir_append]; simp [countDir]
                  rw [hcntT, hcntB] at hih_res
                  have hunion_step : unionOnTrie (lt.node lb) (countDir RowDir.T pref) (countDir RowDir.B pref)
                      prevB (RowDir.T :: d2 :: ws2) acc =
                      unionOnTrie lt (countDir RowDir.T pref + 1) (countDir RowDir.B pref) false (d2 :: ws2) stepBit := by
                    simp [unionOnTrie, stepBit, hsub_eq]
                  rw [hunion_step, hih_res, hstep_iff]
                  constructor
                  · rintro ((ha | h0) | ⟨j, hj, hdel⟩)
                    · exact Or.inl ha
                    · exact Or.inr ⟨0, by simp, by simpa using h0⟩
                    · exact Or.inr ⟨j + 1, by simp at hj ⊢; omega,
                        by simpa [show pref.length + (j + 1) = pref.length + 1 + j by omega] using hdel⟩
                  · rintro (ha | ⟨j, hj, hdel⟩)
                    · exact Or.inl (Or.inl ha)
                    · cases j with
                      | zero => exact Or.inl (Or.inr (by simpa using hdel))
                      | succ j' =>
                          exact Or.inr ⟨j', by simp at hj ⊢; omega,
                            by simpa [show pref.length + 1 + j' = pref.length + (j' + 1) by omega] using hdel⟩

/-- Exact characterization of bits set in `buildBase d t b idx`: each ballot word gets a unique
index in `[idx, (buildBase d t b idx).2)`. -/
theorem buildBase_spec (d t b idx : Nat) (hle : b ≤ t) :
    idx ≤ (buildBase d t b idx).2 ∧
    (∀ w, IsBallotFrom t b w → w.length = d →
      ∃ j, idx ≤ j ∧ j < (buildBase d t b idx).2 ∧ (buildBase d t b idx).1.get w = 1 <<< j) ∧
    (∀ w₁ w₂, IsBallotFrom t b w₁ → IsBallotFrom t b w₂ → w₁.length = d → w₂.length = d →
      (buildBase d t b idx).1.get w₁ = (buildBase d t b idx).1.get w₂ → w₁ = w₂) ∧
    (∀ j, idx ≤ j → j < (buildBase d t b idx).2 →
      ∃ u, IsBallotFrom t b u ∧ u.length = d ∧ (buildBase d t b idx).1.get u = 1 <<< j) := by
  induction d generalizing t b idx with
  | zero =>
      refine ⟨by simp [buildBase], ?_, ?_, ?_⟩
      · intro w _ hl; cases w with
        | nil => exact ⟨idx, Nat.le_refl _, by simp [buildBase], rfl⟩
        | cons _ _ => simp at hl
      · intro w₁ w₂ _ _ h1 h2 _; cases w₁ <;> cases w₂ <;> simp at h1 h2 ⊢
      · intro j hlo hhi; simp [buildBase] at hhi
        exact ⟨[], trivial, rfl, by simp [buildBase, LTrie.get, show j = idx by omega]⟩
  | succ d' ih =>
      simp only [buildBase]
      have ihT := ih (t + 1) b idx (by omega)
      by_cases hlt : b < t
      · simp only [hlt, ↓reduceIte]
        have ihB := ih t (b + 1) (buildBase d' (t + 1) b idx).2 (by omega)
        refine ⟨Nat.le_trans ihT.1 ihB.1, ?_, ?_, ?_⟩
        · intro w hb hl
          cases w with
          | nil => simp at hl
          | cons x ws =>
              cases x with
              | T =>
                  rcases ihT.2.1 ws hb (by simp at hl; omega) with ⟨j, hj1, hj2, hget⟩
                  exact ⟨j, hj1, Nat.lt_of_lt_of_le hj2 ihB.1, by simpa [LTrie.get] using hget⟩
              | B =>
                  rcases ihB.2.1 ws hb.2 (by simp at hl; omega) with ⟨j, hj1, hj2, hget⟩
                  exact ⟨j, Nat.le_trans ihT.1 hj1, hj2, by simpa [LTrie.get] using hget⟩
        · intro w₁ w₂ hb1 hb2 hl1 hl2 hget
          cases w₁ with | nil => simp at hl1 | cons x₁ ws₁ =>
          cases w₂ with | nil => simp at hl2 | cons x₂ ws₂ =>
          cases x₁ <;> cases x₂
          · exact congrArg (RowDir.T :: ·) (ihT.2.2.1 ws₁ ws₂ hb1 hb2 (by simp at hl1; omega) (by simp at hl2; omega) hget)
          · exfalso
            rcases ihT.2.1 ws₁ hb1 (by simp at hl1; omega) with ⟨j1, _, hj1hi, hg1⟩
            rcases ihB.2.1 ws₂ hb2.2 (by simp at hl2; omega) with ⟨j2, hj2lo, _, hg2⟩
            simp only [LTrie.get] at hget
            rw [hg1, hg2] at hget
            have htb := congrArg (fun x => x.testBit j1) hget
            simp [Nat.testBit_shiftLeft, show ¬ (j1 ≥ j2) by omega] at htb
          · exfalso
            rcases ihB.2.1 ws₁ hb1.2 (by simp at hl1; omega) with ⟨j1, hj1lo, _, hg1⟩
            rcases ihT.2.1 ws₂ hb2 (by simp at hl2; omega) with ⟨j2, _, hj2hi, hg2⟩
            simp only [LTrie.get] at hget
            rw [hg1, hg2] at hget
            have htb := congrArg (fun x => x.testBit j2) hget
            simp [Nat.testBit_shiftLeft, show ¬ (j2 ≥ j1) by omega] at htb
          · exact congrArg (RowDir.B :: ·) (ihB.2.2.1 ws₁ ws₂ hb1.2 hb2.2 (by simp at hl1; omega) (by simp at hl2; omega) hget)
        · intro j hlo hhi
          by_cases hj : j < (buildBase d' (t + 1) b idx).2
          · rcases ihT.2.2.2 j hlo hj with ⟨u, hbu, hlu, hgu⟩
            exact ⟨RowDir.T :: u, hbu, by simp [hlu], by simpa [LTrie.get] using hgu⟩
          · rcases ihB.2.2.2 j (by omega) hhi with ⟨u, hbu, hlu, hgu⟩
            exact ⟨RowDir.B :: u, ⟨hlt, hbu⟩, by simp [hlu], by simpa [LTrie.get] using hgu⟩
      · simp only [hlt, ↓reduceIte]
        refine ⟨ihT.1, ?_, ?_, ?_⟩
        · intro w hb hl
          cases w with | nil => simp at hl | cons x ws =>
          cases x with
          | T => exact ihT.2.1 ws hb (by simp at hl; omega)
          | B => exact absurd hb.1 hlt
        · intro w₁ w₂ hb1 hb2 hl1 hl2 hget
          cases w₁ with | nil => simp at hl1 | cons x₁ ws₁ =>
          cases w₂ with | nil => simp at hl2 | cons x₂ ws₂ =>
          cases x₁ <;> cases x₂
          · exact congrArg (RowDir.T :: ·) (ihT.2.2.1 ws₁ ws₂ hb1 hb2 (by simp at hl1; omega) (by simp at hl2; omega) hget)
          · exact absurd hb2.1 hlt
          · exact absurd hb1.1 hlt
          · exact absurd hb1.1 hlt
        · intro j hlo hhi
          rcases ihT.2.2.2 j hlo hhi with ⟨u, hbu, hlu, hgu⟩
          exact ⟨RowDir.T :: u, hbu, by simp [hlu], by simpa [LTrie.get] using hgu⟩

/-- Core bitmask specification of `buildLayer n₀ k`: for every ballot word `w` of length `n₀ + k`
and every bit index `j`, bit `j` of `(buildLayer n₀ k).get w` is `1` iff `j` encodes a ballot word
`u` of length `n₀` with `IsWordKMinor k w u`. -/
theorem buildLayer_testBit_iff (n₀ k : Nat) :
    ∀ (w : List RowDir) (j : Nat), IsBallot w → w.length = n₀ + k →
      (((buildLayer n₀ k).get w).testBit j = true ↔
       ∃ u, IsBallot u ∧ u.length = n₀ ∧ (buildBase n₀ 0 0 0).1.get u = 1 <<< j ∧
         IsWordKMinor k w u) := by
  induction k with
  | zero =>
      intro w j hb hlen
      have hspec := buildBase_spec n₀ 0 0 0 (Nat.le_refl 0)
      rcases hspec.2.1 w hb hlen with ⟨jw, _, hjw_hi, hgw⟩
      simp only [buildLayer, hgw, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hge, h1⟩
        have hj_eq : j = jw := by
          by_cases h0 : j - jw = 0
          · omega
          · have hlt1 : 1 < 2 ^ (j - jw) := by
              have : 1 ≤ j - jw := by omega
              calc 1 < 2 ^ 1 := by omega
                _ ≤ 2 ^ (j - jw) := Nat.pow_le_pow_right (by omega) this
            rw [Nat.testBit_lt_two_pow hlt1] at h1; cases h1
        subst hj_eq
        exact ⟨w, hb, hlen, hgw, IsWordKMinor.zero w⟩
      · rintro ⟨u, hbu, hlu, hgu, hkm⟩
        cases hkm
        rw [hgw] at hgu
        have htb := congrArg (fun x => x.testBit j) hgu
        simp only [Nat.testBit_shiftLeft, Nat.le_refl, decide_true, Nat.sub_self,
          Nat.testBit_one_zero, Bool.and_self, Bool.and_eq_true, decide_eq_true_eq] at htb
        exact htb
  | succ k' ih =>
      intro w j hb hlen
      simp only [buildLayer]
      rw [buildNext_get _ (n₀ + k' + 1) 0 0 [] w hb (by omega)]
      simp only [List.reverse_nil, List.nil_append]
      have hsh := buildLayer_shape n₀ k'
      have hu := testBit_unionOnTrie (buildLayer n₀ k') (n₀ + k') hsh [] w true 0 j hb (by simp; omega) rfl trivial
      simp only [LTrie.sub, countDir, List.length_nil, Nat.zero_add, List.nil_append, Nat.zero_testBit,
        Bool.false_eq_true, false_or] at hu
      rw [hu]
      constructor
      · rintro ⟨i, hi, hbit⟩
        have hd_bal := ((lemma7_two_row_deletion w hb).2 i hi).1
        have hd_len : (ballotDelete w i).length = n₀ + k' := by
          have := length_ballotDelete w i hi; omega
        rcases (ih (ballotDelete w i) j hd_bal hd_len).mp hbit with ⟨u, hbu, hlu, hgu, hkm⟩
        exact ⟨u, hbu, hlu, hgu, IsWordKMinor.succ i hi hkm⟩
      · rintro ⟨u, hbu, hlu, hgu, hkm⟩
        cases hkm with
        | succ i hi hrest =>
            have hd_bal := ((lemma7_two_row_deletion w hb).2 i hi).1
            have hd_len : (ballotDelete w i).length = n₀ + k' := by
              have := length_ballotDelete w i hi; omega
            exact ⟨i, hi, (ih (ballotDelete w i) j hd_bal hd_len).mpr ⟨u, hbu, hlu, hgu, hrest⟩⟩

theorem buildLayer_get_eq_of_equalMinorSets {n₀ k : Nat} {w₁ w₂ : List RowDir}
    (hb1 : IsBallot w₁) (hb2 : IsBallot w₂)
    (hl1 : w₁.length = n₀ + k) (hl2 : w₂.length = n₀ + k)
    (heq : EqualMinorSets k (ballotTableau w₁) (ballotTableau w₂)) :
    (buildLayer n₀ k).get w₁ = (buildLayer n₀ k).get w₂ := by
  have hw := wordMinor_iff_of_equalMinorSets hb1 hb2 heq
  apply Nat.eq_of_testBit_eq
  intro j
  have h1 := buildLayer_testBit_iff n₀ k w₁ j hb1 hl1
  have h2 := buildLayer_testBit_iff n₀ k w₂ j hb2 hl2
  cases hb1j : ((buildLayer n₀ k).get w₁).testBit j <;>
  cases hb2j : ((buildLayer n₀ k).get w₂).testBit j
  · rfl
  · rcases h2.mp hb2j with ⟨u, hbu, hlu, hgu, hkm⟩
    have := h1.mpr ⟨u, hbu, hlu, hgu, (hw u).mpr hkm⟩
    rw [hb1j] at this; cases this
  · rcases h1.mp hb1j with ⟨u, hbu, hlu, hgu, hkm⟩
    have := h2.mpr ⟨u, hbu, hlu, hgu, (hw u).mp hkm⟩
    rw [hb2j] at this; cases this
  · rfl

/-! ### 4. Duplicate-Free Certification via `collectTrie` and `sortNats` -/

theorem collectTrie_eq_append (tr : LTrie) (acc : List Nat) :
    collectTrie tr acc = collectTrie tr [] ++ acc := by
  induction tr generalizing acc with
  | empty => rfl
  | leaf v => rfl
  | node lt lb ih1 ih2 =>
      simp only [collectTrie]
      rw [ih1, ih2, ih1 (collectTrie lb []), List.append_assoc]

theorem count_ge_one_of_mem_trie {d t b : Nat} {tr : LTrie} (hs : HasBallotShape d t b tr)
    {w : List RowDir} (hb : IsBallotFrom t b w) (hl : w.length = d) :
    1 ≤ (collectTrie tr []).count (tr.get w) := by
  induction d generalizing t b tr w with
  | zero =>
      cases tr with
      | empty => exact False.elim hs
      | node _ _ => exact False.elim hs
      | leaf v =>
          cases w with
          | nil => simp [collectTrie, LTrie.get]
          | cons _ _ => simp at hl
  | succ d' ih =>
      cases tr with
      | empty => exact False.elim hs
      | leaf _ => exact False.elim hs
      | node lt lb =>
          cases w with
          | nil => simp at hl
          | cons x ws =>
              simp only [collectTrie]
              rw [collectTrie_eq_append lt (collectTrie lb []), List.count_append]
              cases x with
              | T =>
                  have := ih hs.1 hb (by simp at hl; omega)
                  simp only [LTrie.get]; omega
              | B =>
                  have hlt : b < t := hb.1
                  have hlb : HasBallotShape d' t (b + 1) lb := by
                    have h2 := hs.2; simp only [hlt, ↓reduceIte] at h2; exact h2
                  have := ih hlb hb.2 (by simp at hl; omega)
                  simp only [LTrie.get]; omega

theorem count_ge_two_of_distinct_equal {d t b : Nat} {tr : LTrie} (hs : HasBallotShape d t b tr)
    {w₁ w₂ : List RowDir} (hb1 : IsBallotFrom t b w₁) (hb2 : IsBallotFrom t b w₂)
    (hl1 : w₁.length = d) (hl2 : w₂.length = d)
    (hne : w₁ ≠ w₂) (hget : tr.get w₁ = tr.get w₂) :
    2 ≤ (collectTrie tr []).count (tr.get w₁) := by
  induction d generalizing t b tr w₁ w₂ with
  | zero =>
      cases w₁ <;> cases w₂ <;> simp at hl1 hl2 hne
  | succ d' ih =>
      cases tr with
      | empty => exact False.elim hs
      | leaf _ => exact False.elim hs
      | node lt lb =>
          cases w₁ with | nil => simp at hl1 | cons x₁ ws₁ =>
          cases w₂ with | nil => simp at hl2 | cons x₂ ws₂ =>
          simp only [collectTrie]
          rw [collectTrie_eq_append lt (collectTrie lb []), List.count_append]
          cases x₁ <;> cases x₂
          · have hne' : ws₁ ≠ ws₂ := fun h => hne (congrArg (RowDir.T :: ·) h)
            have := ih hs.1 hb1 hb2 (by simp at hl1; omega) (by simp at hl2; omega) hne' hget
            simp only [LTrie.get]; omega
          · have hlt : b < t := hb2.1
            have hlb : HasBallotShape d' t (b + 1) lb := by
              have h2 := hs.2; simp only [hlt, ↓reduceIte] at h2; exact h2
            have c1 := count_ge_one_of_mem_trie hs.1 hb1 (by simp at hl1; omega)
            have c2 := count_ge_one_of_mem_trie hlb hb2.2 (by simp at hl2; omega)
            simp only [LTrie.get] at hget ⊢
            rw [← hget] at c2; omega
          · have hlt : b < t := hb1.1
            have hlb : HasBallotShape d' t (b + 1) lb := by
              have h2 := hs.2; simp only [hlt, ↓reduceIte] at h2; exact h2
            have c1 := count_ge_one_of_mem_trie hlb hb1.2 (by simp at hl1; omega)
            have c2 := count_ge_one_of_mem_trie hs.1 hb2 (by simp at hl2; omega)
            simp only [LTrie.get] at hget ⊢
            rw [← hget] at c2; omega
          · have hlt : b < t := hb1.1
            have hlb : HasBallotShape d' t (b + 1) lb := by
              have h2 := hs.2; simp only [hlt, ↓reduceIte] at h2; exact h2
            have hne' : ws₁ ≠ ws₂ := fun h => hne (congrArg (RowDir.B :: ·) h)
            have := ih hlb hb1.2 hb2.2 (by simp at hl1; omega) (by simp at hl2; omega) hne' hget
            simp only [LTrie.get]; omega

theorem count_mergeNat (fuel : Nat) (xs ys : List Nat) (v : Nat) :
    (mergeNat fuel xs ys).count v = xs.count v + ys.count v := by
  induction fuel generalizing xs ys with
  | zero => simp [mergeNat, List.count_append]
  | succ f ih =>
      cases xs with
      | nil => simp [mergeNat]
      | cons x xs' =>
          cases ys with
          | nil => simp [mergeNat]
          | cons y ys' =>
              simp only [mergeNat]
              split
              · simp only [List.count_cons, ih]; omega
              · simp only [List.count_cons, ih]; omega

theorem count_flatten_sortPairs (xss : List (List Nat)) (v : Nat) :
    (sortPairs xss).flatten.count v = xss.flatten.count v := by
  match xss with
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest =>
      simp only [sortPairs, List.flatten_cons, List.count_append, count_mergeNat]
      have ih := count_flatten_sortPairs rest v
      omega

theorem count_mergeSortAux (fuel : Nat) (xss : List (List Nat)) (v : Nat) :
    (mergeSortAux fuel xss).count v = xss.flatten.count v := by
  induction fuel generalizing xss with
  | zero => rfl
  | succ f ih =>
      cases xss with
      | nil => rfl
      | cons x rest =>
          cases rest with
          | nil => simp [mergeSortAux]
          | cons y rest' =>
              simp only [mergeSortAux]
              rw [ih, count_flatten_sortPairs]

theorem count_sortNats (xs : List Nat) (v : Nat) :
    (sortNats xs).count v = xs.count v := by
  unfold sortNats
  rw [count_mergeSortAux]
  have hflat : ∀ (l : List Nat), (l.map (fun x => [x])).flatten = l := by
    intro l; induction l with | nil => rfl | cons a as ih => simp [ih]
  rw [hflat]

theorem strictlyInc_head_lt_all {x : Nat} {xs : List Nat} (h : strictlyInc (x :: xs) = true) :
    ∀ y ∈ xs, x < y := by
  induction xs generalizing x with
  | nil => intro _ hm; simp at hm
  | cons y ys ih =>
      simp only [strictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact h.1
      · exact Nat.lt_trans h.1 (ih h.2 z hmem)

theorem count_le_one_of_strictlyInc {xs : List Nat} (h : strictlyInc xs = true) (v : Nat) :
    xs.count v ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      have hrest : strictlyInc rest = true := by
        cases rest with
        | nil => rfl
        | cons _ _ => simp only [strictlyInc, Bool.and_eq_true] at h; exact h.2
      simp only [List.count_cons]
      by_cases hv : x = v
      · subst hv
        have hnot : x ∉ rest := fun hm => Nat.lt_irrefl x (strictlyInc_head_lt_all h x hm)
        rw [List.count_eq_zero.mpr hnot]; simp
      · have hbeq : (x == v) = false := by simp [hv]
        rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih hrest

/-- Master pure-kernel certification theorem: `checkTwoRowInjective n₀ k = true` implies
`InjectiveTwoRowMinorSet k (n₀ + k)`. -/
theorem twoRow_injective_of_ltrie (n₀ k : Nat) (h : checkTwoRowInjective n₀ k = true) :
    InjectiveTwoRowMinorSet k (n₀ + k) := by
  intro T₁ T₂ hT1 hT2 heq
  obtain ⟨w₁, hb1, hl1, rfl⟩ := exists_ballot_of_twoRow (n₀ + k) T₁ hT1
  obtain ⟨w₂, hb2, hl2, rfl⟩ := exists_ballot_of_twoRow (n₀ + k) T₂ hT2
  by_cases hweq : w₁ = w₂
  · exact congrArg ballotTableau hweq
  · exfalso
    have hget := buildLayer_get_eq_of_equalMinorSets hb1 hb2 hl1 hl2 heq
    have hge2 := count_ge_two_of_distinct_equal (buildLayer_shape n₀ k) hb1 hb2 hl1 hl2 hweq hget
    have hle1 := count_le_one_of_strictlyInc h ((buildLayer n₀ k).get w₁)
    rw [count_sortNats] at hle1
    omega

/-! ### 5. Exact Threshold Reductions and Proved Bases `N_2(2) = 8`, `N_2(3) = 11`, `N_2(4) = 13` -/

theorem prefixTableau_length_le (n : Nat) (T : Tableau) :
    (prefixTableau n T).length ≤ T.length := by
  unfold prefixTableau
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

/-- Atomic threshold reduction for `N_2(k) = 3k` from the single base `InjectiveTwoRowMinorSet k (3 * k)`. -/
theorem twoRow_threshold_of_base (k : Nat) (hk : 2 ≤ k)
    (hbase : InjectiveTwoRowMinorSet k (3 * k)) (n : Nat) (hn : 2 ≤ n) :
    InjectiveTwoRowMinorSet k n ↔ 3 * k ≤ n := by
  constructor
  · intro hinj
    by_cases h : 3 * k ≤ n
    · exact h
    · exact False.elim (theorem8ab_two_row_propagation.2 k n hk hn (by omega) hinj)
  · exact theorem8ab_two_row_propagation.1 k (3 * k) hk (by omega) hbase n

def k2N7A : List RowDir :=
  [RowDir.T, RowDir.T, RowDir.B, RowDir.B, RowDir.T, RowDir.B, RowDir.T]

def k2N7B : List RowDir :=
  [RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T, RowDir.B, RowDir.T]

theorem k2N7_same :
    sameWordSet (ballotWordMinors 2 k2N7A) (ballotWordMinors 2 k2N7B) = true := by
  decide +kernel

theorem not_inj_twoRow_of_wordPair (k : Nat) (w₁ w₂ : List RowDir)
    (hb1 : isBallotFromBool 0 0 w₁ = true) (hb2 : isBallotFromBool 0 0 w₂ = true)
    (hlen : w₁.length = w₂.length) (hne : w₁ ≠ w₂)
    (hsame : sameWordSet (ballotWordMinors k w₁) (ballotWordMinors k w₂) = true) :
    ¬ InjectiveTwoRowMinorSet k w₁.length := by
  have hB1 := isBallotFrom_of_bool 0 0 w₁ hb1
  have hB2 := isBallotFrom_of_bool 0 0 w₂ hb2
  have h1 := ballotTableau_isTwoRowSYT w₁ hB1
  have h2 := ballotTableau_isTwoRowSYT w₂ hB2
  rw [← hlen] at h2
  intro hinj
  exact hne (ballotTableau_injective_of_isBallot hB1 hB2
    (hinj _ _ h1 h2 (equalMinorSets_of_sameWordSet k w₁ w₂ hB1 hB2 hsame)))

theorem twoRow_k2_not_inj_6 : ¬ InjectiveTwoRowMinorSet 2 6 :=
  not_inj_twoRow_of_wordPair 2 twoRowN6A twoRowN6B (by decide) (by decide) (by decide)
    (by decide) twoRowN6_same

theorem twoRow_k2_not_inj_7 : ¬ InjectiveTwoRowMinorSet 2 7 :=
  not_inj_twoRow_of_wordPair 2 k2N7A k2N7B (by decide) (by decide) (by decide)
    (by decide) k2N7_same

theorem checkTwoRow_k2_n8 : checkTwoRowInjective 6 2 = true := by decide +kernel
theorem checkTwoRow_k3_n11 : checkTwoRowInjective 8 3 = true := by decide +kernel
theorem checkTwoRow_k4_n13 : checkTwoRowInjective 9 4 = true := by decide +kernel

/-- Exact two-row injectivity base `M_2` on `YT_2(8)` (70 ballot words, pure kernel). -/
theorem twoRow_k2_injective_8 : InjectiveTwoRowMinorSet 2 8 :=
  twoRow_injective_of_ltrie 6 2 checkTwoRow_k2_n8

/-- Exact two-row injectivity base `M_3` on `YT_2(11)` (462 ballot words, pure kernel). -/
theorem twoRow_k3_injective_11 : InjectiveTwoRowMinorSet 3 11 :=
  twoRow_injective_of_ltrie 8 3 checkTwoRow_k3_n11

/-- Exact two-row injectivity base `M_4` on `YT_2(13)` (1,716 ballot words, pure kernel). -/
theorem twoRow_k4_injective_13 : InjectiveTwoRowMinorSet 4 13 :=
  twoRow_injective_of_ltrie 9 4 checkTwoRow_k4_n13

/-- Exact two-row threshold `N_2(2) = 8` (pure kernel, unconditional). -/
theorem twoRow_k2_threshold (n : Nat) (hn : 2 ≤ n) :
    InjectiveTwoRowMinorSet 2 n ↔ 8 ≤ n := by
  constructor
  · intro hinj
    by_cases h : 8 ≤ n
    · exact h
    · by_cases h5 : n ≤ 5
      · exact False.elim (theorem8ab_two_row_propagation.2 2 n (by omega) hn (by omega) hinj)
      · by_cases h6 : n = 6
        · subst h6; exact False.elim (twoRow_k2_not_inj_6 hinj)
        · have h7 : n = 7 := by omega
          subst h7; exact False.elim (twoRow_k2_not_inj_7 hinj)
  · exact theorem8ab_two_row_propagation.1 2 8 (by omega) (by omega) twoRow_k2_injective_8 n

/-- Exact two-row threshold `N_2(3) = 11` (pure kernel, unconditional). -/
theorem twoRow_k3_threshold (n : Nat) (hn : 2 ≤ n) :
    InjectiveTwoRowMinorSet 3 n ↔ 11 ≤ n := by
  constructor
  · intro hinj
    by_cases h : 11 ≤ n
    · exact h
    · by_cases h8 : n ≤ 8
      · exact False.elim (theorem8ab_two_row_propagation.2 3 n (by omega) hn (by omega) hinj)
      · obtain ⟨hA, hB, hne, heq⟩ :=
          theorem1_k3_sharpness_and_n14_triple.1.2.2.2.2.2.1 n (by omega) (by omega)
        exact False.elim (hne (hinj _ _ ⟨hA, prefixTableau_length_le n k3CounterTableauA⟩
          ⟨hB, prefixTableau_length_le n k3CounterTableauB⟩ heq))
  · exact theorem8ab_two_row_propagation.1 3 11 (by omega) (by omega) twoRow_k3_injective_11 n

/-- Exact two-row threshold `N_2(4) = 13` (pure kernel, unconditional). -/
theorem twoRow_k4_threshold (n : Nat) (hn : 2 ≤ n) :
    InjectiveTwoRowMinorSet 4 n ↔ 13 ≤ n := by
  constructor
  · intro hinj
    by_cases h : 13 ≤ n
    · exact h
    · by_cases h11 : n ≤ 11
      · exact False.elim (theorem8ab_two_row_propagation.2 4 n (by omega) hn (by omega) hinj)
      · obtain ⟨hA, hB, hne, heq⟩ :=
          theorem2_k4_lower_bound.2.2.2.2.2.1 n (by omega) (by omega)
        exact False.elim (hne (hinj _ _ ⟨hA, prefixTableau_length_le n k4CounterTableauA⟩
          ⟨hB, prefixTableau_length_le n k4CounterTableauB⟩ heq))
  · exact theorem8ab_two_row_propagation.1 4 13 (by omega) (by omega) twoRow_k4_injective_13 n

end SytHookConjectureRefutation.MaxLean
