/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache-2.0 license.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.MaxLeanTwoRowSparse

/-!
# Stack-Shallow Balanced Sparse `LTrie` Engine and Direct Two-Row Triple Separator

Upgrades `MaxLeanTwoRowSparse` with `O(log N + n)`-depth balanced pairwise `LTrie.union` so
that `decide +kernel` never creates `O(N)` `foldl` thunk chains and never hits default `maxRecDepth`:
* `LTrie.single`, `LTrie.union`, `unionLTries`: balanced pairwise trie merge (`depth ≤ 30`);
* `collectDelsWordsBal`, `buildBalancedSparseOverDense`: stack-shallow sparse-over-dense `LTrie`;
* `checkBalancedSparseTwoRow`: single-evaluation refinement check for `TwoRowCover`;
* `allBallotOfShape` & `checkTwoRowTripleSep`: directly separates two-row ambiguous triples
  `([a, b], (0, a), (1, b))` via fast balanced `LTrie` bitmask evaluation (eliminating heavy
  `k = 6` `TopTree` searches!).

Pure core Lean 4 (zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only).
-/

@[expose] public section

namespace SytHookConjectureRefutation.MaxLean

open SytHookConjectureRefutation

/-! ### 1. Balanced Pairwise `LTrie.union` (`O(log N + n)` Stack Depth) -/

/-- Singleton `LTrie` storing `v` at ballot word `w`. -/
def LTrie.single : List RowDir → Nat → LTrie
  | [], v => .leaf v
  | RowDir.T :: ws, v => .node (LTrie.single ws v) .empty
  | RowDir.B :: ws, v => .node .empty (LTrie.single ws v)

/-- Pointwise bitwise-OR union of two uniform-depth `LTrie`s. -/
def LTrie.union : LTrie → LTrie → LTrie
  | .empty, t => t
  | t, .empty => t
  | .leaf v₁, .leaf v₂ => .leaf (v₁ ||| v₂)
  | .node lt₁ lb₁, .node lt₂ lb₂ => .node (lt₁.union lt₂) (lb₁.union lb₂)
  | t, _ => t

def unionLTriePairs : List LTrie → List LTrie
  | [] => []
  | [t] => [t]
  | t₁ :: t₂ :: rest => t₁.union t₂ :: unionLTriePairs rest

def unionLTrieAux : Nat → List LTrie → LTrie
  | 0, ts => ts.foldl LTrie.union .empty
  | _ + 1, [] => .empty
  | _ + 1, [t] => t
  | fuel + 1, ts => unionLTrieAux fuel (unionLTriePairs ts)

/-- Balanced `O(log N)` pairwise union of a list of uniform-depth `LTrie`s. -/
def unionLTries (ts : List LTrie) : LTrie :=
  unionLTrieAux 22 ts

/-- Uniform-depth invariant for `LTrie`: every `.leaf` sits at depth `d`. -/
def HasLTrieDepth : Nat → LTrie → Prop
  | _, .empty => True
  | 0, .leaf _ => True
  | _ + 1, .leaf _ => False
  | 0, .node _ _ => False
  | d + 1, .node lt lb => HasLTrieDepth d lt ∧ HasLTrieDepth d lb

theorem ltrie_get_empty (w : List RowDir) : LTrie.empty.get w = 0 := by
  cases w with
  | nil => rfl
  | cons d _ => cases d <;> rfl

theorem hasLTrieDepth_empty (d : Nat) : HasLTrieDepth d .empty := by
  cases d <;> trivial

theorem hasLTrieDepth_single (w : List RowDir) (v : Nat) :
    HasLTrieDepth w.length (LTrie.single w v) := by
  induction w with
  | nil => trivial
  | cons d ws ih =>
      cases d with
      | T => exact ⟨ih, hasLTrieDepth_empty _⟩
      | B => exact ⟨hasLTrieDepth_empty _, ih⟩

theorem ltrie_get_single_self (w : List RowDir) (v : Nat) :
    (LTrie.single w v).get w = v := by
  induction w with
  | nil => rfl
  | cons d ws ih => cases d <;> simpa [LTrie.single, LTrie.get] using ih

theorem ltrie_get_single_ne (w u : List RowDir) (v : Nat)
    (hlen : u.length = w.length) (hne : u ≠ w) :
    (LTrie.single w v).get u = 0 := by
  induction w generalizing u with
  | nil =>
      cases u with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at hlen
  | cons d ws ih =>
      cases u with
      | nil => simp at hlen
      | cons e us =>
          have hlen' : us.length = ws.length := by simp at hlen; omega
          cases d <;> cases e
          · exact ih us hlen' (fun h => hne (congrArg (RowDir.T :: ·) h))
          · exact ltrie_get_empty us
          · exact ltrie_get_empty us
          · exact ih us hlen' (fun h => hne (congrArg (RowDir.B :: ·) h))

theorem hasLTrieDepth_union :
    ∀ (d : Nat) (t₁ t₂ : LTrie),
      HasLTrieDepth d t₁ → HasLTrieDepth d t₂ → HasLTrieDepth d (t₁.union t₂) := by
  intro d; induction d with
  | zero =>
      intro t₁ t₂ h1 h2
      cases t₁ <;> cases t₂ <;> first | trivial | exact False.elim h1 | exact False.elim h2
  | succ d' ih =>
      intro t₁ t₂ h1 h2
      cases t₁ with
      | empty => exact h2
      | leaf _ => exact False.elim h1
      | node lt₁ lb₁ =>
          cases t₂ with
          | empty => exact h1
          | leaf _ => exact False.elim h2
          | node lt₂ lb₂ =>
              exact ⟨ih lt₁ lt₂ h1.1 h2.1, ih lb₁ lb₂ h1.2 h2.2⟩

theorem ltrie_get_union :
    ∀ (w : List RowDir) (t₁ t₂ : LTrie),
      HasLTrieDepth w.length t₁ → HasLTrieDepth w.length t₂ →
      (t₁.union t₂).get w = t₁.get w ||| t₂.get w := by
  intro w; induction w with
  | nil =>
      intro t₁ t₂ h1 h2
      cases t₁ with
      | empty => simp [LTrie.union, LTrie.get]
      | node _ _ => exact False.elim h1
      | leaf v₁ =>
          cases t₂ with
          | empty => simp [LTrie.union, LTrie.get]
          | node _ _ => exact False.elim h2
          | leaf v₂ => rfl
  | cons d ws ih =>
      intro t₁ t₂ h1 h2
      cases t₁ with
      | empty => simp [LTrie.union, ltrie_get_empty]
      | leaf _ => exact False.elim h1
      | node lt₁ lb₁ =>
          cases t₂ with
          | empty => simp [LTrie.union, ltrie_get_empty]
          | leaf _ => exact False.elim h2
          | node lt₂ lb₂ =>
              cases d with
              | T => exact ih lt₁ lt₂ h1.1 h2.1
              | B => exact ih lb₁ lb₂ h1.2 h2.2

theorem foldl_or_ltrie_acc (xs : List LTrie) (a : Nat) (w : List RowDir) :
    xs.foldl (fun acc t => acc ||| t.get w) a = a ||| xs.foldl (fun acc t => acc ||| t.get w) 0 := by
  induction xs generalizing a with
  | nil => simp
  | cons x rest ih =>
      simp only [List.foldl_cons, Nat.zero_or]
      rw [ih (a ||| x.get w), ih (x.get w), Nat.or_assoc]

theorem unionLTriePairs_props (d : Nat) (xs : List LTrie)
    (hxs : ∀ t ∈ xs, HasLTrieDepth d t) :
    (∀ t ∈ unionLTriePairs xs, HasLTrieDepth d t) ∧
    (∀ w, w.length = d →
      (unionLTriePairs xs).foldl (fun acc t => acc ||| t.get w) 0 =
      xs.foldl (fun acc t => acc ||| t.get w) 0) := by
  match xs with
  | [] => exact ⟨fun _ h => (by cases h), fun _ _ => rfl⟩
  | [x] => exact ⟨hxs, fun _ _ => rfl⟩
  | x :: y :: rest =>
      have hx := hxs x (List.mem_cons_self ..)
      have hy := hxs y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hrec := unionLTriePairs_props d rest (fun t ht => hxs t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
      refine ⟨fun t ht => ?_, fun w hwl => ?_⟩
      · simp only [unionLTriePairs, List.mem_cons] at ht
        rcases ht with rfl | hrt
        · exact hasLTrieDepth_union d x y hx hy
        · exact hrec.1 t hrt
      · simp only [unionLTriePairs, List.foldl_cons, Nat.zero_or]
        rw [foldl_or_ltrie_acc _ ((x.union y).get w) w, foldl_or_ltrie_acc rest (x.get w ||| y.get w) w,
            hrec.2 w hwl, ltrie_get_union w x y (hwl.symm ▸ hx) (hwl.symm ▸ hy)]

theorem unionLTries_props (d : Nat) (ts : List LTrie)
    (hd : ∀ t ∈ ts, HasLTrieDepth d t) :
    HasLTrieDepth d (unionLTries ts) ∧
    (∀ w, w.length = d →
      (unionLTries ts).get w = ts.foldl (fun acc t => acc ||| t.get w) 0) := by
  have hfold_or : ∀ (xs : List LTrie) (init : LTrie),
      HasLTrieDepth d init → (∀ t ∈ xs, HasLTrieDepth d t) →
      HasLTrieDepth d (xs.foldl LTrie.union init) ∧
      (∀ w, w.length = d →
        (xs.foldl LTrie.union init).get w = xs.foldl (fun acc t => acc ||| t.get w) (init.get w)) := by
    intro xs; induction xs with
    | nil => intro init hi _; exact ⟨hi, fun _ _ => rfl⟩
    | cons x rest ih =>
        intro init hi hxs
        have hx := hxs x (List.mem_cons_self ..)
        have hrec := ih (init.union x) (hasLTrieDepth_union d init x hi hx)
          (fun t ht => hxs t (List.mem_cons_of_mem _ ht))
        refine ⟨hrec.1, fun w hwl => ?_⟩
        simp only [List.foldl_cons]
        rw [hrec.2 w hwl, ltrie_get_union w init x (hwl.symm ▸ hi) (hwl.symm ▸ hx)]
  have haux : ∀ (fuel : Nat) (xs : List LTrie),
      (∀ t ∈ xs, HasLTrieDepth d t) →
      HasLTrieDepth d (unionLTrieAux fuel xs) ∧
      (∀ w, w.length = d →
        (unionLTrieAux fuel xs).get w = xs.foldl (fun acc t => acc ||| t.get w) 0) := by
    intro fuel; induction fuel with
    | zero =>
        intro xs hxs
        have h := hfold_or xs .empty (hasLTrieDepth_empty d) hxs
        exact ⟨h.1, fun w hwl => by simpa [unionLTrieAux, ltrie_get_empty] using h.2 w hwl⟩
    | succ f ih =>
        intro xs hxs
        cases xs with
        | nil => exact ⟨hasLTrieDepth_empty d, fun w _ => by simp [unionLTrieAux, ltrie_get_empty]⟩
        | cons x rest =>
            cases rest with
            | nil =>
                exact ⟨hxs x (List.mem_cons_self ..), fun w _ => by simp [unionLTrieAux]⟩
            | cons y rest' =>
                have hp := unionLTriePairs_props d (x :: y :: rest') hxs
                have hrec := ih _ hp.1
                exact ⟨hrec.1, fun w hwl => by simp only [unionLTrieAux]; rw [hrec.2 w hwl, hp.2 w hwl]⟩
  exact haux 22 ts hd

/-- Build a balanced `LTrie` mapping `w ↦ val w` for all `w ∈ words` of uniform length `n`. -/
def buildLTrieFromList (val : List RowDir → Nat) (words : List (List RowDir)) : LTrie :=
  unionLTries (words.map fun w => LTrie.single w (val w))

theorem buildLTrieFromList_get (n : Nat) (val : List RowDir → Nat) (words : List (List RowDir))
    (hlen : ∀ w ∈ words, w.length = n) :
    HasLTrieDepth n (buildLTrieFromList val words) ∧
    (∀ w ∈ words, (buildLTrieFromList val words).get w = val w) ∧
    (∀ u, u.length = n → u ∉ words → (buildLTrieFromList val words).get u = 0) := by
  have hd : ∀ t ∈ words.map (fun w => LTrie.single w (val w)), HasLTrieDepth n t := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨w, hw, rfl⟩
    rw [← hlen w hw]
    exact hasLTrieDepth_single w (val w)
  have hup := unionLTries_props n _ hd
  have hfold_val : ∀ (ws : List (List RowDir)) (u : List RowDir) (v0 : Nat),
      u.length = n → (∀ x ∈ ws, x.length = n) →
      (u ∈ ws → val u = v0) →
      (ws.map (fun w => LTrie.single w (val w))).foldl (fun acc t => acc ||| t.get u) 0 =
      if u ∈ ws then v0 else 0 := by
    have hgen : ∀ (ws : List (List RowDir)) (u : List RowDir) (v0 init : Nat),
        u.length = n → (∀ x ∈ ws, x.length = n) →
        (init = 0 ∨ init = v0) → (u ∈ ws → val u = v0) →
        (ws.map (fun w => LTrie.single w (val w))).foldl (fun acc t => acc ||| t.get u) init =
        if init = v0 ∨ u ∈ ws then v0 else 0 := by
      intro ws; induction ws with
      | nil =>
          intro u v0 init _ _ hinit _
          simp only [List.map_nil, List.foldl_nil, List.not_mem_nil, or_false]
          rcases hinit with rfl | rfl
          · by_cases h0 : 0 = v0 <;> simp [h0]
          · simp
      | cons x rest ih =>
          intro u v0 init hul hwl hinit hmatch
          simp only [List.map_cons, List.foldl_cons]
          by_cases hux : u = x
          · subst hux
            have hvx : val u = v0 := hmatch (List.mem_cons_self ..)
            rw [ltrie_get_single_self, hvx]
            have hnew : init ||| v0 = v0 := by rcases hinit with rfl | rfl <;> simp
            rw [hnew, ih u v0 v0 hul (fun y hy => hwl y (List.mem_cons_of_mem _ hy))
                  (Or.inr rfl) (fun hm => hmatch (List.mem_cons_of_mem _ hm))]
            simp
          · rw [ltrie_get_single_ne x u (val x) (by rw [hul, hwl x (List.mem_cons_self ..)]) hux,
                Nat.or_zero, ih u v0 init hul (fun y hy => hwl y (List.mem_cons_of_mem _ hy))
                  hinit (fun hm => hmatch (List.mem_cons_of_mem _ hm))]
            simp [hux]
    intro ws u v0 hul hwl hmatch
    have h := hgen ws u v0 0 hul hwl (Or.inl rfl) hmatch
    by_cases hm : u ∈ ws
    · simp only [hm, or_true, ↓reduceIte] at h ⊢; exact h
    · simp only [hm, or_false, ↓reduceIte] at h ⊢
      by_cases h0 : 0 = v0
      · subst h0; simpa using h
      · simp only [h0, ↓reduceIte] at h; exact h
  refine ⟨hup.1, fun w hw => ?_, fun u hul hnot => ?_⟩
  · unfold buildLTrieFromList
    rw [hup.2 w (hlen w hw), hfold_val words w (val w) (hlen w hw) hlen (fun _ => rfl)]
    simp [hw]
  · unfold buildLTrieFromList
    rw [hup.2 u hul, hfold_val words u 0 hul hlen (fun hm => absurd hm hnot)]
    simp [hnot]

/-! ### 2. Stack-Shallow Balanced Sparse-Over-Dense `LTrie` -/

/-- Run-start deletions of a ballot word `w` as a list of words. -/
def delsOfWordAux (w : List RowDir) (prevB : Bool) : Nat → List RowDir → List (List RowDir)
  | _, [] => []
  | i, RowDir.B :: rest =>
      (if prevB then [] else [ballotDelete w i]) ++ delsOfWordAux w true (i + 1) rest
  | i, RowDir.T :: rest =>
      (if !prevB then [] else [ballotDelete w i]) ++ delsOfWordAux w false (i + 1) rest

/-- Collect all unique 1-step deletions of `words` via balanced `LTrie.union` + `trieWordsAux`. -/
def collectDelsWordsBal (words : List (List RowDir)) : List (List RowDir) :=
  let tr := unionLTries (words.map fun w =>
    buildLTrieFromList (fun _ => 1) (delsOfWordAux w true 0 w))
  trieWordsAux tr [] []

/-- Build `r` balanced sparse `LTrie` layers above dense `buildLayer n₀ d`. -/
def buildBalancedSparseOverDense (n₀ d : Nat) : Nat → List (List RowDir) → LTrie
  | 0, _ => buildLayer n₀ d
  | r + 1, words =>
      let prevWords := collectDelsWordsBal words
      let prevTrie := buildBalancedSparseOverDense n₀ d r prevWords
      buildLTrieFromList (unionWord prevTrie) words

theorem delsOfWordAux_spec (pref suf : List RowDir) (prevB : Bool)
    (hb : IsBallot (pref ++ suf))
    (hprevB :
      match pref.reverse with
      | [] => prevB = true
      | RowDir.B :: _ => prevB = true
      | RowDir.T :: _ => prevB = false) :
    (∀ u ∈ delsOfWordAux (pref ++ suf) prevB pref.length suf,
      ∃ i, i < (pref ++ suf).length ∧ u = ballotDelete (pref ++ suf) i) ∧
    (∀ j, j < suf.length →
      ballotDelete (pref ++ suf) (pref.length + j) ∈ delsOfWordAux (pref ++ suf) prevB pref.length suf ∨
      (match pref.reverse with
       | [] => False
       | _ :: _ => ballotDelete (pref ++ suf) (pref.length + j) =
           ballotDelete (pref ++ suf) (pref.length - 1))) := by
  induction suf generalizing pref prevB with
  | nil => exact ⟨fun _ h => (by cases h), fun _ hj => by simp at hj⟩
  | cons d ws ih =>
      have hbal_split := (isBallotFrom_append_iff 0 0 pref (d :: ws)).mp hb
      have hcat_ws : (pref ++ [d]) ++ ws = pref ++ d :: ws := by simp [List.append_assoc]
      cases d with
      | B =>
          have hih := ih (pref ++ [RowDir.B]) true (by rwa [hcat_ws]) (by simp)
          rw [hcat_ws, show (pref ++ [RowDir.B]).length = pref.length + 1 by simp] at hih
          simp only [delsOfWordAux, List.mem_append]
          refine ⟨fun u hu => ?_, fun j hj => ?_⟩
          · rcases hu with hcur | hrest
            · cases prevB with
              | true => simp at hcur
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hcur
                  exact ⟨pref.length, by simp, hcur⟩
            · exact hih.1 u hrest
          · have h0_case :
                ballotDelete (pref ++ RowDir.B :: ws) pref.length ∈
                  (if prevB then [] else [ballotDelete (pref ++ RowDir.B :: ws) pref.length]) ∨
                (match pref.reverse with
                 | [] => False
                 | _ :: _ => ballotDelete (pref ++ RowDir.B :: ws) pref.length =
                     ballotDelete (pref ++ RowDir.B :: ws) (pref.length - 1)) := by
              cases hpb : prevB with
              | false => left; simp
              | true =>
                  right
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
                      have hadj := ballotDelete_adj_eq rest.reverse ws RowDir.B
                      have hlen_r : rest.reverse.length = pref.length - 1 := by rw [hps]; simp
                      have hcat : rest.reverse ++ RowDir.B :: RowDir.B :: ws = pref ++ RowDir.B :: ws := by
                        rw [hps, List.append_assoc]; rfl
                      rw [hcat, hlen_r] at hadj
                      have hpos : 1 ≤ pref.length := by rw [hps]; simp
                      rw [show pref.length - 1 + 1 = pref.length by omega] at hadj
                      exact hadj
            cases j with
            | zero =>
                simp only [Nat.add_zero]
                rcases h0_case with hl | hr
                · exact Or.inl (Or.inl hl)
                · exact Or.inr hr
            | succ j' =>
                rw [show pref.length + (j' + 1) = pref.length + 1 + j' by omega]
                rcases hih.2 j' (by simp at hj; omega) with hl | hr
                · exact Or.inl (Or.inr hl)
                · rw [List.reverse_append] at hr
                  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
                    show pref.length + 1 - 1 = pref.length by omega] at hr
                  rw [hr]
                  rcases h0_case with hl | hr0
                  · exact Or.inl (Or.inl hl)
                  · exact Or.inr hr0
      | T =>
          have hih := ih (pref ++ [RowDir.T]) false (by rwa [hcat_ws]) (by simp)
          rw [hcat_ws, show (pref ++ [RowDir.T]).length = pref.length + 1 by simp] at hih
          simp only [delsOfWordAux, List.mem_append]
          refine ⟨fun u hu => ?_, fun j hj => ?_⟩
          · rcases hu with hcur | hrest
            · cases prevB with
              | false => simp at hcur
              | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hcur
                  exact ⟨pref.length, by simp, hcur⟩
            · exact hih.1 u hrest
          · have h0_case :
                ballotDelete (pref ++ RowDir.T :: ws) pref.length ∈
                  (if !prevB then [] else [ballotDelete (pref ++ RowDir.T :: ws) pref.length]) ∨
                (match pref.reverse with
                 | [] => False
                 | _ :: _ => ballotDelete (pref ++ RowDir.T :: ws) pref.length =
                     ballotDelete (pref ++ RowDir.T :: ws) (pref.length - 1)) := by
              cases hpb : prevB with
              | true => left; simp
              | false =>
                  right
                  cases hrev : pref.reverse with
                  | nil => rw [hrev, hpb] at hprevB; cases hprevB
                  | cons last rest =>
                      have hlastT : last = RowDir.T := by
                        rw [hrev] at hprevB; cases last with
                        | T => rfl | B => rw [hpb] at hprevB; cases hprevB
                      subst hlastT
                      have hps : pref = rest.reverse ++ [RowDir.T] := by
                        have := congrArg List.reverse hrev; simpa using this
                      have hadj := ballotDelete_adj_eq rest.reverse ws RowDir.T
                      have hlen_r : rest.reverse.length = pref.length - 1 := by rw [hps]; simp
                      have hcat : rest.reverse ++ RowDir.T :: RowDir.T :: ws = pref ++ RowDir.T :: ws := by
                        rw [hps, List.append_assoc]; rfl
                      rw [hcat, hlen_r] at hadj
                      have hpos : 1 ≤ pref.length := by rw [hps]; simp
                      rw [show pref.length - 1 + 1 = pref.length by omega] at hadj
                      exact hadj
            cases j with
            | zero =>
                simp only [Nat.add_zero]
                rcases h0_case with hl | hr
                · exact Or.inl (Or.inl hl)
                · exact Or.inr hr
            | succ j' =>
                rw [show pref.length + (j' + 1) = pref.length + 1 + j' by omega]
                rcases hih.2 j' (by simp at hj; omega) with hl | hr
                · exact Or.inl (Or.inr hl)
                · rw [List.reverse_append] at hr
                  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
                    show pref.length + 1 - 1 = pref.length by omega] at hr
                  rw [hr]
                  rcases h0_case with hl | hr0
                  · exact Or.inl (Or.inl hl)
                  · exact Or.inr hr0

/-- Every leaf stored in `LTrie.single w 1` satisfies `P`. -/
theorem allLeavesSatisfy_single {P : List RowDir → Prop} (w revW : List RowDir)
    (hP : P (revW.reverse ++ w)) :
    AllLeavesSatisfy P revW (LTrie.single w 1) := by
  induction w generalizing revW with
  | nil => exact ⟨rfl, by simpa using hP⟩
  | cons d ws ih =>
      have hcat : ∀ x, (x :: revW).reverse ++ ws = revW.reverse ++ x :: ws := by
        intro x; simp [List.append_assoc]
      cases d with
      | T => exact ⟨ih (RowDir.T :: revW) (by rwa [hcat]), trivial⟩
      | B => exact ⟨trivial, ih (RowDir.B :: revW) (by rwa [hcat])⟩

theorem allLeavesSatisfy_union {P : List RowDir → Prop} :
    ∀ (d : Nat) (t₁ t₂ : LTrie) (revW : List RowDir),
      HasLTrieDepth d t₁ → HasLTrieDepth d t₂ →
      AllLeavesSatisfy P revW t₁ → AllLeavesSatisfy P revW t₂ →
      AllLeavesSatisfy P revW (t₁.union t₂) := by
  intro d; induction d with
  | zero =>
      intro t₁ t₂ revW hd1 hd2 h1 h2
      cases t₁ with
      | empty => exact h2
      | node _ _ => exact False.elim hd1
      | leaf v₁ =>
          cases t₂ with
          | empty => exact h1
          | node _ _ => exact False.elim hd2
          | leaf v₂ => exact ⟨by rw [h1.1, h2.1]; rfl, h1.2⟩
  | succ d' ih =>
      intro t₁ t₂ revW hd1 hd2 h1 h2
      cases t₁ with
      | empty => exact h2
      | leaf _ => exact False.elim hd1
      | node lt₁ lb₁ =>
          cases t₂ with
          | empty => exact h1
          | leaf _ => exact False.elim hd2
          | node lt₂ lb₂ =>
              exact ⟨ih lt₁ lt₂ (RowDir.T :: revW) hd1.1 hd2.1 h1.1 h2.1,
                     ih lb₁ lb₂ (RowDir.B :: revW) hd1.2 hd2.2 h1.2 h2.2⟩

theorem allLeavesSatisfy_unionLTriePairs {P : List RowDir → Prop} (d : Nat) (xs : List LTrie)
    (hxd : ∀ t ∈ xs, HasLTrieDepth d t) (hxp : ∀ t ∈ xs, AllLeavesSatisfy P [] t) :
    (∀ t ∈ unionLTriePairs xs, HasLTrieDepth d t) ∧
    (∀ t ∈ unionLTriePairs xs, AllLeavesSatisfy P [] t) := by
  match xs with
  | [] => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | [x] => exact ⟨hxd, hxp⟩
  | x :: y :: rest =>
      have hx1 := hxd x (List.mem_cons_self ..)
      have hy1 := hxd y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hx2 := hxp x (List.mem_cons_self ..)
      have hy2 := hxp y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hrec := allLeavesSatisfy_unionLTriePairs d rest
        (fun t ht => hxd t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
        (fun t ht => hxp t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
      refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · rcases List.mem_cons.mp ht with rfl | hr
        · exact hasLTrieDepth_union d x y hx1 hy1
        · exact hrec.1 t hr
      · rcases List.mem_cons.mp ht with rfl | hr
        · exact allLeavesSatisfy_union d x y [] hx1 hy1 hx2 hy2
        · exact hrec.2 t hr

theorem allLeavesSatisfy_unionLTries {P : List RowDir → Prop} (d : Nat) (ts : List LTrie)
    (hd : ∀ t ∈ ts, HasLTrieDepth d t) (hp : ∀ t ∈ ts, AllLeavesSatisfy P [] t) :
    AllLeavesSatisfy P [] (unionLTries ts) := by
  have hfold : ∀ (xs : List LTrie) (init : LTrie),
      HasLTrieDepth d init → AllLeavesSatisfy P [] init →
      (∀ t ∈ xs, HasLTrieDepth d t) → (∀ t ∈ xs, AllLeavesSatisfy P [] t) →
      AllLeavesSatisfy P [] (xs.foldl LTrie.union init) := by
    intro xs; induction xs with
    | nil => intro _ _ hi _ _; exact hi
    | cons x rest ih =>
        intro init hdi hi hxd hxp
        exact ih (init.union x)
          (hasLTrieDepth_union d init x hdi (hxd x (List.mem_cons_self ..)))
          (allLeavesSatisfy_union d init x [] hdi (hxd x (List.mem_cons_self ..)) hi (hxp x (List.mem_cons_self ..)))
          (fun t ht => hxd t (List.mem_cons_of_mem _ ht))
          (fun t ht => hxp t (List.mem_cons_of_mem _ ht))
  have haux : ∀ (fuel : Nat) (xs : List LTrie),
      (∀ t ∈ xs, HasLTrieDepth d t) → (∀ t ∈ xs, AllLeavesSatisfy P [] t) →
      AllLeavesSatisfy P [] (unionLTrieAux fuel xs) := by
    intro fuel; induction fuel with
    | zero => intro xs hxd hxp; exact hfold xs .empty (hasLTrieDepth_empty d) trivial hxd hxp
    | succ f ih =>
        intro xs hxd hxp
        cases xs with
        | nil => trivial
        | cons x rest =>
            cases rest with
            | nil => exact hxp x (List.mem_cons_self ..)
            | cons y rest' =>
                have hp' := allLeavesSatisfy_unionLTriePairs d (x :: y :: rest') hxd hxp
                exact ih _ hp'.1 hp'.2
  exact haux 22 ts hd hp

theorem collectDelsWordsBal_spec {n : Nat} {words : List (List RowDir)}
    (hall : ∀ w ∈ words, IsBallot w ∧ w.length = n + 1) :
    (∀ u ∈ collectDelsWordsBal words, IsBallot u ∧ u.length = n) ∧
    (∀ w ∈ words, ∀ i, i < w.length → ballotDelete w i ∈ collectDelsWordsBal words) := by
  let P : List RowDir → Prop := fun u => IsBallot u ∧ u.length = n
  let perW := fun w => buildLTrieFromList (fun _ => 1) (delsOfWordAux w true 0 w)
  have hper_props : ∀ w ∈ words,
      HasLTrieDepth n (perW w) ∧ AllLeavesSatisfy P [] (perW w) ∧
      ∀ i, i < w.length → (perW w).get (ballotDelete w i) = 1 := by
    intro w hw
    rcases hall w hw with ⟨hbw, hlw⟩
    have hdels := delsOfWordAux_spec [] w true (by simpa using hbw) rfl
    simp only [List.nil_append, List.length_nil, Nat.zero_add] at hdels
    have hlen_d : ∀ u ∈ delsOfWordAux w true 0 w, u.length = n := by
      intro u hu
      rcases hdels.1 u hu with ⟨i, hi, rfl⟩
      have := length_ballotDelete w i hi; omega
    have hbld := buildLTrieFromList_get n (fun _ => 1) (delsOfWordAux w true 0 w) hlen_d
    refine ⟨hbld.1, ?_, fun i hi => ?_⟩
    · apply allLeavesSatisfy_unionLTries n _
      · intro t ht
        rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
        rw [← hlen_d u hu]; exact hasLTrieDepth_single u 1
      · intro t ht
        rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
        rcases hdels.1 u hu with ⟨i, hi, rfl⟩
        apply allLeavesSatisfy_single
        simp only [List.reverse_nil, List.nil_append]
        exact ⟨((lemma7_two_row_deletion_impl w hbw).2 i hi).1,
               by have := length_ballotDelete w i hi; omega⟩
    · rcases hdels.2 i hi with hm | hfalse
      · exact hbld.2.1 _ hm
      · cases hfalse
  have hmd : ∀ t ∈ words.map perW, HasLTrieDepth n t := by
    intro t ht; rcases List.mem_map.mp ht with ⟨w, hw, rfl⟩; exact (hper_props w hw).1
  have hmp : ∀ t ∈ words.map perW, AllLeavesSatisfy P [] t := by
    intro t ht; rcases List.mem_map.mp ht with ⟨w, hw, rfl⟩; exact (hper_props w hw).2.1
  unfold collectDelsWordsBal
  refine ⟨allLeavesSatisfy_trieWords _ [] (allLeavesSatisfy_unionLTries n _ hmd hmp), fun w hw i hi => ?_⟩
  have hget : (unionLTries (words.map perW)).get (ballotDelete w i) = 1 := by
    have hlen_u : (ballotDelete w i).length = n := by
      have := length_ballotDelete w i hi; have := (hall w hw).2; omega
    rw [(unionLTries_props n _ hmd).2 _ hlen_u]
    have h1 : (perW w).get (ballotDelete w i) = 1 := (hper_props w hw).2.2 i hi
    have hmem_t : perW w ∈ words.map perW := List.mem_map.mpr ⟨w, hw, rfl⟩
    have hle1 : ∀ t ∈ words.map perW, t.get (ballotDelete w i) = 0 ∨ t.get (ballotDelete w i) = 1 := by
      intro t ht
      rcases List.mem_map.mp ht with ⟨x, hx, rfl⟩
      rcases hall x hx with ⟨hbx, hlx⟩
      have hdels := delsOfWordAux_spec [] x true (by simpa using hbx) rfl
      simp only [List.nil_append, List.length_nil, Nat.zero_add] at hdels
      have hlen_d : ∀ u ∈ delsOfWordAux x true 0 x, u.length = n := by
        intro u hu; rcases hdels.1 u hu with ⟨j, hj, rfl⟩
        have := length_ballotDelete x j hj; omega
      have hbld := buildLTrieFromList_get n (fun _ => 1) (delsOfWordAux x true 0 x) hlen_d
      by_cases hm : ballotDelete w i ∈ delsOfWordAux x true 0 x
      · exact Or.inr (hbld.2.1 _ hm)
      · exact Or.inl (hbld.2.2 _ hlen_u hm)
    have hfold_one : ∀ (ts : List LTrie) (init : Nat),
        (init = 0 ∨ init = 1) →
        (∀ t ∈ ts, t.get (ballotDelete w i) = 0 ∨ t.get (ballotDelete w i) = 1) →
        (init = 1 ∨ ∃ t ∈ ts, t.get (ballotDelete w i) = 1) →
        ts.foldl (fun acc t => acc ||| t.get (ballotDelete w i)) init = 1 := by
      intro ts; induction ts with
      | nil =>
          intro init _ _ h1'
          rcases h1' with rfl | ⟨_, hm, _⟩
          · rfl
          · cases hm
      | cons t rest ih =>
          intro init hinit h01 h1'
          simp only [List.foldl_cons]
          have ht01 := h01 t (List.mem_cons_self ..)
          have hinit' : init ||| t.get (ballotDelete w i) = 0 ∨ init ||| t.get (ballotDelete w i) = 1 := by
            rcases hinit with rfl | rfl <;> rcases ht01 with h | h <;> simp [h]
          apply ih _ hinit' (fun s hs => h01 s (List.mem_cons_of_mem _ hs))
          rcases h1' with rfl | ⟨s, hs, hs1⟩
          · left; rcases ht01 with h | h <;> simp [h]
          · rcases List.mem_cons.mp hs with rfl | hsr
            · left; rcases hinit with rfl | rfl <;> simp [hs1]
            · right; exact ⟨s, hsr, hs1⟩
    exact hfold_one (words.map perW) 0 (Or.inl rfl) hle1 (Or.inr ⟨perW w, hmem_t, h1⟩)
  simpa using mem_trieWordsAux_of_get_eq_one _ [] (ballotDelete w i) hget

theorem buildBalancedSparseOverDense_testBit_iff (n₀ d r : Nat) :
    ∀ (words : List (List RowDir)),
      (∀ w ∈ words, IsBallot w ∧ w.length = n₀ + d + r) →
      ∀ w ∈ words, ∀ j : Nat,
        (((buildBalancedSparseOverDense n₀ d r words).get w).testBit j = true ↔
         ∃ u, IsBallot u ∧ u.length = n₀ ∧ (buildBase n₀ 0 0 0).1.get u = 1 <<< j ∧
           IsWordKMinor (d + r) w u) := by
  induction r with
  | zero =>
      intro words hall w hw j
      rcases hall w hw with ⟨hbw, hlw⟩
      simp only [buildBalancedSparseOverDense, Nat.add_zero] at hlw ⊢
      exact buildLayer_testBit_iff n₀ d w j hbw hlw
  | succ r' ih =>
      intro words hall w hw j
      rcases hall w hw with ⟨hbw, hlw⟩
      have hlen_all : ∀ x ∈ words, x.length = n₀ + d + r' + 1 := fun x hx => by
        have := (hall x hx).2; omega
      have hprev := collectDelsWordsBal_spec (n := n₀ + d + r') (fun x hx => ⟨(hall x hx).1, hlen_all x hx⟩)
      have hih := ih (collectDelsWordsBal words) hprev.1
      simp only [buildBalancedSparseOverDense]
      rw [(buildLTrieFromList_get (n₀ + d + r' + 1) _ words hlen_all).2.1 w hw,
          testBit_unionWord _ w j hbw]
      rw [show d + (r' + 1) = (d + r') + 1 by omega]
      constructor
      · rintro ⟨i, hi, hbit⟩
        rcases (hih (ballotDelete w i) (hprev.2 w hw i hi) j).mp hbit with ⟨u, hbu, hlu, hgu, hkm⟩
        exact ⟨u, hbu, hlu, hgu, IsWordKMinor.succ i hi hkm⟩
      · rintro ⟨u, hbu, hlu, hgu, hkm⟩
        cases hkm with
        | succ i hi hrest =>
            exact ⟨i, hi, (hih (ballotDelete w i) (hprev.2 w hw i hi) j).mpr ⟨u, hbu, hlu, hgu, hrest⟩⟩

/-! ### 3. Single-Evaluation Balanced Refinement Checker -/

def balSparseTwoRowSorted (n₀ d r : Nat) (C : List (List (List RowDir))) :
    List (Nat × List RowDir) :=
  let words := C.flatten
  let tr := buildBalancedSparseOverDense n₀ d r words
  sortWordKeyed (words.map fun w => (tr.get w, w))

def checkBalancedSparseTwoRow (n₀ d r : Nat) (C C_out : List (List (List RowDir))) : Bool :=
  let sorted := balSparseTwoRowSorted n₀ d r C
  allValidBallotWords (n₀ + d + r) C &&
  isSortedWordKeyed sorted &&
  decide (groupWordRuns sorted = C_out)

theorem twoRowCover_of_checkBalancedSparse (n₀ d r : Nat) {C C_out : List (List (List RowDir))}
    (hC : TwoRowCover (d + r) (n₀ + d + r) C)
    (hok : checkBalancedSparseTwoRow n₀ d r C C_out = true) :
    TwoRowCover (d + r) (n₀ + d + r) C_out := by
  simp only [checkBalancedSparseTwoRow, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hvalid, hsorted⟩, heq_out⟩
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
  let tr := buildBalancedSparseOverDense n₀ d r C.flatten
  have hget_eq : tr.get w₁ = tr.get w₂ := by
    have hw := wordMinor_iff_of_equalMinorSets hb1 hb2 heq
    apply Nat.eq_of_testBit_eq
    intro j
    have b1 := buildBalancedSparseOverDense_testBit_iff n₀ d r C.flatten hall w₁ hm1f j
    have b2 := buildBalancedSparseOverDense_testBit_iff n₀ d r C.flatten hall w₂ hm2f j
    cases h1j : (tr.get w₁).testBit j <;> cases h2j : (tr.get w₂).testBit j
    · rfl
    · rcases b2.mp h2j with ⟨u, hbu, hlu, hgu, hkm⟩
      have := b1.mpr ⟨u, hbu, hlu, hgu, (hw u).mpr hkm⟩; rw [h1j] at this; cases this
    · rcases b1.mp h1j with ⟨u, hbu, hlu, hgu, hkm⟩
      have := b2.mpr ⟨u, hbu, hlu, hgu, (hw u).mp hkm⟩; rw [h2j] at this; cases this
    · rfl
  let key := tr.get w₁
  have hm1 : (key, w₁) ∈ balSparseTwoRowSorted n₀ d r C := by
    unfold balSparseTwoRowSorted; rw [mem_sortWordKeyed, List.mem_map]
    exact ⟨w₁, hm1f, rfl⟩
  have hm2 : (key, w₂) ∈ balSparseTwoRowSorted n₀ d r C := by
    unfold balSparseTwoRowSorted; rw [mem_sortWordKeyed, List.mem_map]
    exact ⟨w₂, hm2f, by dsimp only [tr, key]; rw [hget_eq]⟩
  rw [← heq_out]
  cases hxs : balSparseTwoRowSorted n₀ d r C with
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

/-! ### 4. Direct Balanced `LTrie` Separation for Two-Row Ambiguous Triples -/

/-- Exact enumeration of all ballot words of two-row shape `(ta, tb)` (`ta` Ts, `tb` Bs). -/
def allBallotShapeAux (ta tb : Nat) : Nat → Nat → Nat → List (List RowDir)
  | 0, _, _ => [[]]
  | rem + 1, t, b =>
      (if t < ta then (allBallotShapeAux ta tb rem (t + 1) b).map (RowDir.T :: ·) else []) ++
      (if b < tb && b < t then (allBallotShapeAux ta tb rem t (b + 1)).map (RowDir.B :: ·) else [])

def allBallotOfShape (ta tb : Nat) : List (List RowDir) :=
  allBallotShapeAux ta tb (ta + tb) 0 0

theorem mem_allBallotShapeAux (ta tb : Nat) :
    ∀ (rem t b : Nat) (w : List RowDir),
      IsBallotFrom t b w →
      t + countDir RowDir.T w = ta →
      b + countDir RowDir.B w = tb →
      w.length = rem →
      w ∈ allBallotShapeAux ta tb rem t b := by
  intro rem; induction rem with
  | zero =>
      intro t b w _ _ _ hl
      cases w with
      | nil => simp [allBallotShapeAux]
      | cons _ _ => simp at hl
  | succ rem' ih =>
      intro t b w hb ht hc hl
      cases w with
      | nil => simp at hl
      | cons d ws =>
          simp only [allBallotShapeAux, List.mem_append]
          cases d with
          | T =>
              left
              have hlt : t < ta := by simp [countDir] at ht; omega
              simp only [hlt, ↓reduceIte, List.mem_map]
              refine ⟨ws, ih (t + 1) b ws hb ?_ ?_ (by simp at hl; omega), rfl⟩
              · simp [countDir] at ht; omega
              · simpa [countDir] using hc
          | B =>
              right
              have hbt : b < t := hb.1
              have hlt : b < tb := by simp [countDir] at hc; omega
              simp only [hlt, hbt, Bool.and_self, decide_true, ↓reduceIte, List.mem_map]
              refine ⟨ws, ih t (b + 1) ws hb.2 ?_ ?_ (by simp at hl; omega), rfl⟩
              · simpa [countDir] using ht
              · simp [countDir] at hc; omega

theorem mem_allBallotOfShape {ta tb : Nat} {w : List RowDir}
    (hb : IsBallot w) (ht : countDir RowDir.T w = ta) (hc : countDir RowDir.B w = tb) :
    w ∈ allBallotOfShape ta tb :=
  mem_allBallotShapeAux ta tb (ta + tb) 0 0 w hb (by omega) (by omega)
    (by have := countDir_sum w; omega)

/-- Two-row ambiguous-triple separation restricted to genuine two-row shapes `mu.length ≤ 2`. -/
def AllTwoRowShapeTriplesSeparated (k n' : Nat) : Prop :=
  ∀ mu r₁ c₁ r₂ c₂ S,
    IsAmbiguousTriple k (n' + 1) mu r₁ c₁ r₂ c₂ →
    r₁ ≤ 1 → r₂ ≤ 1 → mu.length ≤ 2 →
    IsSYT n' S → shape S = mu →
    ¬ EqualMinorSets k (addCellToRow S r₁ (n' + 1)) (addCellToRow S r₂ (n' + 1))

theorem twoRowCover_lift_twoRow {k n' : Nat} {C : List (List (List RowDir))}
    (hk : 1 ≤ k) (hkn : k + 1 ≤ n')
    (hprev : TwoRowCover k n' C)
    (htriples : AllTwoRowShapeTriplesSeparated k n') :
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
    have hmu2 : (shape (removeMax (n' + 1) (ballotTableau w₁))).length ≤ 2 := by
      rw [hrm1]; simp only [shape, List.length_map]
      exact (ballotTableau_isTwoRowSYT p₁ hbp1).2
    have he1 := (eq_addCellToRow_removeMax hT1.1 hmax1).2
    have he2 := (eq_addCellToRow_removeMax hT2.1 hmax2).2
    rw [← hS] at he2
    have hsep := htriples (shape (removeMax (n' + 1) (ballotTableau w₁))) r₁ c₁ r₂ c₂
      (removeMax (n' + 1) (ballotTableau w₁)) hamb hr1 hr2 hmu2 (removeMax_isSYT hT1.1) rfl
    rw [← he1, ← he2] at hsep
    exact hsep heq

/-- Directly certify separation of all two-row tableaux `S` of shape `(a, b)` for `k = d + r`
via balanced sparse-over-dense `LTrie` evaluation on `w ++ [T]` vs `w ++ [B]`. -/
def checkTwoRowShapeSep (n₀ d r a b : Nat) : Bool :=
  let ws := allBallotOfShape a b
  let ext := ws.flatMap fun w => [w ++ [RowDir.T], w ++ [RowDir.B]]
  ext.all (fun w => isBallotFromBool 0 0 w && decide (w.length = n₀ + d + r)) &&
  let tr := buildBalancedSparseOverDense n₀ d r ext
  ws.all fun w => decide (tr.get (w ++ [RowDir.T]) ≠ tr.get (w ++ [RowDir.B]))

theorem twoRowShape_separated_of_check (n₀ d r a b : Nat) (hab : a + b + 1 = n₀ + d + r)
    (hlt : b < a)
    (hok : checkTwoRowShapeSep n₀ d r a b = true) :
    ∀ S, IsSYT (a + b) S → shape S = [a, b] →
      ¬ EqualMinorSets (d + r) (addCellToRow S 0 (a + b + 1)) (addCellToRow S 1 (a + b + 1)) := by
  simp only [checkTwoRowShapeSep, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨hvalid, hneq_all⟩
  let ws := allBallotOfShape a b
  let ext := ws.flatMap fun w => [w ++ [RowDir.T], w ++ [RowDir.B]]
  have hall : ∀ u ∈ ext, IsBallot u ∧ u.length = n₀ + d + r := fun u hu => by
    have hv := hvalid u hu; exact ⟨isBallotFrom_of_bool 0 0 u hv.1, hv.2⟩
  intro S hS hshS heq
  have hS2 : IsTwoRowSYT (a + b) S := ⟨hS, by have := congrArg List.length hshS; simp [shape] at this; omega⟩
  rcases exists_ballot_of_twoRow (a + b) S hS2 with ⟨w, hbw, hlw, rfl⟩
  have hta : countDir RowDir.T w = a := by
    have h0 := congrArg (fun l => shapeRowLen l 0) hshS
    rw [shapeRowLen_ballot_zero] at h0; simpa [shapeRowLen] using h0
  have htb : countDir RowDir.B w = b := by
    have h1 := congrArg (fun l => shapeRowLen l 1) hshS
    rw [shapeRowLen_ballot_one] at h1; simpa [shapeRowLen] using h1
  have hwm : w ∈ ws := mem_allBallotOfShape hbw hta htb
  have hT_ext : addCellToRow (ballotTableau w) 0 (a + b + 1) = ballotTableau (w ++ [RowDir.T]) := by
    rw [← hlw, ballotTableau_append_T]
  have hB_ext : addCellToRow (ballotTableau w) 1 (a + b + 1) = ballotTableau (w ++ [RowDir.B]) := by
    have hne : ballotTop 1 w ≠ [] := by
      intro hnil; have := ballotTop_length 1 w; rw [hnil] at this; simp at this; omega
    rw [← hlw, ballotTableau_append_B w hne]
  rw [hT_ext, hB_ext] at heq
  have hmT : w ++ [RowDir.T] ∈ ext := List.mem_flatMap.mpr ⟨w, hwm, List.mem_cons_self ..⟩
  have hmB : w ++ [RowDir.B] ∈ ext :=
    List.mem_flatMap.mpr ⟨w, hwm, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
  have hbT := (hall _ hmT).1
  have hbB := (hall _ hmB).1
  have hweq : (buildBalancedSparseOverDense n₀ d r ext).get (w ++ [RowDir.T]) =
      (buildBalancedSparseOverDense n₀ d r ext).get (w ++ [RowDir.B]) := by
    have hw := wordMinor_iff_of_equalMinorSets hbT hbB heq
    apply Nat.eq_of_testBit_eq
    intro j
    have b1 := buildBalancedSparseOverDense_testBit_iff n₀ d r ext hall _ hmT j
    have b2 := buildBalancedSparseOverDense_testBit_iff n₀ d r ext hall _ hmB j
    cases h1j : ((buildBalancedSparseOverDense n₀ d r ext).get (w ++ [RowDir.T])).testBit j <;>
    cases h2j : ((buildBalancedSparseOverDense n₀ d r ext).get (w ++ [RowDir.B])).testBit j
    · rfl
    · rcases b2.mp h2j with ⟨u, hbu, hlu, hgu, hkm⟩
      have := b1.mpr ⟨u, hbu, hlu, hgu, (hw u).mpr hkm⟩; rw [h1j] at this; cases this
    · rcases b1.mp h1j with ⟨u, hbu, hlu, hgu, hkm⟩
      have := b2.mpr ⟨u, hbu, hlu, hgu, (hw u).mp hkm⟩; rw [h2j] at this; cases this
    · rfl
  exact hneq_all w hwm hweq

/-- Arithmetic classification of two-row ambiguous triples: any genuine two-row ambiguous triple
at `(k, n' + 1)` with `1 ≤ k ≤ n'` has `{r₁, r₂} = {0, 1}` and `mu = [a, b]` (or `[a]` with `b = 0`)
satisfying `a + b = n'`, `b < a`, `n' + 1 < a + 1 + k`, `n' + 1 < 2 * (b + 1) + k`. -/
theorem twoRowAmbigTriple_shape_bounds {k n' r₁ c₁ r₂ c₂ : Nat} {mu : List Nat}
    (hk : 1 ≤ k) (hkn : k ≤ n') (hr1 : r₁ ≤ 1) (hr2 : r₂ ≤ 1) (hmu2 : mu.length ≤ 2)
    (hamb : IsAmbiguousTriple k (n' + 1) mu r₁ c₁ r₂ c₂) :
    ∃ a b, a + b = n' ∧ b < a ∧
      n' + 1 < (a + 1) + k ∧ n' + 1 < 2 * (b + 1) + k ∧
      ((b = 0 ∧ mu = [a]) ∨ (0 < b ∧ mu = [a, b])) ∧
      ((r₁ = 0 ∧ r₂ = 1) ∨ (r₁ = 1 ∧ r₂ = 0)) := by
  rcases hamb with ⟨hsz, h1, h2, hne, hD⟩
  have hcrit := (lemma4_ambiguous_triples_impl k (n' + 1) mu r₁ c₁ r₂ c₂ hk (by omega) hsz h1 h2 hne).1.mp
    ⟨hsz, h1, h2, hne, hD⟩
  have hrne : r₁ ≠ r₂ := by
    intro heq; subst heq
    rcases hne with h | h
    · exact h rfl
    · have := h1.2.1; have := h2.2.1; omega
  have h01 : (r₁ = 0 ∧ r₂ = 1) ∨ (r₁ = 1 ∧ r₂ = 0) := by omega
  have hc_lt : shapeRowLen mu 1 < shapeRowLen mu 0 := by
    rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := h2.2.2 0 rfl; rw [h2.2.1] at this; exact this
    · have := h1.2.2 0 rfl; rw [h1.2.1] at this; exact this
  have hcrit01 : n' + 1 < (shapeRowLen mu 0 + 1) + k ∧
      n' + 1 < 2 * (shapeRowLen mu 1 + 1) + k := by
    rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [rectSize] at hcrit
      rw [h1.2.1, h2.2.1] at hcrit; omega
    · simp only [rectSize] at hcrit
      rw [h1.2.1, h2.2.1] at hcrit; omega
  cases mu with
  | nil => simp [shapeRowLen] at hc_lt
  | cons a rest =>
      cases rest with
      | nil =>
          simp only [diagramSize, shapeRowLen] at hsz hc_lt hcrit01
          exact ⟨a, 0, by omega, by omega, by omega, by omega, Or.inl ⟨rfl, rfl⟩, h01⟩
      | cons b rest2 =>
          cases rest2 with
          | nil =>
              have hyd := h1.1
              simp only [IsYoungDiagram] at hyd
              simp only [diagramSize, shapeRowLen] at hsz hc_lt hcrit01
              exact ⟨a, b, by omega, by omega, by omega, by omega, Or.inr ⟨by omega, rfl⟩, h01⟩
          | cons _ _ => simp at hmu2

end SytHookConjectureRefutation.MaxLean
