/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache-2.0 license.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.MaxLeanTwoRowBalanced
import SytHookConjectureRefutation.MaxLeanTwoRowK6Data -- build-order serialization (prevents runner OOM)

/-!
# Pure-Kernel Masked Sparse `LTrie` Engine (`BMask` + `buildNextMasked`)

Evaluates sparse multi-layer two-row `k`-minor bitmask tries at full dense speed (`O(1)` per
node, zero `LTrie.union`, zero `List.foldl`, zero higher-order closures, 100% kernel `whnf`
cache hits):
* `BMask`: binary skeleton mask (`empty | leaf | node t b`);
* `buildBaseMasked`, `buildNextMasked`, `buildMaskedChain`: structural-on-mask bitmask DP;
* `checkMaskStep`, `checkMaskChain`: fused zero-allocation closure verifier proving every word
  in layer `r` is ballot and all its 1-deletions lie in layer `r - 1`;
* `checkMaskedTwoRowCover`: single-pass trie walk certifying `TwoRowCover k n C_out`;
* `checkMaskedTwoRowShapeSep`: zero-sort single-pass sibling check certifying two-row
  ambiguous-triple separation for shape `(a, b)`.

Pure core Lean 4 (zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only).
-/

@[expose] public section

namespace SytHookConjectureRefutation.MaxLean

open SytHookConjectureRefutation

/-! ### 1. Binary Skeleton Mask `BMask` and Fused Closure Checker -/

/-- Binary trie skeleton specifying the sparse active set of ballot words at a layer. -/
inductive BMask where
  | empty
  | leaf
  | node (t b : BMask)

def BMask.has : List RowDir → BMask → Bool
  | [], .leaf => true
  | .T :: ws, .node mt _ => mt.has ws
  | .B :: ws, .node _ mb => mb.has ws
  | _, _ => false

def BMask.sub : List RowDir → BMask → BMask
  | [], m => m
  | .T :: ps, .node mt _ => mt.sub ps
  | .B :: ps, .node _ mb => mb.sub ps
  | _, _ => .empty

def BMask.hasFlip (t b : Nat) : List RowDir → BMask → Bool
  | [], .leaf => true
  | .T :: ws, .node mt _ => mt.hasFlip (t + 1) b ws
  | .B :: ws, .node mt mb =>
      if b == t then mt.has ws else mb.hasFlip t (b + 1) ws
  | _, _ => false

def allDelsInMask (curM : BMask) (t b : Nat) (prevB : Bool) : List RowDir → Bool
  | [] => true
  | .B :: ws =>
      (if prevB then true else curM.has ws) &&
      allDelsInMask (curM.sub [.B]) t (b + 1) true ws
  | .T :: ws =>
      (if !prevB then true else curM.hasFlip t b ws) &&
      allDelsInMask (curM.sub [.T]) (t + 1) b false ws

def checkMaskStep (prevM : BMask) : BMask → List RowDir → Bool
  | .empty, _ => true
  | .leaf, revW =>
      let w := revW.reverse
      isBallotFromBool 0 0 w && allDelsInMask prevM 0 0 true w
  | .node mt mb, revW =>
      checkMaskStep prevM mt (.T :: revW) && checkMaskStep prevM mb (.B :: revW)

def checkMaskChain : BMask → List BMask → Bool
  | _, [] => true
  | m0, [m] => checkMaskStep m0 m []
  | m0, m :: mPrev :: ms => checkMaskStep mPrev m [] && checkMaskChain m0 (mPrev :: ms)

/-! ### 2. Masked `LTrie` Builders (`buildBaseMasked`, `buildNextMasked`, `buildMaskedChain`) -/

def buildBaseMasked : BMask → Nat → LTrie × Nat
  | .empty, idx => (.empty, idx)
  | .leaf, idx => (.leaf (1 <<< idx), idx + 1)
  | .node mt mb, idx =>
      let (lt, idx1) := buildBaseMasked mt idx
      let (lb, idx2) := buildBaseMasked mb idx1
      (.node lt lb, idx2)

def buildNextMasked (prev : LTrie) : BMask → List RowDir → LTrie
  | .empty, _ => .empty
  | .leaf, revW => .leaf (unionOnTrie prev 0 0 true revW.reverse 0)
  | .node mt mb, revW =>
      .node (buildNextMasked prev mt (.T :: revW))
            (buildNextMasked prev mb (.B :: revW))

def buildMaskedChain : BMask → List BMask → LTrie
  | m0, [] => (buildBaseMasked m0 0).1
  | m0, m :: ms => buildNextMasked (buildMaskedChain m0 ms) m []

/-- Exact structural skeleton match between `BMask` and `LTrie`. -/
def HasMaskShape : BMask → LTrie → Prop
  | .empty, .empty => True
  | .leaf, .leaf _ => True
  | .node mt mb, .node lt lb => HasMaskShape mt lt ∧ HasMaskShape mb lb
  | _, _ => False

/-! ### 3. Soundness of `BMask` Operations and `checkMaskStep` -/

theorem bmask_has_empty (w : List RowDir) : BMask.empty.has w = false := by
  cases w with
  | nil => rfl
  | cons d _ => cases d <;> rfl

theorem bmask_sub_empty (p : List RowDir) : BMask.empty.sub p = BMask.empty := by
  cases p with
  | nil => rfl
  | cons d _ => cases d <;> rfl

theorem bmask_sub_append (a b : List RowDir) (m : BMask) :
    m.sub (a ++ b) = (m.sub a).sub b := by
  induction a generalizing m with
  | nil => rfl
  | cons x xs ih =>
      cases x <;> cases m <;> simp [BMask.sub, bmask_sub_empty, ih]

theorem bmask_sub_has (p u : List RowDir) (m : BMask) :
    (m.sub p).has u = m.has (p ++ u) := by
  induction p generalizing m with
  | nil => rfl
  | cons d ps ih =>
      cases d <;> cases m <;> simp [BMask.sub, BMask.has, bmask_has_empty, ih]

theorem bmask_hasFlip_eq (t b : Nat) (ws : List RowDir) (m : BMask) :
    m.hasFlip t b ws = m.has (flipFirstNeg t b ws) := by
  induction ws generalizing t b m with
  | nil => cases m <;> rfl
  | cons d ws' ih =>
      cases d with
      | T =>
          cases m with
          | empty => rfl
          | leaf => rfl
          | node mt _ => simp only [BMask.hasFlip, flipFirstNeg, BMask.has, ih]
      | B =>
          cases m with
          | empty => simp only [BMask.hasFlip, flipFirstNeg]; split <;> rfl
          | leaf => simp only [BMask.hasFlip, flipFirstNeg]; split <;> rfl
          | node mt mb =>
              simp only [BMask.hasFlip, flipFirstNeg]
              by_cases h : b = t
              · simp [h, BMask.has]
              · simp [h, BMask.has, ih]

theorem allDelsInMask_spec (prevM : BMask) :
    ∀ (suf pref : List RowDir) (prevB : Bool),
      IsBallot (pref ++ suf) →
      (match pref.reverse with
       | [] => prevB = true
       | .B :: _ => prevB = true
       | .T :: _ => prevB = false) →
      (match pref.reverse with
       | [] => True
       | _ :: _ => prevM.has (ballotDelete (pref ++ suf) (pref.length - 1)) = true) →
      allDelsInMask (prevM.sub pref) (countDir .T pref) (countDir .B pref) prevB suf = true →
      ∀ j, j < suf.length → prevM.has (ballotDelete (pref ++ suf) (pref.length + j)) = true := by
  intro suf; induction suf with
  | nil => intro _ _ _ _ _ _ j hj; simp at hj
  | cons d ws ih =>
      intro pref prevB hb hprevB hprevOk hall j hj
      have hbal_split := (isBallotFrom_append_iff 0 0 pref (d :: ws)).mp hb
      have hb_pref : IsBallot pref := hbal_split.1
      have hg : listGetOpt (pref ++ d :: ws) pref.length = some d := by
        simpa [listGetOpt] using listGetOpt_append_right pref (d :: ws) 0
      have her : eraseAt (pref ++ d :: ws) pref.length = pref ++ ws := by
        rw [eraseAt_append_right pref (d :: ws) pref.length (Nat.le_refl _), Nat.sub_self]; rfl
      cases d with
      | B =>
          simp only [allDelsInMask, Bool.and_eq_true] at hall
          have h0 : prevM.has (ballotDelete (pref ++ .B :: ws) pref.length) = true := by
            cases hpb : prevB with
            | false =>
                have hcur := hall.1
                simp only [hpb, Bool.false_eq_true, ↓reduceIte, bmask_sub_has] at hcur
                simp only [ballotDelete, hg, her]; exact hcur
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
                    rw [hrev] at hprevOk
                    have hadj := ballotDelete_adj_eq rest.reverse ws RowDir.B
                    have hlen_r : rest.reverse.length = pref.length - 1 := by rw [hps]; simp
                    have hcat : rest.reverse ++ RowDir.B :: RowDir.B :: ws = pref ++ RowDir.B :: ws := by
                      rw [hps, List.append_assoc]; rfl
                    rw [hcat, hlen_r] at hadj
                    have hpos : 1 ≤ pref.length := by rw [hps]; simp
                    rw [show pref.length - 1 + 1 = pref.length by omega] at hadj
                    rwa [hadj]
          cases j with
          | zero => simpa using h0
          | succ j' =>
              have hcat : (pref ++ [.B]) ++ ws = pref ++ .B :: ws := by simp [List.append_assoc]
              have hsub_eq : (prevM.sub pref).sub [.B] = prevM.sub (pref ++ [.B]) := by
                rw [bmask_sub_append]
              have hcntT : countDir .T (pref ++ [.B]) = countDir .T pref := by
                rw [countDir_append]; simp [countDir]
              have hcntB : countDir .B (pref ++ [.B]) = countDir .B pref + 1 := by
                rw [countDir_append]; simp [countDir]
              have hrec := hall.2
              rw [hsub_eq, ← hcntT, ← hcntB] at hrec
              have hih := ih (pref ++ [.B]) true (by rwa [hcat]) (by simp)
                (by
                  rw [List.reverse_append]; simp only [List.reverse_cons, List.reverse_nil,
                    List.nil_append, List.cons_append, hcat]
                  have hl : (pref ++ [RowDir.B]).length - 1 = pref.length := by simp
                  rw [hl]; exact h0)
                hrec j' (by simp at hj; omega)
              rw [hcat] at hih
              simpa [List.length_append, show pref.length + 1 + j' = pref.length + (j' + 1) by omega] using hih
      | T =>
          simp only [allDelsInMask, Bool.and_eq_true] at hall
          have h0 : prevM.has (ballotDelete (pref ++ .T :: ws) pref.length) = true := by
            cases hpb : prevB with
            | true =>
                have hcur := hall.1
                simp only [hpb, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  bmask_hasFlip_eq, bmask_sub_has] at hcur
                simp only [ballotDelete, hg, her]
                rw [show flipFirstNeg 0 0 (pref ++ ws) =
                    pref ++ flipFirstNeg (countDir .T pref) (countDir .B pref) ws by
                  simpa using flipFirstNeg_append_of_isBallot 0 0 pref ws hb_pref]
                exact hcur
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
                    rw [hrev] at hprevOk
                    have hadj := ballotDelete_adj_eq rest.reverse ws RowDir.T
                    have hlen_r : rest.reverse.length = pref.length - 1 := by rw [hps]; simp
                    have hcat : rest.reverse ++ RowDir.T :: RowDir.T :: ws = pref ++ RowDir.T :: ws := by
                      rw [hps, List.append_assoc]; rfl
                    rw [hcat, hlen_r] at hadj
                    have hpos : 1 ≤ pref.length := by rw [hps]; simp
                    rw [show pref.length - 1 + 1 = pref.length by omega] at hadj
                    rwa [hadj]
          cases j with
          | zero => simpa using h0
          | succ j' =>
              have hcat : (pref ++ [.T]) ++ ws = pref ++ .T :: ws := by simp [List.append_assoc]
              have hsub_eq : (prevM.sub pref).sub [.T] = prevM.sub (pref ++ [.T]) := by
                rw [bmask_sub_append]
              have hcntT : countDir .T (pref ++ [.T]) = countDir .T pref + 1 := by
                rw [countDir_append]; simp [countDir]
              have hcntB : countDir .B (pref ++ [.T]) = countDir .B pref := by
                rw [countDir_append]; simp [countDir]
              have hrec := hall.2
              rw [hsub_eq, ← hcntT, ← hcntB] at hrec
              have hih := ih (pref ++ [.T]) false (by rwa [hcat]) (by simp)
                (by
                  rw [List.reverse_append]; simp only [List.reverse_cons, List.reverse_nil,
                    List.nil_append, List.cons_append, hcat]
                  have hl : (pref ++ [RowDir.T]).length - 1 = pref.length := by simp
                  rw [hl]; exact h0)
                hrec j' (by simp at hj; omega)
              rw [hcat] at hih
              simpa [List.length_append, show pref.length + 1 + j' = pref.length + (j' + 1) by omega] using hih

theorem checkMaskStep_spec (prevM : BMask) :
    ∀ (m : BMask) (revW : List RowDir),
      checkMaskStep prevM m revW = true →
      ∀ suf, m.has suf = true →
        IsBallot (revW.reverse ++ suf) ∧
        ∀ i, i < (revW.reverse ++ suf).length →
          prevM.has (ballotDelete (revW.reverse ++ suf) i) = true := by
  intro m; induction m with
  | empty => intro _ _ suf hs; rw [bmask_has_empty] at hs; cases hs
  | leaf =>
      intro revW hok suf hs
      cases suf with
      | nil =>
          simp only [List.append_nil]
          simp only [checkMaskStep, Bool.and_eq_true] at hok
          have hb : IsBallot revW.reverse := isBallotFrom_of_bool 0 0 _ hok.1
          refine ⟨hb, fun i hi => ?_⟩
          have h := allDelsInMask_spec prevM revW.reverse [] true (by simpa using hb) rfl trivial
            (by simpa [BMask.sub, countDir] using hok.2) i hi
          simpa using h
      | cons _ _ => simp [BMask.has] at hs
  | node mt mb iht ihb =>
      intro revW hok suf hs
      simp only [checkMaskStep, Bool.and_eq_true] at hok
      cases suf with
      | nil => simp [BMask.has] at hs
      | cons d ws =>
          have hcat : (d :: revW).reverse ++ ws = revW.reverse ++ d :: ws := by
            simp [List.append_assoc]
          cases d with
          | T =>
              have h := iht (.T :: revW) hok.1 ws hs
              rwa [hcat] at h
          | B =>
              have h := ihb (.B :: revW) hok.2 ws hs
              rwa [hcat] at h

/-! ### 4. Soundness of `buildBaseMasked`, `buildNextMasked`, and `buildMaskedChain` -/

theorem eq_of_one_shiftLeft_testBit {a b : Nat} (h : (1 <<< a).testBit b = true) : b = a := by
  rw [Nat.testBit_shiftLeft] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  by_cases hne : b = a
  · exact hne
  · exfalso
    have hpos : 1 ≤ b - a := by omega
    have hlt1 : 1 < 2 ^ (b - a) := calc
      1 < 2 ^ 1 := by omega
      _ ≤ 2 ^ (b - a) := Nat.pow_le_pow_right (by omega) hpos
    have hf := Nat.testBit_lt_two_pow hlt1
    rw [hf] at h; cases h.2

theorem buildBaseMasked_props :
    ∀ (m : BMask) (idx : Nat),
      idx ≤ (buildBaseMasked m idx).2 ∧
      HasMaskShape m (buildBaseMasked m idx).1 ∧
      (∀ w, m.has w = true →
        ∃ j, idx ≤ j ∧ j < (buildBaseMasked m idx).2 ∧
          (buildBaseMasked m idx).1.get w = 1 <<< j) ∧
      (∀ w₁ w₂ j, m.has w₁ = true → m.has w₂ = true →
        (buildBaseMasked m idx).1.get w₁ = 1 <<< j →
        (buildBaseMasked m idx).1.get w₂ = 1 <<< j → w₁ = w₂) := by
  intro m; induction m with
  | empty =>
      intro idx
      refine ⟨Nat.le_refl _, trivial, ?_, ?_⟩
      · intro w hw; rw [bmask_has_empty] at hw; cases hw
      · intro w₁ _ _ hw1; rw [bmask_has_empty] at hw1; cases hw1
  | leaf =>
      intro idx
      refine ⟨by simp [buildBaseMasked], trivial, ?_, ?_⟩
      · intro w hw
        cases w with
        | nil => exact ⟨idx, Nat.le_refl _, by simp [buildBaseMasked], rfl⟩
        | cons _ _ => simp [BMask.has] at hw
      · intro w₁ w₂ _ hw1 hw2 _ _
        cases w₁ with
        | nil => cases w₂ with | nil => rfl | cons _ _ => simp [BMask.has] at hw2
        | cons _ _ => simp [BMask.has] at hw1
  | node mt mb iht ihb =>
      intro idx
      rcases iht idx with ⟨ht_le, ht_sh, ht_get, ht_uniq⟩
      let idx1 := (buildBaseMasked mt idx).2
      rcases ihb idx1 with ⟨hb_le, hb_sh, hb_get, hb_uniq⟩
      refine ⟨Nat.le_trans ht_le hb_le, ⟨ht_sh, hb_sh⟩, ?_, ?_⟩
      · intro w hw
        cases w with
        | nil => simp [BMask.has] at hw
        | cons d ws =>
            cases d with
            | T =>
                rcases ht_get ws hw with ⟨j, h1, h2, hg⟩
                exact ⟨j, h1, Nat.lt_of_lt_of_le h2 hb_le, hg⟩
            | B =>
                rcases hb_get ws hw with ⟨j, h1, h2, hg⟩
                exact ⟨j, Nat.le_trans ht_le h1, h2, hg⟩
      · intro w₁ w₂ j hw1 hw2 hg1 hg2
        cases w₁ with
        | nil => simp [BMask.has] at hw1
        | cons d₁ ws₁ =>
            cases w₂ with
            | nil => simp [BMask.has] at hw2
            | cons d₂ ws₂ =>
                cases d₁ <;> cases d₂
                · exact congrArg (.T :: ·) (ht_uniq ws₁ ws₂ j hw1 hw2 hg1 hg2)
                · exfalso
                  rcases ht_get ws₁ hw1 with ⟨j₁, _, hlt1, h1⟩
                  rcases hb_get ws₂ hw2 with ⟨j₂, hge2, _, h2⟩
                  have hj1 : j = j₁ := eq_of_one_shiftLeft_testBit (by rw [h1.symm.trans hg1]; simp)
                  have hj2 : j = j₂ := eq_of_one_shiftLeft_testBit (by rw [h2.symm.trans hg2]; simp)
                  omega
                · exfalso
                  rcases hb_get ws₁ hw1 with ⟨j₁, hge1, _, h1⟩
                  rcases ht_get ws₂ hw2 with ⟨j₂, _, hlt2, h2⟩
                  have hj1 : j = j₁ := eq_of_one_shiftLeft_testBit (by rw [h1.symm.trans hg1]; simp)
                  have hj2 : j = j₂ := eq_of_one_shiftLeft_testBit (by rw [h2.symm.trans hg2]; simp)
                  omega
                · exact congrArg (.B :: ·) (hb_uniq ws₁ ws₂ j hw1 hw2 hg1 hg2)

theorem hasMaskShape_sub {m : BMask} {tr : LTrie} (hsh : HasMaskShape m tr) (p : List RowDir) :
    HasMaskShape (m.sub p) (tr.sub p) := by
  induction p generalizing m tr with
  | nil => exact hsh
  | cons d ps ih =>
      cases m with
      | empty =>
          cases tr with
          | empty => simp [bmask_sub_empty, ltrie_sub_empty, HasMaskShape]
          | leaf _ => exact False.elim hsh
          | node _ _ => exact False.elim hsh
      | leaf =>
          cases tr with
          | empty => exact False.elim hsh
          | leaf _ => simp [BMask.sub, LTrie.sub, HasMaskShape]
          | node _ _ => exact False.elim hsh
      | node mt mb =>
          cases tr with
          | empty => exact False.elim hsh
          | leaf _ => exact False.elim hsh
          | node lt lb =>
              cases d with
              | T => exact ih hsh.1
              | B => exact ih hsh.2

theorem hasMaskShape_buildNextMasked (prev : LTrie) (m : BMask) (revW : List RowDir) :
    HasMaskShape m (buildNextMasked prev m revW) := by
  induction m generalizing revW with
  | empty => trivial
  | leaf => trivial
  | node mt mb iht ihb => exact ⟨iht (.T :: revW), ihb (.B :: revW)⟩

theorem buildNextMasked_get (prev : LTrie) :
    ∀ (m : BMask) (revW w : List RowDir),
      m.has w = true →
      (buildNextMasked prev m revW).get w =
        unionOnTrie prev 0 0 true (revW.reverse ++ w) 0 := by
  intro m; induction m with
  | empty => intro _ w hw; rw [bmask_has_empty] at hw; cases hw
  | leaf =>
      intro revW w hw
      cases w with
      | nil => simp [buildNextMasked, LTrie.get]
      | cons _ _ => simp [BMask.has] at hw
  | node mt mb iht ihb =>
      intro revW w hw
      cases w with
      | nil => simp [BMask.has] at hw
      | cons d ws =>
          cases d with
          | T =>
              simp only [buildNextMasked, LTrie.get]
              rw [iht (.T :: revW) ws hw]; simp [List.append_assoc]
          | B =>
              simp only [buildNextMasked, LTrie.get]
              rw [ihb (.B :: revW) ws hw]; simp [List.append_assoc]

/-- Sparse-trie version of `testBit_unionOnTrie`: works for ANY sparse `prev` matching `prevM`
whenever every 1-deletion of `pref ++ suf` is present in `prevM`! -/
theorem testBit_unionOnTrie_masked (prevM : BMask) (prev : LTrie) (hsh : HasMaskShape prevM prev)
    (pref suf : List RowDir) (prevB : Bool) (acc bit : Nat)
    (hb : IsBallot (pref ++ suf))
    (hdels : ∀ i, i < (pref ++ suf).length → prevM.has (ballotDelete (pref ++ suf) i) = true)
    (hprevB :
      match pref.reverse with
      | [] => prevB = true
      | .B :: _ => prevB = true
      | .T :: _ => prevB = false)
    (hacc_prev :
      match pref.reverse with
      | [] => True
      | _ :: _ =>
          ((prev.get (ballotDelete (pref ++ suf) (pref.length - 1))).testBit bit = true →
            acc.testBit bit = true)) :
    (unionOnTrie (prev.sub pref) (countDir .T pref) (countDir .B pref) prevB suf acc).testBit bit = true ↔
    acc.testBit bit = true ∨
      ∃ j, j < suf.length ∧
        (prev.get (ballotDelete (pref ++ suf) (pref.length + j))).testBit bit = true := by
  induction suf generalizing pref prevB acc with
  | nil => simp [unionOnTrie]
  | cons d ws ih =>
      have hbal_split := (isBallotFrom_append_iff 0 0 pref (d :: ws)).mp hb
      have hb_pref : IsBallot pref := hbal_split.1
      have hg : listGetOpt (pref ++ d :: ws) pref.length = some d := by
        simpa [listGetOpt] using listGetOpt_append_right pref (d :: ws) 0
      have her : eraseAt (pref ++ d :: ws) pref.length = pref ++ ws := by
        rw [eraseAt_append_right pref (d :: ws) pref.length (Nat.le_refl _), Nat.sub_self]; rfl
      -- Key sparse-trie lemma: if `ws = d2 :: ws2`, deleting index `pref.length + 1` leaves
      -- prefix `pref ++ [d]` intact, forcing `prev.sub pref` to be `.node lt lb`!
      have hsub_node_of_cons : ∀ d2 ws2, ws = d2 :: ws2 →
          ∃ lt lb, prev.sub pref = .node lt lb := by
        intro d2 ws2 hws
        subst hws
        have hb_pd : IsBallot (pref ++ [d]) := by
          have hcat0 : (pref ++ [d]) ++ d2 :: ws2 = pref ++ d :: d2 :: ws2 := by simp [List.append_assoc]
          have hsplit := (isBallotFrom_append_iff 0 0 (pref ++ [d]) (d2 :: ws2)).mp (by rw [hcat0]; exact hb)
          exact hsplit.1
        have hidx_lt : pref.length + 1 < (pref ++ d :: d2 :: ws2).length := by simp
        have hmem := hdels (pref.length + 1) hidx_lt
        have hcat_pd : pref ++ d :: d2 :: ws2 = (pref ++ [d]) ++ d2 :: ws2 := by
          simp [List.append_assoc]
        have hg2 : listGetOpt ((pref ++ [d]) ++ d2 :: ws2) (pref ++ [d]).length = some d2 := by
          simpa [listGetOpt] using listGetOpt_append_right (pref ++ [d]) (d2 :: ws2) 0
        have her2 : eraseAt ((pref ++ [d]) ++ d2 :: ws2) (pref ++ [d]).length = (pref ++ [d]) ++ ws2 := by
          rw [eraseAt_append_right (pref ++ [d]) (d2 :: ws2) (pref ++ [d]).length (Nat.le_refl _),
              Nat.sub_self]; rfl
        have hdel_pref : ∃ tail, ballotDelete (pref ++ d :: d2 :: ws2) (pref.length + 1) = pref ++ d :: tail := by
          rw [hcat_pd, show pref.length + 1 = (pref ++ [d]).length by simp]
          simp only [ballotDelete, hg2, her2]
          cases d2 with
          | B => exact ⟨ws2, by simp [List.append_assoc]⟩
          | T =>
              rw [show flipFirstNeg 0 0 ((pref ++ [d]) ++ ws2) =
                  (pref ++ [d]) ++ flipFirstNeg (countDir RowDir.T (pref ++ [d])) (countDir RowDir.B (pref ++ [d])) ws2 by
                simpa using flipFirstNeg_append_of_isBallot 0 0 (pref ++ [d]) ws2 hb_pd]
              exact ⟨flipFirstNeg (countDir RowDir.T (pref ++ [d])) (countDir RowDir.B (pref ++ [d])) ws2,
                by simp [List.append_assoc]⟩
        rcases hdel_pref with ⟨tail, htail⟩
        rw [htail, ← bmask_sub_has] at hmem
        have hsh_sub := hasMaskShape_sub hsh pref
        cases hm : prevM.sub pref with
        | empty => rw [hm, bmask_has_empty] at hmem; cases hmem
        | leaf => rw [hm] at hmem; simp [BMask.has] at hmem
        | node _ _ =>
            rw [hm] at hsh_sub
            cases hp : prev.sub pref with
            | empty => rw [hp] at hsh_sub; exact False.elim hsh_sub
            | leaf _ => rw [hp] at hsh_sub; exact False.elim hsh_sub
            | node lt lb => exact ⟨lt, lb, rfl⟩
      cases d with
      | B =>
          have hcur_val : (prev.sub pref).get ws = prev.get (ballotDelete (pref ++ .B :: ws) pref.length) := by
            simp only [ballotDelete, hg, her]; exact ltrie_sub_get pref ws prev
          let stepBit := if prevB then acc else acc ||| (prev.sub pref).get ws
          have hstep_iff : stepBit.testBit bit = true ↔
              acc.testBit bit = true ∨
                (prev.get (ballotDelete (pref ++ .B :: ws) pref.length)).testBit bit = true := by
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
                        subst hp0; have := hbal_split.2.1; simp [countDir] at this
                    | cons last rest =>
                        have hlastB : last = .B := by
                          rw [hrev] at hprevB; cases last with
                          | B => rfl | T => rw [hpb] at hprevB; cases hprevB
                        subst hlastB
                        have hps : pref = rest.reverse ++ [.B] := by
                          have := congrArg List.reverse hrev; simpa using this
                        rw [hrev] at hacc_prev
                        apply hacc_prev
                        have hadj := ballotDelete_adj_eq rest.reverse ws RowDir.B
                        have hlen_r : rest.reverse.length = pref.length - 1 := by rw [hps]; simp
                        have hcat : rest.reverse ++ .B :: .B :: ws = pref ++ .B :: ws := by
                          rw [hps, List.append_assoc]; rfl
                        rw [hcat, hlen_r] at hadj
                        have hpos : 1 ≤ pref.length := by rw [hps]; simp
                        rw [show pref.length - 1 + 1 = pref.length by omega] at hadj
                        rwa [← hadj]
          cases ws with
          | nil =>
              have hunion_eq : unionOnTrie (prev.sub pref) (countDir .T pref) (countDir .B pref) prevB [.B] acc = stepBit := by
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
              rcases hsub_node_of_cons d2 ws2 rfl with ⟨lt, lb, hsub_eq⟩
              have hsub_ext : prev.sub (pref ++ [.B]) = lb := by
                rw [ltrie_sub_append, hsub_eq]; rfl
              have hcat_ws : (pref ++ [.B]) ++ (d2 :: ws2) = pref ++ .B :: d2 :: ws2 := by
                simp [List.append_assoc]
              have hih_res := ih (pref ++ [.B]) true stepBit
                (by rwa [hcat_ws]) (by intro i hi; rw [hcat_ws] at hi ⊢; exact hdels i hi) (by simp)
                (by
                  rw [List.reverse_append]; simp only [List.reverse_cons, List.reverse_nil,
                    List.nil_append, List.cons_append]
                  intro hdel; rw [hcat_ws] at hdel
                  have hlen1 : (pref ++ [RowDir.B]).length - 1 = pref.length := by simp
                  rw [hlen1] at hdel; exact hstep_iff.mpr (Or.inr hdel))
              rw [hsub_ext, hcat_ws] at hih_res
              have hcntT : countDir .T (pref ++ [.B]) = countDir .T pref := by
                rw [countDir_append]; simp [countDir]
              have hcntB : countDir .B (pref ++ [.B]) = countDir .B pref + 1 := by
                rw [countDir_append]; simp [countDir]
              rw [hcntT, hcntB] at hih_res
              have hunion_step : unionOnTrie (prev.sub pref) (countDir .T pref) (countDir .B pref)
                  prevB (.B :: d2 :: ws2) acc =
                  unionOnTrie lb (countDir .T pref) (countDir .B pref + 1) true (d2 :: ws2) stepBit := by
                rw [hsub_eq]; simp [unionOnTrie, stepBit, hsub_eq]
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
          have hcur_val : (prev.sub pref).getFlip (countDir .T pref) (countDir .B pref) ws =
              prev.get (ballotDelete (pref ++ .T :: ws) pref.length) := by
            simp only [ballotDelete, hg, her]
            rw [show flipFirstNeg 0 0 (pref ++ ws) =
                pref ++ flipFirstNeg (countDir .T pref) (countDir .B pref) ws by
              simpa using flipFirstNeg_append_of_isBallot 0 0 pref ws hb_pref]
            rw [ltrie_getFlip_eq, ltrie_sub_get]
          let stepBit := if !prevB then acc else acc ||| (prev.sub pref).getFlip (countDir .T pref) (countDir .B pref) ws
          have hstep_iff : stepBit.testBit bit = true ↔
              acc.testBit bit = true ∨
                (prev.get (ballotDelete (pref ++ .T :: ws) pref.length)).testBit bit = true := by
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
                        have hlastT : last = .T := by
                          rw [hrev] at hprevB; cases last with
                          | T => rfl | B => rw [hpb] at hprevB; cases hprevB
                        subst hlastT
                        have hps : pref = rest.reverse ++ [.T] := by
                          have := congrArg List.reverse hrev; simpa using this
                        rw [hrev] at hacc_prev
                        apply hacc_prev
                        have hadj := ballotDelete_adj_eq rest.reverse ws RowDir.T
                        have hlen_r : rest.reverse.length = pref.length - 1 := by rw [hps]; simp
                        have hcat : rest.reverse ++ .T :: .T :: ws = pref ++ .T :: ws := by
                          rw [hps, List.append_assoc]; rfl
                        rw [hcat, hlen_r] at hadj
                        have hpos : 1 ≤ pref.length := by rw [hps]; simp
                        rw [show pref.length - 1 + 1 = pref.length by omega] at hadj
                        rwa [← hadj]
          cases ws with
          | nil =>
              have hunion_eq : unionOnTrie (prev.sub pref) (countDir .T pref) (countDir .B pref) prevB [.T] acc = stepBit := by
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
              rcases hsub_node_of_cons d2 ws2 rfl with ⟨lt, lb, hsub_eq⟩
              have hsub_ext : prev.sub (pref ++ [.T]) = lt := by
                rw [ltrie_sub_append, hsub_eq]; rfl
              have hcat_ws : (pref ++ [.T]) ++ (d2 :: ws2) = pref ++ .T :: d2 :: ws2 := by
                simp [List.append_assoc]
              have hih_res := ih (pref ++ [.T]) false stepBit
                (by rwa [hcat_ws]) (by intro i hi; rw [hcat_ws] at hi ⊢; exact hdels i hi) (by simp)
                (by
                  rw [List.reverse_append]; simp only [List.reverse_cons, List.reverse_nil,
                    List.nil_append, List.cons_append]
                  intro hdel; rw [hcat_ws] at hdel
                  have hlen1 : (pref ++ [RowDir.T]).length - 1 = pref.length := by simp
                  rw [hlen1] at hdel; exact hstep_iff.mpr (Or.inr hdel))
              rw [hsub_ext, hcat_ws] at hih_res
              have hcntT : countDir .T (pref ++ [.T]) = countDir .T pref + 1 := by
                rw [countDir_append]; simp [countDir]
              have hcntB : countDir .B (pref ++ [.T]) = countDir .B pref := by
                rw [countDir_append]; simp [countDir]
              rw [hcntT, hcntB] at hih_res
              have hunion_step : unionOnTrie (prev.sub pref) (countDir .T pref) (countDir .B pref)
                  prevB (.T :: d2 :: ws2) acc =
                  unionOnTrie lt (countDir .T pref + 1) (countDir .B pref) false (d2 :: ws2) stepBit := by
                rw [hsub_eq]; simp [unionOnTrie, stepBit, hsub_eq]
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

/-- Top-level mask of a chain `m0 :: ms` (returns `m0` when `ms = []`, else head of `ms`). -/
def chainTopMask (m0 : BMask) : List BMask → BMask
  | [] => m0
  | m :: _ => m

theorem hasMaskShape_buildMaskedChain (m0 : BMask) (ms : List BMask) :
    HasMaskShape (chainTopMask m0 ms) (buildMaskedChain m0 ms) := by
  cases ms with
  | nil => exact (buildBaseMasked_props m0 0).2.1
  | cons m rest => exact hasMaskShape_buildNextMasked _ m []

/-- Master bit characterization of `buildMaskedChain m0 ms` (`k = ms.length`). -/
theorem buildMaskedChain_testBit_iff (m0 : BMask) :
    ∀ (ms : List BMask),
      checkMaskChain m0 ms = true →
      ∀ w, (chainTopMask m0 ms).has w = true → ∀ j : Nat,
        (((buildMaskedChain m0 ms).get w).testBit j = true ↔
         ∃ u, m0.has u = true ∧ (buildBaseMasked m0 0).1.get u = 1 <<< j ∧
           IsWordKMinor ms.length w u) := by
  intro ms; induction ms with
  | nil =>
      intro _ w hw j
      simp only [buildMaskedChain, List.length_nil]
      rcases (buildBaseMasked_props m0 0).2.2.1 w hw with ⟨j0, _, _, hg0⟩
      constructor
      · intro htb
        rw [hg0] at htb
        have hjeq : j = j0 := eq_of_one_shiftLeft_testBit htb
        subst hjeq
        exact ⟨w, hw, hg0, IsWordKMinor.zero w⟩
      · rintro ⟨u, hu, hgu, hkm⟩
        cases hkm
        rw [hgu]; simp
  | cons m rest ih =>
      intro hchk w hw j
      have hstep : checkMaskStep (chainTopMask m0 rest) m [] = true ∧
          checkMaskChain m0 rest = true := by
        cases rest with
        | nil => exact ⟨hchk, rfl⟩
        | cons mPrev ms' =>
            simp only [checkMaskChain, Bool.and_eq_true] at hchk
            exact hchk
      have hsp := checkMaskStep_spec (chainTopMask m0 rest) m [] hstep.1 w hw
      simp only [List.reverse_nil, List.nil_append] at hsp
      have hsh_prev := hasMaskShape_buildMaskedChain m0 rest
      simp only [buildMaskedChain]
      rw [buildNextMasked_get _ m [] w hw]
      simp only [List.reverse_nil, List.nil_append]
      have htb := testBit_unionOnTrie_masked (chainTopMask m0 rest) (buildMaskedChain m0 rest)
        hsh_prev [] w true 0 j (by simpa using hsp.1) (by simpa using hsp.2) rfl trivial
      simp only [LTrie.sub, countDir, List.nil_append, List.length_nil, Nat.zero_add,
        Nat.zero_testBit, Bool.false_eq_true, false_or] at htb
      rw [htb]
      constructor
      · rintro ⟨i, hi, hbit⟩
        rcases (ih hstep.2 (ballotDelete w i) (hsp.2 i hi) j).mp hbit with ⟨u, hu, hgu, hkm⟩
        exact ⟨u, hu, hgu, IsWordKMinor.succ i hi hkm⟩
      · rintro ⟨u, hu, hgu, hkm⟩
        cases hkm with
        | succ i hi hrest =>
            exact ⟨i, hi, (ih hstep.2 (ballotDelete w i) (hsp.2 i hi) j).mpr ⟨u, hu, hgu, hrest⟩⟩

theorem buildMaskedChain_get_eq_of_equalMinorSets {m0 : BMask} {ms : List BMask}
    (hchk : checkMaskChain m0 ms = true)
    {w₁ w₂ : List RowDir}
    (hb1 : IsBallot w₁) (hb2 : IsBallot w₂)
    (hm1 : (chainTopMask m0 ms).has w₁ = true) (hm2 : (chainTopMask m0 ms).has w₂ = true)
    (heq : EqualMinorSets ms.length (ballotTableau w₁) (ballotTableau w₂)) :
    (buildMaskedChain m0 ms).get w₁ = (buildMaskedChain m0 ms).get w₂ := by
  have hw := wordMinor_iff_of_equalMinorSets hb1 hb2 heq
  apply Nat.eq_of_testBit_eq
  intro j
  have b1 := buildMaskedChain_testBit_iff m0 ms hchk w₁ hm1 j
  have b2 := buildMaskedChain_testBit_iff m0 ms hchk w₂ hm2 j
  cases h1 : ((buildMaskedChain m0 ms).get w₁).testBit j <;>
  cases h2 : ((buildMaskedChain m0 ms).get w₂).testBit j
  · rfl
  · rcases b2.mp h2 with ⟨u, hu, hgu, hkm⟩
    have := b1.mpr ⟨u, hu, hgu, (hw u).mpr hkm⟩; rw [h1] at this; cases this
  · rcases b1.mp h1 with ⟨u, hu, hgu, hkm⟩
    have := b2.mpr ⟨u, hu, hgu, (hw u).mp hkm⟩; rw [h2] at this; cases this
  · rfl

/-! ### 5. Single-Pass `TwoRowCover` Refinement and Zero-Sort Sibling Triple Separation -/

/-- Single-pass walk collecting all `(value, word)` pairs from an `LTrie` without `LTrie.get`. -/
def collectTrieWithWord : LTrie → List RowDir → List (Nat × List RowDir) → List (Nat × List RowDir)
  | .empty, _, acc => acc
  | .leaf v, revW, acc => (v, revW.reverse) :: acc
  | .node lt lb, revW, acc =>
      collectTrieWithWord lt (.T :: revW) (collectTrieWithWord lb (.B :: revW) acc)

theorem mem_collectTrieWithWord_of_has :
    ∀ (m : BMask) (tr : LTrie) (revW : List RowDir) (acc : List (Nat × List RowDir)),
      HasMaskShape m tr →
      ∀ suf, m.has suf = true →
        (tr.get suf, revW.reverse ++ suf) ∈ collectTrieWithWord tr revW acc := by
  have hacc : ∀ (tr : LTrie) (revW : List RowDir) (acc : List (Nat × List RowDir)) p,
      p ∈ acc → p ∈ collectTrieWithWord tr revW acc := by
    intro tr; induction tr with
    | empty => intro _ _ _ hp; exact hp
    | leaf _ => intro _ _ _ hp; exact List.mem_cons_of_mem _ hp
    | node lt lb iht ihb =>
        intro revW acc p hp
        exact iht (.T :: revW) _ p (ihb (.B :: revW) acc p hp)
  intro m; induction m with
  | empty => intro _ _ _ _ suf hs; rw [bmask_has_empty] at hs; cases hs
  | leaf =>
      intro tr revW acc hsh suf hs
      cases tr with
      | empty => exact False.elim hsh
      | node _ _ => exact False.elim hsh
      | leaf v =>
          cases suf with
          | nil => simp [collectTrieWithWord, LTrie.get]
          | cons _ _ => simp [BMask.has] at hs
  | node mt mb iht ihb =>
      intro tr revW acc hsh suf hs
      cases tr with
      | empty => exact False.elim hsh
      | leaf _ => exact False.elim hsh
      | node lt lb =>
          cases suf with
          | nil => simp [BMask.has] at hs
          | cons d ws =>
              have hcat : (d :: revW).reverse ++ ws = revW.reverse ++ d :: ws := by
                simp [List.append_assoc]
              cases d with
              | T =>
                  have h := iht lt (.T :: revW) (collectTrieWithWord lb (.B :: revW) acc) hsh.1 ws hs
                  rwa [hcat] at h
              | B =>
                  have h := ihb lb (.B :: revW) acc hsh.2 ws hs
                  rw [hcat] at h
                  exact hacc lt (.T :: revW) _ _ h

/-- Single-pass masked `TwoRowCover` refinement checker:
1. Verifies mask chain closure (`checkMaskChain`);
2. Verifies every word in `C` is present in `chainTopMask m0 ms`;
3. Walks `buildMaskedChain m0 ms` ONCE via `collectTrieWithWord`, sorts, and checks `= C_out`! -/
def checkMaskedTwoRowCover (m0 : BMask) (ms : List BMask)
    (C C_out : List (List (List RowDir))) : Bool :=
  let mTop := chainTopMask m0 ms
  checkMaskChain m0 ms &&
  C.all (fun cls => cls.all fun w => mTop.has w) &&
  let sorted := sortWordKeyed (collectTrieWithWord (buildMaskedChain m0 ms) [] [])
  isSortedWordKeyed sorted &&
  decide (groupWordRuns sorted = C_out)

theorem twoRowCover_of_checkMasked (n : Nat) (m0 : BMask) (ms : List BMask)
    {C C_out : List (List (List RowDir))}
    (hC : TwoRowCover ms.length n C)
    (hok : checkMaskedTwoRowCover m0 ms C C_out = true) :
    TwoRowCover ms.length n C_out := by
  simp only [checkMaskedTwoRowCover, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hchain, hcovMask⟩, hsorted, heq_out⟩
  intro w₁ w₂ hb1 hb2 hl1 hl2 hne heq
  rcases hC w₁ w₂ hb1 hb2 hl1 hl2 hne heq with ⟨cls, hcls, hw1c, hw2c⟩
  have hm1 : (chainTopMask m0 ms).has w₁ = true := hcovMask cls hcls w₁ hw1c
  have hm2 : (chainTopMask m0 ms).has w₂ = true := hcovMask cls hcls w₂ hw2c
  let tr := buildMaskedChain m0 ms
  have hsh := hasMaskShape_buildMaskedChain m0 ms
  have hget_eq : tr.get w₁ = tr.get w₂ :=
    buildMaskedChain_get_eq_of_equalMinorSets hchain hb1 hb2 hm1 hm2 heq
  let key := tr.get w₁
  have hmem1_raw : (key, w₁) ∈ collectTrieWithWord tr [] [] := by
    simpa [key] using mem_collectTrieWithWord_of_has (chainTopMask m0 ms) tr [] [] hsh w₁ hm1
  have hmem2_raw : (key, w₂) ∈ collectTrieWithWord tr [] [] := by
    have h := mem_collectTrieWithWord_of_has (chainTopMask m0 ms) tr [] [] hsh w₂ hm2
    simp only [List.reverse_nil, List.nil_append] at h
    rwa [hget_eq.symm] at h
  let sorted := sortWordKeyed (collectTrieWithWord tr [] [])
  have hsorted' : isSortedWordKeyed sorted = true := hsorted
  have heq_out' : groupWordRuns sorted = C_out := heq_out
  have hm1s : (key, w₁) ∈ sorted := (mem_sortWordKeyed _ _).mpr hmem1_raw
  have hm2s : (key, w₂) ∈ sorted := (mem_sortWordKeyed _ _).mpr hmem2_raw
  rw [← heq_out']
  cases hxs : sorted with
  | nil => rw [hxs] at hm1s; cases hm1s
  | cons p rest =>
      rcases p with ⟨k0, w0⟩
      rw [hxs] at hsorted' hm1s hm2s
      have hs' : isSortedWordKeyed ((k0, []) :: rest) = true := by
        cases rest with
        | nil => rfl
        | cons q qs =>
            simp only [isSortedWordKeyed, Bool.and_eq_true, decide_eq_true_eq] at hsorted' ⊢
            exact hsorted'
      simp only [groupWordRuns]
      apply groupWordRunsAux_cover rest k0 [w0] hs' hne
      · rcases List.mem_cons.mp hm1s with heq1 | hr1
        · injection heq1 with hk hw; subst hk; subst hw; exact Or.inl ⟨rfl, List.mem_cons_self ..⟩
        · exact Or.inr hr1
      · rcases List.mem_cons.mp hm2s with heq2 | hr2
        · injection heq2 with hk hw; subst hk; subst hw; exact Or.inl ⟨rfl, List.mem_cons_self ..⟩
        · exact Or.inr hr2

/-- Check that every ballot word `w` of shape `(ta, tb)` has BOTH `w ++ [T]` and `w ++ [B]` in `m`. -/
def checkShapeHasBoth (ta tb : Nat) : Nat → Nat → Nat → BMask → Bool
  | 0, _, _, .node .leaf .leaf => true
  | 0, _, _, _ => false
  | rem + 1, t, b, .node mt mb =>
      (if t < ta then checkShapeHasBoth ta tb rem (t + 1) b mt else true) &&
      (if b < tb && b < t then checkShapeHasBoth ta tb rem t (b + 1) mb else true)
  | _ + 1, _, _, _ => false

theorem checkShapeHasBoth_spec (ta tb : Nat) :
    ∀ (rem t b : Nat) (m : BMask),
      checkShapeHasBoth ta tb rem t b m = true →
      ∀ w, IsBallotFrom t b w →
        t + countDir .T w = ta → b + countDir .B w = tb → w.length = rem →
        m.has (w ++ [.T]) = true ∧ m.has (w ++ [.B]) = true := by
  intro rem; induction rem with
  | zero =>
      intro t b m hok w _ _ _ hl
      cases w with
      | nil =>
          cases m with
          | empty => simp [checkShapeHasBoth] at hok
          | leaf => simp [checkShapeHasBoth] at hok
          | node mt mb =>
              cases mt <;> cases mb <;> first | exact ⟨rfl, rfl⟩ | simp [checkShapeHasBoth] at hok
      | cons _ _ => simp at hl
  | succ rem' ih =>
      intro t b m hok w hb ht hc hl
      cases w with
      | nil => simp at hl
      | cons d ws =>
          cases m with
          | empty => simp [checkShapeHasBoth] at hok
          | leaf => simp [checkShapeHasBoth] at hok
          | node mt mb =>
              simp only [checkShapeHasBoth, Bool.and_eq_true] at hok
              cases d with
              | T =>
                  have hlt : t < ta := by simp [countDir] at ht; omega
                  have hm := hok.1; simp only [hlt, ↓reduceIte] at hm
                  exact ih (t + 1) b mt hm ws hb
                    (by simp [countDir] at ht; omega) (by simpa [countDir] using hc)
                    (by simp at hl; omega)
              | B =>
                  have hbt : b < t := hb.1
                  have hlt : b < tb := by simp [countDir] at hc; omega
                  have hm := hok.2
                  simp only [hlt, hbt, decide_true] at hm
                  exact ih t (b + 1) mb hm ws hb.2
                    (by simpa [countDir] using ht) (by simp [countDir] at hc; omega)
                    (by simp at hl; omega)

/-- Zero-sort single-pass check that no immediate sibling leaves `.node (.leaf vT) (.leaf vB)` collide. -/
def checkNoSiblingCollision : LTrie → Bool
  | .empty => true
  | .leaf _ => true
  | .node (.leaf vT) (.leaf vB) => decide (vT ≠ vB)
  | .node lt lb => checkNoSiblingCollision lt && checkNoSiblingCollision lb

theorem checkNoSiblingCollision_spec :
    ∀ (tr : LTrie), checkNoSiblingCollision tr = true →
      ∀ (m : BMask), HasMaskShape m tr →
      ∀ w, m.has (w ++ [.T]) = true → m.has (w ++ [.B]) = true →
        tr.get (w ++ [.T]) ≠ tr.get (w ++ [.B]) := by
  intro tr; induction tr with
  | empty =>
      intro _ m hsh w h1
      cases m with
      | empty => rw [bmask_has_empty] at h1; cases h1
      | leaf => exact False.elim hsh
      | node _ _ => exact False.elim hsh
  | leaf _ =>
      intro _ m hsh w h1
      cases m with
      | leaf => cases w <;> simp [BMask.has] at h1
      | empty => exact False.elim hsh
      | node _ _ => exact False.elim hsh
  | node lt lb iht ihb =>
      intro hok m hsh w h1 h2
      cases m with
      | empty => exact False.elim hsh
      | leaf => exact False.elim hsh
      | node mt mb =>
          cases w with
          | nil =>
              simp only [List.nil_append, BMask.has] at h1 h2
              cases mt with
              | empty => simp [BMask.has] at h1
              | node _ _ => simp [BMask.has] at h1
              | leaf =>
                  cases mb with
                  | empty => simp [BMask.has] at h2
                  | node _ _ => simp [BMask.has] at h2
                  | leaf =>
                      cases lt with
                      | empty => exact False.elim hsh.1
                      | node _ _ => exact False.elim hsh.1
                      | leaf vT =>
                          cases lb with
                          | empty => exact False.elim hsh.2
                          | node _ _ => exact False.elim hsh.2
                          | leaf vB =>
                              simp only [checkNoSiblingCollision, decide_eq_true_eq] at hok
                              exact hok
          | cons d ws =>
              cases lt with
              | leaf vT =>
                  cases lb with
                  | leaf vB =>
                      cases mt with
                      | empty => exact False.elim hsh.1
                      | node _ _ => exact False.elim hsh.1
                      | leaf =>
                          cases mb with
                          | empty => exact False.elim hsh.2
                          | node _ _ => exact False.elim hsh.2
                          | leaf =>
                              cases d <;> simp [BMask.has] at h1
                  | empty =>
                      cases d with
                      | T => exact iht rfl mt hsh.1 ws h1 h2
                      | B => exact ihb rfl mb hsh.2 ws h1 h2
                  | node t b =>
                      have hrb : checkNoSiblingCollision (LTrie.node t b) = true := by
                        simpa [checkNoSiblingCollision] using hok
                      cases d with
                      | T => exact iht rfl mt hsh.1 ws h1 h2
                      | B => exact ihb hrb mb hsh.2 ws h1 h2
              | empty =>
                  have hrb : checkNoSiblingCollision lb = true := by
                    simpa [checkNoSiblingCollision] using hok
                  cases d with
                  | T => exact iht rfl mt hsh.1 ws h1 h2
                  | B => exact ihb hrb mb hsh.2 ws h1 h2
              | node _ _ =>
                  simp only [checkNoSiblingCollision, Bool.and_eq_true] at hok
                  cases d with
                  | T => exact iht hok.1 mt hsh.1 ws h1 h2
                  | B => exact ihb hok.2 mb hsh.2 ws h1 h2

/-- Zero-sort masked pure-kernel check separating every two-row tableau of shape `(ta, tb)`. -/
def checkMaskedTwoRowShapeSep (ta tb : Nat) (m0 : BMask) (ms : List BMask) : Bool :=
  checkMaskChain m0 ms &&
  checkShapeHasBoth ta tb (ta + tb) 0 0 (chainTopMask m0 ms) &&
  checkNoSiblingCollision (buildMaskedChain m0 ms)

theorem twoRowShape_separated_of_checkMasked (ta tb : Nat) (m0 : BMask) (ms : List BMask)
    (hlt : tb < ta)
    (hok : checkMaskedTwoRowShapeSep ta tb m0 ms = true) :
    ∀ S, IsSYT (ta + tb) S → shape S = [ta, tb] →
      ¬ EqualMinorSets ms.length (addCellToRow S 0 (ta + tb + 1)) (addCellToRow S 1 (ta + tb + 1)) := by
  simp only [checkMaskedTwoRowShapeSep, Bool.and_eq_true] at hok
  rcases hok with ⟨⟨hchain, hboth⟩, hnosib⟩
  intro S hS hshS heq
  have hS2 : IsTwoRowSYT (ta + tb) S :=
    ⟨hS, by have := congrArg List.length hshS; simp [shape] at this; omega⟩
  rcases exists_ballot_of_twoRow (ta + tb) S hS2 with ⟨w, hbw, hlw, rfl⟩
  have hta : countDir .T w = ta := by
    have h0 := congrArg (fun l => shapeRowLen l 0) hshS
    rw [shapeRowLen_ballot_zero] at h0; simpa [shapeRowLen] using h0
  have htb : countDir .B w = tb := by
    have h1 := congrArg (fun l => shapeRowLen l 1) hshS
    rw [shapeRowLen_ballot_one] at h1; simpa [shapeRowLen] using h1
  have hhas := checkShapeHasBoth_spec ta tb (ta + tb) 0 0 (chainTopMask m0 ms) hboth w hbw
    (by omega) (by omega) hlw
  have hT_ext : addCellToRow (ballotTableau w) 0 (ta + tb + 1) = ballotTableau (w ++ [.T]) := by
    rw [← hlw, ballotTableau_append_T]
  have hB_ext : addCellToRow (ballotTableau w) 1 (ta + tb + 1) = ballotTableau (w ++ [.B]) := by
    have hne : ballotTop 1 w ≠ [] := by
      intro hnil; have := ballotTop_length 1 w; rw [hnil] at this; simp at this; omega
    rw [← hlw, ballotTableau_append_B w hne]
  rw [hT_ext, hB_ext] at heq
  have hbT : IsBallot (w ++ [.T]) := (isBallotFrom_append_iff 0 0 w [.T]).mpr ⟨hbw, trivial⟩
  have hbB : IsBallot (w ++ [.B]) := by
    refine (isBallotFrom_append_iff 0 0 w [.B]).mpr ⟨hbw, ?_⟩
    simp only [IsBallotFrom, Nat.zero_add]; exact ⟨by omega, trivial⟩
  have hweq := buildMaskedChain_get_eq_of_equalMinorSets hchain hbT hbB hhas.1 hhas.2 heq
  exact checkNoSiblingCollision_spec (buildMaskedChain m0 ms) hnosib (chainTopMask m0 ms)
    (hasMaskShape_buildMaskedChain m0 ms) w hhas.1 hhas.2 hweq

end SytHookConjectureRefutation.MaxLean
