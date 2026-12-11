/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache-2.0 license.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.MaxLeanMultisetEngine

/-!
# Pure-Kernel Masked Sparse `SYTTrie` Engine (`SMask` + `buildSYTNextMasked` + `buildMultisetMasked`)

Evaluates sparse multi-layer general-`YT(n)` `k`-minor bitmask tries and `mM_k` polynomial-hash
linear-functional tries at full dense speed (`O(1)` per node, zero `SYTTrie.unionDepth`, zero
`List.foldl`, 100% structural recursion on `Nat` depth):
* `SMask`: positional skeleton mask (`empty | leaf | node cs`);
* `buildSYTBaseMasked`, `buildSYTNextMasked`, `buildSYTMaskedChain`: bitmask `M_k` DP;
* `checkSYTMaskStep`, `checkSYTMaskChain`: structural closure verifier certifying every masked
  word is a valid `IsSYT` and all its 1-deletions lie in the previous mask;
* `checkMaskedSYTRefine`: single-pass collector certifying shardable `ClassRefines k n C C_out`;
* `checkMaskedMultisetInjective`: single-pass `weightedMinorSum (tabWeight n₀)` verifier
  certifying `InjectiveMinorMultiset k n` over any `CollidingCover k n C`.

Pure core Lean 4 (zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only).
-/

@[expose] public section

namespace SytHookConjectureRefutation.MaxLean

open SytHookConjectureRefutation

/-! ### 1. Positional Skeleton Mask `SMask` and Structural Helpers -/

/-- Positional multi-way trie skeleton specifying active Yamanouchi row words at a layer. -/
inductive SMask where
  | empty
  | leaf
  | node (cs : List SMask)

def SMask.has : List Nat → SMask → Bool
  | [], .leaf => true
  | r :: rs, .node cs =>
      match listGetOpt cs r with
      | some sub => sub.has rs
      | none => false
  | _, _ => false

def mapSMaskIdx (f : Nat → SMask → SYTTrie) : Nat → List SMask → List SYTTrie
  | _, [] => []
  | r, m :: rest => f r m :: mapSMaskIdx f (r + 1) rest

def allSMaskIdx (f : Nat → SMask → Bool) : Nat → List SMask → Bool
  | _, [] => true
  | r, m :: rest => f r m && allSMaskIdx f (r + 1) rest

def foldBaseSMask (f : SMask → Nat → SYTTrie × Nat) : List SMask → Nat → List SYTTrie × Nat
  | [], idx => ([], idx)
  | m :: rest, idx =>
      let (sub, idx1) := f m idx
      let (rs, idx2) := foldBaseSMask f rest idx1
      (sub :: rs, idx2)

def collectSMaskChildren (f : Nat → SYTTrie → List (Nat × Tableau) → List (Nat × Tableau)) :
    Nat → List SYTTrie → List (Nat × Tableau) → List (Nat × Tableau)
  | _, [], acc => acc
  | r, c :: rest, acc => f r c (collectSMaskChildren f (r + 1) rest acc)

/-! ### 2. Closure Verifier `checkSYTMaskStep` and `checkSYTMaskChain` -/

def allSYTDelsInMask (prevM : SMask) (n' : Nat) (T : Tableau) : Nat → Nat → Bool
  | 0, _ => true
  | count + 1, m =>
      prevM.has (sytWord n' (deleteEntry T m)) && allSYTDelsInMask prevM n' T count (m + 1)

def checkSYTMaskStep (prevM : SMask) : Nat → Nat → Tableau → List Nat → SMask → Bool
  | _, _, _, _, .empty => true
  | 0, curN, T, revW, .leaf =>
      match curN with
      | 0 => prevM.has []
      | n' + 1 =>
          let parentW := match revW with | _ :: ps => ps.reverse | [] => []
          prevM.has parentW && allSYTDelsInMask prevM n' T n' 1
  | d + 1, curN, T, revW, .node cs =>
      allSMaskIdx (fun r m =>
        match m with
        | .empty => true
        | _ =>
            decide (r ≤ T.length) && isAddableRowBool (shape T) r &&
            checkSYTMaskStep prevM d (curN + 1) (addCellToRow T r (curN + 1)) (r :: revW) m) 0 cs
  | _, _, _, _, _ => false

def sytChainTop (m0 : SMask) : List SMask → SMask
  | [] => m0
  | m :: _ => m

def checkSYTMaskChain (n₀ : Nat) : SMask → List SMask → Bool
  | _, [] => true
  | m0, [m] => checkSYTMaskStep m0 (n₀ + 1) 0 [] [] m
  | m0, m :: mPrev :: ms =>
      checkSYTMaskStep mPrev (n₀ + ms.length + 2) 0 [] [] m &&
      checkSYTMaskChain n₀ m0 (mPrev :: ms)

/-! ### 3. Masked Bitmask `SYTTrie` Builders (`M_k`) -/

def buildSYTBaseMasked : Nat → SMask → Nat → SYTTrie × Nat
  | _, .empty, idx => (.empty, idx)
  | 0, .leaf, idx => (.leaf (1 <<< idx), idx + 1)
  | d + 1, .node cs, idx =>
      let (cs', idx') := foldBaseSMask (buildSYTBaseMasked d) cs idx
      (.node cs', idx')
  | _, _, idx => (.empty, idx)

def buildSYTNextMasked (prev : SYTTrie) : Nat → Nat → Tableau → List Nat → SMask → SYTTrie
  | _, _, _, _, .empty => .empty
  | 0, curN, T, revW, .leaf =>
      match curN with
      | 0 => .leaf (prev.get [])
      | n' + 1 =>
          let parentW := match revW with | _ :: ps => ps.reverse | [] => []
          .leaf (unionSYTDel prev n' T n' 1 (prev.get parentW))
  | d + 1, curN, T, revW, .node cs =>
      .node (mapSMaskIdx (fun r m =>
        buildSYTNextMasked prev d (curN + 1) (addCellToRow T r (curN + 1)) (r :: revW) m) 0 cs)
  | _, _, _, _, _ => .empty

def buildSYTMaskedChain (n₀ : Nat) : SMask → List SMask → SYTTrie
  | m0, [] => (buildSYTBaseMasked n₀ m0 0).1
  | m0, m :: ms =>
      buildSYTNextMasked (buildSYTMaskedChain n₀ m0 ms) (n₀ + ms.length + 1) 0 [] [] m

/-- Single-pass collector walking a depth-`d` `SYTTrie` once and returning all `(value, T)` pairs. -/
def collectSYTTriePairs : Nat → Nat → Tableau → SYTTrie → List (Nat × Tableau) → List (Nat × Tableau)
  | _, _, _, .empty, acc => acc
  | 0, _, T, .leaf v, acc => (v, T) :: acc
  | d + 1, curN, T, .node cs, acc =>
      collectSMaskChildren (fun r c acc' =>
        collectSYTTriePairs d (curN + 1) (addCellToRow T r (curN + 1)) c acc') 0 cs acc
  | _, _, _, _, acc => acc

/-! ### 4. Masked Multiset `SYTTrie` Builders (`mM_k`) -/

def sumSYTDelAcc (prev : SYTTrie) (n' : Nat) (T : Tableau) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | count + 1, m, acc =>
      sumSYTDelAcc prev n' T count (m + 1) (acc + prev.get (sytWord n' (deleteEntry T m)))

def buildMultisetBaseMasked (f : Tableau → Nat) : Nat → Nat → Tableau → SMask → SYTTrie
  | _, _, _, .empty => .empty
  | 0, _, T, .leaf => .leaf (f T)
  | d + 1, curN, T, .node cs =>
      .node (mapSMaskIdx (fun r m =>
        buildMultisetBaseMasked f d (curN + 1) (addCellToRow T r (curN + 1)) m) 0 cs)
  | _, _, _, _ => .empty

def buildMultisetNextMasked (prev : SYTTrie) : Nat → Nat → Tableau → List Nat → SMask → SYTTrie
  | _, _, _, _, .empty => .empty
  | 0, curN, T, revW, .leaf =>
      match curN with
      | 0 => .leaf (prev.get [])
      | n' + 1 =>
          let parentW := match revW with | _ :: ps => ps.reverse | [] => []
          .leaf (sumSYTDelAcc prev n' T n' 1 (prev.get parentW))
  | d + 1, curN, T, revW, .node cs =>
      .node (mapSMaskIdx (fun r m =>
        buildMultisetNextMasked prev d (curN + 1) (addCellToRow T r (curN + 1)) (r :: revW) m) 0 cs)
  | _, _, _, _, _ => .empty

def buildMultisetMaskedChain (f : Tableau → Nat) (n₀ : Nat) : SMask → List SMask → SYTTrie
  | m0, [] => buildMultisetBaseMasked f n₀ 0 [] m0
  | m0, m :: ms =>
      buildMultisetNextMasked (buildMultisetMaskedChain f n₀ m0 ms) (n₀ + ms.length + 1) 0 [] [] m

/-! ### 5. Soundness Proofs for `SMask` Helpers, `checkSYTMaskStep`, and `buildSYTMaskedChain` -/

theorem smask_has_empty (w : List Nat) : SMask.empty.has w = false := by
  cases w <;> rfl

theorem listGetOpt_mapSMaskIdx (f : Nat → SMask → SYTTrie) :
    ∀ (cs : List SMask) (r0 i : Nat) (m : SMask),
      listGetOpt cs i = some m →
      listGetOpt (mapSMaskIdx f r0 cs) i = some (f (r0 + i) m) := by
  intro cs; induction cs with
  | nil => intro _ i _ h; simp [listGetOpt] at h
  | cons c rest ih =>
      intro r0 i m h
      cases i with
      | zero => simp [listGetOpt] at h; subst h; simp [mapSMaskIdx, listGetOpt]
      | succ i' =>
          simp only [listGetOpt] at h
          simp only [mapSMaskIdx, listGetOpt]
          have hr := ih (r0 + 1) i' m h
          rwa [show r0 + 1 + i' = r0 + (i' + 1) by omega] at hr

theorem allSMaskIdx_spec (f : Nat → SMask → Bool) :
    ∀ (cs : List SMask) (r0 : Nat),
      allSMaskIdx f r0 cs = true →
      ∀ i m, listGetOpt cs i = some m → f (r0 + i) m = true := by
  intro cs; induction cs with
  | nil => intro _ _ i _ h; simp [listGetOpt] at h
  | cons c rest ih =>
      intro r0 hall i m h
      simp only [allSMaskIdx, Bool.and_eq_true] at hall
      cases i with
      | zero => simp [listGetOpt] at h; subst h; simpa using hall.1
      | succ i' =>
          simp only [listGetOpt] at h
          have hr := ih (r0 + 1) hall.2 i' m h
          rwa [show r0 + 1 + i' = r0 + (i' + 1) by omega] at hr

theorem allSYTDelsInMask_spec (prevM : SMask) (n' : Nat) (T : Tableau) :
    ∀ (count start : Nat),
      allSYTDelsInMask prevM n' T count start = true →
      ∀ m, start ≤ m → m < start + count → prevM.has (sytWord n' (deleteEntry T m)) = true := by
  intro count; induction count with
  | zero => intro _ _ m h1 h2; omega
  | succ c' ih =>
      intro start hall m h1 h2
      simp only [allSYTDelsInMask, Bool.and_eq_true] at hall
      by_cases hms : m = start
      · subst hms; exact hall.1
      · exact ih (start + 1) hall.2 m (by omega) (by omega)

theorem checkSYTMaskStep_spec (prevM : SMask) :
    ∀ (d curN : Nat) (S : Tableau) (revW : List Nat) (m : SMask),
      IsSYT curN S →
      revW.reverse = sytWord curN S →
      checkSYTMaskStep prevM d curN S revW m = true →
      ∀ suf, m.has suf = true →
        suf.length = d ∧
        IsSYT (curN + d) (wordToSYT curN S suf) ∧
        sytWord (curN + d) (wordToSYT curN S suf) = revW.reverse ++ suf ∧
        (∀ i, 1 ≤ i → i ≤ curN + d →
          prevM.has (sytWord (curN + d - 1) (deleteEntry (wordToSYT curN S suf) i)) = true) := by
  intro d; induction d with
  | zero =>
      intro curN S revW m hS hrev hok suf hs
      cases m with
      | empty => rw [smask_has_empty] at hs; cases hs
      | node _ => simp [checkSYTMaskStep] at hok
      | leaf =>
          cases suf with
          | cons _ _ => simp [SMask.has] at hs
          | nil =>
              simp only [List.length_nil, Nat.add_zero, wordToSYT, List.append_nil]
              refine ⟨trivial, hS, hrev.symm, fun i hi1 hi2 => ?_⟩
              cases curN with
              | zero => omega
              | succ n' =>
                  simp only [Nat.add_sub_cancel]
                  by_cases htop : i = n' + 1
                  · subst htop
                    have hrm_eq : deleteEntry S (n' + 1) = removeMax (n' + 1) S := by
                      cases n' with
                      | zero =>
                          have hS1 := isSYT_one_unique hS
                          rw [hS1]; rfl
                      | succ _ => exact deleteEntry_max_eq_removeMax (n := _ + 2) (by omega) hS
                    rw [hrm_eq]
                    rcases hS.2.2.1 (n' + 1) (by omega) (Nat.le_refl _) with ⟨r, c, hget, _⟩
                    rcases eq_addCellToRow_removeMax hS hget with ⟨hadd, hEq⟩
                    have hsw : sytWord (n' + 1) S = sytWord n' (removeMax (n' + 1) S) ++ [r] := by
                      conv => lhs; rw [hEq]
                      exact sytWord_addCellToRow (removeMax_isSYT hS) hadd
                    rw [hsw] at hrev
                    cases revW with
                    | nil => simp at hrev
                    | cons x xs =>
                        simp only [List.reverse_cons] at hrev
                        have hlen : xs.reverse.length = (sytWord n' (removeMax (n' + 1) S)).length := by
                          have h := congrArg List.length hrev
                          simp only [List.length_append, List.length_singleton] at h; omega
                        have hxs := List.append_inj_left hrev hlen
                        have hok' : prevM.has xs.reverse = true ∧ allSYTDelsInMask prevM n' S n' 1 = true := by
                          simpa [checkSYTMaskStep, Bool.and_eq_true] using hok
                        rw [← hxs]; exact hok'.1
                  · cases revW with
                    | nil =>
                        simp only [checkSYTMaskStep, Bool.and_eq_true] at hok
                        exact allSYTDelsInMask_spec prevM n' S n' 1 hok.2 i hi1 (by omega)
                    | cons x xs =>
                        simp only [checkSYTMaskStep, Bool.and_eq_true] at hok
                        exact allSYTDelsInMask_spec prevM n' S n' 1 hok.2 i hi1 (by omega)
  | succ d' ih =>
      intro curN S revW m hS hrev hok suf hs
      cases m with
      | empty => rw [smask_has_empty] at hs; cases hs
      | leaf => simp [checkSYTMaskStep] at hok
      | node cs =>
          cases suf with
          | nil => simp [SMask.has] at hs
          | cons r rs =>
              simp only [SMask.has] at hs
              cases hg : listGetOpt cs r with
              | none => rw [hg] at hs; cases hs
              | some sub =>
                  rw [hg] at hs; dsimp only at hs
                  have hne : sub ≠ .empty := fun he => by subst he; rw [smask_has_empty] at hs; cases hs
                  simp only [checkSYTMaskStep] at hok
                  have hsub_ok := allSMaskIdx_spec _ cs 0 hok r sub hg
                  simp only [Nat.zero_add] at hsub_ok
                  cases sub with
                  | empty => exact absurd rfl hne
                  | leaf =>
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsub_ok
                      have hadd := isAddableCell_of_isAddableRowBool hS.1 hsub_ok.1.2
                      have hS' := (addCellToRow_isSYT_gen hS hadd).1
                      have hrev' : (r :: revW).reverse = sytWord (curN + 1) (addCellToRow S r (curN + 1)) := by
                        rw [List.reverse_cons, hrev, sytWord_addCellToRow hS hadd]
                      have hrec := ih (curN + 1) (addCellToRow S r (curN + 1)) (r :: revW) .leaf
                        hS' hrev' hsub_ok.2 rs hs
                      rw [show curN + 1 + d' = curN + (d' + 1) by omega] at hrec
                      refine ⟨by simp [hrec.1], hrec.2.1, ?_, hrec.2.2.2⟩
                      simpa [wordToSYT, List.reverse_cons, List.append_assoc] using hrec.2.2.1
                  | node cs2 =>
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsub_ok
                      have hadd := isAddableCell_of_isAddableRowBool hS.1 hsub_ok.1.2
                      have hS' := (addCellToRow_isSYT_gen hS hadd).1
                      have hrev' : (r :: revW).reverse = sytWord (curN + 1) (addCellToRow S r (curN + 1)) := by
                        rw [List.reverse_cons, hrev, sytWord_addCellToRow hS hadd]
                      have hrec := ih (curN + 1) (addCellToRow S r (curN + 1)) (r :: revW) (.node cs2)
                        hS' hrev' hsub_ok.2 rs hs
                      rw [show curN + 1 + d' = curN + (d' + 1) by omega] at hrec
                      refine ⟨by simp [hrec.1], hrec.2.1, ?_, hrec.2.2.2⟩
                      simpa [wordToSYT, List.reverse_cons, List.append_assoc] using hrec.2.2.1

theorem isSYT_nil_zero : IsSYT 0 [] :=
  ⟨trivial, fun _ _ _ hg => by simp [entryAt, listGetOpt] at hg,
   fun _ h1 h2 => by omega,
   fun _ _ _ _ hg => by simp [entryAt, listGetOpt] at hg,
   fun _ _ _ _ hg => by simp [entryAt, listGetOpt] at hg⟩

theorem buildSYTBaseMasked_props :
    ∀ (d : Nat) (m : SMask) (idx : Nat),
      idx ≤ (buildSYTBaseMasked d m idx).2 ∧
      (∀ w, m.has w = true → w.length = d →
        ∃ j, idx ≤ j ∧ j < (buildSYTBaseMasked d m idx).2 ∧
          (buildSYTBaseMasked d m idx).1.get w = 1 <<< j) := by
  intro d; induction d with
  | zero =>
      intro m idx
      cases m with
      | empty => exact ⟨Nat.le_refl _, fun w hw => by rw [smask_has_empty] at hw; cases hw⟩
      | leaf =>
          refine ⟨by simp [buildSYTBaseMasked], fun w hw hl => ?_⟩
          cases w with
          | nil => exact ⟨idx, Nat.le_refl _, by simp [buildSYTBaseMasked], rfl⟩
          | cons _ _ => simp at hl
      | node _ =>
          refine ⟨Nat.le_refl _, fun w hw hl => ?_⟩
          cases w with | nil => simp [SMask.has] at hw | cons _ _ => simp at hl
  | succ d' ih =>
      intro m idx
      cases m with
      | empty => exact ⟨Nat.le_refl _, fun w hw => by rw [smask_has_empty] at hw; cases hw⟩
      | leaf =>
          refine ⟨Nat.le_refl _, fun w hw hl => ?_⟩
          cases w with | nil => simp at hl | cons _ _ => simp [SMask.has] at hw
      | node cs =>
          have hfold : ∀ (ls : List SMask) (i0 : Nat),
              i0 ≤ (foldBaseSMask (buildSYTBaseMasked d') ls i0).2 ∧
              (∀ r sub, listGetOpt ls r = some sub →
                ∃ lo hi, i0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ (foldBaseSMask (buildSYTBaseMasked d') ls i0).2 ∧
                  listGetOpt (foldBaseSMask (buildSYTBaseMasked d') ls i0).1 r =
                    some (buildSYTBaseMasked d' sub lo).1 ∧
                  (buildSYTBaseMasked d' sub lo).2 = hi) := by
            intro ls; induction ls with
            | nil => intro i0; exact ⟨Nat.le_refl _, fun _ _ h => by simp [listGetOpt] at h⟩
            | cons x xs ihls =>
                intro i0
                have hx := (ih x i0).1
                have hrec := ihls (buildSYTBaseMasked d' x i0).2
                refine ⟨Nat.le_trans hx hrec.1, fun r sub hr => ?_⟩
                cases r with
                | zero =>
                    simp [listGetOpt] at hr; subst hr
                    exact ⟨i0, (buildSYTBaseMasked d' x i0).2, Nat.le_refl _, hx, hrec.1, rfl, rfl⟩
                | succ r' =>
                    simp only [listGetOpt] at hr
                    rcases hrec.2 r' sub hr with ⟨lo, hi, h1, h2, h3, h4, h5⟩
                    exact ⟨lo, hi, Nat.le_trans hx h1, h2, h3, h4, h5⟩
          have hf := hfold cs idx
          refine ⟨hf.1, fun w hw hl => ?_⟩
          cases w with
          | nil => simp at hl
          | cons r rs =>
              simp only [SMask.has] at hw
              cases hg : listGetOpt cs r with
              | none => rw [hg] at hw; cases hw
              | some sub =>
                  rw [hg] at hw
                  rcases hf.2 r sub hg with ⟨lo, hi, h1, _, h3, hget, hhi⟩
                  rcases (ih sub lo).2 rs hw (by simp at hl; omega) with ⟨j, hj1, hj2, hgv⟩
                  rw [hhi] at hj2
                  refine ⟨j, Nat.le_trans h1 hj1, Nat.lt_of_lt_of_le hj2 h3, ?_⟩
                  simp only [buildSYTBaseMasked, SYTTrie.get, hget, hgv]

theorem buildSYTNextMasked_get (prev : SYTTrie) :
    ∀ (d curN : Nat) (S : Tableau) (revW : List Nat) (m : SMask) (suf : List Nat),
      m.has suf = true →
      suf.length = d →
      (buildSYTNextMasked prev d curN S revW m).get suf =
        match curN + d with
        | 0 => prev.get []
        | n' + 1 =>
            let T := wordToSYT curN S suf
            let parentW := match (revW.reverse ++ suf).reverse with | _ :: ps => ps.reverse | [] => []
            unionSYTDel prev n' T n' 1 (prev.get parentW) := by
  intro d; induction d with
  | zero =>
      intro curN S revW m suf hm hl
      cases suf with
      | cons _ _ => simp at hl
      | nil =>
          cases m with
          | empty => simp [SMask.has] at hm
          | node _ => simp [SMask.has] at hm
          | leaf =>
              simp only [Nat.add_zero, wordToSYT, List.append_nil, List.reverse_reverse]
              cases curN <;> rfl
  | succ d' ih =>
      intro curN S revW m suf hm hl
      cases suf with
      | nil => simp at hl
      | cons r rs =>
          cases m with
          | empty => simp [SMask.has] at hm
          | leaf => simp [SMask.has] at hm
          | node cs =>
              simp only [SMask.has] at hm
              cases hg : listGetOpt cs r with
              | none => rw [hg] at hm; cases hm
              | some sub =>
                  rw [hg] at hm; dsimp only at hm
                  have hmap := listGetOpt_mapSMaskIdx
                    (fun r' m' => buildSYTNextMasked prev d' (curN + 1) (addCellToRow S r' (curN + 1)) (r' :: revW) m')
                    cs 0 r sub hg
                  simp only [Nat.zero_add] at hmap
                  dsimp only [buildSYTNextMasked, SYTTrie.get]
                  rw [hmap]; dsimp only
                  have hcat : (r :: revW).reverse ++ rs = revW.reverse ++ r :: rs := by
                    simp [List.append_assoc]
                  have hadd : curN + 1 + d' = curN + (d' + 1) := by omega
                  have hrec := ih (curN + 1) (addCellToRow S r (curN + 1)) (r :: revW) sub rs hm (by simp at hl; omega)
                  rw [hadd, hcat] at hrec; exact hrec

theorem buildSYTBaseMasked_testBit_iff (d : Nat) (m0 : SMask) (w : List Nat) (j : Nat)
    (hm : m0.has w = true) (hl : w.length = d) :
    ((buildSYTBaseMasked d m0 0).1.get w).testBit j = true ↔
      (buildSYTBaseMasked d m0 0).1.get w = 1 <<< j := by
  rcases (buildSYTBaseMasked_props d m0 0).2 w hm hl with ⟨j0, _, _, hg0⟩
  rw [hg0]
  constructor
  · intro htb
    have hjeq : j = j0 := by
      rw [Nat.testBit_shiftLeft] at htb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htb
      by_cases hne : j = j0
      · exact hne
      · exfalso
        have hpos : 1 ≤ j - j0 := by omega
        have hlt1 : 1 < 2 ^ (j - j0) := calc
          1 < 2 ^ 1 := by omega
          _ ≤ 2 ^ (j - j0) := Nat.pow_le_pow_right (by omega) hpos
        have hf := Nat.testBit_lt_two_pow hlt1
        rw [hf] at htb; cases htb.2
    subst hjeq; rfl
  · intro heq; rw [heq]; simp

theorem buildSYTMaskedChain_testBit_iff (n₀ : Nat) (m0 : SMask) :
    ∀ (ms : List SMask),
      checkSYTMaskChain n₀ m0 ms = true →
      ∀ T, IsSYT (n₀ + ms.length) T →
        (sytChainTop m0 ms).has (sytWord (n₀ + ms.length) T) = true →
        ∀ j : Nat,
          (((buildSYTMaskedChain n₀ m0 ms).get (sytWord (n₀ + ms.length) T)).testBit j = true ↔
           ∃ U, IsSYT n₀ U ∧ m0.has (sytWord n₀ U) = true ∧
             (buildSYTBaseMasked n₀ m0 0).1.get (sytWord n₀ U) = 1 <<< j ∧
             IsKMinor ms.length T U) := by
  intro ms; induction ms with
  | nil =>
      intro _ T hT hm j
      simp only [buildSYTMaskedChain, List.length_nil, Nat.add_zero] at hT hm ⊢
      rw [buildSYTBaseMasked_testBit_iff n₀ m0 (sytWord n₀ T) j hm (sytWord_length n₀ T)]
      constructor
      · intro hgu; exact ⟨T, hT, hm, hgu, IsKMinor.zero T⟩
      · rintro ⟨U, _, _, hgu, hkm⟩; cases hkm; exact hgu
  | cons m rest ih =>
      intro hchk T hT hm j
      have hstep : checkSYTMaskStep (sytChainTop m0 rest) (n₀ + rest.length + 1) 0 [] [] m = true ∧
          checkSYTMaskChain n₀ m0 rest = true := by
        cases rest with
        | nil => exact ⟨hchk, rfl⟩
        | cons mPrev ms' =>
            simp only [checkSYTMaskChain, Bool.and_eq_true] at hchk
            exact ⟨by simpa [sytChainTop, show n₀ + ms'.length + 2 = n₀ + (ms'.length + 1) + 1 by omega] using hchk.1, hchk.2⟩
      have hT' : IsSYT (n₀ + rest.length + 1) T := by simpa [List.length_cons, Nat.add_assoc] using hT
      have hm' : m.has (sytWord (n₀ + rest.length + 1) T) = true := by
        simpa [sytChainTop, List.length_cons, Nat.add_assoc] using hm
      have hsp := checkSYTMaskStep_spec (sytChainTop m0 rest) (n₀ + rest.length + 1) 0 [] [] m
        isSYT_nil_zero rfl hstep.1 (sytWord (n₀ + rest.length + 1) T) hm'
      rw [wordToSYT_sytWord _ T hT'] at hsp
      have hdels : ∀ i, 1 ≤ i → i ≤ n₀ + rest.length + 1 →
          (sytChainTop m0 rest).has (sytWord (n₀ + rest.length) (deleteEntry T i)) = true := by
        intro i h1 h2
        have := hsp.2.2.2 i h1 (by omega)
        simpa [Nat.zero_add, Nat.add_sub_cancel] using this
      simp only [buildSYTMaskedChain, List.length_cons]
      have hget := buildSYTNextMasked_get (buildSYTMaskedChain n₀ m0 rest) (n₀ + rest.length + 1) 0 [] [] m
        (sytWord (n₀ + rest.length + 1) T) hm' (sytWord_length _ T)
      rw [show n₀ + (rest.length + 1) = n₀ + rest.length + 1 by omega]
      rw [hget]
      simp only [List.reverse_nil, List.nil_append, wordToSYT_sytWord _ T hT']
      rw [show Nat.add 0 (n₀ + rest.length) = n₀ + rest.length from Nat.zero_add _]
      -- Identify `parentW` with `sytWord (n₀ + rest.length) (removeMax (n₀ + rest.length + 1) T)`
      have hparentW :
          (match (sytWord (n₀ + rest.length + 1) T).reverse with | _ :: ps => ps.reverse | [] => []) =
          sytWord (n₀ + rest.length) (removeMax (n₀ + rest.length + 1) T) := by
        rcases hT'.2.2.1 (n₀ + rest.length + 1) (by omega) (Nat.le_refl _) with ⟨r, c, hg, _⟩
        rcases eq_addCellToRow_removeMax hT' hg with ⟨hadd, hEq⟩
        have hsw : sytWord (n₀ + rest.length + 1) T =
            sytWord (n₀ + rest.length) (removeMax (n₀ + rest.length + 1) T) ++ [r] := by
          conv => lhs; rw [hEq]
          exact sytWord_addCellToRow (removeMax_isSYT hT') hadd
        rw [hsw, List.reverse_append]; simp
      rw [hparentW, testBit_unionSYTDel]
      have hrm_eq : deleteEntry T (n₀ + rest.length + 1) = removeMax (n₀ + rest.length + 1) T := by
        cases h0 : n₀ + rest.length with
        | zero =>
            have hT1 := isSYT_one_unique (by rwa [h0] at hT')
            rw [hT1]; rfl
        | succ _ => rw [← h0]; exact deleteEntry_max_eq_removeMax (n := n₀ + rest.length + 1) (by omega) hT'
      have htc := isSYT_totalCells hT'
      constructor
      · rintro (hmax | ⟨i, hi1, hi2, hdel⟩)
        · have hrm_has : (sytChainTop m0 rest).has (sytWord (n₀ + rest.length) (removeMax (n₀ + rest.length + 1) T)) = true := by
            rw [← hrm_eq]; exact hdels (n₀ + rest.length + 1) (by omega) (Nat.le_refl _)
          rcases (ih hstep.2 (removeMax (n₀ + rest.length + 1) T) (removeMax_isSYT hT') hrm_has j).mp hmax with
            ⟨U, hU, hmU, hgu, hkm⟩
          rw [← hrm_eq] at hkm
          exact ⟨U, hU, hmU, hgu, IsKMinor.succ (n₀ + rest.length + 1) (by omega) (by omega) hkm⟩
        · have hdelSYT := (deleteEntry_isSYT_and_shape hT' hi1 (by omega)).1
          have hdel_has := hdels i hi1 (by omega)
          rcases (ih hstep.2 (deleteEntry T i) hdelSYT hdel_has j).mp hdel with ⟨U, hU, hmU, hgu, hkm⟩
          exact ⟨U, hU, hmU, hgu, IsKMinor.succ i hi1 (by omega) hkm⟩
      · rintro ⟨U, hU, hmU, hgu, hkm⟩
        cases hkm with
        | succ i hi1 hin hrest =>
            rw [htc] at hin
            by_cases htop : i = n₀ + rest.length + 1
            · subst htop; rw [hrm_eq] at hrest
              have hrm_has : (sytChainTop m0 rest).has (sytWord (n₀ + rest.length) (removeMax (n₀ + rest.length + 1) T)) = true := by
                rw [← hrm_eq]; exact hdels (n₀ + rest.length + 1) (by omega) (Nat.le_refl _)
              exact Or.inl ((ih hstep.2 _ (removeMax_isSYT hT') hrm_has j).mpr ⟨U, hU, hmU, hgu, hrest⟩)
            · have hdelSYT := (deleteEntry_isSYT_and_shape hT' hi1 (by omega)).1
              have hdel_has := hdels i hi1 (by omega)
              exact Or.inr ⟨i, hi1, by omega,
                (ih hstep.2 _ hdelSYT hdel_has j).mpr ⟨U, hU, hmU, hgu, hrest⟩⟩

theorem buildSYTMaskedChain_get_eq_of_equalMinorSets {n₀ : Nat} {m0 : SMask} {ms : List SMask}
    (hchk : checkSYTMaskChain n₀ m0 ms = true)
    {T₁ T₂ : Tableau} (h1 : IsSYT (n₀ + ms.length) T₁) (h2 : IsSYT (n₀ + ms.length) T₂)
    (hm1 : (sytChainTop m0 ms).has (sytWord (n₀ + ms.length) T₁) = true)
    (hm2 : (sytChainTop m0 ms).has (sytWord (n₀ + ms.length) T₂) = true)
    (heq : EqualMinorSets ms.length T₁ T₂) :
    (buildSYTMaskedChain n₀ m0 ms).get (sytWord (n₀ + ms.length) T₁) =
    (buildSYTMaskedChain n₀ m0 ms).get (sytWord (n₀ + ms.length) T₂) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have b1 := buildSYTMaskedChain_testBit_iff n₀ m0 ms hchk T₁ h1 hm1 j
  have b2 := buildSYTMaskedChain_testBit_iff n₀ m0 ms hchk T₂ h2 hm2 j
  cases h1j : ((buildSYTMaskedChain n₀ m0 ms).get (sytWord (n₀ + ms.length) T₁)).testBit j <;>
  cases h2j : ((buildSYTMaskedChain n₀ m0 ms).get (sytWord (n₀ + ms.length) T₂)).testBit j
  · rfl
  · rcases b2.mp h2j with ⟨U, hU, hmU, hgu, hkm⟩
    have := b1.mpr ⟨U, hU, hmU, hgu, (heq U).mpr hkm⟩; rw [h1j] at this; cases this
  · rcases b1.mp h1j with ⟨U, hU, hmU, hgu, hkm⟩
    have := b2.mpr ⟨U, hU, hmU, hgu, (heq U).mp hkm⟩; rw [h2j] at this; cases this
  · rfl

/-! ### 6. Single-Pass Collector Soundness, Masked `ClassRefines`, and Masked Multiset Engine -/

theorem mem_collectSMaskChildren_acc (f : Nat → SYTTrie → List (Nat × Tableau) → List (Nat × Tableau))
    (hf : ∀ r c a p, p ∈ a → p ∈ f r c a) :
    ∀ (cs : List SYTTrie) (r0 : Nat) (acc : List (Nat × Tableau)) (p : Nat × Tableau),
      p ∈ acc → p ∈ collectSMaskChildren f r0 cs acc := by
  intro cs; induction cs with
  | nil => intro _ _ _ hp; exact hp
  | cons c rest ih =>
      intro r0 acc p hp
      exact hf r0 c _ p (ih (r0 + 1) acc p hp)

theorem mem_collectSMaskChildren_get (f : Nat → SYTTrie → List (Nat × Tableau) → List (Nat × Tableau))
    (hf : ∀ r c a p, p ∈ a → p ∈ f r c a) :
    ∀ (cs : List SYTTrie) (r0 i : Nat) (c : SYTTrie) (acc : List (Nat × Tableau)) (p : Nat × Tableau),
      listGetOpt cs i = some c →
      (∀ a, p ∈ f (r0 + i) c a) →
      p ∈ collectSMaskChildren f r0 cs acc := by
  intro cs; induction cs with
  | nil => intro _ _ _ _ _ h; simp [listGetOpt] at h
  | cons x rest ih =>
      intro r0 i c acc p hg hp
      cases i with
      | zero =>
          simp [listGetOpt] at hg; subst hg
          simpa [collectSMaskChildren] using hp (collectSMaskChildren f (r0 + 1) rest acc)
      | succ i' =>
          simp only [listGetOpt] at hg
          exact hf r0 x _ p (ih (r0 + 1) i' c acc p hg
            (by rwa [show r0 + 1 + i' = r0 + (i' + 1) by omega]))

theorem mem_collectSYTTriePairs_acc :
    ∀ (d curN : Nat) (S : Tableau) (tr : SYTTrie) (acc : List (Nat × Tableau)) (p : Nat × Tableau),
      p ∈ acc → p ∈ collectSYTTriePairs d curN S tr acc := by
  intro d; induction d with
  | zero =>
      intro curN S tr acc p hp
      cases tr with
      | empty => exact hp
      | leaf _ => exact List.mem_cons_of_mem _ hp
      | node _ => exact hp
  | succ d' ih =>
      intro curN S tr acc p hp
      cases tr with
      | empty => exact hp
      | leaf _ => exact hp
      | node cs =>
          apply mem_collectSMaskChildren_acc
          · intro r c a q hq
            exact ih (curN + 1) (addCellToRow S r (curN + 1)) c a q hq
          · exact hp

theorem mem_collectSYTTriePairs_next (prev : SYTTrie) :
    ∀ (d curN : Nat) (S : Tableau) (revW : List Nat) (m : SMask) (suf : List Nat)
      (acc : List (Nat × Tableau)),
      m.has suf = true → suf.length = d →
      ((buildSYTNextMasked prev d curN S revW m).get suf, wordToSYT curN S suf) ∈
        collectSYTTriePairs d curN S (buildSYTNextMasked prev d curN S revW m) acc := by
  intro d; induction d with
  | zero =>
      intro curN S revW m suf acc hm hl
      cases suf with
      | cons _ _ => simp at hl
      | nil =>
          cases m with
          | empty => simp [SMask.has] at hm
          | node _ => simp [SMask.has] at hm
          | leaf =>
              simp only [wordToSYT]
              cases curN <;> exact List.mem_cons_self ..
  | succ d' ih =>
      intro curN S revW m suf acc hm hl
      cases suf with
      | nil => simp at hl
      | cons r rs =>
          cases m with
          | empty => simp [SMask.has] at hm
          | leaf => simp [SMask.has] at hm
          | node cs =>
              simp only [SMask.has] at hm
              cases hg : listGetOpt cs r with
              | none => rw [hg] at hm; cases hm
              | some sub =>
                  rw [hg] at hm; dsimp only at hm
                  have hmap := listGetOpt_mapSMaskIdx
                    (fun r' m' => buildSYTNextMasked prev d' (curN + 1) (addCellToRow S r' (curN + 1)) (r' :: revW) m')
                    cs 0 r sub hg
                  simp only [Nat.zero_add] at hmap
                  dsimp only [buildSYTNextMasked, SYTTrie.get, collectSYTTriePairs, wordToSYT]
                  rw [hmap]; dsimp only
                  apply mem_collectSMaskChildren_get
                  · intro r' c a q hq
                    exact mem_collectSYTTriePairs_acc d' (curN + 1) (addCellToRow S r' (curN + 1)) c a q hq
                  · exact hmap
                  · intro a
                    simp only [Nat.zero_add]
                    exact ih (curN + 1) (addCellToRow S r (curN + 1)) (r :: revW) sub rs a hm (by simp at hl; omega)

/-- Single-pass masked `ClassRefines` verifier for `k = ms.length ≥ 1`:
checks mask chain closure, verifies all tableaux of `C` sit in `mTop`, walks the top
`SYTTrie` ONCE via `collectSYTTriePairs`, sorts, and checks `groupRuns sorted = C_out`! -/
def checkMaskedSYTRefine (n₀ : Nat) (m0 : SMask) (ms : List SMask)
    (C C_out : List (List Tableau)) : Bool :=
  let n := n₀ + ms.length
  let mTop := sytChainTop m0 ms
  checkSYTMaskChain n₀ m0 ms &&
  C.all (fun cls => cls.all fun T => mTop.has (sytWord n T)) &&
  let sorted := sortKeyed (collectSYTTriePairs n 0 [] (buildSYTMaskedChain n₀ m0 ms) [])
  isSortedKeyed sorted &&
  decide (groupRuns sorted = C_out)

theorem classRefines_of_checkMaskedSYT (n₀ : Nat) (m0 mTop : SMask) (ms : List SMask)
    {C C_out : List (List Tableau)}
    (hok : checkMaskedSYTRefine n₀ m0 (mTop :: ms) C C_out = true) :
    ClassRefines (mTop :: ms).length (n₀ + (mTop :: ms).length) C C_out := by
  simp only [checkMaskedSYTRefine, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hchain, hcovMask⟩, hsorted, heq_out⟩
  intro cls hcls T₁ T₂ h1 h2 hne ht1 ht2 heq
  have hm1 : mTop.has (sytWord (n₀ + (mTop :: ms).length) T₁) = true := hcovMask cls hcls T₁ ht1
  have hm2 : mTop.has (sytWord (n₀ + (mTop :: ms).length) T₂) = true := hcovMask cls hcls T₂ ht2
  let tr := buildSYTMaskedChain n₀ m0 (mTop :: ms)
  have hget_eq : tr.get (sytWord (n₀ + (mTop :: ms).length) T₁) =
      tr.get (sytWord (n₀ + (mTop :: ms).length) T₂) :=
    buildSYTMaskedChain_get_eq_of_equalMinorSets hchain h1 h2 hm1 hm2 heq
  let key := tr.get (sytWord (n₀ + (mTop :: ms).length) T₁)
  have hlen_eq : n₀ + (mTop :: ms).length = n₀ + ms.length + 1 := by simp [Nat.add_assoc]
  have hmem1_raw : (key, T₁) ∈ collectSYTTriePairs (n₀ + (mTop :: ms).length) 0 [] tr [] := by
    have h := mem_collectSYTTriePairs_next (buildSYTMaskedChain n₀ m0 ms)
      (n₀ + ms.length + 1) 0 [] [] mTop (sytWord (n₀ + ms.length + 1) T₁) []
      (by rwa [← hlen_eq]) (sytWord_length _ T₁)
    rw [wordToSYT_sytWord _ T₁ (by rwa [← hlen_eq])] at h
    dsimp only [key, tr, buildSYTMaskedChain]
    rw [hlen_eq]; exact h
  have hmem2_raw : (key, T₂) ∈ collectSYTTriePairs (n₀ + (mTop :: ms).length) 0 [] tr [] := by
    have h := mem_collectSYTTriePairs_next (buildSYTMaskedChain n₀ m0 ms)
      (n₀ + ms.length + 1) 0 [] [] mTop (sytWord (n₀ + ms.length + 1) T₂) []
      (by rwa [← hlen_eq]) (sytWord_length _ T₂)
    rw [wordToSYT_sytWord _ T₂ (by rwa [← hlen_eq])] at h
    have h' : (tr.get (sytWord (n₀ + (mTop :: ms).length) T₂), T₂) ∈
        collectSYTTriePairs (n₀ + (mTop :: ms).length) 0 [] tr [] := by
      dsimp only [tr, buildSYTMaskedChain]; rw [hlen_eq]; exact h
    rwa [hget_eq.symm] at h'
  let sorted := sortKeyed (collectSYTTriePairs (n₀ + (mTop :: ms).length) 0 [] tr [])
  have hsorted' : isSortedKeyed sorted = true := hsorted
  have heq_out' : groupRuns sorted = C_out := heq_out
  have hm1s : (key, T₁) ∈ sorted := (mem_sortKeyed _ _).mpr hmem1_raw
  have hm2s : (key, T₂) ∈ sorted := (mem_sortKeyed _ _).mpr hmem2_raw
  rw [← heq_out']
  cases hxs : sorted with
  | nil => rw [hxs] at hm1s; cases hm1s
  | cons p rest =>
      rcases p with ⟨k0, T0⟩
      rw [hxs] at hsorted' hm1s hm2s
      have hs' : isSortedKeyed ((k0, []) :: rest) = true := by
        cases rest with
        | nil => rfl
        | cons q qs =>
            simp only [isSortedKeyed, Bool.and_eq_true, decide_eq_true_eq] at hsorted' ⊢
            exact hsorted'
      simp only [groupRuns]
      apply groupRunsAux_cover rest k0 [T0] hs' hne
      · rcases List.mem_cons.mp hm1s with heq1 | hr1
        · injection heq1 with hk ht; subst hk; subst ht; exact Or.inl ⟨rfl, List.mem_cons_self ..⟩
        · exact Or.inr hr1
      · rcases List.mem_cons.mp hm2s with heq2 | hr2
        · injection heq2 with hk ht; subst hk; subst ht; exact Or.inl ⟨rfl, List.mem_cons_self ..⟩
        · exact Or.inr hr2

/-! ### 7. Masked Multiset Soundness (`weightedMinorSum` + `checkMaskedMultisetInjective`) -/

theorem sumSYTDelAcc_eq (prev : SYTTrie) (n' : Nat) (T : Tableau) :
    ∀ (count start acc : Nat),
      sumSYTDelAcc prev n' T count start acc =
        acc + sumRange start count (fun m => prev.get (sytWord n' (deleteEntry T m))) := by
  intro count; induction count with
  | zero => intro _ acc; simp [sumSYTDelAcc, sumRange]
  | succ c' ih =>
      intro start acc
      simp only [sumSYTDelAcc, sumRange, ih (start + 1)]
      omega

theorem buildMultisetBaseMasked_get (f : Tableau → Nat) :
    ∀ (d curN : Nat) (S : Tableau) (m : SMask) (suf : List Nat),
      m.has suf = true → suf.length = d →
      (buildMultisetBaseMasked f d curN S m).get suf = f (wordToSYT curN S suf) := by
  intro d; induction d with
  | zero =>
      intro curN S m suf hm hl
      cases suf with
      | cons _ _ => simp at hl
      | nil =>
          cases m with
          | empty => simp [SMask.has] at hm
          | node _ => simp [SMask.has] at hm
          | leaf => rfl
  | succ d' ih =>
      intro curN S m suf hm hl
      cases suf with
      | nil => simp at hl
      | cons r rs =>
          cases m with
          | empty => simp [SMask.has] at hm
          | leaf => simp [SMask.has] at hm
          | node cs =>
              simp only [SMask.has] at hm
              cases hg : listGetOpt cs r with
              | none => rw [hg] at hm; cases hm
              | some sub =>
                  rw [hg] at hm; dsimp only at hm
                  have hmap := listGetOpt_mapSMaskIdx
                    (fun r' m' => buildMultisetBaseMasked f d' (curN + 1) (addCellToRow S r' (curN + 1)) m')
                    cs 0 r sub hg
                  simp only [Nat.zero_add] at hmap
                  dsimp only [buildMultisetBaseMasked, SYTTrie.get, wordToSYT]
                  rw [hmap]; dsimp only
                  exact ih (curN + 1) (addCellToRow S r (curN + 1)) sub rs hm (by simp at hl; omega)

theorem buildMultisetNextMasked_get (prev : SYTTrie) :
    ∀ (d curN : Nat) (S : Tableau) (revW : List Nat) (m : SMask) (suf : List Nat),
      m.has suf = true → suf.length = d →
      (buildMultisetNextMasked prev d curN S revW m).get suf =
        match curN + d with
        | 0 => prev.get []
        | n' + 1 =>
            let T := wordToSYT curN S suf
            let parentW := match (revW.reverse ++ suf).reverse with | _ :: ps => ps.reverse | [] => []
            sumSYTDelAcc prev n' T n' 1 (prev.get parentW) := by
  intro d; induction d with
  | zero =>
      intro curN S revW m suf hm hl
      cases suf with
      | cons _ _ => simp at hl
      | nil =>
          cases m with
          | empty => simp [SMask.has] at hm
          | node _ => simp [SMask.has] at hm
          | leaf =>
              simp only [Nat.add_zero, wordToSYT, List.append_nil, List.reverse_reverse]
              cases curN <;> rfl
  | succ d' ih =>
      intro curN S revW m suf hm hl
      cases suf with
      | nil => simp at hl
      | cons r rs =>
          cases m with
          | empty => simp [SMask.has] at hm
          | leaf => simp [SMask.has] at hm
          | node cs =>
              simp only [SMask.has] at hm
              cases hg : listGetOpt cs r with
              | none => rw [hg] at hm; cases hm
              | some sub =>
                  rw [hg] at hm; dsimp only at hm
                  have hmap := listGetOpt_mapSMaskIdx
                    (fun r' m' => buildMultisetNextMasked prev d' (curN + 1) (addCellToRow S r' (curN + 1)) (r' :: revW) m')
                    cs 0 r sub hg
                  simp only [Nat.zero_add] at hmap
                  dsimp only [buildMultisetNextMasked, SYTTrie.get]
                  rw [hmap]; dsimp only
                  have hcat : (r :: revW).reverse ++ rs = revW.reverse ++ r :: rs := by
                    simp [List.append_assoc]
                  have hadd : curN + 1 + d' = curN + (d' + 1) := by omega
                  have hrec := ih (curN + 1) (addCellToRow S r (curN + 1)) (r :: revW) sub rs hm (by simp at hl; omega)
                  rw [hadd, hcat] at hrec; exact hrec

theorem buildMultisetMaskedChain_get (f : Tableau → Nat) (n₀ : Nat) (m0 : SMask) :
    ∀ (ms : List SMask),
      checkSYTMaskChain n₀ m0 ms = true →
      ∀ T, IsSYT (n₀ + ms.length) T →
        (sytChainTop m0 ms).has (sytWord (n₀ + ms.length) T) = true →
        (buildMultisetMaskedChain f n₀ m0 ms).get (sytWord (n₀ + ms.length) T) =
          weightedMinorSum f ms.length T := by
  intro ms; induction ms with
  | nil =>
      intro _ T hT hm
      simp only [buildMultisetMaskedChain, List.length_nil, Nat.add_zero, weightedMinorSum] at hT hm ⊢
      rw [buildMultisetBaseMasked_get f n₀ 0 [] m0 (sytWord n₀ T) hm (sytWord_length n₀ T),
          wordToSYT_sytWord n₀ T hT]
  | cons m rest ih =>
      intro hchk T hT hm
      have hstep : checkSYTMaskStep (sytChainTop m0 rest) (n₀ + rest.length + 1) 0 [] [] m = true ∧
          checkSYTMaskChain n₀ m0 rest = true := by
        cases rest with
        | nil => exact ⟨hchk, rfl⟩
        | cons mPrev ms' =>
            simp only [checkSYTMaskChain, Bool.and_eq_true] at hchk
            exact ⟨by simpa [sytChainTop, show n₀ + ms'.length + 2 = n₀ + (ms'.length + 1) + 1 by omega] using hchk.1, hchk.2⟩
      have hT' : IsSYT (n₀ + rest.length + 1) T := by simpa [List.length_cons, Nat.add_assoc] using hT
      have hm' : m.has (sytWord (n₀ + rest.length + 1) T) = true := by
        simpa [sytChainTop, List.length_cons, Nat.add_assoc] using hm
      have hsp := checkSYTMaskStep_spec (sytChainTop m0 rest) (n₀ + rest.length + 1) 0 [] [] m
        isSYT_nil_zero rfl hstep.1 (sytWord (n₀ + rest.length + 1) T) hm'
      rw [wordToSYT_sytWord _ T hT'] at hsp
      have hdels : ∀ i, 1 ≤ i → i ≤ n₀ + rest.length + 1 →
          (sytChainTop m0 rest).has (sytWord (n₀ + rest.length) (deleteEntry T i)) = true := by
        intro i h1 h2
        have := hsp.2.2.2 i h1 (by omega)
        simpa [Nat.zero_add, Nat.add_sub_cancel] using this
      simp only [buildMultisetMaskedChain, List.length_cons]
      have hget := buildMultisetNextMasked_get (buildMultisetMaskedChain f n₀ m0 rest)
        (n₀ + rest.length + 1) 0 [] [] m (sytWord (n₀ + rest.length + 1) T) hm' (sytWord_length _ T)
      rw [show n₀ + (rest.length + 1) = n₀ + rest.length + 1 by omega]
      rw [hget]
      simp only [List.reverse_nil, List.nil_append, wordToSYT_sytWord _ T hT']
      rw [show Nat.add 0 (n₀ + rest.length) = n₀ + rest.length from Nat.zero_add _]
      have hparentW :
          (match (sytWord (n₀ + rest.length + 1) T).reverse with | _ :: ps => ps.reverse | [] => []) =
          sytWord (n₀ + rest.length) (removeMax (n₀ + rest.length + 1) T) := by
        rcases hT'.2.2.1 (n₀ + rest.length + 1) (by omega) (Nat.le_refl _) with ⟨r, c, hg, _⟩
        rcases eq_addCellToRow_removeMax hT' hg with ⟨hadd, hEq⟩
        have hsw : sytWord (n₀ + rest.length + 1) T =
            sytWord (n₀ + rest.length) (removeMax (n₀ + rest.length + 1) T) ++ [r] := by
          conv => lhs; rw [hEq]
          exact sytWord_addCellToRow (removeMax_isSYT hT') hadd
        rw [hsw, List.reverse_append]; simp
      have hrm_eq : deleteEntry T (n₀ + rest.length + 1) = removeMax (n₀ + rest.length + 1) T := by
        cases h0 : n₀ + rest.length with
        | zero =>
            have hT1 := isSYT_one_unique (by rwa [h0] at hT')
            rw [hT1]; rfl
        | succ _ => rw [← h0]; exact deleteEntry_max_eq_removeMax (n := n₀ + rest.length + 1) (by omega) hT'
      rw [hparentW, sumSYTDelAcc_eq]
      unfold weightedMinorSum
      rw [isSYT_totalCells hT', sumRange_split_last 1 (n₀ + rest.length)]
      have hrm_has : (sytChainTop m0 rest).has (sytWord (n₀ + rest.length) (removeMax (n₀ + rest.length + 1) T)) = true := by
        rw [← hrm_eq]; exact hdels (n₀ + rest.length + 1) (by omega) (Nat.le_refl _)
      have hlast : (buildMultisetMaskedChain f n₀ m0 rest).get
          (sytWord (n₀ + rest.length) (removeMax (n₀ + rest.length + 1) T)) =
          weightedMinorSum f rest.length (deleteEntry T (1 + (n₀ + rest.length))) := by
        rw [show 1 + (n₀ + rest.length) = n₀ + rest.length + 1 by omega, hrm_eq]
        exact ih hstep.2 (removeMax (n₀ + rest.length + 1) T) (removeMax_isSYT hT') hrm_has
      have hcongr := sumRange_congr 1 (n₀ + rest.length)
        (fun i => (buildMultisetMaskedChain f n₀ m0 rest).get (sytWord (n₀ + rest.length) (deleteEntry T i)))
        (fun i => weightedMinorSum f rest.length (deleteEntry T i))
        (fun i hi1 hi2 => ih hstep.2 (deleteEntry T i)
          (deleteEntry_isSYT_and_shape hT' hi1 (by omega)).1 (hdels i hi1 (by omega)))
      rw [hcongr, hlast]; omega

/-- Single-pass masked multiset injectivity checker over any `CollidingCover k n C`:
verifies every class in `C` receives strictly distinct `weightedMinorSum (tabWeight n₀) k` hashes! -/
def checkMaskedMultisetInjective (n₀ : Nat) (m0 : SMask) (ms : List SMask)
    (C : List (List Tableau)) : Bool :=
  let n := n₀ + ms.length
  let mTop := sytChainTop m0 ms
  checkSYTMaskChain n₀ m0 ms &&
  C.all (fun cls => cls.all fun T => mTop.has (sytWord n T)) &&
  let tr := buildMultisetMaskedChain (tabWeight n₀) n₀ m0 ms
  C.all fun cls =>
    let scls := sortKeyed (cls.map fun T => (tr.get (sytWord n T), T))
    isSortedKeyed scls && noDistinctSameKey scls

theorem injectiveMinorMultiset_of_checkMasked (n₀ : Nat) (m0 : SMask) (ms : List SMask)
    {C : List (List Tableau)}
    (hC : CollidingCover ms.length (n₀ + ms.length) C)
    (hok : checkMaskedMultisetInjective n₀ m0 ms C = true) :
    InjectiveMinorMultiset ms.length (n₀ + ms.length) := by
  simp only [checkMaskedMultisetInjective, Bool.and_eq_true, List.all_eq_true] at hok
  rcases hok with ⟨⟨hchain, hcovMask⟩, hallCls⟩
  intro T₁ T₂ h1 h2 heqM
  by_cases heqT : T₁ = T₂
  · exact heqT
  · exfalso
    have heqS := equalMinorSets_of_equalMinorMultisets heqM
    rcases hC T₁ T₂ h1 h2 heqT heqS with ⟨cls, hcls, ht1, ht2⟩
    have hm1 := hcovMask cls hcls T₁ ht1
    have hm2 := hcovMask cls hcls T₂ ht2
    have hc := hallCls cls hcls
    let tr := buildMultisetMaskedChain (tabWeight n₀) n₀ m0 ms
    let scls := sortKeyed (cls.map fun T => (tr.get (sytWord (n₀ + ms.length) T), T))
    have hv1 := buildMultisetMaskedChain_get (tabWeight n₀) n₀ m0 ms hchain T₁ h1 hm1
    have hv2 := buildMultisetMaskedChain_get (tabWeight n₀) n₀ m0 ms hchain T₂ h2 hm2
    have hveq : tr.get (sytWord (n₀ + ms.length) T₁) = tr.get (sytWord (n₀ + ms.length) T₂) := by
      dsimp only [tr]; rw [hv1, hv2]
      exact weightedMinorSum_eq_of_equalMinorMultisets (tabWeight n₀) h1 h2 heqM
    have hs1 : (tr.get (sytWord (n₀ + ms.length) T₁), T₁) ∈ scls := by
      dsimp only [scls]; rw [mem_sortKeyed, List.mem_map]; exact ⟨T₁, ht1, rfl⟩
    have hs2 : (tr.get (sytWord (n₀ + ms.length) T₁), T₂) ∈ scls := by
      dsimp only [scls]; rw [mem_sortKeyed, List.mem_map]
      exact ⟨T₂, ht2, by dsimp only [tr]; rw [hveq]⟩
    exact heqT (noDistinctSameKey_sound scls hc.1 hc.2 _ T₁ T₂ hs1 hs2)

end SytHookConjectureRefutation.MaxLean
