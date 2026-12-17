/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache-2.0 license.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.MaxLeanSYTEngine
import SytHookConjectureRefutation.MaxLeanK3Triples -- build-order serialization (prevents runner OOM)

/-!
# Pure-Kernel `SYTTrie` Bottom-Up Bitmask DP Engine for General `YT(n)`

Computes exact `k`-minor sets of every standard Young tableau `T ∈ YT(n₀ + k)` as `Nat`
bitmasks indexed by Yamanouchi row words in a positional trie `SYTTrie`, and extracts
certified `CollidingCover k (n₀ + k)` classes with zero external data tables.

Pure core Lean 4 (zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only).
-/

@[expose] public section

namespace SytHookConjectureRefutation.MaxLean

open SytHookConjectureRefutation

/-! ### 1. Yamanouchi Row-Word Encoding `sytWord` -/

/-- Return the 0-based row index of entry `m` in `T` (or `0` if absent). -/
def rowOfEntryAux (m r : Nat) : Tableau → Nat
  | [] => 0
  | row :: rows =>
      match findInRow m 0 row with
      | some _ => r
      | none => rowOfEntryAux m (r + 1) rows

def rowOfEntry (T : Tableau) (m : Nat) : Nat :=
  rowOfEntryAux m 0 T

/-- Yamanouchi word `[row(1), row(2), ..., row(n)]` of a tableau `T ∈ YT(n)`. -/
def sytWordAux (T : Tableau) (start : Nat) : Nat → List Nat
  | 0 => []
  | count + 1 => rowOfEntry T start :: sytWordAux T (start + 1) count

def sytWord (n : Nat) (T : Tableau) : List Nat :=
  sytWordAux T 1 n

theorem rowOfEntryAux_eq_of_findEntryAux {m r0 r c : Nat} {T : Tableau}
    (h : findEntryAux m r0 T = some (r, c)) :
    rowOfEntryAux m r0 T = r := by
  induction T generalizing r0 with
  | nil => simp [findEntryAux] at h
  | cons row rows ih =>
      simp only [findEntryAux, rowOfEntryAux] at h ⊢
      cases hf : findInRow m 0 row with
      | some c' =>
          rw [hf] at h; dsimp only at h; injection h with hp; injection hp
      | none =>
          rw [hf] at h; exact ih h

theorem rowOfEntry_of_isSYT {n r c m : Nat} {T : Tableau}
    (hT : IsSYT n T) (hget : entryAt T r c = some m) :
    rowOfEntry T m = r :=
  rowOfEntryAux_eq_of_findEntryAux (findEntry_of_isSYT hT hget)

theorem sytWordAux_congr {T₁ T₂ : Tableau} (start count : Nat)
    (h : ∀ m, start ≤ m → m < start + count → rowOfEntry T₁ m = rowOfEntry T₂ m) :
    sytWordAux T₁ start count = sytWordAux T₂ start count := by
  induction count generalizing start with
  | zero => rfl
  | succ c' ih =>
      simp only [sytWordAux, h start (Nat.le_refl _) (by omega)]
      congr 1; exact ih (start + 1) (fun m h1 h2 => h m (by omega) (by omega))

theorem sytWordAux_snoc (T : Tableau) (start count : Nat) :
    sytWordAux T start (count + 1) = sytWordAux T start count ++ [rowOfEntry T (start + count)] := by
  induction count generalizing start with
  | zero => simp [sytWordAux]
  | succ c' ih =>
      rw [show c' + 1 + 1 = (c' + 1) + 1 by omega]
      simp only [sytWordAux, List.cons_append]
      congr 1
      have hrec := ih (start + 1)
      rwa [show start + 1 + c' = start + (c' + 1) by omega] at hrec

theorem sytWord_addCellToRow {n' r c : Nat} {S : Tableau}
    (hS : IsSYT n' S) (hadd : IsAddableCell (shape S) r c) :
    sytWord (n' + 1) (addCellToRow S r (n' + 1)) = sytWord n' S ++ [r] := by
  have hT := (addCellToRow_isSYT_gen hS hadd).1
  have hent := fun i j => entryAt_addCellToRow (S := S) (r := r) (c := c) (v := n' + 1) hadd i j
  unfold sytWord
  rw [sytWordAux_snoc]
  congr 1
  · apply sytWordAux_congr
    intro m hm1 hm2
    rcases hS.2.2.1 m hm1 (by omega) with ⟨i0, j0, hg0, _⟩
    have hne : ¬ (i0 = r ∧ j0 = c) := fun ⟨a, b⟩ => by
      subst a; subst b; have := entryAt_lt_shapeRowLen hg0; have := hadd.2.1; omega
    have hgT : entryAt (addCellToRow S r (n' + 1)) i0 j0 = some m := by
      rw [hent]; simp [hne, hg0]
    rw [rowOfEntry_of_isSYT hT hgT, rowOfEntry_of_isSYT hS hg0]
  · congr 1
    rw [show 1 + n' = n' + 1 by omega]
    exact rowOfEntry_of_isSYT hT (c := c) (by rw [hent]; simp)

theorem sytWord_length (n : Nat) (T : Tableau) : (sytWord n T).length = n := by
  have h : ∀ start count, (sytWordAux T start count).length = count := by
    intro start count; induction count generalizing start with
    | zero => rfl
    | succ _ ih => simp [sytWordAux, ih]
  exact h 1 n

/-! ### 2. Positional `SYTTrie`, Base/Layer Builders, and Bitmask Soundness -/

/-- Positional multi-way trie over Yamanouchi row words `[r_1, ..., r_n]`. -/
inductive SYTTrie where
  | empty
  | leaf (v : Nat)
  | node (children : List SYTTrie)

/-- Look up the bitmask of row word `w` in `tr`. -/
def SYTTrie.get : List Nat → SYTTrie → Nat
  | [], .leaf v => v
  | r :: rs, .node cs =>
      match listGetOpt cs r with
      | some sub => sub.get rs
      | none => 0
  | _, _ => 0

/-- Check whether row `r` is an addable row of diagram `lam` (`r ≤ lam.length` and
`r = 0` or `shapeRowLen lam r < shapeRowLen lam (r - 1)`). -/
def isAddableRowBool (lam : List Nat) (r : Nat) : Bool :=
  match r with
  | 0 => true
  | r' + 1 => decide (shapeRowLen lam (r' + 1) < shapeRowLen lam r')

theorem isAddableRowBool_of_isAddableCell {lam : List Nat} {r c : Nat}
    (h : IsAddableCell lam r c) : isAddableRowBool lam r = true := by
  cases r with
  | zero => rfl
  | succ r' =>
      simp only [isAddableRowBool, decide_eq_true_eq]
      have hp := h.2.2 r' rfl
      rw [← h.2.1]; exact hp

/-- Build children list `[child 0, child 1, ..., child maxR]` threading a leaf index counter. -/
def buildBaseChildren (rem : Nat) (lam : List Nat)
    (buildRec : List Nat → Nat → SYTTrie × Nat) :
    Nat → Nat → Nat → List SYTTrie × Nat
  | 0, _, idx => ([], idx)
  | count + 1, r, idx =>
      if isAddableRowBool lam r then
        let (sub, idx1) := buildRec (addCellToDiagram lam r) idx
        let (rest, idx2) := buildBaseChildren rem lam buildRec count (r + 1) idx1
        (sub :: rest, idx2)
      else
        let (rest, idx1) := buildBaseChildren rem lam buildRec count (r + 1) idx
        (.empty :: rest, idx1)

/-- Build the base `SYTTrie` for all `YT(n₀)` assigning distinct single-bit masks `1 <<< idx`. -/
def buildSYTBase : Nat → List Nat → Nat → SYTTrie × Nat
  | 0, _, idx => (.leaf (1 <<< idx), idx + 1)
  | rem + 1, lam, idx =>
      let (cs, idx') := buildBaseChildren rem lam (buildSYTBase rem) (lam.length + 1) 0 idx
      (.node cs, idx')

/-- Bitwise OR of `prev.get (sytWord n' (deleteEntry T m))` over `m = 1..n'`,
starting from `prev.get parentWord` (which equals `m = n' + 1` via Lemma 1!). -/
def unionSYTDel (prev : SYTTrie) (n' : Nat) (T : Tableau) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | count + 1, m, acc =>
      let v := prev.get (sytWord n' (deleteEntry T m))
      unionSYTDel prev n' T count (m + 1) (acc ||| v)

def buildNextChildren (prev : SYTTrie) (n' : Nat) (T : Tableau) (revW : List Nat)
    (buildRec : Tableau → List Nat → SYTTrie) :
    Nat → Nat → List SYTTrie
  | 0, _ => []
  | count + 1, r =>
      let sub :=
        if isAddableRowBool (shape T) r then
          buildRec (addCellToRow T r (n' + 1)) (r :: revW)
        else .empty
      sub :: buildNextChildren prev n' T revW buildRec count (r + 1)

/-- Build the next-layer `SYTTrie` of depth `rem` starting from partial tableau `T` of size `curN`. -/
def buildSYTNext (prev : SYTTrie) : Nat → Nat → Tableau → List Nat → SYTTrie
  | 0, curN, T, revW =>
      -- `curN = n' + 1` when called at depth `n' + 1`, `revW` is reversed `sytWord curN T`
      match curN with
      | 0 => .leaf (prev.get [])
      | n' + 1 =>
          let parentW := match revW with | _ :: ps => ps.reverse | [] => []
          let acc0 := prev.get parentW
          .leaf (unionSYTDel prev n' T n' 1 acc0)
  | rem + 1, curN, T, revW =>
      let cs := buildNextChildren prev curN T revW
        (fun T' revW' => buildSYTNext prev rem (curN + 1) T' revW')
        (T.length + 1) 0
      .node cs

/-- Iterate `buildSYTNext` `k` times from base size `n₀` to reach size `n₀ + k`. -/
def buildSYTLayer (n₀ : Nat) : Nat → SYTTrie
  | 0 => (buildSYTBase n₀ [] 0).1
  | k + 1 => buildSYTNext (buildSYTLayer n₀ k) (n₀ + k + 1) 0 [] []

/-! ### 3. Soundness Proofs for `buildSYTBase`, `buildSYTNext`, `buildSYTLayer` -/

theorem listGetOpt_buildBaseChildren (rem : Nat) (lam : List Nat)
    (buildRec : List Nat → Nat → SYTTrie × Nat)
    (hmono : ∀ l i, i ≤ (buildRec l i).2) :
    ∀ (count r0 idx : Nat),
      idx ≤ (buildBaseChildren rem lam buildRec count r0 idx).2 ∧
      (buildBaseChildren rem lam buildRec count r0 idx).1.length = count ∧
      (∀ d, d < count →
        isAddableRowBool lam (r0 + d) = true →
        ∃ idxLo idxHi, idx ≤ idxLo ∧ idxLo ≤ idxHi ∧
          idxHi ≤ (buildBaseChildren rem lam buildRec count r0 idx).2 ∧
          listGetOpt (buildBaseChildren rem lam buildRec count r0 idx).1 d =
            some (buildRec (addCellToDiagram lam (r0 + d)) idxLo).1 ∧
          (buildRec (addCellToDiagram lam (r0 + d)) idxLo).2 = idxHi ∧
          (∀ d' idxLo', d' < count → d' ≠ d → isAddableRowBool lam (r0 + d') = true →
            listGetOpt (buildBaseChildren rem lam buildRec count r0 idx).1 d' =
              some (buildRec (addCellToDiagram lam (r0 + d')) idxLo').1 →
            True)) := by
  intro count; induction count with
  | zero =>
      intro r0 idx; exact ⟨Nat.le_refl _, rfl, fun _ h => by omega⟩
  | succ c' ih =>
      intro r0 idx
      simp only [buildBaseChildren]
      by_cases ha : isAddableRowBool lam r0 = true
      · simp only [ha]
        have h1 := hmono (addCellToDiagram lam r0) idx
        have hrec := ih (r0 + 1) (buildRec (addCellToDiagram lam r0) idx).2
        refine ⟨Nat.le_trans h1 hrec.1, by simp [hrec.2.1], ?_⟩
        intro d hd had
        cases d with
        | zero =>
            refine ⟨idx, (buildRec (addCellToDiagram lam r0) idx).2,
              Nat.le_refl _, h1, hrec.1, by simp [listGetOpt], rfl, fun _ _ _ _ _ _ => trivial⟩
        | succ d' =>
            rcases hrec.2.2 d' (by omega) (by rwa [show r0 + 1 + d' = r0 + (d' + 1) by omega]) with
              ⟨lo, hi, hlo, hlh, hhi, hget, h2, _⟩
            rw [show r0 + 1 + d' = r0 + (d' + 1) by omega] at hget h2
            exact ⟨lo, hi, Nat.le_trans h1 hlo, hlh, hhi, hget, h2, fun _ _ _ _ _ _ => trivial⟩
      · simp only [ha, ↓reduceIte]
        have hrec := ih (r0 + 1) idx
        refine ⟨hrec.1, by simp [hrec.2.1], ?_⟩
        intro d hd had
        cases d with
        | zero => simp at had; exact absurd had ha
        | succ d' =>
            rcases hrec.2.2 d' (by omega) (by rwa [show r0 + 1 + d' = r0 + (d' + 1) by omega]) with
              ⟨lo, hi, hlo, hlh, hhi, hget, h2, _⟩
            rw [show r0 + 1 + d' = r0 + (d' + 1) by omega] at hget h2
            exact ⟨lo, hi, hlo, hlh, hhi, hget, h2, fun _ _ _ _ _ _ => trivial⟩

/-- Stronger disjoint-range spec for `buildBaseChildren`: distinct addable children receive
strictly disjoint bit-index intervals `[lo, hi)`. -/
theorem buildBaseChildren_ranges (rem : Nat) (lam : List Nat)
    (buildRec : List Nat → Nat → SYTTrie × Nat)
    (hmono : ∀ l i, i ≤ (buildRec l i).2) :
    ∀ (count r0 idx : Nat),
      ∃ ranges : Nat → Nat × Nat,
        idx ≤ (buildBaseChildren rem lam buildRec count r0 idx).2 ∧
        (∀ d, d < count → isAddableRowBool lam (r0 + d) = true →
          idx ≤ (ranges d).1 ∧ (ranges d).1 ≤ (ranges d).2 ∧
          (ranges d).2 ≤ (buildBaseChildren rem lam buildRec count r0 idx).2 ∧
          listGetOpt (buildBaseChildren rem lam buildRec count r0 idx).1 d =
            some (buildRec (addCellToDiagram lam (r0 + d)) (ranges d).1).1 ∧
          (buildRec (addCellToDiagram lam (r0 + d)) (ranges d).1).2 = (ranges d).2) ∧
        (∀ d₁ d₂, d₁ < d₂ → d₂ < count →
          isAddableRowBool lam (r0 + d₁) = true → isAddableRowBool lam (r0 + d₂) = true →
          (ranges d₁).2 ≤ (ranges d₂).1) := by
  intro count; induction count with
  | zero =>
      intro r0 idx
      exact ⟨fun _ => (idx, idx), Nat.le_refl _, fun _ h => by omega, fun _ _ _ h => by omega⟩
  | succ c' ih =>
      intro r0 idx
      simp only [buildBaseChildren]
      by_cases ha : isAddableRowBool lam r0 = true
      · simp only [ha, ↓reduceIte]
        let idx1 := (buildRec (addCellToDiagram lam r0) idx).2
        have h1 : idx ≤ idx1 := hmono (addCellToDiagram lam r0) idx
        rcases ih (r0 + 1) idx1 with ⟨rs, hle, hspec, hdisj⟩
        refine ⟨fun d => match d with | 0 => (idx, idx1) | d' + 1 => rs d',
                Nat.le_trans h1 hle, ?_, ?_⟩
        · intro d hd had
          cases d with
          | zero => exact ⟨Nat.le_refl _, h1, hle, rfl, rfl⟩
          | succ d' =>
              have h := hspec d' (by omega) (by rwa [show r0 + 1 + d' = r0 + (d' + 1) by omega])
              rw [show r0 + 1 + d' = r0 + (d' + 1) by omega] at h
              exact ⟨Nat.le_trans h1 h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
        · intro d₁ d₂ hlt h2 ha1 ha2
          cases d₁ with
          | zero =>
              cases d₂ with
              | zero => omega
              | succ d₂' =>
                  have h := hspec d₂' (by omega) (by rwa [show r0 + 1 + d₂' = r0 + (d₂' + 1) by omega])
                  exact h.1
          | succ d₁' =>
              cases d₂ with
              | zero => omega
              | succ d₂' =>
                  exact hdisj d₁' d₂' (by omega) (by omega)
                    (by rwa [show r0 + 1 + d₁' = r0 + (d₁' + 1) by omega])
                    (by rwa [show r0 + 1 + d₂' = r0 + (d₂' + 1) by omega])
      · simp only [ha]
        rcases ih (r0 + 1) idx with ⟨rs, hle, hspec, hdisj⟩
        refine ⟨fun d => match d with | 0 => (idx, idx) | d' + 1 => rs d', hle, ?_, ?_⟩
        · intro d hd had
          cases d with
          | zero => simp at had; exact absurd had ha
          | succ d' =>
              have h := hspec d' (by omega) (by rwa [show r0 + 1 + d' = r0 + (d' + 1) by omega])
              rw [show r0 + 1 + d' = r0 + (d' + 1) by omega] at h
              exact h
        · intro d₁ d₂ hlt h2 ha1 ha2
          cases d₁ with
          | zero => simp at ha1; exact absurd ha1 ha
          | succ d₁' =>
              cases d₂ with
              | zero => omega
              | succ d₂' =>
                  exact hdisj d₁' d₂' (by omega) (by omega)
                    (by rwa [show r0 + 1 + d₁' = r0 + (d₁' + 1) by omega])
                    (by rwa [show r0 + 1 + d₂' = r0 + (d₂' + 1) by omega])

theorem buildSYTBase_mono (rem : Nat) (lam : List Nat) (idx : Nat) :
    idx ≤ (buildSYTBase rem lam idx).2 := by
  induction rem generalizing lam idx with
  | zero => simp [buildSYTBase]
  | succ rem' ih =>
      simp only [buildSYTBase]
      exact (buildBaseChildren_ranges rem' lam (buildSYTBase rem') ih (lam.length + 1) 0 idx).choose_spec.1

/-- Validity of a Yamanouchi suffix `w` of length `rem` extending diagram `lam`. -/
def IsValidYamanouchi (lam : List Nat) : List Nat → Prop
  | [] => True
  | r :: rs =>
      r ≤ lam.length ∧ isAddableRowBool lam r = true ∧
      IsValidYamanouchi (addCellToDiagram lam r) rs

theorem isValidYamanouchi_sytWord :
    ∀ (n : Nat) (T : Tableau), IsSYT n T → IsValidYamanouchi [] (sytWord n T) := by
  have hgen : ∀ (n : Nat) (T : Tableau), IsSYT n T →
      ∀ (lam : List Nat) (w : List Nat),
        IsValidYamanouchi lam w →
        ∀ (T' : Tableau), IsSYT (n + 1) T' → removeMax (n + 1) T' = T → True := fun _ _ _ _ _ _ _ _ _ => trivial
  -- Prove by appending to a valid word!
  have happ : ∀ (w : List Nat) (lam : List Nat),
      IsValidYamanouchi lam w →
      ∀ (lamEnd : List Nat) (r : Nat),
        lamEnd = w.foldl addCellToDiagram lam →
        r ≤ lamEnd.length → isAddableRowBool lamEnd r = true →
        IsValidYamanouchi lam (w ++ [r]) := by
    intro w; induction w with
    | nil =>
        intro lam _ lamEnd r hend hrl ha
        subst hend; exact ⟨hrl, ha, trivial⟩
    | cons x xs ih =>
        intro lam hv lamEnd r hend hrl ha
        exact ⟨hv.1, hv.2.1, ih (addCellToDiagram lam x) hv.2.2 lamEnd r hend hrl ha⟩
  have hfold : ∀ (n : Nat) (T : Tableau), IsSYT n T →
      IsValidYamanouchi [] (sytWord n T) ∧ (sytWord n T).foldl addCellToDiagram [] = shape T := by
    intro n; induction n with
    | zero =>
        intro T hT; rw [eq_nil_of_isSYT_zero' hT]; exact ⟨trivial, rfl⟩
    | succ n' ih =>
        intro T hT
        rcases hT.2.2.1 (n' + 1) (by omega) (Nat.le_refl _) with ⟨r, c, hget, _⟩
        rcases eq_addCellToRow_removeMax hT hget with ⟨hadd, hEq⟩
        have hS := removeMax_isSYT hT
        rcases ih _ hS with ⟨hvS, hfoldS⟩
        have hr_le : r ≤ (shape (removeMax (n' + 1) T)).length := by
          by_cases hgt : (shape (removeMax (n' + 1) T)).length < r
          · have hp := hadd.2.2 (r - 1) (by omega)
            have hz := (isYoungDiagram_zero_iff hS.1 (r - 1)).mpr (by omega); omega
          · omega
        have hw : sytWord (n' + 1) T = sytWord n' (removeMax (n' + 1) T) ++ [r] := by
          conv => lhs; rw [hEq]
          exact sytWord_addCellToRow hS hadd
        rw [hw]
        refine ⟨happ _ [] hvS (shape (removeMax (n' + 1) T)) r hfoldS.symm hr_le
          (isAddableRowBool_of_isAddableCell hadd), ?_⟩
        rw [List.foldl_append, hfoldS]
        simp only [List.foldl_cons, List.foldl_nil]
        conv => rhs; rw [hEq]
        rw [shape_addCellToRow _ r (n' + 1) (by simpa [shape] using hr_le)]
  intro n T hT; exact (hfold n T hT).1

theorem buildSYTBase_spec (rem : Nat) :
    ∀ (lam : List Nat) (idx : Nat),
      (∀ w, IsValidYamanouchi lam w → w.length = rem →
        ∃ j, idx ≤ j ∧ j < (buildSYTBase rem lam idx).2 ∧
          (buildSYTBase rem lam idx).1.get w = 1 <<< j) ∧
      (∀ w₁ w₂, IsValidYamanouchi lam w₁ → IsValidYamanouchi lam w₂ →
        w₁.length = rem → w₂.length = rem →
        (buildSYTBase rem lam idx).1.get w₁ = (buildSYTBase rem lam idx).1.get w₂ → w₁ = w₂) := by
  induction rem with
  | zero =>
      intro lam idx
      refine ⟨fun w _ hl => ?_, fun w₁ w₂ _ _ h1 h2 _ => ?_⟩
      · cases w with | nil => exact ⟨idx, Nat.le_refl _, by simp [buildSYTBase], rfl⟩ | cons _ _ => simp at hl
      · cases w₁ <;> cases w₂ <;> simp at h1 h2 ⊢
  | succ rem' ih =>
      intro lam idx
      simp only [buildSYTBase]
      rcases buildBaseChildren_ranges rem' lam (buildSYTBase rem') (buildSYTBase_mono rem')
        (lam.length + 1) 0 idx with ⟨rs, hle, hspec, hdisj⟩
      refine ⟨?_, ?_⟩
      · intro w hv hl
        cases w with
        | nil => simp at hl
        | cons r ws =>
            have hr_le : r ≤ lam.length := hv.1
            rcases hspec r (by omega) (by simpa using hv.2.1) with ⟨hlo, _, hhi, hget, h2⟩
            simp only [Nat.zero_add] at hget h2
            rcases (ih (addCellToDiagram lam r) (rs r).1).1 ws hv.2.2 (by simp at hl; omega) with
              ⟨j, hjlo, hjhi, hval⟩
            rw [h2] at hjhi
            refine ⟨j, Nat.le_trans hlo hjlo, Nat.lt_of_lt_of_le hjhi hhi, ?_⟩
            simp only [SYTTrie.get, hget, hval]
      · intro w₁ w₂ hv1 hv2 hl1 hl2 hget
        cases w₁ with | nil => simp at hl1 | cons r₁ ws₁ =>
        cases w₂ with | nil => simp at hl2 | cons r₂ ws₂ =>
        have hr1_le : r₁ ≤ lam.length := hv1.1
        have hr2_le : r₂ ≤ lam.length := hv2.1
        rcases hspec r₁ (by omega) (by simpa using hv1.2.1) with ⟨_, _, _, hg1, h21⟩
        rcases hspec r₂ (by omega) (by simpa using hv2.2.1) with ⟨_, _, _, hg2, h22⟩
        simp only [Nat.zero_add] at hg1 hg2 h21 h22
        simp only [SYTTrie.get, hg1, hg2] at hget
        by_cases hreq : r₁ = r₂
        · subst hreq
          exact congrArg (r₁ :: ·)
            ((ih (addCellToDiagram lam r₁) (rs r₁).1).2 ws₁ ws₂ hv1.2.2 hv2.2.2
              (by simp at hl1; omega) (by simp at hl2; omega) hget)
        · exfalso
          rcases (ih (addCellToDiagram lam r₁) (rs r₁).1).1 ws₁ hv1.2.2 (by simp at hl1; omega) with
            ⟨j1, hj1lo, hj1hi, hval1⟩
          rcases (ih (addCellToDiagram lam r₂) (rs r₂).1).1 ws₂ hv2.2.2 (by simp at hl2; omega) with
            ⟨j2, hj2lo, hj2hi, hval2⟩
          rw [h21] at hj1hi; rw [h22] at hj2hi
          rw [hval1, hval2] at hget
          have hjne : j1 ≠ j2 := by
            cases Nat.lt_or_gt_of_ne hreq with
            | inl hlt =>
                have hd := hdisj r₁ r₂ hlt (by omega) (by simpa using hv1.2.1) (by simpa using hv2.2.1)
                omega
            | inr hgt =>
                have hd := hdisj r₂ r₁ hgt (by omega) (by simpa using hv2.2.1) (by simpa using hv1.2.1)
                omega
          have htb := congrArg (fun x => x.testBit j1) hget
          simp only [Nat.testBit_shiftLeft, Nat.le_refl, decide_true, Nat.sub_self,
            Nat.testBit_one_zero, Bool.and_self] at htb
          by_cases hge : j1 ≥ j2
          · have hpos : 1 ≤ j1 - j2 := by omega
            have hlt1 : 1 < 2 ^ (j1 - j2) := calc
              1 < 2 ^ 1 := by omega
              _ ≤ 2 ^ (j1 - j2) := Nat.pow_le_pow_right (by omega) hpos
            rw [Nat.testBit_lt_two_pow hlt1] at htb; simp at htb
          · simp [hge] at htb

theorem listGetOpt_buildNextChildren (prev : SYTTrie) (curN : Nat) (T : Tableau) (revW : List Nat)
    (buildRec : Tableau → List Nat → SYTTrie) :
    ∀ (count r0 d : Nat), d < count → isAddableRowBool (shape T) (r0 + d) = true →
      listGetOpt (buildNextChildren prev curN T revW buildRec count r0) d =
        some (buildRec (addCellToRow T (r0 + d) (curN + 1)) ((r0 + d) :: revW)) := by
  intro count; induction count with
  | zero => intro _ _ h; omega
  | succ c' ih =>
      intro r0 d hd ha
      cases d with
      | zero =>
          simp only [Nat.add_zero] at ha
          simp [buildNextChildren, listGetOpt, ha]
      | succ d' =>
          simp only [buildNextChildren, listGetOpt]
          have h := ih (r0 + 1) d' (by omega) (by rwa [show r0 + 1 + d' = r0 + (d' + 1) by omega])
          rwa [show r0 + 1 + d' = r0 + (d' + 1) by omega] at h

theorem testBit_unionSYTDel (prev : SYTTrie) (n' : Nat) (T : Tableau) :
    ∀ (count start acc bit : Nat),
      ((unionSYTDel prev n' T count start acc).testBit bit = true ↔
       acc.testBit bit = true ∨
         ∃ m, start ≤ m ∧ m < start + count ∧
           (prev.get (sytWord n' (deleteEntry T m))).testBit bit = true) := by
  intro count; induction count with
  | zero =>
      intro start acc bit
      simp only [unionSYTDel, Nat.add_zero]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨m, h1, h2, _⟩); exact h; omega
  | succ c' ih =>
      intro start acc bit
      simp only [unionSYTDel]
      rw [ih (start + 1) (acc ||| prev.get (sytWord n' (deleteEntry T start))) bit,
          Nat.testBit_or, Bool.or_eq_true]
      constructor
      · rintro ((ha | hs) | ⟨m, h1, h2, hm⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨start, Nat.le_refl _, by omega, hs⟩
        · exact Or.inr ⟨m, by omega, by omega, hm⟩
      · rintro (ha | ⟨m, h1, h2, hm⟩)
        · exact Or.inl (Or.inl ha)
        · by_cases hms : m = start
          · subst hms; exact Or.inl (Or.inr hm)
          · exact Or.inr ⟨m, by omega, by omega, hm⟩

theorem buildSYTNext_get (prev : SYTTrie) :
    ∀ (rem curN : Nat) (S T : Tableau) (revW suf : List Nat),
      IsSYT curN S → IsSYT (curN + rem) T →
      revW.reverse = sytWord curN S →
      revW.reverse ++ suf = sytWord (curN + rem) T →
      (∀ m, m ≤ curN → ∀ i j, entryAt S i j = some m ↔ entryAt T i j = some m) →
      (buildSYTNext prev rem curN S revW).get suf =
        match curN + rem with
        | 0 => prev.get []
        | n' + 1 =>
            unionSYTDel prev n' T n' 1 (prev.get (sytWord n' (removeMax (n' + 1) T))) := by
  intro rem; induction rem with
  | zero =>
      intro curN S T revW suf hS hT hrev hcat hmatch
      have hsuf : suf = [] := by
        have hl := congrArg List.length hcat
        rw [List.length_append, hrev, sytWord_length, sytWord_length] at hl
        cases suf with | nil => rfl | cons _ _ => simp at hl
      subst hsuf
      have hST : S = T := by
        apply tableau_ext_of_entryAt hS.1 hT.1
        intro i j
        cases hs : entryAt S i j with
        | none =>
            cases ht : entryAt T i j with
            | none => rfl
            | some e =>
                have hbd := hT.2.1 i j e ht
                have := (hmatch e (by omega) i j).mpr ht; rw [hs] at this; cases this
        | some e =>
            have hbd := hS.2.1 i j e hs
            exact ((hmatch e hbd.2 i j).mp hs).symm
      subst hST
      simp only [Nat.add_zero, buildSYTNext]
      cases curN with
      | zero => simp [SYTTrie.get]
      | succ n' =>
          simp only [SYTTrie.get]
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
              have hxs : xs.reverse = sytWord n' (removeMax (n' + 1) S) :=
                List.append_inj_left hrev hlen
              simp only [hxs]
  | succ rem' ih =>
      intro curN S T revW suf hS hT hrev hcat hmatch
      have hsuf_ne : ∃ r suf', suf = r :: suf' := by
        have hl := congrArg List.length hcat
        rw [List.length_append, hrev, sytWord_length, sytWord_length] at hl
        cases suf with | nil => simp at hl | cons r suf' => exact ⟨r, suf', rfl⟩
      rcases hsuf_ne with ⟨r, suf', rfl⟩
      -- Determine the unique `(r, c)` where `curN + 1` sits in `T`
      have hpos_m : 1 ≤ curN + 1 ∧ curN + 1 ≤ curN + (rem' + 1) := by omega
      rcases hT.2.2.1 (curN + 1) hpos_m.1 hpos_m.2 with ⟨r0, c0, hget0, _⟩
      have hr0 : r0 = r := by
        have hw0 : listGetOpt (sytWord (curN + (rem' + 1)) T) curN = some r := by
          rw [← hcat]
          have h1 := listGetOpt_append_right revW.reverse (r :: suf') 0
          have hlen : revW.reverse.length = curN := by rw [hrev, sytWord_length]
          rw [hlen] at h1
          simpa [listGetOpt] using h1
        have hget_word : ∀ s cnt idx, idx < cnt →
            listGetOpt (sytWordAux T s cnt) idx = some (rowOfEntry T (s + idx)) := by
          intro s cnt; induction cnt generalizing s with
          | zero => intro _ h; omega
          | succ c' ihc =>
              intro idx hi; cases idx with
              | zero => simp [sytWordAux, listGetOpt]
              | succ idx' =>
                  simp only [sytWordAux, listGetOpt]
                  rw [ihc (s + 1) idx' (by omega), show s + 1 + idx' = s + (idx' + 1) by omega]
        have hget_m := hget_word 1 (curN + (rem' + 1)) curN (by omega)
        unfold sytWord at hw0
        rw [hget_m] at hw0; injection hw0 with heq
        rw [show 1 + curN = curN + 1 by omega] at heq
        rw [rowOfEntry_of_isSYT hT hget0] at heq
        exact heq
      subst hr0
      have hadd : IsAddableCell (shape S) r0 c0 := by
        refine ⟨hS.1, ?_, ?_⟩
        · have hc0_ge : shapeRowLen (shape S) r0 ≤ c0 := by
            by_cases hlt : c0 < shapeRowLen (shape S) r0
            · rcases (entryAt_isSome_iff S r0 c0).mpr hlt with ⟨e, he⟩
              have hbd := hS.2.1 r0 c0 e he
              have hTe := (hmatch e hbd.2 r0 c0).mp he
              rw [hget0] at hTe; injection hTe; omega
            · omega
          have hc0_le : c0 ≤ shapeRowLen (shape S) r0 := by
            by_cases hgt : shapeRowLen (shape S) r0 < c0
            · have hltT := entryAt_lt_shapeRowLen hget0
              rcases (entryAt_isSome_iff T r0 (shapeRowLen (shape S) r0)).mpr (by omega) with ⟨e, he⟩
              have hlt_e := isSYT_row_strict hT hgt he hget0
              have hSe := (hmatch e (by omega) r0 (shapeRowLen (shape S) r0)).mpr he
              have := entryAt_lt_shapeRowLen hSe; omega
            · omega
          omega
        · intro r' hr'
          have hltT := entryAt_lt_shapeRowLen hget0
          have hantiT := isYoungDiagram_anti_step hT.1 r'
          rw [hr'] at hantiT
          rcases (entryAt_isSome_iff T r' c0).mpr (by omega) with ⟨e, he⟩
          have hlt_e := isSYT_col_strict hT (by omega) he hget0
          have hSe := (hmatch e (by omega) r' c0).mpr he
          exact entryAt_lt_shapeRowLen hSe
      have hr0_le : r0 ≤ S.length := by
        by_cases hgt : S.length < r0
        · have hp := hadd.2.2 (r0 - 1) (by omega)
          have hz := (isYoungDiagram_zero_iff hS.1 (r0 - 1)).mpr (by simp [shape]; omega); omega
        · omega
      have hS' := (addCellToRow_isSYT_gen hS hadd).1
      have hget_child := listGetOpt_buildNextChildren prev curN S revW
        (fun T' revW' => buildSYTNext prev rem' (curN + 1) T' revW')
        (S.length + 1) 0 r0 (by omega) (by simpa using isAddableRowBool_of_isAddableCell hadd)
      simp only [Nat.zero_add] at hget_child
      simp only [buildSYTNext, SYTTrie.get, hget_child]
      have hrev' : (r0 :: revW).reverse = sytWord (curN + 1) (addCellToRow S r0 (curN + 1)) := by
        rw [List.reverse_cons, hrev, sytWord_addCellToRow hS hadd]
      have hcat' : (r0 :: revW).reverse ++ suf' = sytWord (curN + 1 + rem') T := by
        rw [List.reverse_cons, List.append_assoc, List.singleton_append,
            show curN + 1 + rem' = curN + (rem' + 1) by omega]
        exact hcat
      have hmatch' : ∀ m, m ≤ curN + 1 → ∀ i j,
          entryAt (addCellToRow S r0 (curN + 1)) i j = some m ↔ entryAt T i j = some m := by
        intro m hm i j
        rw [entryAt_addCellToRow hadd i j]
        by_cases hhit : i = r0 ∧ j = c0
        · rcases hhit with ⟨rfl, rfl⟩
          simp only [true_and, ↓reduceIte, hget0]
        · simp only [hhit, ↓reduceIte]
          by_cases hmeq : m = curN + 1
          · subst hmeq
            constructor
            · intro hSe; have := hS.2.1 i j (curN + 1) hSe; omega
            · intro hTe
              rcases hT.2.2.1 (curN + 1) hpos_m.1 hpos_m.2 with ⟨_, _, _, hu⟩
              have h1 := hu i j hTe; have h2 := hu r0 c0 hget0
              exact absurd ⟨by omega, by omega⟩ hhit
          · exact hmatch m (by omega) i j
      have hrec := ih (curN + 1) (addCellToRow S r0 (curN + 1)) T (r0 :: revW) suf'
        hS' (by rwa [show curN + 1 + rem' = curN + (rem' + 1) by omega]) hrev' hcat' hmatch'
      rwa [show curN + 1 + rem' = curN + (rem' + 1) by omega] at hrec

/-- Core bitmask specification of `buildSYTLayer n₀ k`: bit `j` of `(buildSYTLayer n₀ k).get (sytWord (n₀ + k) T)`
is `1` iff `j` encodes an `SYT n₀` `U` with `IsKMinor k T U`. -/
theorem buildSYTLayer_testBit_iff (n₀ k : Nat) :
    ∀ (T : Tableau) (j : Nat), IsSYT (n₀ + k) T →
      (((buildSYTLayer n₀ k).get (sytWord (n₀ + k) T)).testBit j = true ↔
       ∃ U, IsSYT n₀ U ∧ (buildSYTBase n₀ [] 0).1.get (sytWord n₀ U) = 1 <<< j ∧
         IsKMinor k T U) := by
  induction k with
  | zero =>
      intro T j hT
      have hspec := buildSYTBase_spec n₀ [] 0
      rcases hspec.1 (sytWord n₀ T) (isValidYamanouchi_sytWord n₀ T hT) (sytWord_length n₀ T) with
        ⟨jw, _, _, hgw⟩
      simp only [buildSYTLayer, Nat.add_zero, hgw, Nat.testBit_shiftLeft,
        Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hge, h1⟩
        have hj_eq : j = jw := by
          by_cases h0 : j - jw = 0
          · omega
          · have hlt1 : 1 < 2 ^ (j - jw) := calc
              1 < 2 ^ 1 := by omega
              _ ≤ 2 ^ (j - jw) := Nat.pow_le_pow_right (by omega) (by omega)
            rw [Nat.testBit_lt_two_pow hlt1] at h1; cases h1
        subst hj_eq
        exact ⟨T, hT, hgw, IsKMinor.zero T⟩
      · rintro ⟨U, _, hgu, hkm⟩
        cases hkm
        rw [hgw] at hgu
        have htb := congrArg (fun x => x.testBit j) hgu
        simp only [Nat.testBit_shiftLeft, Nat.le_refl, decide_true, Nat.sub_self,
          Nat.testBit_one_zero, Bool.and_self, Bool.and_eq_true, decide_eq_true_eq] at htb
        exact htb
  | succ k' ih =>
      intro T j hT
      simp only [buildSYTLayer]
      rw [show n₀ + (k' + 1) = n₀ + k' + 1 by omega] at hT ⊢
      have hget0 := buildSYTNext_get (buildSYTLayer n₀ k') (n₀ + k' + 1) 0 [] T []
        (sytWord (n₀ + k' + 1) T)
        (by exact ⟨trivial, fun _ _ _ h => by simp [entryAt, listGetOpt] at h,
                   fun _ h1 h2 => by omega,
                   fun _ _ _ _ h => by simp [entryAt, listGetOpt] at h,
                   fun _ _ _ _ h => by simp [entryAt, listGetOpt] at h⟩)
        (by simpa [Nat.zero_add] using hT) rfl (by simp)
        (fun m hm _ _ => by
          have hm0 : m = 0 := by omega
          subst hm0; simp only [entryAt, listGetOpt, reduceCtorEq, false_iff]
          intro h; have := hT.2.1 _ _ 0 h; omega)
      have hget : (buildSYTNext (buildSYTLayer n₀ k') (n₀ + k' + 1) 0 [] []).get
          (sytWord (n₀ + k' + 1) T) =
          unionSYTDel (buildSYTLayer n₀ k') (n₀ + k') T (n₀ + k') 1
            ((buildSYTLayer n₀ k').get (sytWord (n₀ + k') (removeMax (n₀ + k' + 1) T))) := by
        simpa using hget0
      rw [hget, testBit_unionSYTDel]
      have hT_tc := isSYT_totalCells hT
      have hrm_eq : deleteEntry T (n₀ + k' + 1) = removeMax (n₀ + k' + 1) T := by
        cases h0 : n₀ + k' with
        | zero =>
            -- n₀ + k' = 0 ⇒ T = [[1]] ⇒ deleteEntry [[1]] 1 = [] = removeMax 1 [[1]]
            have hT1 : T = [[1]] := isSYT_one_unique (by rwa [h0] at hT)
            subst hT1; rfl
        | succ _ => rw [← h0]; exact deleteEntry_max_eq_removeMax (n := n₀ + k' + 1) (by omega) hT
      constructor
      · rintro (hmax | ⟨m, hm1, hm2, hdel⟩)
        · rcases (ih (removeMax (n₀ + k' + 1) T) j (removeMax_isSYT hT)).mp hmax with
            ⟨U, hU, hgu, hkm⟩
          rw [← hrm_eq] at hkm
          exact ⟨U, hU, hgu, IsKMinor.succ (n₀ + k' + 1) (by omega) (by omega) hkm⟩
        · have hdelSYT := (deleteEntry_isSYT_and_shape hT hm1 (by omega)).1
          rcases (ih (deleteEntry T m) j hdelSYT).mp hdel with ⟨U, hU, hgu, hkm⟩
          exact ⟨U, hU, hgu, IsKMinor.succ m hm1 (by omega) hkm⟩
      · rintro ⟨U, hU, hgu, hkm⟩
        cases hkm with
        | succ m hm1 hmn hrest =>
            rw [hT_tc] at hmn
            by_cases htop : m = n₀ + k' + 1
            · subst htop
              rw [hrm_eq] at hrest
              exact Or.inl ((ih (removeMax (n₀ + k' + 1) T) j (removeMax_isSYT hT)).mpr
                ⟨U, hU, hgu, hrest⟩)
            · have hdelSYT := (deleteEntry_isSYT_and_shape hT hm1 (by omega)).1
              exact Or.inr ⟨m, hm1, by omega,
                (ih (deleteEntry T m) j hdelSYT).mpr ⟨U, hU, hgu, hrest⟩⟩

theorem buildSYTLayer_get_eq_of_equalMinorSets {n₀ k : Nat} {T₁ T₂ : Tableau}
    (h1 : IsSYT (n₀ + k) T₁) (h2 : IsSYT (n₀ + k) T₂)
    (heq : EqualMinorSets k T₁ T₂) :
    (buildSYTLayer n₀ k).get (sytWord (n₀ + k) T₁) =
    (buildSYTLayer n₀ k).get (sytWord (n₀ + k) T₂) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have b1 := buildSYTLayer_testBit_iff n₀ k T₁ j h1
  have b2 := buildSYTLayer_testBit_iff n₀ k T₂ j h2
  cases hb1 : ((buildSYTLayer n₀ k).get (sytWord (n₀ + k) T₁)).testBit j <;>
  cases hb2 : ((buildSYTLayer n₀ k).get (sytWord (n₀ + k) T₂)).testBit j
  · rfl
  · rcases b2.mp hb2 with ⟨U, hU, hgu, hkm⟩
    have := b1.mpr ⟨U, hU, hgu, (heq U).mpr hkm⟩; rw [hb1] at this; cases this
  · rcases b1.mp hb1 with ⟨U, hU, hgu, hkm⟩
    have := b2.mpr ⟨U, hU, hgu, (heq U).mp hkm⟩; rw [hb2] at this; cases this
  · rfl

/-! ### 4. `O(N log N)` Extraction of Colliding Classes from `buildSYTLayer` -/

/-- Fuel-bounded merge of two `Nat × Tableau` lists sorted by `Nat` key. -/
def mergeKeyed : Nat → List (Nat × Tableau) → List (Nat × Tableau) → List (Nat × Tableau)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
      if x.1 ≤ y.1 then x :: mergeKeyed fuel xs (y :: ys)
      else y :: mergeKeyed fuel (x :: xs) ys

def sortKeyedPairs : List (List (Nat × Tableau)) → List (List (Nat × Tableau))
  | [] => []
  | [x] => [x]
  | x :: y :: rest => mergeKeyed (x.length + y.length) x y :: sortKeyedPairs rest

def mergeSortKeyedAux : Nat → List (List (Nat × Tableau)) → List (Nat × Tableau)
  | 0, xs => xs.flatten
  | _ + 1, [] => []
  | _ + 1, [x] => x
  | fuel + 1, xs => mergeSortKeyedAux fuel (sortKeyedPairs xs)

def sortKeyed (xs : List (Nat × Tableau)) : List (Nat × Tableau) :=
  mergeSortKeyedAux 20 (xs.map fun x => [x])

/-- Check that a keyed list is weakly increasing in its `Nat` key. -/
def isSortedKeyed : List (Nat × Tableau) → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x.1 ≤ y.1) && isSortedKeyed (y :: rest)

/-- Group consecutive equal-key runs of a sorted keyed list into classes. -/
def groupRunsAux (curKey : Nat) (curGrp : List Tableau) :
    List (Nat × Tableau) → List (List Tableau)
  | [] => if 2 ≤ curGrp.length then [curGrp] else []
  | (k, T) :: rest =>
      if k = curKey then groupRunsAux curKey (T :: curGrp) rest
      else
        let tail := groupRunsAux k [T] rest
        if 2 ≤ curGrp.length then curGrp :: tail else tail

def groupRuns : List (Nat × Tableau) → List (List Tableau)
  | [] => []
  | (k, T) :: rest => groupRunsAux k [T] rest

theorem mem_mergeKeyed_iff (fuel : Nat) (xs ys : List (Nat × Tableau)) (p : Nat × Tableau) :
    p ∈ mergeKeyed fuel xs ys ↔ p ∈ xs ∨ p ∈ ys := by
  induction fuel generalizing xs ys with
  | zero => simp [mergeKeyed]
  | succ f ih =>
      cases xs with
      | nil => simp [mergeKeyed]
      | cons x xs' =>
          cases ys with
          | nil => simp [mergeKeyed]
          | cons y ys' =>
              simp only [mergeKeyed]
              split
              · simp only [List.mem_cons, ih]
                exact ⟨fun h => h.elim (fun h1 => Or.inl (Or.inl h1))
                         (fun h2 => h2.elim (fun h3 => Or.inl (Or.inr h3)) Or.inr),
                       fun h => h.elim (fun h1 => h1.elim Or.inl (fun h2 => Or.inr (Or.inl h2)))
                         (fun h3 => Or.inr (Or.inr h3))⟩
              · simp only [List.mem_cons, ih]
                exact ⟨fun h => h.elim (fun h1 => Or.inr (Or.inl h1))
                         (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3))),
                       fun h => h.elim (fun h1 => Or.inr (Or.inl h1))
                         (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3)))⟩

theorem mem_flatten_sortKeyedPairs (xss : List (List (Nat × Tableau))) (p : Nat × Tableau) :
    p ∈ (sortKeyedPairs xss).flatten ↔ p ∈ xss.flatten := by
  match xss with
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest =>
      simp only [sortKeyedPairs, List.flatten_cons, List.mem_append, mem_mergeKeyed_iff,
        mem_flatten_sortKeyedPairs rest p, or_assoc]

theorem mem_mergeSortKeyedAux (fuel : Nat) (xss : List (List (Nat × Tableau))) (p : Nat × Tableau) :
    p ∈ mergeSortKeyedAux fuel xss ↔ p ∈ xss.flatten := by
  induction fuel generalizing xss with
  | zero => rfl
  | succ f ih =>
      cases xss with
      | nil => rfl
      | cons x rest =>
          cases rest with
          | nil => simp [mergeSortKeyedAux]
          | cons y rest' =>
              simp only [mergeSortKeyedAux]
              rw [ih, mem_flatten_sortKeyedPairs]

theorem mem_sortKeyed (xs : List (Nat × Tableau)) (p : Nat × Tableau) :
    p ∈ sortKeyed xs ↔ p ∈ xs := by
  unfold sortKeyed
  rw [mem_mergeSortKeyedAux]
  have hf : ∀ (l : List (Nat × Tableau)), (l.map fun x => [x]).flatten = l := by
    intro l; induction l with | nil => rfl | cons a as ih => simp [ih]
  rw [hf]

theorem isSortedKeyed_head_le_all {x : Nat × Tableau} {xs : List (Nat × Tableau)}
    (h : isSortedKeyed (x :: xs) = true) :
    ∀ y ∈ xs, x.1 ≤ y.1 := by
  induction xs generalizing x with
  | nil => intro _ hm; cases hm
  | cons y ys ih =>
      simp only [isSortedKeyed, Bool.and_eq_true, decide_eq_true_eq] at h
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hm
      · exact h.1
      · exact Nat.le_trans h.1 (ih h.2 z hm)

theorem groupRunsAux_cover :
    ∀ (xs : List (Nat × Tableau)) (curKey : Nat) (curGrp : List Tableau),
      isSortedKeyed ((curKey, []) :: xs) = true →
      ∀ {k : Nat} {T₁ T₂ : Tableau}, T₁ ≠ T₂ →
      ((k = curKey ∧ T₁ ∈ curGrp) ∨ (k, T₁) ∈ xs) →
      ((k = curKey ∧ T₂ ∈ curGrp) ∨ (k, T₂) ∈ xs) →
      ∃ cls ∈ groupRunsAux curKey curGrp xs, T₁ ∈ cls ∧ T₂ ∈ cls := by
  intro xs; induction xs with
  | nil =>
      intro curKey curGrp _ k T₁ T₂ hne h1 h2
      rcases h1 with ⟨_, ht1⟩ | hm
      · rcases h2 with ⟨_, ht2⟩ | hm
        · have hlen : 2 ≤ curGrp.length := by
            cases curGrp with
            | nil => cases ht1
            | cons a rest =>
                cases rest with
                | nil =>
                    simp only [List.mem_singleton] at ht1 ht2
                    exact absurd (ht1.trans ht2.symm) hne
                | cons _ _ => simp
          exact ⟨curGrp, by simp [groupRunsAux, hlen], ht1, ht2⟩
        · cases hm
      · cases hm
  | cons p rest ih =>
      intro curKey curGrp hsorted k T₁ T₂ hne h1 h2
      rcases p with ⟨k0, T0⟩
      simp only [isSortedKeyed, Bool.and_eq_true, decide_eq_true_eq] at hsorted
      have hrest_sorted : isSortedKeyed ((k0, []) :: rest) = true := by
        cases rest with
        | nil => rfl
        | cons q qs =>
            simp only [isSortedKeyed, Bool.and_eq_true, decide_eq_true_eq] at hsorted ⊢
            exact hsorted.2
      simp only [groupRunsAux]
      by_cases hkeq : k0 = curKey
      · subst hkeq
        simp only [↓reduceIte]
        apply ih k0 (T0 :: curGrp) hrest_sorted hne
        · rcases h1 with ⟨hk, hm⟩ | hm
          · exact Or.inl ⟨hk, List.mem_cons_of_mem _ hm⟩
          · rcases List.mem_cons.mp hm with heq | hmr
            · injection heq with hk ht; subst hk; subst ht
              exact Or.inl ⟨rfl, List.mem_cons_self ..⟩
            · exact Or.inr hmr
        · rcases h2 with ⟨hk, hm⟩ | hm
          · exact Or.inl ⟨hk, List.mem_cons_of_mem _ hm⟩
          · rcases List.mem_cons.mp hm with heq | hmr
            · injection heq with hk ht; subst hk; subst ht
              exact Or.inl ⟨rfl, List.mem_cons_self ..⟩
            · exact Or.inr hmr
      · simp only [hkeq, ↓reduceIte]
        have hlt : curKey < k0 := by have := hsorted.1; omega
        by_cases hkcur : k = curKey
        · subst hkcur
          have hno_rest : ∀ T, (k, T) ∉ (k0, T0) :: rest := fun T hm => by
            rcases List.mem_cons.mp hm with heq | hmr
            · injection heq with hk _; exact hkeq hk.symm
            · have := isSortedKeyed_head_le_all hsorted.2 (k, T) hmr; dsimp only at this; omega
          rcases h1 with ⟨_, ht1⟩ | hm1
          · rcases h2 with ⟨_, ht2⟩ | hm2
            · have hlen : 2 ≤ curGrp.length := by
                cases curGrp with
                | nil => cases ht1
                | cons a rs =>
                    cases rs with
                    | nil =>
                        simp only [List.mem_singleton] at ht1 ht2
                        exact absurd (ht1.trans ht2.symm) hne
                    | cons _ _ => simp
              exact ⟨curGrp, by simp [hlen], ht1, ht2⟩
            · exact absurd hm2 (hno_rest T₂)
          · exact absurd hm1 (hno_rest T₁)
        · rcases h1 with ⟨hk, _⟩ | hm1
          · exact absurd hk hkcur
          · rcases h2 with ⟨hk, _⟩ | hm2
            · exact absurd hk hkcur
            · have hsub := ih k0 [T0] hrest_sorted hne
                (by
                  rcases List.mem_cons.mp hm1 with heq | hmr
                  · injection heq with hk ht; subst hk; subst ht
                    exact Or.inl ⟨rfl, List.mem_cons_self ..⟩
                  · exact Or.inr hmr)
                (by
                  rcases List.mem_cons.mp hm2 with heq | hmr
                  · injection heq with hk ht; subst hk; subst ht
                    exact Or.inl ⟨rfl, List.mem_cons_self ..⟩
                  · exact Or.inr hmr)
              rcases hsub with ⟨cls, hcls, ht1, ht2⟩
              refine ⟨cls, ?_, ht1, ht2⟩
              split
              · exact List.mem_cons_of_mem _ hcls
              · exact hcls

/-- Pure-kernel `SYTTrie` colliding-class extractor: computes exact `M_k` bitmasks on
all of `YT(n₀ + k)` and groups colliding tableaux in `O(N log N)`. -/
def sytTrieSorted (n₀ k : Nat) : List (Nat × Tableau) :=
  let tr := buildSYTLayer n₀ k
  let n := n₀ + k
  sortKeyed ((allSYT n).map fun T => (tr.get (sytWord n T), T))

def sytTrieCollidingClasses (n₀ k : Nat) : List (List Tableau) :=
  groupRuns (sytTrieSorted n₀ k)

/-- Master soundness theorem: `sytTrieCollidingClasses n₀ k` is a certified
`CollidingCover k (n₀ + k)` whenever `isSortedKeyed (sytTrieSorted n₀ k) = true`. -/
theorem collidingCover_of_sytTrie (n₀ k : Nat)
    (hsorted : isSortedKeyed (sytTrieSorted n₀ k) = true) :
    CollidingCover k (n₀ + k) (sytTrieCollidingClasses n₀ k) := by
  intro T₁ T₂ h1 h2 hne heq
  let tr := buildSYTLayer n₀ k
  let key := tr.get (sytWord (n₀ + k) T₁)
  have hkey2 : tr.get (sytWord (n₀ + k) T₂) = key :=
    (buildSYTLayer_get_eq_of_equalMinorSets h1 h2 heq).symm
  have hm1 : (key, T₁) ∈ sytTrieSorted n₀ k := by
    unfold sytTrieSorted
    rw [mem_sortKeyed, List.mem_map]
    exact ⟨T₁, mem_allSYT_of_isSYT (n₀ + k) T₁ h1, rfl⟩
  have hm2 : (key, T₂) ∈ sytTrieSorted n₀ k := by
    unfold sytTrieSorted
    rw [mem_sortKeyed, List.mem_map]
    exact ⟨T₂, mem_allSYT_of_isSYT (n₀ + k) T₂ h2, by dsimp only [tr, key]; rw [hkey2]⟩
  unfold sytTrieCollidingClasses
  cases hxs : sytTrieSorted n₀ k with
  | nil => rw [hxs] at hm1; cases hm1
  | cons p rest =>
      rcases p with ⟨k0, T0⟩
      rw [hxs] at hsorted hm1 hm2
      have hs' : isSortedKeyed ((k0, []) :: rest) = true := by
        cases rest with
        | nil => rfl
        | cons q qs =>
            simp only [isSortedKeyed, Bool.and_eq_true, decide_eq_true_eq] at hsorted ⊢
            exact hsorted
      simp only [groupRuns]
      apply groupRunsAux_cover rest k0 [T0] hs' hne
      · rcases List.mem_cons.mp hm1 with heq1 | hr1
        · injection heq1 with hk ht; subst hk; subst ht
          exact Or.inl ⟨rfl, List.mem_cons_self ..⟩
        · exact Or.inr hr1
      · rcases List.mem_cons.mp hm2 with heq2 | hr2
        · injection heq2 with hk ht; subst hk; subst ht
          exact Or.inl ⟨rfl, List.mem_cons_self ..⟩
        · exact Or.inr hr2

/-- Direct injectivity check from `SYTTrie` when `sytTrieCollidingClasses n₀ k = []`. -/
theorem injectiveMinorSet_of_sytTrie (n₀ k : Nat)
    (hsorted : isSortedKeyed (sytTrieSorted n₀ k) = true)
    (hempty : sytTrieCollidingClasses n₀ k = []) :
    InjectiveMinorSet k (n₀ + k) := by
  have hcov := collidingCover_of_sytTrie n₀ k hsorted
  rw [hempty] at hcov
  exact injectiveMinorSet_of_empty_cover hcov

/-- Single-evaluation check for `SYTTrie`: builds `buildSYTLayer n₀ k` ONCE, checks sort order
AND equality with concrete literal cover `C_out` (so downstream modules never rebuild the trie!). -/
def checkSYTTrieCover (n₀ k : Nat) (C_out : List (List Tableau)) : Bool :=
  let sorted := sytTrieSorted n₀ k
  isSortedKeyed sorted && decide (groupRuns sorted = C_out)

theorem collidingCover_of_checkSYTTrie (n₀ k : Nat) (C_out : List (List Tableau))
    (hok : checkSYTTrieCover n₀ k C_out = true) :
    CollidingCover k (n₀ + k) C_out := by
  simp only [checkSYTTrieCover, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hcov := collidingCover_of_sytTrie n₀ k hok.1
  unfold sytTrieCollidingClasses at hcov
  rwa [hok.2] at hcov

/-! ### 5. One-Step Lifting Over `buildSYTLayer n₀ k'` (e.g. `k = 4, n = 10` over `buildSYTLayer 6 3`) -/

/-- Exact `M_{k'+1}` bitmask of an SYT `T` of size `n' + 1 = n₀ + k' + 1` computed directly
from `prev = buildSYTLayer n₀ k'` without materializing layer `n' + 1`. -/
def sytMaskFromPrev (prev : SYTTrie) (n' : Nat) (T : Tableau) : Nat :=
  unionSYTDel prev n' T n' 1 (prev.get (sytWord n' (removeMax (n' + 1) T)))

theorem sytMaskFromPrev_testBit_iff (n₀ k' : Nat) (T : Tableau) (j : Nat)
    (hT : IsSYT (n₀ + k' + 1) T) :
    ((sytMaskFromPrev (buildSYTLayer n₀ k') (n₀ + k') T).testBit j = true ↔
     ∃ U, IsSYT n₀ U ∧ (buildSYTBase n₀ [] 0).1.get (sytWord n₀ U) = 1 <<< j ∧
       IsKMinor (k' + 1) T U) := by
  unfold sytMaskFromPrev
  rw [testBit_unionSYTDel]
  have hT_tc := isSYT_totalCells hT
  have hrm_eq : deleteEntry T (n₀ + k' + 1) = removeMax (n₀ + k' + 1) T := by
    cases h0 : n₀ + k' with
    | zero =>
        have hT1 : T = [[1]] := isSYT_one_unique (by rwa [h0] at hT)
        subst hT1; rfl
    | succ _ => rw [← h0]; exact deleteEntry_max_eq_removeMax (n := n₀ + k' + 1) (by omega) hT
  constructor
  · rintro (hmax | ⟨m, hm1, hm2, hdel⟩)
    · rcases (buildSYTLayer_testBit_iff n₀ k' (removeMax (n₀ + k' + 1) T) j (removeMax_isSYT hT)).mp hmax with
        ⟨U, hU, hgu, hkm⟩
      rw [← hrm_eq] at hkm
      exact ⟨U, hU, hgu, IsKMinor.succ (n₀ + k' + 1) (by omega) (by omega) hkm⟩
    · have hdelSYT := (deleteEntry_isSYT_and_shape hT hm1 (by omega)).1
      rcases (buildSYTLayer_testBit_iff n₀ k' (deleteEntry T m) j hdelSYT).mp hdel with ⟨U, hU, hgu, hkm⟩
      exact ⟨U, hU, hgu, IsKMinor.succ m hm1 (by omega) hkm⟩
  · rintro ⟨U, hU, hgu, hkm⟩
    cases hkm with
    | succ m hm1 hmn hrest =>
        rw [hT_tc] at hmn
        by_cases htop : m = n₀ + k' + 1
        · subst htop
          rw [hrm_eq] at hrest
          exact Or.inl ((buildSYTLayer_testBit_iff n₀ k' (removeMax (n₀ + k' + 1) T) j
            (removeMax_isSYT hT)).mpr ⟨U, hU, hgu, hrest⟩)
        · have hdelSYT := (deleteEntry_isSYT_and_shape hT hm1 (by omega)).1
          exact Or.inr ⟨m, hm1, by omega,
            (buildSYTLayer_testBit_iff n₀ k' (deleteEntry T m) j hdelSYT).mpr ⟨U, hU, hgu, hrest⟩⟩

theorem sytMaskFromPrev_eq_of_equalMinorSets {n₀ k' : Nat} {T₁ T₂ : Tableau}
    (h1 : IsSYT (n₀ + k' + 1) T₁) (h2 : IsSYT (n₀ + k' + 1) T₂)
    (heq : EqualMinorSets (k' + 1) T₁ T₂) :
    sytMaskFromPrev (buildSYTLayer n₀ k') (n₀ + k') T₁ =
    sytMaskFromPrev (buildSYTLayer n₀ k') (n₀ + k') T₂ := by
  apply Nat.eq_of_testBit_eq
  intro j
  have b1 := sytMaskFromPrev_testBit_iff n₀ k' T₁ j h1
  have b2 := sytMaskFromPrev_testBit_iff n₀ k' T₂ j h2
  cases hb1 : (sytMaskFromPrev (buildSYTLayer n₀ k') (n₀ + k') T₁).testBit j <;>
  cases hb2 : (sytMaskFromPrev (buildSYTLayer n₀ k') (n₀ + k') T₂).testBit j
  · rfl
  · rcases b2.mp hb2 with ⟨U, hU, hgu, hkm⟩
    have := b1.mpr ⟨U, hU, hgu, (heq U).mpr hkm⟩; rw [hb1] at this; cases this
  · rcases b1.mp hb1 with ⟨U, hU, hgu, hkm⟩
    have := b2.mpr ⟨U, hU, hgu, (heq U).mp hkm⟩; rw [hb2] at this; cases this
  · rfl

/-- Single-evaluation check refining a `CollidingCover (k' + 1) (n₀ + k' + 1) C` into `C_out`
by evaluating `sytMaskFromPrev` once against `buildSYTLayer n₀ k'`. -/
def checkRefineCoverWithPrev (n₀ k' : Nat) (C C_out : List (List Tableau)) : Bool :=
  let prev := buildSYTLayer n₀ k'
  let n' := n₀ + k'
  let sortedClasses := C.map fun cls => sortKeyed (cls.map fun T => (sytMaskFromPrev prev n' T, T))
  sortedClasses.all isSortedKeyed &&
  decide (sortedClasses.flatMap groupRuns = C_out)

theorem collidingCover_of_checkRefineCoverWithPrev (n₀ k' : Nat)
    {C C_out : List (List Tableau)}
    (hC : CollidingCover (k' + 1) (n₀ + k' + 1) C)
    (hok : checkRefineCoverWithPrev n₀ k' C C_out = true) :
    CollidingCover (k' + 1) (n₀ + k' + 1) C_out := by
  simp only [checkRefineCoverWithPrev, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨halls, heq_out⟩
  intro T₁ T₂ h1 h2 hne heq
  rcases hC T₁ T₂ h1 h2 hne heq with ⟨cls, hcls, ht1, ht2⟩
  let prev := buildSYTLayer n₀ k'
  let n' := n₀ + k'
  let scls := sortKeyed (cls.map fun T => (sytMaskFromPrev prev n' T, T))
  have hscls_mem : scls ∈ C.map (fun c => sortKeyed (c.map fun T => (sytMaskFromPrev prev n' T, T))) :=
    List.mem_map.mpr ⟨cls, hcls, rfl⟩
  have hsorted : isSortedKeyed scls = true := halls scls hscls_mem
  let key := sytMaskFromPrev prev n' T₁
  have hkey2 : sytMaskFromPrev prev n' T₂ = key :=
    (sytMaskFromPrev_eq_of_equalMinorSets h1 h2 heq).symm
  have hm1 : (key, T₁) ∈ scls := by
    dsimp only [scls]; rw [mem_sortKeyed, List.mem_map]; exact ⟨T₁, ht1, rfl⟩
  have hm2 : (key, T₂) ∈ scls := by
    dsimp only [scls]; rw [mem_sortKeyed, List.mem_map]
    exact ⟨T₂, ht2, by dsimp only [key, prev, n']; rw [hkey2]⟩
  have hgrp : ∃ g ∈ groupRuns scls, T₁ ∈ g ∧ T₂ ∈ g := by
    cases hxs : scls with
    | nil => rw [hxs] at hm1; cases hm1
    | cons p rest =>
        rcases p with ⟨k0, T0⟩
        rw [hxs] at hsorted hm1 hm2
        have hs' : isSortedKeyed ((k0, []) :: rest) = true := by
          cases rest with
          | nil => rfl
          | cons q qs =>
              simp only [isSortedKeyed, Bool.and_eq_true, decide_eq_true_eq] at hsorted ⊢
              exact hsorted
        simp only [groupRuns]
        apply groupRunsAux_cover rest k0 [T0] hs' hne
        · rcases List.mem_cons.mp hm1 with heq1 | hr1
          · injection heq1 with hk ht; subst hk; subst ht; exact Or.inl ⟨rfl, List.mem_cons_self ..⟩
          · exact Or.inr hr1
        · rcases List.mem_cons.mp hm2 with heq2 | hr2
          · injection heq2 with hk ht; subst hk; subst ht; exact Or.inl ⟨rfl, List.mem_cons_self ..⟩
          · exact Or.inr hr2
  rcases hgrp with ⟨g, hg, hg1, hg2⟩
  rw [← heq_out]
  exact ⟨g, List.mem_flatMap.mpr ⟨scls, hscls_mem, hg⟩, hg1, hg2⟩

end SytHookConjectureRefutation.MaxLean
