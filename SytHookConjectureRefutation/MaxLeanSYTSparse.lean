/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache-2.0 license.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.MaxLeanSYTTrie

/-!
# Pure-Kernel Stack-Shallow Balanced Sparse-Over-Dense `SYTTrie` Engine

Extends `MaxLeanSYTTrie` with `O(log N + n)`-depth balanced pairwise trie union so that
`decide +kernel` never builds `O(N)` `foldl` thunk chains and never hits default `maxRecDepth`:
* `isSYTBool`: fast structural `IsSYT n T` checker via `removeMax` + `addCellToRow`;
* `SYTTrie.single`, `SYTTrie.union`, `unionSYTTries`: balanced pairwise trie merge (`depth ≤ 30`);
* `collectSYTDels`: stack-shallow trie-deduplicated 1-step deletion collector via `trieToSYTs`;
* `buildSYTSparseOverDense n₀ d r tabs`: builds `r` sparse layers above dense `buildSYTLayer n₀ d`;
* `ClassRefines k n C C_out`: shardable class-by-class refinement composable under `++`;
* `checkSparseRefineSYT`: single-evaluation kernel checker certifying `ClassRefines` and
  `CollidingCover` with zero decision-tree tables.

Pure core Lean 4 (zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only).
-/

@[expose] public section

namespace SytHookConjectureRefutation.MaxLean

open SytHookConjectureRefutation

/-! ### 1. `sytWord` Injectivity, `wordToSYT`, and Fast `isSYTBool` Checker -/

theorem sytWord_injective :
    ∀ (n : Nat) (T₁ T₂ : Tableau),
      IsSYT n T₁ → IsSYT n T₂ → sytWord n T₁ = sytWord n T₂ → T₁ = T₂ := by
  intro n; induction n with
  | zero =>
      intro T₁ T₂ h1 h2 _
      rw [eq_nil_of_isSYT_zero' h1, eq_nil_of_isSYT_zero' h2]
  | succ n' ih =>
      intro T₁ T₂ h1 h2 hw
      rcases h1.2.2.1 (n' + 1) (by omega) (Nat.le_refl _) with ⟨r₁, c₁, hg1, _⟩
      rcases h2.2.2.1 (n' + 1) (by omega) (Nat.le_refl _) with ⟨r₂, c₂, hg2, _⟩
      rcases eq_addCellToRow_removeMax h1 hg1 with ⟨hadd1, heq1⟩
      rcases eq_addCellToRow_removeMax h2 hg2 with ⟨hadd2, heq2⟩
      have hw1 : sytWord (n' + 1) T₁ = sytWord n' (removeMax (n' + 1) T₁) ++ [r₁] := by
        conv => lhs; rw [heq1]
        exact sytWord_addCellToRow (removeMax_isSYT h1) hadd1
      have hw2 : sytWord (n' + 1) T₂ = sytWord n' (removeMax (n' + 1) T₂) ++ [r₂] := by
        conv => lhs; rw [heq2]
        exact sytWord_addCellToRow (removeMax_isSYT h2) hadd2
      rw [hw1, hw2] at hw
      have hlen : (sytWord n' (removeMax (n' + 1) T₁)).length =
          (sytWord n' (removeMax (n' + 1) T₂)).length := by
        rw [sytWord_length, sytWord_length]
      have hpref := List.append_inj_left hw hlen
      have hsuf := List.append_inj_right hw hlen
      simp only [List.cons.injEq, and_true] at hsuf
      have hrm : removeMax (n' + 1) T₁ = removeMax (n' + 1) T₂ :=
        ih _ _ (removeMax_isSYT h1) (removeMax_isSYT h2) hpref
      rw [heq1, heq2, hrm, hsuf]

/-- Reconstruct a tableau by appending entries `curN + 1, curN + 2, ...` along row word `w`. -/
def wordToSYT (curN : Nat) (T : Tableau) : List Nat → Tableau
  | [] => T
  | r :: rs => wordToSYT (curN + 1) (addCellToRow T r (curN + 1)) rs

theorem wordToSYT_append (curN : Nat) (T : Tableau) (w₁ w₂ : List Nat) :
    wordToSYT curN T (w₁ ++ w₂) = wordToSYT (curN + w₁.length) (wordToSYT curN T w₁) w₂ := by
  induction w₁ generalizing curN T with
  | nil => simp [wordToSYT]
  | cons r rs ih =>
      simp only [List.cons_append, wordToSYT, List.length_cons]
      rw [ih (curN + 1) (addCellToRow T r (curN + 1)), show curN + 1 + rs.length = curN + (rs.length + 1) by omega]

theorem wordToSYT_sytWord :
    ∀ (n : Nat) (T : Tableau), IsSYT n T → wordToSYT 0 [] (sytWord n T) = T := by
  intro n; induction n with
  | zero =>
      intro T hT; rw [eq_nil_of_isSYT_zero' hT]; rfl
  | succ n' ih =>
      intro T hT
      rcases hT.2.2.1 (n' + 1) (by omega) (Nat.le_refl _) with ⟨r, c, hg, _⟩
      rcases eq_addCellToRow_removeMax hT hg with ⟨hadd, heq⟩
      have hS := removeMax_isSYT hT
      have hw : sytWord (n' + 1) T = sytWord n' (removeMax (n' + 1) T) ++ [r] := by
        conv => lhs; rw [heq]
        exact sytWord_addCellToRow hS hadd
      rw [hw, wordToSYT_append, ih _ hS, sytWord_length, Nat.zero_add]
      simpa [wordToSYT] using heq.symm

/-- Fast boolean verifier for `IsSYT n T` using `removeMax` + `addCellToRow`. -/
def isSYTBool : Nat → Tableau → Bool
  | 0, T => T.isEmpty
  | n' + 1, T =>
      match findEntry T (n' + 1) with
      | none => false
      | some (r, c) =>
          let S := removeMax (n' + 1) T
          isSYTBool n' S &&
          decide (r ≤ S.length) &&
          decide (c = shapeRowLen (shape S) r) &&
          isAddableRowBool (shape S) r &&
          decide (T = addCellToRow S r (n' + 1))

theorem isAddableCell_of_isAddableRowBool {lam : List Nat} {r : Nat}
    (hyd : IsYoungDiagram lam) (ha : isAddableRowBool lam r = true) :
    IsAddableCell lam r (shapeRowLen lam r) := by
  refine ⟨hyd, rfl, fun r' hr' => ?_⟩
  unfold isAddableRowBool at ha
  cases r with
  | zero => omega
  | succ r0 =>
      have hr0 : r' = r0 := by omega
      subst hr0
      simp only [decide_eq_true_eq] at ha
      exact ha

theorem isSYT_of_isSYTBool :
    ∀ (n : Nat) (T : Tableau), isSYTBool n T = true → IsSYT n T := by
  intro n; induction n with
  | zero =>
      intro T h
      cases T with
      | nil =>
          exact ⟨trivial, fun _ _ _ hg => by simp [entryAt, listGetOpt] at hg,
                 fun _ h1 h2 => by omega,
                 fun _ _ _ _ hg => by simp [entryAt, listGetOpt] at hg,
                 fun _ _ _ _ hg => by simp [entryAt, listGetOpt] at hg⟩
      | cons _ _ => simp [isSYTBool] at h
  | succ n' ih =>
      intro T h
      simp only [isSYTBool] at h
      cases hf : findEntry T (n' + 1) with
      | none => rw [hf] at h; cases h
      | some rc =>
          rcases rc with ⟨r, c⟩
          rw [hf] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨⟨⟨⟨hS_b, _⟩, hc⟩, hadd_b⟩, hTeq⟩
          have hS : IsSYT n' (removeMax (n' + 1) T) := ih _ hS_b
          have hadd : IsAddableCell (shape (removeMax (n' + 1) T)) r c := by
            rw [hc]; exact isAddableCell_of_isAddableRowBool hS.1 hadd_b
          rw [hTeq]
          exact (addCellToRow_isSYT_gen hS hadd).1

/-! ### 2. Balanced Pairwise `SYTTrie.union` (`O(log N + n)` Kernel Stack Depth) -/

def getChild (cs : List SYTTrie) (r : Nat) : SYTTrie :=
  match listGetOpt cs r with
  | some c => c
  | none => .empty

def listPadAt : Nat → SYTTrie → List SYTTrie
  | 0, x => [x]
  | r + 1, x => .empty :: listPadAt r x

def mergeChildren (f : SYTTrie → SYTTrie → SYTTrie) :
    List SYTTrie → List SYTTrie → List SYTTrie
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => f x y :: mergeChildren f xs ys

/-- Singleton `SYTTrie` storing `v` at row word `w`. -/
def SYTTrie.single : List Nat → Nat → SYTTrie
  | [], v => .leaf v
  | r :: rs, v => .node (listPadAt r (SYTTrie.single rs v))

/-- Pointwise bitwise-OR union of two uniform-depth `SYTTrie`s (structural on depth `d`). -/
def SYTTrie.unionDepth : Nat → SYTTrie → SYTTrie → SYTTrie
  | _, .empty, t => t
  | _, t, .empty => t
  | 0, .leaf v₁, .leaf v₂ => .leaf (v₁ ||| v₂)
  | d + 1, .node cs₁, .node cs₂ => .node (mergeChildren (SYTTrie.unionDepth d) cs₁ cs₂)
  | _, t, _ => t

def unionSYTTriePairs (d : Nat) : List SYTTrie → List SYTTrie
  | [] => []
  | [t] => [t]
  | t₁ :: t₂ :: rest => SYTTrie.unionDepth d t₁ t₂ :: unionSYTTriePairs d rest

def unionSYTTrieAux (d : Nat) : Nat → List SYTTrie → SYTTrie
  | 0, ts => ts.foldl (SYTTrie.unionDepth d) .empty
  | _ + 1, [] => .empty
  | _ + 1, [t] => t
  | fuel + 1, ts => unionSYTTrieAux d fuel (unionSYTTriePairs d ts)

/-- Balanced `O(log N)` pairwise union of a list of depth-`d` `SYTTrie`s. -/
def unionSYTTries (d : Nat) (ts : List SYTTrie) : SYTTrie :=
  unionSYTTrieAux d 22 ts

/-- Uniform-depth invariant for `SYTTrie`: every `.leaf` sits at depth `d`. -/
def HasSYTDepth : Nat → SYTTrie → Prop
  | _, .empty => True
  | 0, .leaf _ => True
  | _ + 1, .leaf _ => False
  | 0, .node _ => False
  | d + 1, .node cs => ∀ c ∈ cs, HasSYTDepth d c

theorem syttrie_get_empty (w : List Nat) : SYTTrie.empty.get w = 0 := by
  cases w <;> rfl

theorem syttrie_get_node_eq (r : Nat) (rs : List Nat) (cs : List SYTTrie) :
    (SYTTrie.node cs).get (r :: rs) = (getChild cs r).get rs := by
  simp only [SYTTrie.get, getChild]
  cases listGetOpt cs r with
  | some c => rfl
  | none => exact (syttrie_get_empty rs).symm

theorem getChild_listPadAt_self (r : Nat) (x : SYTTrie) :
    getChild (listPadAt r x) r = x := by
  induction r with
  | zero => rfl
  | succ r' ih => simpa [listPadAt, getChild, listGetOpt] using ih

theorem getChild_listPadAt_ne (r i : Nat) (x : SYTTrie) (hne : i ≠ r) :
    getChild (listPadAt r x) i = .empty := by
  induction r generalizing i with
  | zero =>
      cases i with
      | zero => exact absurd rfl hne
      | succ i' => rfl
  | succ r' ih =>
      cases i with
      | zero => rfl
      | succ i' => simpa [listPadAt, getChild, listGetOpt] using ih i' (by omega)

theorem mem_listPadAt {r : Nat} {x c : SYTTrie} (hc : c ∈ listPadAt r x) :
    c = .empty ∨ c = x := by
  induction r with
  | zero => simp [listPadAt] at hc; exact Or.inr hc
  | succ r' ih =>
      simp only [listPadAt, List.mem_cons] at hc
      rcases hc with rfl | hrest
      · exact Or.inl rfl
      · exact ih hrest

theorem hasSYTDepth_empty (d : Nat) : HasSYTDepth d .empty := by
  cases d <;> trivial

theorem hasSYTDepth_single (w : List Nat) (v : Nat) :
    HasSYTDepth w.length (SYTTrie.single w v) := by
  induction w with
  | nil => trivial
  | cons r rs ih =>
      intro c hc
      rcases mem_listPadAt hc with rfl | rfl
      · exact hasSYTDepth_empty _
      · exact ih

theorem syttrie_get_single_self (w : List Nat) (v : Nat) :
    (SYTTrie.single w v).get w = v := by
  induction w with
  | nil => rfl
  | cons r rs ih =>
      simp only [SYTTrie.single, syttrie_get_node_eq, getChild_listPadAt_self]
      exact ih

theorem syttrie_get_single_ne (w u : List Nat) (v : Nat)
    (hlen : u.length = w.length) (hne : u ≠ w) :
    (SYTTrie.single w v).get u = 0 := by
  induction w generalizing u with
  | nil =>
      cases u with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at hlen
  | cons r rs ih =>
      cases u with
      | nil => simp at hlen
      | cons r' us =>
          have hlen' : us.length = rs.length := by simp at hlen; omega
          simp only [SYTTrie.single, syttrie_get_node_eq]
          by_cases hreq : r' = r
          · subst hreq
            rw [getChild_listPadAt_self]
            exact ih us hlen' (fun h => hne (congrArg (r' :: ·) h))
          · rw [getChild_listPadAt_ne r r' _ hreq, syttrie_get_empty]

theorem getChild_mem_or_empty (cs : List SYTTrie) (r : Nat) :
    getChild cs r = .empty ∨ getChild cs r ∈ cs := by
  unfold getChild
  cases hg : listGetOpt cs r with
  | none => exact Or.inl rfl
  | some c => exact Or.inr ((mem_iff_listGetOpt cs c).mpr ⟨r, hg⟩)

theorem getChild_mergeChildren (f : SYTTrie → SYTTrie → SYTTrie)
    (hfL : ∀ t, f .empty t = t) (hfR : ∀ t, f t .empty = t)
    (cs₁ cs₂ : List SYTTrie) (r : Nat) :
    getChild (mergeChildren f cs₁ cs₂) r = f (getChild cs₁ r) (getChild cs₂ r) := by
  induction cs₁ generalizing cs₂ r with
  | nil =>
      simp only [mergeChildren, getChild, listGetOpt]
      cases listGetOpt cs₂ r <;> simp [hfL]
  | cons x xs ih =>
      cases cs₂ with
      | nil =>
          simp only [mergeChildren, getChild, listGetOpt]
          cases r with
          | zero => simp [hfR]
          | succ r' => cases listGetOpt xs r' <;> simp [hfR]
      | cons y ys =>
          cases r with
          | zero => rfl
          | succ r' => simpa [mergeChildren, getChild, listGetOpt] using ih ys r'

theorem mem_mergeChildren {f : SYTTrie → SYTTrie → SYTTrie} {cs₁ cs₂ : List SYTTrie} {z : SYTTrie}
    (hz : z ∈ mergeChildren f cs₁ cs₂) :
    z ∈ cs₁ ∨ z ∈ cs₂ ∨ ∃ x ∈ cs₁, ∃ y ∈ cs₂, z = f x y := by
  induction cs₁ generalizing cs₂ with
  | nil => exact Or.inr (Or.inl hz)
  | cons x xs ih =>
      cases cs₂ with
      | nil => exact Or.inl hz
      | cons y ys =>
          simp only [mergeChildren, List.mem_cons] at hz
          rcases hz with rfl | hrest
          · exact Or.inr (Or.inr ⟨x, List.mem_cons_self .., y, List.mem_cons_self .., rfl⟩)
          · rcases ih hrest with h1 | h2 | ⟨a, ha, b, hb, rfl⟩
            · exact Or.inl (List.mem_cons_of_mem _ h1)
            · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h2))
            · exact Or.inr (Or.inr ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, rfl⟩)

theorem hasSYTDepth_union :
    ∀ (d : Nat) (t₁ t₂ : SYTTrie),
      HasSYTDepth d t₁ → HasSYTDepth d t₂ → HasSYTDepth d (SYTTrie.unionDepth d t₁ t₂) := by
  intro d; induction d with
  | zero =>
      intro t₁ t₂ h1 h2
      cases t₁ <;> cases t₂ <;> first | trivial | exact False.elim h1 | exact False.elim h2
  | succ d' ih =>
      intro t₁ t₂ h1 h2
      cases t₁ with
      | empty => exact h2
      | leaf _ => exact False.elim h1
      | node cs₁ =>
          cases t₂ with
          | empty => exact h1
          | leaf _ => exact False.elim h2
          | node cs₂ =>
              intro z hz
              rcases mem_mergeChildren hz with hm1 | hm2 | ⟨a, ha, b, hb, rfl⟩
              · exact h1 z hm1
              · exact h2 z hm2
              · exact ih a b (h1 a ha) (h2 b hb)

theorem syttrie_union_empty_left (d : Nat) (t : SYTTrie) : SYTTrie.unionDepth d .empty t = t := by
  cases d <;> cases t <;> rfl
theorem syttrie_union_empty_right (d : Nat) (t : SYTTrie) : SYTTrie.unionDepth d t .empty = t := by
  cases d <;> cases t <;> rfl

theorem syttrie_get_union :
    ∀ (w : List Nat) (t₁ t₂ : SYTTrie),
      HasSYTDepth w.length t₁ → HasSYTDepth w.length t₂ →
      (SYTTrie.unionDepth w.length t₁ t₂).get w = t₁.get w ||| t₂.get w := by
  intro w; induction w with
  | nil =>
      intro t₁ t₂ h1 h2
      cases t₁ with
      | empty => simp [SYTTrie.unionDepth, SYTTrie.get]
      | node _ => exact False.elim h1
      | leaf v₁ =>
          cases t₂ with
          | empty => simp [SYTTrie.unionDepth, SYTTrie.get]
          | node _ => exact False.elim h2
          | leaf v₂ => rfl
  | cons r rs ih =>
      intro t₁ t₂ h1 h2
      cases t₁ with
      | empty => simp [SYTTrie.unionDepth, SYTTrie.get]
      | leaf _ => exact False.elim h1
      | node cs₁ =>
          cases t₂ with
          | empty => simp [SYTTrie.unionDepth, SYTTrie.get]
          | leaf _ => exact False.elim h2
          | node cs₂ =>
              simp only [List.length_cons, SYTTrie.unionDepth, syttrie_get_node_eq]
              rw [getChild_mergeChildren (SYTTrie.unionDepth rs.length)
                    (syttrie_union_empty_left rs.length) (syttrie_union_empty_right rs.length) cs₁ cs₂ r]
              have hc1 : HasSYTDepth rs.length (getChild cs₁ r) := by
                rcases getChild_mem_or_empty cs₁ r with he | hm
                · rw [he]; exact hasSYTDepth_empty _
                · exact h1 _ hm
              have hc2 : HasSYTDepth rs.length (getChild cs₂ r) := by
                rcases getChild_mem_or_empty cs₂ r with he | hm
                · rw [he]; exact hasSYTDepth_empty _
                · exact h2 _ hm
              exact ih (getChild cs₁ r) (getChild cs₂ r) hc1 hc2

theorem foldl_or_syt_acc (xs : List SYTTrie) (a : Nat) (w : List Nat) :
    xs.foldl (fun acc t => acc ||| t.get w) a = a ||| xs.foldl (fun acc t => acc ||| t.get w) 0 := by
  induction xs generalizing a with
  | nil => simp
  | cons x rest ih =>
      simp only [List.foldl_cons, Nat.zero_or]
      rw [ih (a ||| x.get w), ih (x.get w), Nat.or_assoc]

theorem unionSYTTriePairs_props (d : Nat) (xs : List SYTTrie)
    (hxs : ∀ t ∈ xs, HasSYTDepth d t) :
    (∀ t ∈ unionSYTTriePairs d xs, HasSYTDepth d t) ∧
    (∀ w, w.length = d →
      (unionSYTTriePairs d xs).foldl (fun acc t => acc ||| t.get w) 0 =
      xs.foldl (fun acc t => acc ||| t.get w) 0) := by
  match xs with
  | [] => exact ⟨fun _ h => (by cases h), fun _ _ => rfl⟩
  | [x] => exact ⟨hxs, fun _ _ => rfl⟩
  | x :: y :: rest =>
      have hx := hxs x (List.mem_cons_self ..)
      have hy := hxs y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hrec := unionSYTTriePairs_props d rest (fun t ht => hxs t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
      refine ⟨fun t ht => ?_, fun w hwl => ?_⟩
      · simp only [unionSYTTriePairs, List.mem_cons] at ht
        rcases ht with rfl | hrt
        · exact hasSYTDepth_union d x y hx hy
        · exact hrec.1 t hrt
      · simp only [unionSYTTriePairs, List.foldl_cons, Nat.zero_or]
        rw [foldl_or_syt_acc _ ((SYTTrie.unionDepth d x y).get w) w, foldl_or_syt_acc rest (x.get w ||| y.get w) w,
            hrec.2 w hwl, ← hwl, syttrie_get_union w x y (hwl.symm ▸ hx) (hwl.symm ▸ hy)]

theorem unionSYTTries_props (d : Nat) (ts : List SYTTrie)
    (hd : ∀ t ∈ ts, HasSYTDepth d t) :
    HasSYTDepth d (unionSYTTries d ts) ∧
    (∀ w, w.length = d →
      (unionSYTTries d ts).get w = ts.foldl (fun acc t => acc ||| t.get w) 0) := by
  have hfold_or : ∀ (xs : List SYTTrie) (init : SYTTrie),
      HasSYTDepth d init → (∀ t ∈ xs, HasSYTDepth d t) →
      HasSYTDepth d (xs.foldl (SYTTrie.unionDepth d) init) ∧
      (∀ w, w.length = d →
        (xs.foldl (SYTTrie.unionDepth d) init).get w = xs.foldl (fun acc t => acc ||| t.get w) (init.get w)) := by
    intro xs; induction xs with
    | nil => intro init hi _; exact ⟨hi, fun _ _ => rfl⟩
    | cons x rest ih =>
        intro init hi hxs
        have hx := hxs x (List.mem_cons_self ..)
        have hrec := ih (SYTTrie.unionDepth d init x) (hasSYTDepth_union d init x hi hx)
          (fun t ht => hxs t (List.mem_cons_of_mem _ ht))
        refine ⟨hrec.1, fun w hwl => ?_⟩
        simp only [List.foldl_cons]
        rw [hrec.2 w hwl, ← hwl, syttrie_get_union w init x (hwl.symm ▸ hi) (hwl.symm ▸ hx)]
  have haux : ∀ (fuel : Nat) (xs : List SYTTrie),
      (∀ t ∈ xs, HasSYTDepth d t) →
      HasSYTDepth d (unionSYTTrieAux d fuel xs) ∧
      (∀ w, w.length = d →
        (unionSYTTrieAux d fuel xs).get w = xs.foldl (fun acc t => acc ||| t.get w) 0) := by
    intro fuel; induction fuel with
    | zero =>
        intro xs hxs
        have h := hfold_or xs .empty (hasSYTDepth_empty d) hxs
        exact ⟨h.1, fun w hwl => by simpa [unionSYTTrieAux, syttrie_get_empty] using h.2 w hwl⟩
    | succ f ih =>
        intro xs hxs
        cases xs with
        | nil => exact ⟨hasSYTDepth_empty d, fun w _ => by simp [unionSYTTrieAux, syttrie_get_empty]⟩
        | cons x rest =>
            cases rest with
            | nil =>
                exact ⟨hxs x (List.mem_cons_self ..), fun w _ => by simp [unionSYTTrieAux]⟩
            | cons y rest' =>
                have hp := unionSYTTriePairs_props d (x :: y :: rest') hxs
                have hrec := ih _ hp.1
                exact ⟨hrec.1, fun w hwl => by simp only [unionSYTTrieAux]; rw [hrec.2 w hwl, hp.2 w hwl]⟩
  exact haux 22 ts hd

/-- Build a balanced `SYTTrie` mapping `sytWord n T ↦ val T` for all `T ∈ tabs`. -/
def buildSYTFromList (n : Nat) (val : Tableau → Nat) (tabs : List Tableau) : SYTTrie :=
  unionSYTTries n (tabs.map fun T => SYTTrie.single (sytWord n T) (val T))

theorem buildSYTFromList_get (n : Nat) (val : Tableau → Nat) (tabs : List Tableau)
    (hall : ∀ X ∈ tabs, IsSYT n X) :
    HasSYTDepth n (buildSYTFromList n val tabs) ∧
    (∀ T ∈ tabs, (buildSYTFromList n val tabs).get (sytWord n T) = val T) ∧
    (∀ w, w.length = n → (∀ X ∈ tabs, w ≠ sytWord n X) →
      (buildSYTFromList n val tabs).get w = 0) := by
  have hd : ∀ t ∈ tabs.map (fun T => SYTTrie.single (sytWord n T) (val T)), HasSYTDepth n t := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨X, _, rfl⟩
    have h := hasSYTDepth_single (sytWord n X) (val X)
    rwa [sytWord_length] at h
  have hup := unionSYTTries_props n _ hd
  have hfold_val : ∀ (ts : List Tableau) (w : List Nat) (v0 : Nat),
      w.length = n →
      (∀ X ∈ ts, w = sytWord n X → val X = v0) →
      (ts.map (fun T => SYTTrie.single (sytWord n T) (val T))).foldl (fun acc t => acc ||| t.get w) 0 =
      if ∃ X ∈ ts, w = sytWord n X then v0 else 0 := by
    have hgen : ∀ (ts : List Tableau) (w : List Nat) (v0 init : Nat),
        w.length = n → (init = 0 ∨ init = v0) →
        (∀ X ∈ ts, w = sytWord n X → val X = v0) →
        (ts.map (fun T => SYTTrie.single (sytWord n T) (val T))).foldl (fun acc t => acc ||| t.get w) init =
        if init = v0 ∨ ∃ X ∈ ts, w = sytWord n X then v0 else 0 := by
      intro ts; induction ts with
      | nil =>
          intro w v0 init _ hinit _
          simp only [List.map_nil, List.foldl_nil, List.not_mem_nil, false_and, exists_false, or_false]
          rcases hinit with rfl | rfl
          · by_cases h0 : 0 = v0 <;> simp [h0]
          · simp
      | cons X rest ih =>
          intro w v0 init hwl hinit hmatch
          simp only [List.map_cons, List.foldl_cons]
          by_cases hwx : w = sytWord n X
          · have hvx : val X = v0 := hmatch X (List.mem_cons_self ..) hwx
            have hget : (SYTTrie.single (sytWord n X) (val X)).get w = v0 := by
              rw [hwx, hvx]; exact syttrie_get_single_self _ _
            rw [hget]
            have hnew : init ||| v0 = v0 := by
              rcases hinit with rfl | rfl <;> simp
            rw [hnew, ih w v0 v0 hwl (Or.inr rfl) (fun Y hY => hmatch Y (List.mem_cons_of_mem _ hY))]
            have hcond : init = v0 ∨ ∃ Y ∈ X :: rest, w = sytWord n Y :=
              Or.inr ⟨X, List.mem_cons_self .., hwx⟩
            simp only [hcond, true_or, ↓reduceIte]
          · have hget : (SYTTrie.single (sytWord n X) (val X)).get w = 0 :=
              syttrie_get_single_ne (sytWord n X) w (val X) (by rw [hwl, sytWord_length]) hwx
            rw [hget, Nat.or_zero, ih w v0 init hwl hinit (fun Y hY => hmatch Y (List.mem_cons_of_mem _ hY))]
            have heq_cond : (init = v0 ∨ ∃ Y ∈ rest, w = sytWord n Y) ↔
                (init = v0 ∨ ∃ Y ∈ X :: rest, w = sytWord n Y) := by
              constructor
              · rintro (h | ⟨Y, hY, hwY⟩)
                · exact Or.inl h
                · exact Or.inr ⟨Y, List.mem_cons_of_mem _ hY, hwY⟩
              · rintro (h | ⟨Y, hY, hwY⟩)
                · exact Or.inl h
                · rcases List.mem_cons.mp hY with rfl | hr
                  · exact absurd hwY hwx
                  · exact Or.inr ⟨Y, hr, hwY⟩
            by_cases hc : init = v0 ∨ ∃ Y ∈ rest, w = sytWord n Y
            · have hc' := heq_cond.mp hc
              simp only [hc, hc', ↓reduceIte]
            · have hnc' : ¬ (init = v0 ∨ ∃ Y ∈ X :: rest, w = sytWord n Y) :=
                fun h => hc (heq_cond.mpr h)
              simp only [hc, hnc', ↓reduceIte]
    intro ts w v0 hwl hmatch
    have h := hgen ts w v0 0 hwl (Or.inl rfl) hmatch
    by_cases hex : ∃ X ∈ ts, w = sytWord n X
    · simp only [hex, or_true, ↓reduceIte] at h ⊢; exact h
    · simp only [hex, or_false, ↓reduceIte] at h ⊢
      by_cases h0 : 0 = v0
      · subst h0; simpa using h
      · simp only [h0, ↓reduceIte] at h; exact h
  refine ⟨hup.1, fun T hT => ?_, fun w hwl hnot => ?_⟩
  · unfold buildSYTFromList
    rw [hup.2 (sytWord n T) (sytWord_length n T)]
    have hmatch : ∀ X ∈ tabs, sytWord n T = sytWord n X → val X = val T := fun X hX hw => by
      have heq := sytWord_injective n T X (hall T hT) (hall X hX) hw
      rw [heq]
    rw [hfold_val tabs (sytWord n T) (val T) (sytWord_length n T) hmatch]
    have hex : ∃ X ∈ tabs, sytWord n T = sytWord n X := ⟨T, hT, rfl⟩
    simp [hex]
  · unfold buildSYTFromList
    rw [hup.2 w hwl]
    have hmatch : ∀ X ∈ tabs, w = sytWord n X → val X = 0 := fun X hX hw => absurd hw (hnot X hX)
    rw [hfold_val tabs w 0 hwl hmatch]
    have hnex : ¬ ∃ X ∈ tabs, w = sytWord n X := by rintro ⟨X, hX, hw⟩; exact hnot X hX hw
    simp [hnex]

/-! ### 3. Stack-Shallow Deletion Collector `collectSYTDels` via Balanced `SYTTrie` + `trieToSYTs` -/

/-- Extract all tableaux stored at depth `rem` in a `SYTTrie` in `O(rem)` stack depth. -/
def trieToSYTsChildren (curN : Nat) (T : Tableau)
    (rec : Tableau → SYTTrie → List Tableau → List Tableau) :
    Nat → List SYTTrie → List Tableau → List Tableau
  | _, [], acc => acc
  | r, sub :: rest, acc =>
      let acc1 := trieToSYTsChildren curN T rec (r + 1) rest acc
      match sub with
      | .empty => acc1
      | _ => rec (addCellToRow T r (curN + 1)) sub acc1

def trieToSYTs : Nat → Nat → Tableau → SYTTrie → List Tableau → List Tableau
  | 0, _, T, .leaf _, acc => T :: acc
  | 0, _, _, _, acc => acc
  | _ + 1, _, _, .empty, acc => acc
  | _ + 1, _, _, .leaf _, acc => acc
  | rem + 1, curN, T, .node cs, acc =>
      trieToSYTsChildren curN T (trieToSYTs rem (curN + 1)) 0 cs acc

theorem trieToSYTsChildren_eq_append (curN : Nat) (T : Tableau)
    (rec : Tableau → SYTTrie → List Tableau → List Tableau)
    (hrec : ∀ T' sub acc, rec T' sub acc = rec T' sub [] ++ acc)
    (r : Nat) (cs : List SYTTrie) (acc : List Tableau) :
    trieToSYTsChildren curN T rec r cs acc =
      trieToSYTsChildren curN T rec r cs [] ++ acc := by
  induction cs generalizing r acc with
  | nil => rfl
  | cons sub rest ih =>
      simp only [trieToSYTsChildren]
      cases sub with
      | empty => exact ih (r + 1) acc
      | leaf v =>
          rw [hrec _ (.leaf v), ih (r + 1) acc, hrec _ (.leaf v) (trieToSYTsChildren curN T rec (r + 1) rest []),
              List.append_assoc]
      | node cs' =>
          rw [hrec _ (.node cs'), ih (r + 1) acc, hrec _ (.node cs') (trieToSYTsChildren curN T rec (r + 1) rest []),
              List.append_assoc]

theorem trieToSYTs_eq_append :
    ∀ (rem curN : Nat) (T : Tableau) (tr : SYTTrie) (acc : List Tableau),
      trieToSYTs rem curN T tr acc = trieToSYTs rem curN T tr [] ++ acc := by
  intro rem; induction rem with
  | zero =>
      intro curN T tr acc
      cases tr <;> rfl
  | succ rem' ih =>
      intro curN T tr acc
      cases tr with
      | empty => rfl
      | leaf _ => rfl
      | node cs =>
          exact trieToSYTsChildren_eq_append curN T (trieToSYTs rem' (curN + 1))
            (fun T' sub a => ih (curN + 1) T' sub a) 0 cs acc

/-- Predicate: `tr` has a `.leaf` node at path `w`. -/
def HasLeafAt : List Nat → SYTTrie → Prop
  | [], .leaf _ => True
  | r :: rs, .node cs => ∃ sub, listGetOpt cs r = some sub ∧ HasLeafAt rs sub
  | _, _ => False

theorem listGetOpt_listPadAt_self (r : Nat) (x : SYTTrie) :
    listGetOpt (listPadAt r x) r = some x := by
  induction r with
  | zero => rfl
  | succ r' ih => exact ih

theorem hasSYTDepth_single_sytWord (n : Nat) (T : Tableau) (v : Nat) :
    HasSYTDepth n (SYTTrie.single (sytWord n T) v) := by
  have h := hasSYTDepth_single (sytWord n T) v
  rwa [sytWord_length] at h

theorem hasLeafAt_single_iff (w u : List Nat) (v : Nat) :
    HasLeafAt u (SYTTrie.single w v) ↔ u = w := by
  induction w generalizing u with
  | nil =>
      cases u with
      | nil => simp [SYTTrie.single, HasLeafAt]
      | cons _ _ => simp [SYTTrie.single, HasLeafAt]
  | cons r rs ih =>
      cases u with
      | nil => simp [SYTTrie.single, HasLeafAt]
      | cons r' us =>
          simp only [SYTTrie.single, HasLeafAt, List.cons.injEq]
          by_cases hreq : r' = r
          · subst hreq
            simp [listGetOpt_listPadAt_self, ih]
          · have hg : ∀ sub, listGetOpt (listPadAt r (SYTTrie.single rs v)) r' = some sub → sub = .empty := by
              intro sub hopt
              have h := getChild_listPadAt_ne r r' (SYTTrie.single rs v) hreq
              unfold getChild at h; rw [hopt] at h; exact h
            constructor
            · rintro ⟨sub, hopt, hl⟩
              rw [hg sub hopt] at hl; cases us <;> cases hl
            · rintro ⟨he, _⟩; exact absurd he hreq

theorem hasLeafAt_empty (u : List Nat) : ¬ HasLeafAt u .empty := by
  cases u <;> simp [HasLeafAt]

theorem hasLeafAt_union_iff :
    ∀ (u : List Nat) (t₁ t₂ : SYTTrie),
      HasSYTDepth u.length t₁ → HasSYTDepth u.length t₂ →
      (HasLeafAt u (SYTTrie.unionDepth u.length t₁ t₂) ↔ HasLeafAt u t₁ ∨ HasLeafAt u t₂) := by
  intro u; induction u with
  | nil =>
      intro t₁ t₂ h1 h2
      cases t₁ with
      | empty => simp [SYTTrie.unionDepth, HasLeafAt]
      | node _ => exact False.elim h1
      | leaf _ =>
          cases t₂ with
          | empty => simp [SYTTrie.unionDepth, HasLeafAt]
          | node _ => exact False.elim h2
          | leaf _ => simp [SYTTrie.unionDepth, HasLeafAt]
  | cons r rs ih =>
      intro t₁ t₂ h1 h2
      have hget_iff : ∀ (cs : List SYTTrie),
          (∃ sub, listGetOpt cs r = some sub ∧ HasLeafAt rs sub) ↔ HasLeafAt rs (getChild cs r) := by
        intro cs; unfold getChild
        cases listGetOpt cs r with
        | none => simp [hasLeafAt_empty]
        | some s => simp
      cases t₁ with
      | empty => simp [SYTTrie.unionDepth, HasLeafAt]
      | leaf _ => exact False.elim h1
      | node cs₁ =>
          cases t₂ with
          | empty => simp [SYTTrie.unionDepth, HasLeafAt]
          | leaf _ => exact False.elim h2
          | node cs₂ =>
              simp only [List.length_cons, SYTTrie.unionDepth, HasLeafAt]
              rw [hget_iff, hget_iff, hget_iff,
                  getChild_mergeChildren (SYTTrie.unionDepth rs.length)
                    (syttrie_union_empty_left rs.length) (syttrie_union_empty_right rs.length) cs₁ cs₂ r]
              have hc1 : HasSYTDepth rs.length (getChild cs₁ r) := by
                rcases getChild_mem_or_empty cs₁ r with he | hm
                · rw [he]; exact hasSYTDepth_empty _
                · exact h1 _ hm
              have hc2 : HasSYTDepth rs.length (getChild cs₂ r) := by
                rcases getChild_mem_or_empty cs₂ r with he | hm
                · rw [he]; exact hasSYTDepth_empty _
                · exact h2 _ hm
              exact ih (getChild cs₁ r) (getChild cs₂ r) hc1 hc2

theorem mem_trieToSYTs_iff :
    ∀ (rem curN : Nat) (T : Tableau) (tr : SYTTrie) (U : Tableau),
      U ∈ trieToSYTs rem curN T tr [] ↔
      ∃ w, w.length = rem ∧ HasLeafAt w tr ∧ wordToSYT curN T w = U := by
  intro rem; induction rem with
  | zero =>
      intro curN T tr U
      cases tr with
      | empty =>
          simp only [trieToSYTs, List.not_mem_nil, false_iff]; rintro ⟨w, hlen, hl, _⟩
          cases w with | nil => exact hl | cons _ _ => simp at hlen
      | node _ =>
          simp only [trieToSYTs, List.not_mem_nil, false_iff]; rintro ⟨w, hlen, hl, _⟩
          cases w with | nil => exact hl | cons _ _ => simp at hlen
      | leaf _ =>
          simp only [trieToSYTs, List.mem_singleton]
          constructor
          · rintro rfl; exact ⟨[], rfl, trivial, rfl⟩
          · rintro ⟨w, hlen, _, heq⟩
            cases w with | nil => exact heq.symm | cons _ _ => simp at hlen
  | succ rem' ih =>
      intro curN T tr U
      cases tr with
      | empty =>
          simp only [trieToSYTs, List.not_mem_nil, false_iff]; rintro ⟨w, hlen, hl, _⟩
          cases w with | nil => simp at hlen | cons _ _ => exact hl
      | leaf _ =>
          simp only [trieToSYTs, List.not_mem_nil, false_iff]; rintro ⟨w, hlen, hl, _⟩
          cases w with | nil => simp at hlen | cons _ _ => exact hl
      | node cs =>
          have hch : ∀ (base : Nat) (l : List SYTTrie),
              U ∈ trieToSYTsChildren curN T (trieToSYTs rem' (curN + 1)) base l [] ↔
              ∃ d sub, listGetOpt l d = some sub ∧
                ∃ ws, ws.length = rem' ∧ HasLeafAt ws sub ∧
                  wordToSYT (curN + 1) (addCellToRow T (base + d) (curN + 1)) ws = U := by
            intro base l; induction l generalizing base with
            | nil =>
                simp only [trieToSYTsChildren, List.not_mem_nil, false_iff]
                rintro ⟨d, sub, hg, _⟩; cases d <;> simp [listGetOpt] at hg
            | cons sub rest ihl =>
                simp only [trieToSYTsChildren]
                have hrec := ihl (base + 1)
                cases sub with
                | empty =>
                    rw [hrec]
                    constructor
                    · rintro ⟨d, s, hg, ws, hl, hlf, hw⟩
                      refine ⟨d + 1, s, hg, ws, hl, hlf, ?_⟩
                      rwa [show base + (d + 1) = base + 1 + d by omega]
                    · rintro ⟨d, s, hg, ws, hl, hlf, hw⟩
                      cases d with
                      | zero => simp [listGetOpt] at hg; subst hg; exact absurd hlf (hasLeafAt_empty ws)
                      | succ d' =>
                          refine ⟨d', s, hg, ws, hl, hlf, ?_⟩
                          rwa [show base + 1 + d' = base + (d' + 1) by omega]
                | leaf v =>
                    rw [trieToSYTs_eq_append, List.mem_append, ih, hrec]
                    constructor
                    · rintro (⟨ws, hl, hlf, hw⟩ | ⟨d, s, hg, ws, hl, hlf, hw⟩)
                      · exact ⟨0, .leaf v, rfl, ws, hl, hlf, by simpa using hw⟩
                      · exact ⟨d + 1, s, hg, ws, hl, hlf, by rwa [show base + (d + 1) = base + 1 + d by omega]⟩
                    · rintro ⟨d, s, hg, ws, hl, hlf, hw⟩
                      cases d with
                      | zero => simp [listGetOpt] at hg; subst hg; exact Or.inl ⟨ws, hl, hlf, by simpa using hw⟩
                      | succ d' =>
                          exact Or.inr ⟨d', s, hg, ws, hl, hlf, by rwa [show base + 1 + d' = base + (d' + 1) by omega]⟩
                | node cs' =>
                    rw [trieToSYTs_eq_append, List.mem_append, ih, hrec]
                    constructor
                    · rintro (⟨ws, hl, hlf, hw⟩ | ⟨d, s, hg, ws, hl, hlf, hw⟩)
                      · exact ⟨0, .node cs', rfl, ws, hl, hlf, by simpa using hw⟩
                      · exact ⟨d + 1, s, hg, ws, hl, hlf, by rwa [show base + (d + 1) = base + 1 + d by omega]⟩
                    · rintro ⟨d, s, hg, ws, hl, hlf, hw⟩
                      cases d with
                      | zero => simp [listGetOpt] at hg; subst hg; exact Or.inl ⟨ws, hl, hlf, by simpa using hw⟩
                      | succ d' =>
                          exact Or.inr ⟨d', s, hg, ws, hl, hlf, by rwa [show base + 1 + d' = base + (d' + 1) by omega]⟩
          simp only [trieToSYTs]
          rw [hch 0 cs]
          constructor
          · rintro ⟨r, sub, hg, ws, hlen, hlf, hw⟩
            exact ⟨r :: ws, by simp [hlen], ⟨sub, hg, hlf⟩, by simpa [wordToSYT] using hw⟩
          · rintro ⟨w, hlen, hlf, hw⟩
            cases w with
            | nil => simp at hlen
            | cons r ws =>
                rcases hlf with ⟨sub, hg, hlf'⟩
                exact ⟨r, sub, hg, ws, by simp at hlen; omega, hlf', by simpa [wordToSYT] using hw⟩

theorem hasLeafAt_unionSYTTriePairs (d : Nat) (w : List Nat) (hwl : w.length = d) (xs : List SYTTrie)
    (hxs : ∀ t ∈ xs, HasSYTDepth d t) :
    (∀ t ∈ unionSYTTriePairs d xs, HasSYTDepth d t) ∧
    ((∃ t ∈ unionSYTTriePairs d xs, HasLeafAt w t) ↔ (∃ t ∈ xs, HasLeafAt w t)) := by
  match xs with
  | [] => exact ⟨fun _ h => (by cases h), Iff.rfl⟩
  | [x] => exact ⟨hxs, Iff.rfl⟩
  | x :: y :: rest =>
      have hx := hxs x (List.mem_cons_self ..)
      have hy := hxs y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hrec := hasLeafAt_unionSYTTriePairs d w hwl rest
        (fun t ht => hxs t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
      refine ⟨fun t ht => ?_, ?_⟩
      · simp only [unionSYTTriePairs, List.mem_cons] at ht
        rcases ht with rfl | hrt
        · exact hasSYTDepth_union d x y hx hy
        · exact hrec.1 t hrt
      · simp only [unionSYTTriePairs]
        constructor
        · rintro ⟨t, ht, hl⟩
          rcases List.mem_cons.mp ht with rfl | hrt
          · rw [← hwl] at hl
            rcases (hasLeafAt_union_iff w x y (hwl.symm ▸ hx) (hwl.symm ▸ hy)).mp hl with h1 | h2
            · exact ⟨x, List.mem_cons_self .., h1⟩
            · exact ⟨y, List.mem_cons_of_mem _ (List.mem_cons_self ..), h2⟩
          · rcases hrec.2.mp ⟨t, hrt, hl⟩ with ⟨s, hs, hls⟩
            exact ⟨s, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs), hls⟩
        · rintro ⟨t, ht, hl⟩
          rcases List.mem_cons.mp ht with htx | hrest
          · rw [htx] at hl
            exact ⟨SYTTrie.unionDepth d x y, List.mem_cons_self ..,
              by rw [← hwl]; exact (hasLeafAt_union_iff w x y (hwl.symm ▸ hx) (hwl.symm ▸ hy)).mpr (Or.inl hl)⟩
          · rcases List.mem_cons.mp hrest with hty | hrest2
            · rw [hty] at hl
              exact ⟨SYTTrie.unionDepth d x y, List.mem_cons_self ..,
                by rw [← hwl]; exact (hasLeafAt_union_iff w x y (hwl.symm ▸ hx) (hwl.symm ▸ hy)).mpr (Or.inr hl)⟩
            · rcases hrec.2.mpr ⟨t, hrest2, hl⟩ with ⟨s, hs, hls⟩
              exact ⟨s, List.mem_cons_of_mem _ hs, hls⟩

theorem hasLeafAt_unionSYTTries (d : Nat) (ts : List SYTTrie)
    (hd : ∀ t ∈ ts, HasSYTDepth d t) (w : List Nat) (hwl : w.length = d) :
    HasLeafAt w (unionSYTTries d ts) ↔ ∃ t ∈ ts, HasLeafAt w t := by
  have hfold : ∀ (xs : List SYTTrie) (init : SYTTrie),
      HasSYTDepth d init → (∀ t ∈ xs, HasSYTDepth d t) →
      (HasLeafAt w (xs.foldl (SYTTrie.unionDepth d) init) ↔ HasLeafAt w init ∨ ∃ t ∈ xs, HasLeafAt w t) := by
    intro xs; induction xs with
    | nil => intro init _ _; simp
    | cons x rest ih =>
        intro init hi hxs
        have hx := hxs x (List.mem_cons_self ..)
        simp only [List.foldl_cons]
        rw [ih (SYTTrie.unionDepth d init x) (hasSYTDepth_union d init x hi hx)
              (fun t ht => hxs t (List.mem_cons_of_mem _ ht)),
            ← hwl, hasLeafAt_union_iff w init x (hwl.symm ▸ hi) (hwl.symm ▸ hx)]
        constructor
        · rintro ((h1 | h2) | ⟨t, ht, hl⟩)
          · exact Or.inl h1
          · exact Or.inr ⟨x, List.mem_cons_self .., h2⟩
          · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, hl⟩
        · rintro (h1 | ⟨t, ht, hl⟩)
          · exact Or.inl (Or.inl h1)
          · rcases List.mem_cons.mp ht with rfl | hrest
            · exact Or.inl (Or.inr hl)
            · exact Or.inr ⟨t, hrest, hl⟩
  have haux : ∀ (fuel : Nat) (xs : List SYTTrie),
      (∀ t ∈ xs, HasSYTDepth d t) →
      (HasLeafAt w (unionSYTTrieAux d fuel xs) ↔ ∃ t ∈ xs, HasLeafAt w t) := by
    intro fuel; induction fuel with
    | zero =>
        intro xs hxs
        simp only [unionSYTTrieAux]
        rw [hfold xs .empty (hasSYTDepth_empty d) hxs]
        simp [hasLeafAt_empty]
    | succ f ih =>
        intro xs hxs
        cases xs with
        | nil => simp [unionSYTTrieAux, hasLeafAt_empty]
        | cons x rest =>
            cases rest with
            | nil => simp [unionSYTTrieAux]
            | cons y rest' =>
                have hp := hasLeafAt_unionSYTTriePairs d w hwl (x :: y :: rest') hxs
                simp only [unionSYTTrieAux]
                rw [ih _ hp.1, hp.2]
  exact haux 22 ts hd

/-- List of single-deletion singleton tries of `T` (size `n' + 1`). -/
def sytDelsRangeTries (n' : Nat) (T : Tableau) : Nat → Nat → List SYTTrie
  | 0, _ => []
  | count + 1, start =>
      SYTTrie.single (sytWord n' (deleteEntry T start)) 1 ::
      sytDelsRangeTries n' T count (start + 1)

/-- Stack-shallow deduplicated 1-step deletion collector for `tabs` (size `n' + 1`). -/
def collectSYTDels (n' : Nat) (tabs : List Tableau) : List Tableau :=
  let tr := unionSYTTries n' (tabs.map fun T =>
    unionSYTTries n' (SYTTrie.single (sytWord n' (removeMax (n' + 1) T)) 1 ::
                      sytDelsRangeTries n' T n' 1))
  trieToSYTs n' 0 [] tr []

theorem collectSYTDels_spec (n' : Nat) (tabs : List Tableau)
    (hall : ∀ T ∈ tabs, IsSYT (n' + 1) T) :
    (∀ U ∈ collectSYTDels n' tabs, IsSYT n' U) ∧
    (∀ T ∈ tabs, removeMax (n' + 1) T ∈ collectSYTDels n' tabs ∧
      ∀ m, 1 ≤ m → m ≤ n' → deleteEntry T m ∈ collectSYTDels n' tabs) := by
  have hrange : ∀ (T : Tableau) (count start : Nat),
      (∀ t ∈ sytDelsRangeTries n' T count start, HasSYTDepth n' t) ∧
      (∀ t ∈ sytDelsRangeTries n' T count start, ∃ m, start ≤ m ∧ m < start + count ∧
        t = SYTTrie.single (sytWord n' (deleteEntry T m)) 1) ∧
      (∀ m, start ≤ m → m < start + count →
        SYTTrie.single (sytWord n' (deleteEntry T m)) 1 ∈ sytDelsRangeTries n' T count start) := by
    intro T count; induction count with
    | zero =>
        intro start; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h1 h2 => by omega⟩
    | succ c' ih =>
        intro start
        have hrec := ih (start + 1)
        refine ⟨fun t ht => ?_, fun t ht => ?_, fun m h1 h2 => ?_⟩
        · rcases List.mem_cons.mp ht with rfl | hr
          · exact hasSYTDepth_single_sytWord n' (deleteEntry T start) 1
          · exact hrec.1 t hr
        · rcases List.mem_cons.mp ht with rfl | hr
          · exact ⟨start, Nat.le_refl _, by omega, rfl⟩
          · rcases hrec.2.1 t hr with ⟨m, hm1, hm2, rfl⟩
            exact ⟨m, by omega, by omega, rfl⟩
        · by_cases hm : m = start
          · subst hm; exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hrec.2.2 m (by omega) (by omega))
  let perTab := fun T => unionSYTTries n' (SYTTrie.single (sytWord n' (removeMax (n' + 1) T)) 1 ::
                                           sytDelsRangeTries n' T n' 1)
  have hpt_depth : ∀ T, HasSYTDepth n' (perTab T) := fun T => by
    apply (unionSYTTries_props n' _ ?_).1
    intro t ht
    rcases List.mem_cons.mp ht with rfl | hr
    · exact hasSYTDepth_single_sytWord n' (removeMax (n' + 1) T) 1
    · exact (hrange T n' 1).1 t hr
  have hall_depth : ∀ t ∈ tabs.map perTab, HasSYTDepth n' t := fun t ht => by
    rcases List.mem_map.mp ht with ⟨T, _, rfl⟩; exact hpt_depth T
  unfold collectSYTDels
  refine ⟨fun U hU => ?_, fun T hT => ?_⟩
  · rcases (mem_trieToSYTs_iff n' 0 [] _ U).mp hU with ⟨w, hwl, hlf, hrec⟩
    rcases (hasLeafAt_unionSYTTries n' (tabs.map perTab) hall_depth w hwl).mp hlf with ⟨pt, hpt, hpt_lf⟩
    rcases List.mem_map.mp hpt with ⟨T, hT, rfl⟩
    have hT_syt := hall T hT
    have hts_d : ∀ t ∈ SYTTrie.single (sytWord n' (removeMax (n' + 1) T)) 1 :: sytDelsRangeTries n' T n' 1,
        HasSYTDepth n' t := by
      intro t ht; rcases List.mem_cons.mp ht with rfl | hr
      · exact hasSYTDepth_single_sytWord n' (removeMax (n' + 1) T) 1
      · exact (hrange T n' 1).1 t hr
    rcases (hasLeafAt_unionSYTTries n' _ hts_d w hwl).mp hpt_lf with ⟨st, hst, hst_lf⟩
    rcases List.mem_cons.mp hst with rfl | hr
    · have hweq := (hasLeafAt_single_iff _ w 1).mp hst_lf
      rw [hweq, wordToSYT_sytWord n' _ (removeMax_isSYT hT_syt)] at hrec
      rw [← hrec]; exact removeMax_isSYT hT_syt
    · rcases (hrange T n' 1).2.1 st hr with ⟨m, hm1, hm2, rfl⟩
      have hweq := (hasLeafAt_single_iff _ w 1).mp hst_lf
      have hdel := (deleteEntry_isSYT_and_shape hT_syt hm1 (by omega)).1
      rw [hweq, wordToSYT_sytWord n' _ hdel] at hrec
      rw [← hrec]; exact hdel
  · have hT_syt := hall T hT
    have hts_d : ∀ t ∈ SYTTrie.single (sytWord n' (removeMax (n' + 1) T)) 1 :: sytDelsRangeTries n' T n' 1,
        HasSYTDepth n' t := by
      intro t ht; rcases List.mem_cons.mp ht with rfl | hr
      · exact hasSYTDepth_single_sytWord n' (removeMax (n' + 1) T) 1
      · exact (hrange T n' 1).1 t hr
    refine ⟨?_, fun m hm1 hmn => ?_⟩
    · apply (mem_trieToSYTs_iff n' 0 [] _ _).mpr
      refine ⟨sytWord n' (removeMax (n' + 1) T), sytWord_length n' _, ?_,
              wordToSYT_sytWord n' _ (removeMax_isSYT hT_syt)⟩
      apply (hasLeafAt_unionSYTTries n' (tabs.map perTab) hall_depth _ (sytWord_length n' _)).mpr
      refine ⟨perTab T, List.mem_map.mpr ⟨T, hT, rfl⟩, ?_⟩
      apply (hasLeafAt_unionSYTTries n' _ hts_d _ (sytWord_length n' _)).mpr
      exact ⟨SYTTrie.single (sytWord n' (removeMax (n' + 1) T)) 1, List.mem_cons_self ..,
             (hasLeafAt_single_iff _ _ 1).mpr rfl⟩
    · have hdel := (deleteEntry_isSYT_and_shape hT_syt hm1 (by omega)).1
      apply (mem_trieToSYTs_iff n' 0 [] _ _).mpr
      refine ⟨sytWord n' (deleteEntry T m), sytWord_length n' _, ?_,
              wordToSYT_sytWord n' _ hdel⟩
      apply (hasLeafAt_unionSYTTries n' (tabs.map perTab) hall_depth _ (sytWord_length n' _)).mpr
      refine ⟨perTab T, List.mem_map.mpr ⟨T, hT, rfl⟩, ?_⟩
      apply (hasLeafAt_unionSYTTries n' _ hts_d _ (sytWord_length n' _)).mpr
      exact ⟨SYTTrie.single (sytWord n' (deleteEntry T m)) 1,
             List.mem_cons_of_mem _ ((hrange T n' 1).2.2 m hm1 (by omega)),
             (hasLeafAt_single_iff _ _ 1).mpr rfl⟩

/-! ### 4. Sparse-Over-Dense `SYTTrie` Bitmask DP and Shardable `ClassRefines` -/

/-- Build one balanced sparse `SYTTrie` layer of size `n' + 1` over `prev` (size `n'`). -/
def buildSYTSparseNext (prev : SYTTrie) (n' : Nat) (tabs : List Tableau) : SYTTrie :=
  buildSYTFromList (n' + 1) (sytMaskFromPrev prev n') tabs

/-- Automatically build `r` balanced sparse `SYTTrie` layers above dense `buildSYTLayer n₀ d`
for `tabs` of size `n₀ + d + r`. -/
def buildSYTSparseOverDense (n₀ d : Nat) : Nat → List Tableau → SYTTrie
  | 0, _ => buildSYTLayer n₀ d
  | r + 1, tabs =>
      let prevTabs := collectSYTDels (n₀ + d + r) tabs
      let prevTr := buildSYTSparseOverDense n₀ d r prevTabs
      buildSYTSparseNext prevTr (n₀ + d + r) tabs

theorem buildSYTSparseOverDense_testBit_iff (n₀ d r : Nat) :
    ∀ (tabs : List Tableau),
      (∀ T ∈ tabs, IsSYT (n₀ + d + r) T) →
      ∀ T ∈ tabs, ∀ j : Nat,
        (((buildSYTSparseOverDense n₀ d r tabs).get (sytWord (n₀ + d + r) T)).testBit j = true ↔
         ∃ U, IsSYT n₀ U ∧ (buildSYTBase n₀ [] 0).1.get (sytWord n₀ U) = 1 <<< j ∧
           IsKMinor (d + r) T U) := by
  induction r with
  | zero =>
      intro tabs hall T hT j
      simp only [buildSYTSparseOverDense, Nat.add_zero]
      exact buildSYTLayer_testBit_iff n₀ d T j (by simpa using hall T hT)
  | succ r' ih =>
      intro tabs hall T hT j
      have hT_syt : IsSYT (n₀ + d + r' + 1) T := by simpa [Nat.add_assoc] using hall T hT
      have hall' : ∀ X ∈ tabs, IsSYT (n₀ + d + r' + 1) X := fun X hX => by
        simpa [Nat.add_assoc] using hall X hX
      have hprev_spec := collectSYTDels_spec (n₀ + d + r') tabs hall'
      have hih := ih (collectSYTDels (n₀ + d + r') tabs) hprev_spec.1
      simp only [buildSYTSparseOverDense, buildSYTSparseNext]
      rw [show n₀ + d + (r' + 1) = n₀ + d + r' + 1 by omega]
      rw [(buildSYTFromList_get (n₀ + d + r' + 1) _ tabs hall').2.1 T hT]
      unfold sytMaskFromPrev
      rw [testBit_unionSYTDel]
      have hT_tc := isSYT_totalCells hT_syt
      have hrm_eq : deleteEntry T (n₀ + d + r' + 1) = removeMax (n₀ + d + r' + 1) T := by
        cases h0 : n₀ + d + r' with
        | zero =>
            have hT1 : T = [[1]] := isSYT_one_unique (by rwa [h0] at hT_syt)
            subst hT1; rfl
        | succ _ => rw [← h0]; exact deleteEntry_max_eq_removeMax (n := n₀ + d + r' + 1) (by omega) hT_syt
      have hT_dels := hprev_spec.2 T hT
      rw [show d + (r' + 1) = (d + r') + 1 by omega]
      constructor
      · rintro (hmax | ⟨m, hm1, hm2, hdel⟩)
        · rcases (hih _ hT_dels.1 j).mp hmax with ⟨U, hU, hgu, hkm⟩
          rw [← hrm_eq] at hkm
          exact ⟨U, hU, hgu, IsKMinor.succ (n₀ + d + r' + 1) (by omega) (by omega) hkm⟩
        · rcases (hih _ (hT_dels.2 m hm1 (by omega)) j).mp hdel with ⟨U, hU, hgu, hkm⟩
          exact ⟨U, hU, hgu, IsKMinor.succ m hm1 (by omega) hkm⟩
      · rintro ⟨U, hU, hgu, hkm⟩
        cases hkm with
        | succ m hm1 hmn hrest =>
            rw [hT_tc] at hmn
            by_cases htop : m = n₀ + d + r' + 1
            · subst htop
              rw [hrm_eq] at hrest
              exact Or.inl ((hih _ hT_dels.1 j).mpr ⟨U, hU, hgu, hrest⟩)
            · exact Or.inr ⟨m, hm1, by omega,
                (hih _ (hT_dels.2 m hm1 (by omega)) j).mpr ⟨U, hU, hgu, hrest⟩⟩

/-- `ClassRefines k n C C_out`: any distinct colliding pair of size-`n` SYTs inside a class
`cls ∈ C` remains inside a single class `g ∈ C_out`. Composes cleanly under `++` for sharding! -/
def ClassRefines (k n : Nat) (C C_out : List (List Tableau)) : Prop :=
  ∀ cls ∈ C, ∀ T₁ T₂, IsSYT n T₁ → IsSYT n T₂ → T₁ ≠ T₂ →
    T₁ ∈ cls → T₂ ∈ cls → EqualMinorSets k T₁ T₂ →
    ∃ g ∈ C_out, T₁ ∈ g ∧ T₂ ∈ g

theorem collidingCover_of_classRefines {k n : Nat} {C C_out : List (List Tableau)}
    (hC : CollidingCover k n C) (href : ClassRefines k n C C_out) :
    CollidingCover k n C_out := by
  intro T₁ T₂ h1 h2 hne heq
  rcases hC T₁ T₂ h1 h2 hne heq with ⟨cls, hcls, ht1, ht2⟩
  exact href cls hcls T₁ T₂ h1 h2 hne ht1 ht2 heq

theorem classRefines_append {k n : Nat} {C₁ C₂ O₁ O₂ : List (List Tableau)}
    (h1 : ClassRefines k n C₁ O₁) (h2 : ClassRefines k n C₂ O₂) :
    ClassRefines k n (C₁ ++ C₂) (O₁ ++ O₂) := by
  intro cls hcls T₁ T₂ ht1s ht2s hne hm1 hm2 heq
  rcases List.mem_append.mp hcls with hc1 | hc2
  · rcases h1 cls hc1 T₁ T₂ ht1s ht2s hne hm1 hm2 heq with ⟨g, hg, g1, g2⟩
    exact ⟨g, List.mem_append_left _ hg, g1, g2⟩
  · rcases h2 cls hc2 T₁ T₂ ht1s ht2s hne hm1 hm2 heq with ⟨g, hg, g1, g2⟩
    exact ⟨g, List.mem_append_right _ hg, g1, g2⟩

/-- Single-evaluation balanced sparse-over-dense `SYTTrie` refinement check. -/
def checkSparseRefineSYT (n₀ d r : Nat) (C C_out : List (List Tableau)) : Bool :=
  let n := n₀ + d + r
  let tabs := C.flatten
  tabs.all (isSYTBool n) &&
  let tr := buildSYTSparseOverDense n₀ d r tabs
  let sortedClasses := C.map fun cls => sortKeyed (cls.map fun T => (tr.get (sytWord n T), T))
  sortedClasses.all isSortedKeyed &&
  decide (sortedClasses.flatMap groupRuns = C_out)

theorem classRefines_of_checkSparseRefineSYT (n₀ d r : Nat) (C C_out : List (List Tableau))
    (hok : checkSparseRefineSYT n₀ d r C C_out = true) :
    ClassRefines (d + r) (n₀ + d + r) C C_out := by
  simp only [checkSparseRefineSYT, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨hvalid, halls, heq_out⟩
  have hall : ∀ T ∈ C.flatten, IsSYT (n₀ + d + r) T := fun T hT =>
    isSYT_of_isSYTBool (n₀ + d + r) T (hvalid T hT)
  intro cls hcls T₁ T₂ h1 h2 hne hm1c hm2c heq
  let n := n₀ + d + r
  let tr := buildSYTSparseOverDense n₀ d r C.flatten
  have hm1f : T₁ ∈ C.flatten := List.mem_flatten.mpr ⟨cls, hcls, hm1c⟩
  have hm2f : T₂ ∈ C.flatten := List.mem_flatten.mpr ⟨cls, hcls, hm2c⟩
  have hget_eq : tr.get (sytWord n T₁) = tr.get (sytWord n T₂) := by
    apply Nat.eq_of_testBit_eq
    intro j
    have b1 := buildSYTSparseOverDense_testBit_iff n₀ d r C.flatten hall T₁ hm1f j
    have b2 := buildSYTSparseOverDense_testBit_iff n₀ d r C.flatten hall T₂ hm2f j
    cases h1j : (tr.get (sytWord n T₁)).testBit j <;>
    cases h2j : (tr.get (sytWord n T₂)).testBit j
    · rfl
    · rcases b2.mp h2j with ⟨U, hU, hgu, hkm⟩
      have := b1.mpr ⟨U, hU, hgu, (heq U).mpr hkm⟩; rw [h1j] at this; cases this
    · rcases b1.mp h1j with ⟨U, hU, hgu, hkm⟩
      have := b2.mpr ⟨U, hU, hgu, (heq U).mp hkm⟩; rw [h2j] at this; cases this
    · rfl
  let scls := sortKeyed (cls.map fun T => (tr.get (sytWord n T), T))
  have hscls_mem : scls ∈ C.map (fun c => sortKeyed (c.map fun T => (tr.get (sytWord n T), T))) :=
    List.mem_map.mpr ⟨cls, hcls, rfl⟩
  have hsorted : isSortedKeyed scls = true := halls scls hscls_mem
  let key := tr.get (sytWord n T₁)
  have hm1 : (key, T₁) ∈ scls := by
    dsimp only [scls]; rw [mem_sortKeyed, List.mem_map]; exact ⟨T₁, hm1c, rfl⟩
  have hm2 : (key, T₂) ∈ scls := by
    dsimp only [scls]; rw [mem_sortKeyed, List.mem_map]
    exact ⟨T₂, hm2c, by dsimp only [key, tr, n]; rw [hget_eq]⟩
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

/-- Partition a cover by `D_k` (`subdiagramsOfSize (n - k)`) while keeping `CollidingCover`. -/
def partitionCoverByDk (k n : Nat) (C : List (List Tableau)) : List (List Tableau) :=
  C.flatMap (partitionByKey fun T => subdiagramsOfSize (n - k) (shape T))

theorem collidingCover_partitionCoverByDk {k n : Nat} {C : List (List Tableau)}
    (hC : CollidingCover k n C) (hkn : k < n) :
    CollidingCover k n (partitionCoverByDk k n C) :=
  collidingCover_partitionByKey hC (fun T => subdiagramsOfSize (n - k) (shape T))
    (fun _ _ h1 h2 heq => subdiagramsOfSize_eq_of_equalMinorSets hkn h1 h2 heq)

end SytHookConjectureRefutation.MaxLean
