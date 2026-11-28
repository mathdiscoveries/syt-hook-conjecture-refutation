/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation
public import SytHookConjectureRefutation.MaxLeanThresholds

/-!
# Palomar Solution Module for `SytHookConjectureRefutation`

Declares and proves all 21 compared theorems of `Challenge.lean` in
`namespace SytHookConjectureRefutation`, delegating directly to the proved
pure-kernel `SytHookConjectureRefutation` library (zero Mathlib imports,
zero `sorry`, zero `native_decide`, standard axioms `propext`,
`Classical.choice`, `Quot.sound` only).
-/

@[expose] public section

namespace SytHookConjectureRefutation

/-! ### 7. Frozen Main Theorem Statements (16 Statements; No Extra Axioms) -/

/-- **Claim L1 (Lemma 1):** Largest-entry commutation:
(a) `T - n = R_n T`;
(b) for `1 ≤ m < n`, `R_{n-1}(T - m) = (R_n T) - m`, and the cell of `n - 1` in `T - m`
    is the cell `c` of `n` in `T`, directly left of `c`, or directly above `c`;
(c) for `1 ≤ k` and `k + 2 ≤ n`, `M_k(R_n T) = { R_{n-k} U : U ∈ M_k(T) }`;
(d) `M_k(T) = M_k(T') → M_k(R_n T) = M_k(R_n T')`. -/
theorem lemma1_largest_entry :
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
      EqualMinorSets k T T' → EqualMinorSets k (removeMax n T) (removeMax n T')) := lemma1_largest_entry_impl

/-- **Claim L2 (Lemma 2):** Monotonicity in `k`: for `1 ≤ j ≤ k < n`, equal `j`-minor
sets imply equal `k`-minor sets, and equal `j`-minor multisets imply equal `k`-minor
multisets. -/
theorem lemma2_monotone_in_k (j k n : Nat) (T T' : Tableau)
    (hj : 1 ≤ j) (hjk : j ≤ k) (hkn : k < n)
    (hT : IsSYT n T) (hT' : IsSYT n T') :
    (EqualMinorSets j T T' → EqualMinorSets k T T') ∧
    (EqualMinorMultisets j T T' → EqualMinorMultisets k T T') := lemma2_monotone_in_k_impl j k n T T' hj hjk hkn hT hT'

/-- **Claim L3 (Lemma 3):** For every `T ∈ YT(n)` and `k < n`, the shapes of tableaux
in `M_k(T)` are precisely `D_k(shape T)`. -/
theorem lemma3_minor_shapes (k n : Nat) (T : Tableau) (hkn : k < n) (hT : IsSYT n T) :
    ∀ nu : List Nat,
      (∃ U : Tableau, IsKMinor k T U ∧ shape U = nu) ↔
      InDiagramsAfterK k (shape T) nu := lemma3_minor_shapes_impl k n T hkn hT

/-- **Claim L4 (Lemma 4 — Monks 2009 Cor. 3.4 & Lemmas 3.5–3.6):**
Ambiguity criterion and sharp upper bound `n ≤ k^2 + 2k - 1`. -/
theorem lemma4_ambiguous_triples (k n : Nat) (mu : List Nat) (r₁ c₁ r₂ c₂ : Nat)
    (hk : 1 ≤ k) (hkn : k < n) (hsz : diagramSize mu + 1 = n)
    (h1 : IsAddableCell mu r₁ c₁) (h2 : IsAddableCell mu r₂ c₂)
    (hne : r₁ ≠ r₂ ∨ c₁ ≠ c₂) :
    (IsAmbiguousTriple k n mu r₁ c₁ r₂ c₂ ↔
      n < rectSize r₁ c₁ + k ∧ n < rectSize r₂ c₂ + k) ∧
    (IsAmbiguousTriple k n mu r₁ c₁ r₂ c₂ → n + 1 ≤ k * k + 2 * k) := lemma4_ambiguous_triples_impl k n mu r₁ c₁ r₂ c₂ hk hkn hsz h1 h2 hne

/-- **Claim L5 (Lemma 5):** Step and lifting lemma.
(i) Dichotomy for distinct `T, T' ∈ YT(n)` with `M_k(T) = M_k(T')`;
(ii) Consequence (a): injectivity on `YT(n)` propagates to all `m ≥ n` once `n + 1 ≥ k^2 + 2k`;
(iii) Consequence (b): injectivity propagates from `n` to `n + 1` whenever every ambiguous
triple of size `n + 1` separates. -/
theorem lemma5_step_and_lifting :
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
      InjectiveMinorSet k (n' + 1)) := lemma5_step_and_lifting_impl

/-- **Claim L6 (Lemma 6):** Top-part invariance: `Q_J(T)` equals the abstract reachability
set of `top_J(T)`, and distinct abstract `Q_J` sets imply `M_k(T) ≠ M_k(T')`. -/
theorem lemma6_top_part_invariance (u m k n : Nat) (T : Tableau)
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hn : u + m + k = n) (hT : IsSYT n T) :
    (∀ st' : TopState,
      InTopQ k m (topPartFrom u (m + k) T) st' ↔
      ∃ U : Tableau, IsKMinor k T U ∧ topPartFrom u m U = st') ∧
    (∀ T' : Tableau, IsSYT n T' →
      (∃ st' : TopState,
        InTopQ k m (topPartFrom u (m + k) T) st' ↔
        ¬ InTopQ k m (topPartFrom u (m + k) T') st') →
      ¬ EqualMinorSets k T T') := lemma6_top_part_invariance_impl u m k n T hm hk hn hT

/-- **Claim L7 (Lemma 7):** Two-row ballot word bijection and deletion rule: every ballot
word defines a valid two-row SYT, and jeu de taquin deletion of entry `idx + 1` matches
`ballotDelete`. -/
theorem lemma7_two_row_deletion (w : List RowDir) (hb : IsBallot w) :
    IsTwoRowSYT w.length (ballotTableau w) ∧
    (∀ idx, idx < w.length →
      IsBallot (ballotDelete w idx) ∧
      deleteEntry (ballotTableau w) (idx + 1) = ballotTableau (ballotDelete w idx)) := lemma7_two_row_deletion_impl w hb

/-- **Claim T4 (Theorem 4):** Universal general lower bound `N(k) ≥ N_2(k) ≥ 3k`:
(a) For every `k = k' + 2 ≥ 2`, the block-word tableaux `w = (k+1, k-1, k-1)` and
    `w' = (k+1, k, k-2)` of size `3k - 1` are distinct two-row SYTs with exact `k`-minor
    set `S_k` of cardinality `(k + 4)(k - 1) / 2` (i.e. `2 * |S_k| = (k' + 6)(k' + 1)`);
(b) For every `k ≥ 2` and every `n` with `2 ≤ n` and `n + 1 ≤ 3 * k`, `M_k` is not
    injective on `YT_2(n)` (and hence not injective on `YT(n)`). -/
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
      ¬ InjectiveTwoRowMinorSet k n ∧ ¬ InjectiveMinorSet k n) := theorem4_general_lower_bound_impl

/-- **Claim T8ab (Theorem 8(a)–(b)):** Two-row propagation and lower bound:
(a) For every `k ≥ 2` and `n₀` with `3 * k ≤ n₀ + 1`, injectivity of `M_k` on `YT_2(n₀)`
    propagates to `YT_2(n)` for every `n ≥ n₀`;
(b) For every `k ≥ 2` and `2 ≤ n` with `n + 1 ≤ 3 * k`, `M_k` is not injective on `YT_2(n)`. -/
theorem theorem8ab_two_row_propagation :
    (∀ k n₀ : Nat, 2 ≤ k → 3 * k ≤ n₀ + 1 → InjectiveTwoRowMinorSet k n₀ →
      ∀ n : Nat, n₀ ≤ n → InjectiveTwoRowMinorSet k n) ∧
    (∀ k n : Nat, 2 ≤ k → 2 ≤ n → n + 1 ≤ 3 * k →
      ¬ InjectiveTwoRowMinorSet k n) := theorem8ab_two_row_propagation_impl

/-- **Claim L8 (Lemma 8):** Hook minor multiset formula (both sequence and `k`-subset
conventions) and the subsequence identity `F_x(u) = cnt_x(u) + cnt_x(Ru) + cnt_x(Cu)`. -/
theorem lemma8_hook_minor_multiset (x : List HookDir) (k : Nat)
    (hk : 1 ≤ k) (hkx : k ≤ x.length) :
    IsSYT (x.length + 1) (hookTableau x) ∧
    (∀ U : Tableau, IsKMinor k (hookTableau x) U →
      ∃ u : List HookDir, u.length + k = x.length ∧ U = hookTableau u) ∧
    (∀ u : List HookDir, 1 ≤ u.length → u.length + k = x.length →
      minorCount k (hookTableau x) (hookTableau u) = natFact k * weightedFirstSum x u ∧
      subsetMinorCount k (hookTableau x) (hookTableau u) = weightedFirstSum x u ∧
      weightedFirstSum x u =
        subseqCount x u + subseqCount x (HookDir.R :: u) + subseqCount x (HookDir.C :: u)) := lemma8_hook_minor_multiset_impl x k hk hkx

/-- **Claim L9 (Lemma 9):** Right-padding invariance of `weightedFirstSum`:
(a) prefix-specific determination (`F_{ws}(u)` depends only on `|w|`, `s`, and `F_w` on the
    nonempty prefixes of `u`);
(b) bounded-length invariance (`F_w = F_{w'}` through length `t` implies `F_{ws} = F_{w's}`
    through length `t`). -/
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
        weightedFirstSum (w ++ s) u = weightedFirstSum (w' ++ s) u) := lemma9_padding_impl w w' s hlen

/-- **Claim L10 (Lemma 10):** Binary `s`-deck to hook-minor multiset bridge:
(a) `F_w(u) = cnt_{z :: w}(R :: u) + cnt_{z :: w}(C :: u)`;
(b) Any two distinct words `v, v'` of length `L ≥ s ≥ 2` with equal `s`-decks decompose as
    `v = z :: w`, `v' = z' :: w'` with distinct tails `w ≠ w'` agreeing in `F` on every
    nonempty word of length `≤ s - 1`, and for every `k` with `L ≤ k + s` and every suffix
    `pad` of length `k + s - L` (so `|w| + |pad| + 1 = k + s`), the hook tableaux
    `hookTableau (w ++ pad)` and `hookTableau (w' ++ pad)` are distinct elements of
    `YT(k + s)` sharing identical `k`-minor multisets (both sequence and subset conventions). -/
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
          EqualMinorMultisets k T T' ∧ EqualSubsetMultisets k T T')) := lemma10_kdeck_hook_bridge_impl

/-- **Claim T5 (Theorem 5 — REFUTATION of Erickson et al. Conjecture 7.2 for every `k ≥ 8`):**
(a) The explicit 12-entry hook tableaux `hookK8TableauA` and `hookK8TableauB` are distinct
    elements of `YT(12)` with identical `8`-minor multisets (both sequence and subset
    conventions), consisting of all 8 length-3 hooks with exact subset multiplicities
    `{17, 42, 43, 66, 75, 79, 84, 89}`, sequence multiplicities `8!` times those values,
    and total sequence count `19,958,400`;
(b) Right-padding `hookWordK8A` and `hookWordK8B` by *every* suffix `s` of length `k - 8`
    yields distinct hook tableaux in `YT(k + 4)` with identical `k`-minor multisets (under
    both conventions), so for every integer `k ≥ 8` neither `mM_k` nor the `k`-subset
    multiset map is injective on `YT(k + 4)`. -/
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
        EqualSubsetMultisets k T T' → T = T')) := theorem5_refute_conjecture_7_2_impl

/-- **Claim T6 (Theorem 6 and Corollary — No Additive Bound `n ≥ k + c`):**
(a) For every `j ≥ 1`, Thue–Morse words `A_j, B_j` have length `2^j`, are distinct, and
    share the same `j`-deck;
(b) For every `s ≥ 2`, every `k` with `2^s ≤ k + s`, and every `n` with `2 ≤ n ≤ k + s`,
    `mM_k` is not injective on `YT(n)`; hence no constant `c` satisfies `n ≥ k + c ⇒ mM_k`
    injective for all `k`;
(c) Explicit sharper witnesses: `mM_k` is non-injective on `YT(k + 5)` for every `k ≥ 11`
    and on `YT(k + 6)` for every `k ≥ 24` (via OEIS A335892). -/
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
    (∀ k : Nat, 24 ≤ k → ¬ InjectiveMinorMultiset k (k + 6)) := theorem6_no_additive_multiset_bound_impl

/-- **Claim T1a (Theorem 1 Lower Bound and Unique `n = 14` Ambiguous Triple):**
(a) `k3CounterTableauA` and `k3CounterTableauB` are distinct `SYT 10` with 22 common
    `3`-minors, their `n`-entry prefixes for `4 ≤ n ≤ 10` are distinct `SYT n` with equal
    `M_3`, and `M_3` is not injective on `YT(n)` for every `2 ≤ n ≤ 10`;
(b) `([4, 4, 3, 2], (2, 3), (3, 2))` IS an ambiguous triple for `k = 3, n = 14`, and is
    the unique ambiguous triple (up to swapping `c₁, c₂`) for `k = 3` and `n ≥ 11`;
(c) For every `S ∈ YT(13)` of shape `[4, 4, 3, 2]`, `M_3(S + 14@(2,3)) ≠ M_3(S + 14@(3,2))`. -/
theorem theorem1_k3_sharpness_and_n14_triple :
    (IsSYT 10 k3CounterTableauA ∧ IsSYT 10 k3CounterTableauB ∧
      k3CounterTableauA ≠ k3CounterTableauB ∧
      EqualMinorSets 3 k3CounterTableauA k3CounterTableauB ∧
      (∃ L : List Tableau, L.length = 22 ∧
        (∀ i j T₁ T₂, i < j → listGetOpt L i = some T₁ → listGetOpt L j = some T₂ → T₁ ≠ T₂) ∧
        (∀ U, IsKMinor 3 k3CounterTableauA U ↔ U ∈ L)) ∧
      (∀ n : Nat, 4 ≤ n → n ≤ 10 →
        IsSYT n (prefixTableau n k3CounterTableauA) ∧
        IsSYT n (prefixTableau n k3CounterTableauB) ∧
        prefixTableau n k3CounterTableauA ≠ prefixTableau n k3CounterTableauB ∧
        EqualMinorSets 3 (prefixTableau n k3CounterTableauA) (prefixTableau n k3CounterTableauB)) ∧
      ∀ n : Nat, 2 ≤ n → n ≤ 10 → ¬ InjectiveMinorSet 3 n) ∧
    (IsAmbiguousTriple 3 14 [4, 4, 3, 2] 2 3 3 2 ∧
      ∀ n : Nat, ∀ mu : List Nat, ∀ r₁ c₁ r₂ c₂ : Nat,
        11 ≤ n → IsAmbiguousTriple 3 n mu r₁ c₁ r₂ c₂ →
        n = 14 ∧ mu = [4, 4, 3, 2] ∧
        ((r₁ = 2 ∧ c₁ = 3 ∧ r₂ = 3 ∧ c₂ = 2) ∨ (r₁ = 3 ∧ c₁ = 2 ∧ r₂ = 2 ∧ c₂ = 3))) ∧
    (∀ S : Tableau, IsSYT 13 S → shape S = [4, 4, 3, 2] →
      ¬ EqualMinorSets 3 (addCellToRow S 2 14) (addCellToRow S 3 14)) := theorem1_k3_sharpness_and_n14_triple_impl

/-- **Claim T2a (Theorem 2 `k = 4` Lower Bound):**
`k4CounterTableauA` and `k4CounterTableauB` are distinct `SYT 12` with 51 common `4`-minors,
their `n`-entry prefixes for `4 ≤ n ≤ 12` are distinct `SYT n` with equal `M_4`, and
`M_4` is not injective on `YT(n)` for every `2 ≤ n ≤ 12`. -/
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
    ∀ n : Nat, 2 ≤ n → n ≤ 12 → ¬ InjectiveMinorSet 4 n := theorem2_k4_lower_bound_impl

/-! ### 8. Unconditional Pure-Kernel Small-`k` Set, Multiset, and Two-Row Thresholds (5 Statements) -/

/-- **Claim T2-base (`N(2) = 8`, Erickson et al. 2025 Theorem 6.1):**
For every `n ≥ 2`, `M_2` is injective on `YT(n)` if and only if `n ≥ 8`. -/
theorem theorem_k2_threshold (n : Nat) (hn : 2 ≤ n) :
    InjectiveMinorSet 2 n ↔ 8 ≤ n := MaxLean.theorem_k2_threshold n hn

/-- **Claim T5 (Theorem 5 — Exact `k = 3` Set-Minor Threshold `N(3) = 11`):**
For every `n ≥ 2`, `M_3` is injective on `YT(n)` if and only if `n ≥ 11`. -/
theorem theorem_k3_threshold (n : Nat) (hn : 2 ≤ n) :
    InjectiveMinorSet 3 n ↔ 11 ≤ n := MaxLean.theorem_k3_threshold n hn

/-- **Claim T7a (Theorem 7, `k = 4` Half — Exact `k = 4` Set-Minor Threshold `N(4) = 13`):**
For every `n ≥ 2`, `M_4` is injective on `YT(n)` if and only if `n ≥ 13`. -/
theorem theorem_k4_threshold (n : Nat) (hn : 2 ≤ n) :
    InjectiveMinorSet 4 n ↔ 13 ≤ n := MaxLean.theorem_k4_threshold n hn

/-- **Claim T9-core (Theorem 9 — Sharp Multiset Thresholds `mM_2, mM_3, mM_4` and All `2 ≤ k ≤ 6` Lower Bounds):** -/
theorem theorem_multiset_k2_to_k4_and_all_lower_bounds :
    (∀ k n, 2 ≤ k → k ≤ 6 → 2 ≤ n → n ≤ k + 3 → ¬ InjectiveMinorMultiset k n) ∧
    (∀ n, 2 ≤ n → (InjectiveMinorMultiset 2 n ↔ 6 ≤ n)) ∧
    (∀ n, 2 ≤ n → (InjectiveMinorMultiset 3 n ↔ 7 ≤ n)) ∧
    (∀ n, 2 ≤ n → (InjectiveMinorMultiset 4 n ↔ 8 ≤ n)) :=
  MaxLean.theorem_multiset_k2_to_k4_and_all_lower_bounds

/-- **Claim T11-core (Theorem 11 — Exact Two-Row Thresholds `N_2(2)..N_2(6)`):** -/
theorem theorem_tworow_thresholds_k2_to_k6 :
    (∀ n, 2 ≤ n → (InjectiveTwoRowMinorSet 2 n ↔ 8 ≤ n)) ∧
    (∀ n, 2 ≤ n → (InjectiveTwoRowMinorSet 3 n ↔ 11 ≤ n)) ∧
    (∀ n, 2 ≤ n → (InjectiveTwoRowMinorSet 4 n ↔ 13 ≤ n)) ∧
    (∀ n, 2 ≤ n → (InjectiveTwoRowMinorSet 5 n ↔ 15 ≤ n)) ∧
    (∀ n, 2 ≤ n → (InjectiveTwoRowMinorSet 6 n ↔ 18 ≤ n)) :=
  MaxLean.theorem_tworow_thresholds_k2_to_k6

end SytHookConjectureRefutation
