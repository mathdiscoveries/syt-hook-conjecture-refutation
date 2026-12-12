/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
# Frozen Statement Specification for `SytHookConjectureRefutation`

Zero-Mathlib pure core Lean 4 specification (zero imports, zero `Nat.sub`, zero `Nat.div`,
zero `Nat.pred`, zero junk-value APIs) formalizing the exact jeu de taquin `k`-minor
definitions of Erickson et al. (arXiv:2307.13161v1, Section 2; *J. Combin. Theory Ser. A* 209, 2025 journal text unread) and all
21 frozen Lean theorem statements (no extra axioms beyond each statement) covering:

* Lemmas 1–6 (largest-entry commutation, monotonicity in `k`, minor shapes, Monks's
  ambiguous-triple criterion and `k^2 + 2k - 1` bound, step/lifting lemma, top-part invariance);
* Lemma 7, Theorem 4, and Theorem 8(a)–(b) (two-row ballot deletion rule, universal
  general lower bound `N(k) ≥ 3k` for all `k ≥ 2`, two-row propagation from `n₀ ≥ 3k - 1`);
* Lemmas 8–10, Theorem 5, and Theorem 6 + Corollary (hook minor multiset formula `k! F_x(u)`
  and `k`-subset formula `F_x(u)` for nonempty surviving words `u`, padding invariance, binary `s`-deck bridge, refutation
  of Erickson et al. (arXiv:2307.13161v1) Conjecture 7.2 for every `k ≥ 8`, no additive bound `n ≥ k + c` via
  Thue–Morse words for every `s ≥ 2` and `k ≥ 2^s - s`, plus sharper `s = 5` (`k ≥ 11`)
  and OEIS A335892 `s = 6` (`k ≥ 24`) witnesses);
* Theorem 1 (`k = 3`) lower bound (`2 ≤ n ≤ 10`), unique ambiguous triple at `n = 14`,
  and pure-kernel separation of all 22 depth-4 top parts; plus Theorem 2 (`k = 4`)
  lower bound (`2 ≤ n ≤ 12`).
-/

@[expose] public section

namespace SytHookConjectureRefutation

/-! ### 1. Core Tableaux, Young Diagrams, and Jeu de Taquin Deletion -/

/-- A tableau in English notation, represented as a list of rows of positive integers. -/
abbrev Tableau := List (List Nat)

/-- Safe 0-based list lookup returning `Option α`. -/
def listGetOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i + 1 => listGetOpt xs i

/-- Safe 0-based list update. -/
def listSet {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, i + 1, v => x :: listSet xs i v

/-- Drop the last element of a list. -/
def listDropLast {α : Type} : List α → List α
  | [] => []
  | [_] => []
  | x :: xs => x :: listDropLast xs

/-- Erase the element at 0-based index `i`. -/
def eraseAt {α : Type} : List α → Nat → List α
  | [], _ => []
  | _ :: xs, 0 => xs
  | x :: xs, i + 1 => x :: eraseAt xs i

/-- Entry at 0-based cell `(r, c)` of `T`. -/
def entryAt (T : Tableau) (r c : Nat) : Option Nat :=
  match listGetOpt T r with
  | none => none
  | some row => listGetOpt row c

/-- Shape of a tableau (list of row lengths). -/
def shape (T : Tableau) : List Nat :=
  T.map List.length

/-- Length of row `r` in a diagram `lam` (`0` if `r ≥ lam.length`). -/
def shapeRowLen : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: rest, r + 1 => shapeRowLen rest r

/-- Total number of cells of a diagram `lam`. -/
def diagramSize : List Nat → Nat
  | [] => 0
  | a :: rest => a + diagramSize rest

/-- Total number of cells of a tableau `T`. -/
def totalCells (T : Tableau) : Nat :=
  diagramSize (shape T)

/-- A Young diagram (partition): nonempty positive parts in weakly decreasing order. -/
def IsYoungDiagram : List Nat → Prop
  | [] => True
  | [a] => 1 ≤ a
  | a :: b :: rest => 1 ≤ a ∧ b ≤ a ∧ IsYoungDiagram (b :: rest)

/-- `IsSYT n T`: `T` is a standard Young tableau with `n` cells filled bijectively by
`{1, ..., n}`, strictly increasing along rows and down columns. -/
def IsSYT (n : Nat) (T : Tableau) : Prop :=
  IsYoungDiagram (shape T) ∧
  (∀ r c e, entryAt T r c = some e → 1 ≤ e ∧ e ≤ n) ∧
  (∀ m, 1 ≤ m → m ≤ n →
    ∃ r c, entryAt T r c = some m ∧
      ∀ r' c', entryAt T r' c' = some m → r' = r ∧ c' = c) ∧
  (∀ r c e₁ e₂, entryAt T r c = some e₁ → entryAt T r (c + 1) = some e₂ → e₁ < e₂) ∧
  (∀ r c e₁ e₂, entryAt T r c = some e₁ → entryAt T (r + 1) c = some e₂ → e₁ < e₂)

/-- `IsTwoRowSYT n T`: `T ∈ YT_2(n)`, a standard Young tableau of size `n` with at most 2 rows. -/
def IsTwoRowSYT (n : Nat) (T : Tableau) : Prop :=
  IsSYT n T ∧ T.length ≤ 2

/-- Replace entry at cell `(r, c)` with `v`. -/
def setCell : Tableau → Nat → Nat → Nat → Tableau
  | [], _, _, _ => []
  | row :: rows, 0, c, v => listSet row c v :: rows
  | row :: rows, r + 1, c, v => row :: setCell rows r c v

/-- Remove the last cell of row `r`, dropping row `r` if it becomes empty. -/
def removeRowLast : Tableau → Nat → Tableau
  | [], _ => []
  | row :: rows, 0 =>
      let row' := listDropLast row
      if row'.isEmpty then rows else row' :: rows
  | row :: rows, r + 1 => row :: removeRowLast rows r

/-- Locate entry `m` in a single row starting at column `c`. -/
def findInRow (m : Nat) (c : Nat) : List Nat → Option Nat
  | [] => none
  | x :: xs => if x = m then some c else findInRow m (c + 1) xs

/-- Locate entry `m` in a tableau starting at row `r`. -/
def findEntryAux (m : Nat) (r : Nat) : Tableau → Option (Nat × Nat)
  | [] => none
  | row :: rows =>
      match findInRow m 0 row with
      | some c => some (r, c)
      | none => findEntryAux m (r + 1) rows

/-- Locate entry `m` in `T`. -/
def findEntry (T : Tableau) (m : Nat) : Option (Nat × Nat) :=
  findEntryAux m 0 T

/-- Decrement `v` by `1` whenever `m < v` (without `Nat.sub`). -/
def decIfGt (m : Nat) : Nat → Nat
  | 0 => 0
  | v + 1 => if m < v + 1 then v else v + 1

/-- Jeu de taquin forward slide from empty cell `(r, c)` with bounded fuel. -/
def slideLoop : Nat → Tableau → Nat → Nat → Tableau
  | 0, T, r, _ => removeRowLast T r
  | fuel + 1, T, r, c =>
      match entryAt T r (c + 1), entryAt T (r + 1) c with
      | none, none => removeRowLast T r
      | some vR, none => slideLoop fuel (setCell T r c vR) r (c + 1)
      | none, some vD => slideLoop fuel (setCell T r c vD) (r + 1) c
      | some vR, some vD =>
          if vR < vD then slideLoop fuel (setCell T r c vR) r (c + 1)
          else slideLoop fuel (setCell T r c vD) (r + 1) c

/-- Jeu de taquin 1-minor `T - m` (Erickson et al., arXiv:2307.13161v1, Section 2; JCTA 209, 2025 journal text unread): delete `m`,
slide the smaller of right/below neighbours into the hole until reaching an outer corner,
remove that corner, and decrement every entry strictly larger than `m`. -/
def deleteEntry (T : Tableau) (m : Nat) : Tableau :=
  match findEntry T m with
  | none => T
  | some (r, c) =>
      let slid := slideLoop (totalCells T) T r c
      slid.map (fun row => row.map (decIfGt m))

/-- `R_n T`: remove the largest entry `n` from `T` directly (no sliding or renumbering). -/
def removeMax (n : Nat) (T : Tableau) : Tableau :=
  (T.map (fun row => row.filter (fun v => v != n))).filter (fun row => !row.isEmpty)

/-- Restrict tableau `T` to its entries `≤ n` (the `n`-entry prefix subtableau). -/
def prefixTableau (n : Nat) (T : Tableau) : Tableau :=
  (T.map (fun row => row.filter (fun v => decide (v ≤ n)))).filter (fun row => !row.isEmpty)

/-- Append entry `n` at the end of row `r` (creating row `T.length` when `r = T.length`). -/
def addCellToRow : Tableau → Nat → Nat → Tableau
  | [], 0, n => [[n]]
  | [], _ + 1, _ => []
  | row :: rows, 0, n => (row ++ [n]) :: rows
  | row :: rows, r + 1, n => row :: addCellToRow rows r n

/-! ### 2. Sets and Multisets of `k`-Minors -/

/-- `IsKMinor k T U`: `U ∈ M_k(T)`, i.e., `U` is obtained from `T` by `k` successive
valid deletions `1 ≤ m_i ≤ size`. -/
inductive IsKMinor : Nat → Tableau → Tableau → Prop
  | zero (T : Tableau) : IsKMinor 0 T T
  | succ {k : Nat} {T U : Tableau} (m : Nat)
      (hm1 : 1 ≤ m) (hmn : m ≤ totalCells T)
      (h : IsKMinor k (deleteEntry T m) U) :
      IsKMinor (k + 1) T U

/-- Sum of `f m` over `m = start, start + 1, ..., start + count - 1`. -/
def sumRange (start : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | count + 1, f => f start + sumRange (start + 1) count f

/-- Sequence multiset multiplicity `mM_k(T)(U)`: exact number of `k`-step valid deletion
sequences `(m_1, ..., m_k)` from `T` resulting in `U` (total `n(n-1)...(n-k+1)` sequences,
matching Erickson et al., arXiv:2307.13161v1, Section 2 and proof of Theorem 4.1; JCTA 209, 2025 journal text unread). -/
def minorCount : Nat → Tableau → Tableau → Nat
  | 0, T, U => if T = U then 1 else 0
  | k + 1, T, U =>
      sumRange 1 (totalCells T) (fun m => minorCount k (deleteEntry T m) U)

/-- Subset multiset helper: count strictly decreasing sequences `hi ≥ m_1 > ... > m_k ≥ 1`
producing `U`. -/
def subsetMinorCountAux : Nat → Nat → Tableau → Tableau → Nat
  | 0, _, T, U => if T = U then 1 else 0
  | _ + 1, 0, _, _ => 0
  | k + 1, hi + 1, T, U =>
      subsetMinorCountAux (k + 1) hi T U +
      subsetMinorCountAux k hi (deleteEntry T (hi + 1)) U

/-- `k`-subset multiset multiplicity (Remark in Section 3.8): count of `k`-subsets of
`{1, ..., totalCells T}` whose entries, deleted from largest to smallest, yield `U`. -/
def subsetMinorCount (k : Nat) (T U : Tableau) : Nat :=
  subsetMinorCountAux k (totalCells T) T U

/-- `EqualMinorSets k T T'`: `M_k(T) = M_k(T')`. -/
def EqualMinorSets (k : Nat) (T T' : Tableau) : Prop :=
  ∀ U : Tableau, IsKMinor k T U ↔ IsKMinor k T' U

/-- `EqualMinorMultisets k T T'`: `mM_k(T) = mM_k(T')` (sequence convention). -/
def EqualMinorMultisets (k : Nat) (T T' : Tableau) : Prop :=
  ∀ U : Tableau, minorCount k T U = minorCount k T' U

/-- `EqualSubsetMultisets k T T'`: equal `k`-minor multisets under the `k`-subset convention. -/
def EqualSubsetMultisets (k : Nat) (T T' : Tableau) : Prop :=
  ∀ U : Tableau, subsetMinorCount k T U = subsetMinorCount k T' U

/-- `InjectiveMinorSet k n`: `M_k` is injective on `YT(n)`. -/
def InjectiveMinorSet (k n : Nat) : Prop :=
  ∀ T T' : Tableau, IsSYT n T → IsSYT n T' → EqualMinorSets k T T' → T = T'

/-- `InjectiveMinorMultiset k n`: `mM_k` is injective on `YT(n)`. -/
def InjectiveMinorMultiset (k n : Nat) : Prop :=
  ∀ T T' : Tableau, IsSYT n T → IsSYT n T' → EqualMinorMultisets k T T' → T = T'

/-- `InjectiveTwoRowMinorSet k n`: `M_k` is injective on `YT_2(n)`. -/
def InjectiveTwoRowMinorSet (k n : Nat) : Prop :=
  ∀ T T' : Tableau, IsTwoRowSYT n T → IsTwoRowSYT n T' → EqualMinorSets k T T' → T = T'

/-! ### 3. Subdiagrams, Addable Cells, and Ambiguous Triples (Lemmas 3–5) -/

/-- `Subdiagram nu lam`: `nu` and `lam` are Young diagrams with `nu ⊆ lam`. -/
def Subdiagram (nu lam : List Nat) : Prop :=
  IsYoungDiagram nu ∧ IsYoungDiagram lam ∧ ∀ r, shapeRowLen nu r ≤ shapeRowLen lam r

/-- `InDiagramsAfterK k lam nu`: `nu ∈ D_k(lam)` (`nu ⊆ lam` and `|nu| + k = |lam|`). -/
def InDiagramsAfterK (k : Nat) (lam nu : List Nat) : Prop :=
  Subdiagram nu lam ∧ diagramSize nu + k = diagramSize lam

/-- `IsAddableCell mu r c`: cell `(r, c)` lies outside `mu` and adding it yields a diagram. -/
def IsAddableCell (mu : List Nat) (r c : Nat) : Prop :=
  IsYoungDiagram mu ∧
  c = shapeRowLen mu r ∧
  (∀ r', r' + 1 = r → c < shapeRowLen mu r')

/-- Add one cell at the end of row `r` of diagram `mu`. -/
def addCellToDiagram : List Nat → Nat → List Nat
  | [], 0 => [1]
  | [], _ + 1 => []
  | a :: rest, 0 => (a + 1) :: rest
  | a :: rest, r + 1 => a :: addCellToDiagram rest r

/-- Size `|rect(r, c)| = (r + 1)(c + 1)` of the minimal rectangle containing 0-based cell `(r, c)`. -/
def rectSize (r c : Nat) : Nat :=
  (r + 1) * (c + 1)

/-- `IsAmbiguousTriple k n mu r₁ c₁ r₂ c₂`: `|mu| = n - 1`, `(r₁, c₁) ≠ (r₂, c₂)` are
distinct addable cells of `mu`, and `D_k(mu + c₁) = D_k(mu + c₂)`. -/
def IsAmbiguousTriple (k n : Nat) (mu : List Nat) (r₁ c₁ r₂ c₂ : Nat) : Prop :=
  diagramSize mu + 1 = n ∧
  IsAddableCell mu r₁ c₁ ∧
  IsAddableCell mu r₂ c₂ ∧
  (r₁ ≠ r₂ ∨ c₁ ≠ c₂) ∧
  ∀ nu, InDiagramsAfterK k (addCellToDiagram mu r₁) nu ↔
        InDiagramsAfterK k (addCellToDiagram mu r₂) nu

/-! ### 4. Top-Part Operator (Lemma 6 and `k = 3, n = 14`) -/

/-- A top-`J` state recording the diagram `lam` and the 0-based cells of the `J` largest
entries in strictly increasing entry order. -/
structure TopState where
  lam : List Nat
  marked : List (Nat × Nat)
  deriving Repr

/-- Boolean equality on `TopState`. -/
def beqTopState (a b : TopState) : Bool :=
  (a.lam == b.lam) && (a.marked == b.marked)

/-- Membership test in a list of `TopState`s. -/
def memTopState (x : TopState) : List TopState → Bool
  | [] => false
  | y :: ys => if beqTopState x y then true else memTopState x ys

/-- Extract `top_J(T)` when `T` has `u` unmarked entries `{1, ..., u}` and `J` marked
entries `{u + 1, ..., u + J}` (so `n = u + J`). -/
def collectMarkedCells (T : Tableau) (start : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | count + 1 =>
      match findEntry T start with
      | some rc => rc :: collectMarkedCells T (start + 1) count
      | none => collectMarkedCells T (start + 1) count

/-- `topPartFrom u J T`: shape of `T` plus cells of entries `u + 1, ..., u + J`. -/
def topPartFrom (u J : Nat) (T : Tableau) : TopState :=
  { lam := shape T, marked := collectMarkedCells T (u + 1) J }

/-- Index of cell `rc` in a list of marked cells. -/
def indexOfCell (rc : Nat × Nat) (idx : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | p :: ps => if p = rc then some idx else indexOfCell rc (idx + 1) ps

/-- Replace cell `old` with `new` in a marked-cell list. -/
def replaceCell (old new : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | p :: ps => (if p = old then new else p) :: replaceCell old new ps

/-- Decrement row `r` of a diagram by `1`, dropping it if it becomes `0`. -/
def decDiagramRow : List Nat → Nat → List Nat
  | [], _ => []
  | 0 :: rest, 0 => rest
  | 1 :: rest, 0 => rest
  | (a + 2) :: rest, 0 => (a + 1) :: rest
  | a :: rest, r + 1 => a :: decDiagramRow rest r

/-- Abstract slide of a hole at `(r, c)` through marked cells `mk` inside diagram `lam`. -/
def topSlideLoop : Nat → List Nat → List (Nat × Nat) → Nat → Nat → TopState
  | 0, lam, mk, r, _ => { lam := decDiagramRow lam r, marked := mk }
  | fuel + 1, lam, mk, r, c =>
      let rOpt := if c + 1 < shapeRowLen lam r then indexOfCell (r, c + 1) 0 mk else none
      let dOpt := if c < shapeRowLen lam (r + 1) then indexOfCell (r + 1, c) 0 mk else none
      match rOpt, dOpt with
      | none, none => { lam := decDiagramRow lam r, marked := mk }
      | some _, none =>
          topSlideLoop fuel lam (replaceCell (r, c + 1) (r, c) mk) r (c + 1)
      | none, some _ =>
          topSlideLoop fuel lam (replaceCell (r + 1, c) (r, c) mk) (r + 1) c
      | some rRank, some dRank =>
          if rRank < dRank then
            topSlideLoop fuel lam (replaceCell (r, c + 1) (r, c) mk) r (c + 1)
          else
            topSlideLoop fuel lam (replaceCell (r + 1, c) (r, c) mk) (r + 1) c

/-- Check membership of a cell in a cell list. -/
def memCell (rc : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => false
  | p :: ps => if p = rc then true else memCell rc ps

/-- Whether cell `(r, c)` is in `st.lam` and unmarked. -/
def isUnmarkedCell (st : TopState) (r c : Nat) : Bool :=
  decide (c < shapeRowLen st.lam r) && !(memCell (r, c) st.marked)

/-- Whether `(r, c)` is an outer corner of the unmarked subdiagram `st.lam \ st.marked`. -/
def isUnmarkedOC (st : TopState) (r c : Nat) : Bool :=
  isUnmarkedCell st r c &&
  !(isUnmarkedCell st r (c + 1)) &&
  !(isUnmarkedCell st (r + 1) c)

/-- Enumerate cells `(r, 0), ..., (r, len - 1)`. -/
def rowCells (r c : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | len + 1 => (r, c) :: rowCells r (c + 1) len

/-- Enumerate all cells of a diagram `lam`. -/
def diagramCellsAux (r : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | len :: rest => rowCells r 0 len ++ diagramCellsAux (r + 1) rest

/-- Deduplicate a list of `TopState`s while preserving membership. -/
def dedupTopStates : List TopState → List TopState
  | [] => []
  | x :: xs =>
      let rest := dedupTopStates xs
      if memTopState x rest then rest else x :: rest

/-- All abstract 1-step marked-deletion states (A) from `st`. -/
def markedDeletionSteps (st : TopState) (idx : Nat) : List (Nat × Nat) → List TopState
  | [] => []
  | (r, c) :: rest =>
      let mk' := eraseAt st.marked idx
      topSlideLoop (diagramSize st.lam) st.lam mk' r c ::
      markedDeletionSteps st (idx + 1) rest

/-- All abstract 1-step unmarked-outer-corner states (B) from `st`. -/
def unmarkedOCSteps (st : TopState) : List (Nat × Nat) → List TopState
  | [] => []
  | (r, c) :: rest =>
      if isUnmarkedOC st r c then
        topSlideLoop (diagramSize st.lam) st.lam st.marked r c :: unmarkedOCSteps st rest
      else
        unmarkedOCSteps st rest

/-- One abstract step of Lemma 6 from `st`. -/
def topSteps1 (st : TopState) : List TopState :=
  dedupTopStates
    (markedDeletionSteps st 0 st.marked ++
     unmarkedOCSteps st (diagramCellsAux 0 st.lam))

/-- `k` iterated abstract steps of Lemma 6. -/
def topStepsList : Nat → List TopState → List TopState
  | 0, sts => dedupTopStates sts
  | k + 1, sts => topStepsList k (dedupTopStates (sts.flatMap topSteps1))

/-- Keep the last `m` marked cells of a `TopState` (its `m` largest marked entries). -/
def cutTopState (m : Nat) (st : TopState) : TopState :=
  { lam := st.lam, marked := (st.marked.reverse.take m).reverse }

/-- Abstract `Q_J` set as a deduplicated list: states after `k` abstract steps, each cut
to its `m` largest marked cells (where `m + k = J`). -/
def topReachCutList (k m : Nat) (st : TopState) : List TopState :=
  dedupTopStates ((topStepsList k [st]).map (cutTopState m))

/-- `InTopQ k m st st'`: `st'` lies in the abstract set `Q_J(st)` (with `J = m + k`). -/
def InTopQ (k m : Nat) (st st' : TopState) : Prop :=
  st' ∈ topReachCutList k m st

/-! ### 5. Two-Row Tableaux, Ballot Words, and Block Words (Lemma 7, Theorems 4 & 8) -/

/-- Row placement of an entry in a two-row tableau (`T` = top row, `B` = bottom row). -/
inductive RowDir where
  | T
  | B
  deriving DecidableEq, Repr

/-- Ballot prefix invariant from counts `(tCount, bCount)`. -/
def IsBallotFrom (tCount bCount : Nat) : List RowDir → Prop
  | [] => True
  | RowDir.T :: ws => IsBallotFrom (tCount + 1) bCount ws
  | RowDir.B :: ws => bCount < tCount ∧ IsBallotFrom tCount (bCount + 1) ws

/-- `IsBallot w`: every prefix of `w` has at least as many `T` as `B`. -/
def IsBallot (w : List RowDir) : Prop :=
  IsBallotFrom 0 0 w

/-- Build the two-row tableau of a ballot word `w`. -/
def ballotTableauAux (next : Nat) (top bot : List Nat) : List RowDir → Tableau
  | [] => if bot.isEmpty then (if top.isEmpty then [] else [top]) else [top, bot]
  | RowDir.T :: ws => ballotTableauAux (next + 1) (top ++ [next]) bot ws
  | RowDir.B :: ws => ballotTableauAux (next + 1) top (bot ++ [next]) ws

/-- Two-row tableau corresponding to word `w`. -/
def ballotTableau (w : List RowDir) : Tableau :=
  ballotTableauAux 1 [] [] w

/-- Flip the first `B` where `bCount = tCount` (height drops to `-1`) into `T`. -/
def flipFirstNeg (tCount bCount : Nat) : List RowDir → List RowDir
  | [] => []
  | RowDir.T :: ws => RowDir.T :: flipFirstNeg (tCount + 1) bCount ws
  | RowDir.B :: ws =>
      if bCount = tCount then RowDir.T :: ws
      else RowDir.B :: flipFirstNeg tCount (bCount + 1) ws

/-- Word-level deletion rule of Lemma 7 at 0-based index `idx` (entry `idx + 1`). -/
def ballotDelete (w : List RowDir) (idx : Nat) : List RowDir :=
  match listGetOpt w idx with
  | some RowDir.B => eraseAt w idx
  | some RowDir.T => flipFirstNeg 0 0 (eraseAt w idx)
  | none => w

/-- Block word `T^a B^b T^c`. -/
def blockWord (a b c : Nat) : List RowDir :=
  List.replicate a RowDir.T ++ List.replicate b RowDir.B ++ List.replicate c RowDir.T

/-- Explicit common `k`-minor set `S_k` of Theorem 4 for `k = k' + 2`:
`T^(2k-1)` together with `(a, b, c)` where `a + b + c = 2k - 1`, `1 ≤ b ≤ a`, and
either `a ≤ k - 1`, or (`a = k` and `b ≤ k - 1`), or (`a = k + 1` and `b ≤ k - 2`). -/
def InThm4Set (k' : Nat) (U : Tableau) : Prop :=
  U = ballotTableau (blockWord (2 * k' + 3) 0 0) ∨
  ∃ a b c : Nat,
    U = ballotTableau (blockWord a b c) ∧
    a + b + c = 2 * k' + 3 ∧
    1 ≤ b ∧ b ≤ a ∧
    (a ≤ k' + 1 ∨
     (a = k' + 2 ∧ b ≤ k' + 1) ∨
     (a = k' + 3 ∧ b ≤ k'))

/-! ### 6. Hook Tableaux, Binary Words, `s`-Decks, and Thue–Morse (Lemmas 8–10, Theorems 5–6) -/

/-- Placement of entry `i + 2` in a hook tableau (`R` = first row, `C` = first column). -/
inductive HookDir where
  | R
  | C
  deriving DecidableEq, Repr

/-- Build the hook tableau with word `w` (entry `1` at corner `(0, 0)`). -/
def hookTableauAux (next : Nat) (row0 : List Nat) (cols : List (List Nat)) :
    List HookDir → Tableau
  | [] => row0 :: cols
  | HookDir.R :: ws => hookTableauAux (next + 1) (row0 ++ [next]) cols ws
  | HookDir.C :: ws => hookTableauAux (next + 1) row0 (cols ++ [[next]]) ws

/-- Hook tableau of size `w.length + 1` encoded by `w ∈ {R, C}^*`. -/
def hookTableau (w : List HookDir) : Tableau :=
  hookTableauAux 2 [1] [] w

/-- `natFact k = k!`. -/
def natFact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * natFact k

/-- `subseqCount x v` (`cnt_x(v)`): number of occurrences of `v` as a subsequence of `x`. -/
def subseqCount : List HookDir → List HookDir → Nat
  | _, [] => 1
  | [], _ :: _ => 0
  | a :: xs, b :: vs =>
      subseqCount xs (b :: vs) + (if a = b then subseqCount xs vs else 0)

/-- Helper computing `F_x(u)` with current 1-based position `pos`. -/
def weightedFirstSumAux (pos : Nat) : List HookDir → List HookDir → Nat
  | _, [] => 0
  | [], _ :: _ => 0
  | a :: xs, b :: vs =>
      weightedFirstSumAux (pos + 1) xs (b :: vs) +
      (if a = b then pos * subseqCount xs vs else 0)

/-- `weightedFirstSum x u` (`F_x(u)`): sum of 1-based starting positions `i_1` over all
subsequence occurrences of nonempty `u` in `x`. -/
def weightedFirstSum (x u : List HookDir) : Nat :=
  weightedFirstSumAux 1 x u

/-- `SameSDeck s v v'`: `v` and `v'` have equal length and equal `s`-decks. -/
def SameSDeck (s : Nat) (v v' : List HookDir) : Prop :=
  v.length = v'.length ∧
  ∀ u : List HookDir, u.length = s → subseqCount v u = subseqCount v' u

/-- Thue–Morse pair `(A_j, B_j)` of binary words of length `2^j`. -/
def thueMorsePair : Nat → List HookDir × List HookDir
  | 0 => ([HookDir.R], [HookDir.C])
  | j + 1 =>
      let p := thueMorsePair j
      (p.1 ++ p.2, p.2 ++ p.1)

/-- Thue–Morse word `A_j`. -/
def thueMorseA (j : Nat) : List HookDir := (thueMorsePair j).1

/-- Thue–Morse word `B_j`. -/
def thueMorseB (j : Nat) : List HookDir := (thueMorsePair j).2

/-- The explicit 11-letter hook word `w = RRCCRCCCRRC` of Theorem 5 (`k = 8, n = 12`). -/
def hookWordK8A : List HookDir :=
  [HookDir.R, HookDir.R, HookDir.C, HookDir.C, HookDir.R,
   HookDir.C, HookDir.C, HookDir.C, HookDir.R, HookDir.R, HookDir.C]

/-- The explicit 11-letter hook word `w' = CCCRRCRCCCR` of Theorem 5 (`k = 8, n = 12`). -/
def hookWordK8B : List HookDir :=
  [HookDir.C, HookDir.C, HookDir.C, HookDir.R, HookDir.R,
   HookDir.C, HookDir.R, HookDir.C, HookDir.C, HookDir.C, HookDir.R]

/-- Explicit 12-entry hook tableau `T = 1 2 3 6 10 11 / 4 / 5 / 7 / 8 / 9 / 12`. -/
def hookK8TableauA : Tableau :=
  [[1, 2, 3, 6, 10, 11], [4], [5], [7], [8], [9], [12]]

/-- Explicit 12-entry hook tableau `T' = 1 5 6 8 12 / 2 / 3 / 4 / 7 / 9 / 10 / 11`. -/
def hookK8TableauB : Tableau :=
  [[1, 5, 6, 8, 12], [2], [3], [4], [7], [9], [10], [11]]

/-- Explicit 10-entry `k = 3` counterexample tableau `X = 1 2 5 7 8 10 / 3 4 6 9`. -/
def k3CounterTableauA : Tableau := [[1, 2, 5, 7, 8, 10], [3, 4, 6, 9]]

/-- Explicit 10-entry `k = 3` counterexample tableau `X' = 1 3 5 7 8 10 / 2 4 6 9`. -/
def k3CounterTableauB : Tableau := [[1, 3, 5, 7, 8, 10], [2, 4, 6, 9]]

/-- Explicit 12-entry `k = 4` counterexample tableau `1 2 5 7 8 10 12 / 3 4 6 9 11`. -/
def k4CounterTableauA : Tableau := [[1, 2, 5, 7, 8, 10, 12], [3, 4, 6, 9, 11]]

/-- Explicit 12-entry `k = 4` counterexample tableau `1 3 5 7 8 10 12 / 2 4 6 9 11`. -/
def k4CounterTableauB : Tableau := [[1, 3, 5, 7, 8, 10, 12], [2, 4, 6, 9, 11]]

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
      EqualMinorSets k T T' → EqualMinorSets k (removeMax n T) (removeMax n T')) := by
  sorry

/-- **Claim L2 (Lemma 2):** Monotonicity in `k`: for `1 ≤ j ≤ k < n`, equal `j`-minor
sets imply equal `k`-minor sets, and equal `j`-minor multisets imply equal `k`-minor
multisets. -/
theorem lemma2_monotone_in_k (j k n : Nat) (T T' : Tableau)
    (hj : 1 ≤ j) (hjk : j ≤ k) (hkn : k < n)
    (hT : IsSYT n T) (hT' : IsSYT n T') :
    (EqualMinorSets j T T' → EqualMinorSets k T T') ∧
    (EqualMinorMultisets j T T' → EqualMinorMultisets k T T') := by
  sorry

/-- **Claim L3 (Lemma 3):** For every `T ∈ YT(n)` and `k < n`, the shapes of tableaux
in `M_k(T)` are precisely `D_k(shape T)`. -/
theorem lemma3_minor_shapes (k n : Nat) (T : Tableau) (hkn : k < n) (hT : IsSYT n T) :
    ∀ nu : List Nat,
      (∃ U : Tableau, IsKMinor k T U ∧ shape U = nu) ↔
      InDiagramsAfterK k (shape T) nu := by
  sorry

/-- **Claim L4 (Lemma 4 — Monks 2009 Cor. 3.4 & Lemmas 3.5–3.6):**
Ambiguity criterion and sharp upper bound `n ≤ k^2 + 2k - 1`. -/
theorem lemma4_ambiguous_triples (k n : Nat) (mu : List Nat) (r₁ c₁ r₂ c₂ : Nat)
    (hk : 1 ≤ k) (hkn : k < n) (hsz : diagramSize mu + 1 = n)
    (h1 : IsAddableCell mu r₁ c₁) (h2 : IsAddableCell mu r₂ c₂)
    (hne : r₁ ≠ r₂ ∨ c₁ ≠ c₂) :
    (IsAmbiguousTriple k n mu r₁ c₁ r₂ c₂ ↔
      n < rectSize r₁ c₁ + k ∧ n < rectSize r₂ c₂ + k) ∧
    (IsAmbiguousTriple k n mu r₁ c₁ r₂ c₂ → n + 1 ≤ k * k + 2 * k) := by
  sorry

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
      InjectiveMinorSet k (n' + 1)) := by
  sorry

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
      ¬ EqualMinorSets k T T') := by
  sorry

/-- **Claim L7 (Lemma 7):** Two-row ballot word construction and deletion rule: every ballot
word defines a valid two-row SYT, and jeu de taquin deletion of entry `idx + 1` matches
`ballotDelete` (injectivity and surjectivity of the full bijection are proved separately
outside `comparator.json` as `ballotTableau_injective_of_isBallot` in `TwoRow.lean` and
`MaxLean.exists_ballot_of_twoRow` in `MaxLeanTwoRowEngine.lean`). -/
theorem lemma7_two_row_deletion (w : List RowDir) (hb : IsBallot w) :
    IsTwoRowSYT w.length (ballotTableau w) ∧
    (∀ idx, idx < w.length →
      IsBallot (ballotDelete w idx) ∧
      deleteEntry (ballotTableau w) (idx + 1) = ballotTableau (ballotDelete w idx)) := by
  sorry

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
      ¬ InjectiveTwoRowMinorSet k n ∧ ¬ InjectiveMinorSet k n) := by
  sorry

/-- **Claim T8ab (Theorem 8(a)–(b)):** Two-row propagation and lower bound:
(a) For every `k ≥ 2` and `n₀` with `3 * k ≤ n₀ + 1`, injectivity of `M_k` on `YT_2(n₀)`
    propagates to `YT_2(n)` for every `n ≥ n₀`;
(b) For every `k ≥ 2` and `2 ≤ n` with `n + 1 ≤ 3 * k`, `M_k` is not injective on `YT_2(n)`. -/
theorem theorem8ab_two_row_propagation :
    (∀ k n₀ : Nat, 2 ≤ k → 3 * k ≤ n₀ + 1 → InjectiveTwoRowMinorSet k n₀ →
      ∀ n : Nat, n₀ ≤ n → InjectiveTwoRowMinorSet k n) ∧
    (∀ k n : Nat, 2 ≤ k → 2 ≤ n → n + 1 ≤ 3 * k →
      ¬ InjectiveTwoRowMinorSet k n) := by
  sorry

/-- **Claim L8 (Lemma 8):** Hook minor multiset formula (both sequence and `k`-subset
conventions) and the subsequence identity `F_x(u) = cnt_x(u) + cnt_x(Ru) + cnt_x(Cu)`
for every nonempty surviving word `u` (`1 ≤ u.length`, `|u| + k = |x|`). -/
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
  sorry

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
        weightedFirstSum (w ++ s) u = weightedFirstSum (w' ++ s) u) := by
  sorry

/-- **Claim L10 (Lemma 10):** Binary `s`-deck to hook-minor multiset bridge:
(a) for every nonempty word `u` (`1 ≤ u.length`) and prefix letter `z`, `F_w(u) = cnt_{z :: w}(R :: u) + cnt_{z :: w}(C :: u)`;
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
          EqualMinorMultisets k T T' ∧ EqualSubsetMultisets k T T')) := by
  sorry

/-- **Claim T5 (Theorem 5 — REFUTATION of Erickson et al. (arXiv:2307.13161v1) Conjecture 7.2 for every `k ≥ 8`):**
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
        EqualSubsetMultisets k T T' → T = T')) := by
  sorry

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
    (∀ k : Nat, 24 ≤ k → ¬ InjectiveMinorMultiset k (k + 6)) := by
  sorry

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
      ¬ EqualMinorSets 3 (addCellToRow S 2 14) (addCellToRow S 3 14)) := by
  sorry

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
    ∀ n : Nat, 2 ≤ n → n ≤ 12 → ¬ InjectiveMinorSet 4 n := by
  sorry

namespace MaxLean

/-- **Claim T_k2 (Exact `k = 2` Threshold `N(2) = 8`):**
For every `n ≥ 2`, `M_2` is injective on `YT(n)` if and only if `n ≥ 8`. -/
theorem theorem_k2_threshold (n : Nat) (hn : 2 ≤ n) :
    InjectiveMinorSet 2 n ↔ 8 ≤ n := by
  sorry

/-- **Claim T1b (Exact `k = 3` Threshold `N(3) = 11`):**
For every `n ≥ 2`, `M_3` is injective on `YT(n)` if and only if `n ≥ 11`. -/
theorem theorem_k3_threshold (n : Nat) (hn : 2 ≤ n) :
    InjectiveMinorSet 3 n ↔ 11 ≤ n := by
  sorry

/-- **Claim T2b-k4 (Exact `k = 4` Threshold `N(4) = 13`):**
For every `n ≥ 2`, `M_4` is injective on `YT(n)` if and only if `n ≥ 13`. -/
theorem theorem_k4_threshold (n : Nat) (hn : 2 ≤ n) :
    InjectiveMinorSet 4 n ↔ 13 ≤ n := by
  sorry

/-- **Claim T7-partial (Exact Multiset Thresholds `mM_2, mM_3, mM_4` and Lower Bounds `2 ≤ k ≤ 6`):**
Non-injectivity of `mM_k` for `2 ≤ k ≤ 6, 2 ≤ n ≤ k + 3` and exact thresholds for `k = 2, 3, 4`. -/
theorem theorem_multiset_k2_to_k4_and_all_lower_bounds :
    (∀ k n, 2 ≤ k → k ≤ 6 → 2 ≤ n → n ≤ k + 3 → ¬ InjectiveMinorMultiset k n) ∧
    (∀ n, 2 ≤ n → (InjectiveMinorMultiset 2 n ↔ 6 ≤ n)) ∧
    (∀ n, 2 ≤ n → (InjectiveMinorMultiset 3 n ↔ 7 ≤ n)) ∧
    (∀ n, 2 ≤ n → (InjectiveMinorMultiset 4 n ↔ 8 ≤ n)) := by
  sorry

/-- **Claim T8c-partial (Exact Two-Row Thresholds `N_2(2)..N_2(6)`):**
Exact two-row thresholds `N_2(2) = 8`, `N_2(3) = 11`, `N_2(4) = 13`, `N_2(5) = 15`, `N_2(6) = 18`. -/
theorem theorem_tworow_thresholds_k2_to_k6 :
    (∀ n, 2 ≤ n → (InjectiveTwoRowMinorSet 2 n ↔ 8 ≤ n)) ∧
    (∀ n, 2 ≤ n → (InjectiveTwoRowMinorSet 3 n ↔ 11 ≤ n)) ∧
    (∀ n, 2 ≤ n → (InjectiveTwoRowMinorSet 4 n ↔ 13 ≤ n)) ∧
    (∀ n, 2 ≤ n → (InjectiveTwoRowMinorSet 5 n ↔ 15 ≤ n)) ∧
    (∀ n, 2 ≤ n → (InjectiveTwoRowMinorSet 6 n ↔ 18 ≤ n)) := by
  sorry

end MaxLean

end SytHookConjectureRefutation
