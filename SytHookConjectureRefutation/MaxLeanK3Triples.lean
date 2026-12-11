/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache-2.0 license.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.MaxLeanSYTEngine

@[expose] public section

namespace SytHookConjectureRefutation.MaxLean

open SytHookConjectureRefutation

theorem triples_k3_n9_empty : allAmbigTriples 3 9 = [] := by decide +kernel
theorem allTriplesSeparated_k3_n9 : AllTriplesSeparated 3 8 :=
  all_triples_separated_of_certs (by omega) (by omega) [] (by rw [triples_k3_n9_empty]; rfl) rfl

def cert_k3_n10_0 : TripleCert :=
  (([4, 3, 2], (1, 3), (2, 2)),
   TopTree.branch [((0, 3), TopTree.branch [((1, 2), TopTree.branch [((0, 2), TopTree.leaf false { lam := [3, 2, 2], marked := [(2, 1)] } [1, 1, 0]), ((2, 1), TopTree.leaf false { lam := [4, 2, 1], marked := [(2, 0)] } [0, 0, 4])]), ((2, 1), TopTree.branch [((1, 2), TopTree.leaf false { lam := [4, 2, 1], marked := [(2, 0)] } [1, 0, 4]), ((2, 0), TopTree.leaf false { lam := [4, 2, 1], marked := [(2, 0)] } [0, 0, 2])])]), ((1, 2), TopTree.branch [((0, 3), TopTree.branch [((0, 2), TopTree.leaf true { lam := [4, 3], marked := [(0, 3)] } [0, 2, 3]), ((2, 1), TopTree.leaf true { lam := [4, 3], marked := [(0, 3)] } [0, 0, 4])]), ((2, 1), TopTree.branch [((0, 3), TopTree.leaf true { lam := [4, 3], marked := [(0, 3)] } [0, 0, 4]), ((1, 1), TopTree.leaf true { lam := [4, 2, 1], marked := [(0, 3)] } [0, 1, 0]), ((2, 0), TopTree.leaf true { lam := [4, 3], marked := [(0, 3)] } [0, 0, 1])])]), ((2, 1), TopTree.branch [((0, 3), TopTree.branch [((1, 2), TopTree.branch [((0, 2), TopTree.leaf true { lam := [4, 2, 1], marked := [(2, 0), (0, 3)] } [1, 0, 4]), ((1, 1), TopTree.leaf true { lam := [4, 2, 1], marked := [(2, 0), (0, 3)] } [1, 0, 3]), ((2, 0), TopTree.branch [((0, 2), TopTree.leaf true { lam := [4, 2, 1], marked := [(1, 1), (2, 0), (0, 3)] } [1, 1, 3]), ((1, 1), TopTree.leaf true { lam := [4, 2, 1], marked := [(0, 2), (2, 0), (0, 3)] } [1, 1, 3])])]), ((2, 0), TopTree.branch [((1, 2), TopTree.leaf true { lam := [4, 2, 1], marked := [(1, 1), (0, 3)] } [2, 0, 3])])]), ((1, 2), TopTree.branch [((0, 3), TopTree.leaf true { lam := [4, 3], marked := [(0, 3)] } [0, 1, 4]), ((1, 1), TopTree.leaf true { lam := [4, 2, 1], marked := [(0, 3)] } [1, 1, 0]), ((2, 0), TopTree.leaf true { lam := [4, 3], marked := [(0, 3)] } [0, 1, 1])]), ((2, 0), TopTree.branch [((0, 3), TopTree.leaf true { lam := [4, 2, 1], marked := [(0, 3)] } [0, 0, 2]), ((1, 2), TopTree.leaf true { lam := [4, 3], marked := [(0, 3)] } [1, 1, 1])])])])
theorem cert_k3_n10_0_ok : checkTripleCert 3 cert_k3_n10_0 = true := by decide +kernel

def cert_k3_n10_1 : TripleCert :=
  (([3, 3, 2, 1], (2, 2), (3, 1)),
   TopTree.branch [((1, 2), TopTree.branch [((0, 2), TopTree.branch [((2, 1), TopTree.leaf false { lam := [2, 2, 2, 1], marked := [(3, 0)] } [1, 1, 2]), ((3, 0), TopTree.leaf false { lam := [3, 2, 1, 1], marked := [(3, 0)] } [0, 0, 2])]), ((2, 1), TopTree.branch [((0, 2), TopTree.leaf false { lam := [2, 2, 2, 1], marked := [(3, 0)] } [0, 1, 2]), ((1, 1), TopTree.leaf false { lam := [2, 2, 2, 1], marked := [(3, 0)] } [1, 1, 2]), ((3, 0), TopTree.leaf false { lam := [2, 2, 2, 1], marked := [(3, 0)] } [0, 1, 2])]), ((3, 0), TopTree.branch [((0, 2), TopTree.branch [((2, 1), TopTree.leaf false { lam := [3, 2, 1, 1], marked := [(1, 1), (3, 0)] } [2, 0, 2])]), ((2, 1), TopTree.branch [((0, 2), TopTree.branch [((1, 1), TopTree.leaf true { lam := [3, 3, 1], marked := [(2, 0), (0, 2), (1, 2)] } [1, 0, 4]), ((2, 0), TopTree.leaf true { lam := [3, 3, 1], marked := [(1, 1), (0, 2), (1, 2)] } [1, 1, 2])]), ((1, 1), TopTree.leaf true { lam := [3, 3, 1], marked := [(0, 2), (1, 2)] } [1, 2, 0]), ((2, 0), TopTree.leaf true { lam := [3, 3, 1], marked := [(0, 2), (1, 2)] } [1, 2, 0])])])]), ((2, 1), TopTree.branch [((1, 2), TopTree.branch [((0, 2), TopTree.leaf true { lam := [3, 2, 2], marked := [(0, 2)] } [0, 0, 3]), ((1, 1), TopTree.leaf true { lam := [3, 2, 2], marked := [(0, 2)] } [0, 2, 3]), ((3, 0), TopTree.leaf true { lam := [3, 2, 2], marked := [(0, 2)] } [0, 0, 2])]), ((3, 0), TopTree.branch [((1, 2), TopTree.leaf true { lam := [3, 2, 2], marked := [(0, 2)] } [0, 0, 2]), ((2, 0), TopTree.leaf true { lam := [3, 3, 1], marked := [(1, 2)] } [0, 1, 0])])]), ((3, 0), TopTree.branch [((1, 2), TopTree.branch [((0, 2), TopTree.leaf true { lam := [3, 2, 1, 1], marked := [(0, 2)] } [0, 0, 2]), ((2, 1), TopTree.leaf true { lam := [3, 2, 1, 1], marked := [(0, 2)] } [1, 0, 2])]), ((2, 1), TopTree.branch [((1, 2), TopTree.leaf true { lam := [3, 2, 1, 1], marked := [(0, 2)] } [0, 0, 2]), ((2, 0), TopTree.leaf true { lam := [3, 3, 1], marked := [(1, 2)] } [1, 1, 0])])])])
theorem cert_k3_n10_1_ok : checkTripleCert 3 cert_k3_n10_1 = true := by decide +kernel

def certs_k3_n10 : List TripleCert := [cert_k3_n10_0, cert_k3_n10_1]
theorem certs_k3_n10_cov : certs_k3_n10.map Prod.fst = allAmbigTriples 3 10 := by decide +kernel
theorem allTriplesSeparated_k3_n10 : AllTriplesSeparated 3 9 := by
  apply all_triples_separated_of_certs (by omega) (by omega) certs_k3_n10 certs_k3_n10_cov
  simp only [certs_k3_n10, List.all_cons, List.all_nil, Bool.and_true, cert_k3_n10_0_ok, cert_k3_n10_1_ok]

theorem triples_k3_n11_empty : allAmbigTriples 3 11 = [] := by decide +kernel
theorem allTriplesSeparated_k3_n11 : AllTriplesSeparated 3 10 :=
  all_triples_separated_of_certs (by omega) (by omega) [] (by rw [triples_k3_n11_empty]; rfl) rfl

end SytHookConjectureRefutation.MaxLean
