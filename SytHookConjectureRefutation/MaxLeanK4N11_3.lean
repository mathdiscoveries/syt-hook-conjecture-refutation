/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache-2.0 license.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.MaxLeanK4Data
import SytHookConjectureRefutation.MaxLeanK4N11_2 -- build-order serialization to cap CI peak RSS

@[expose] public section

namespace SytHookConjectureRefutation.MaxLean

open SytHookConjectureRefutation

def k4N11_3_m0 : SMask :=
  let s0_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s0_1 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s0_2 := (SMask.node [s0_0, s0_0, s0_1])
  let s0_3 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.leaf])
  let s0_4 := (SMask.node [s0_0, (SMask.node [SMask.leaf, SMask.empty, SMask.leaf]), s0_3])
  let s0_5 := (SMask.node [s0_1, s0_3])
  let s0_6 := (SMask.node [s0_2, s0_4, s0_5])
  let s0_7 := (SMask.node [s0_5, (SMask.node [s0_3])])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.leaf, SMask.leaf]), s0_0]), s0_2]), (SMask.node [s0_2, s0_4])]), (SMask.node [s0_6, (SMask.node [s0_4]), s0_7])]), (SMask.node [(SMask.node [s0_6, (SMask.node [s0_4, SMask.empty, (SMask.node [s0_3, SMask.empty, (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])])]), s0_7]), SMask.empty, (SMask.node [s0_7])])])])

def k4N11_3_m1 : SMask :=
  let s1_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s1_1 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s1_2 := (SMask.node [s1_0, s1_0, s1_1])
  let s1_3 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.leaf])
  let s1_4 := (SMask.node [s1_0, s1_0, s1_3])
  let s1_5 := (SMask.node [s1_2, s1_4])
  let s1_6 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.leaf])
  let s1_7 := (SMask.node [s1_0, SMask.empty, s1_6])
  let s1_8 := (SMask.node [s1_4, s1_7])
  let s1_9 := (SMask.node [s1_3, s1_6])
  let s1_10 := (SMask.node [(SMask.node [SMask.empty, s1_3]), s1_9])
  let s1_11 := (SMask.node [s1_5, s1_8, s1_10])
  let s1_12 := (SMask.node [s1_10, (SMask.node [s1_9])])
  let s1_13 := (SMask.node [s1_3, s1_6, s1_1])
  let s1_14 := (SMask.node [s1_6, s1_6])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.leaf, SMask.leaf]), s1_0]), s1_2]), s1_5]), (SMask.node [s1_5, s1_8])]), (SMask.node [s1_11, (SMask.node [s1_8]), s1_12])]), (SMask.node [(SMask.node [s1_11, (SMask.node [(SMask.node [s1_4, s1_7, s1_13]), SMask.empty, (SMask.node [s1_13, SMask.empty, (SMask.node [s1_1])])]), s1_12]), SMask.empty, (SMask.node [(SMask.node [(SMask.node [SMask.empty, s1_14]), (SMask.node [s1_14])])])])])])

def k4N11_3_m2 : SMask :=
  let s2_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s2_1 := (SMask.node [SMask.empty, s2_0])
  let s2_2 := (SMask.node [s2_0, s2_0])
  let s2_3 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.leaf])
  let s2_4 := (SMask.node [s2_0, s2_0, s2_3])
  let s2_5 := (SMask.node [s2_2, s2_4])
  let s2_6 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf])
  let s2_7 := (SMask.node [s2_0, s2_6, s2_3])
  let s2_8 := (SMask.node [s2_4, s2_7])
  let s2_9 := (SMask.node [s2_5, s2_8])
  let s2_10 := (SMask.node [s2_7])
  let s2_11 := (SMask.node [s2_8, s2_10])
  let s2_12 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.leaf])
  let s2_13 := (SMask.node [SMask.empty, s2_3])
  let s2_14 := (SMask.node [s2_12])
  let s2_15 := (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, s2_12])]), (SMask.node [s2_13, s2_14])])
  let s2_16 := (SMask.node [(SMask.node [SMask.empty, s2_14])])
  let s2_17 := (SMask.node [s2_15, s2_16])
  let s2_18 := (SMask.node [(SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf]), s2_12])
  let s2_19 := (SMask.node [s2_13, s2_14, s2_18])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [s2_1, s2_2]), s2_5]), s2_9]), (SMask.node [s2_9, (SMask.node [(SMask.node [s2_2, s2_7]), (SMask.node [(SMask.node [s2_0, s2_6])])])])]), (SMask.node [(SMask.node [s2_9, s2_11, s2_15]), (SMask.node [s2_11]), s2_17])]), (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [s2_1, s2_4]), s2_8]), s2_11, s2_15]), (SMask.node [(SMask.node [s2_8, s2_10, s2_19]), SMask.empty, (SMask.node [s2_19, SMask.empty, (SMask.node [s2_18])])]), s2_17]), SMask.empty, (SMask.node [(SMask.node [SMask.empty, s2_16])])])])])

def k4N11_3_m3 : SMask :=
  let s3_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s3_1 := (SMask.node [SMask.empty, s3_0])
  let s3_2 := (SMask.node [s3_0, s3_0])
  let s3_3 := (SMask.node [s3_1, s3_2])
  let s3_4 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf])
  let s3_5 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.leaf])
  let s3_6 := (SMask.node [s3_0, s3_4, s3_5])
  let s3_7 := (SMask.node [s3_1, s3_6])
  let s3_8 := (SMask.node [s3_4])
  let s3_9 := (SMask.node [s3_0])
  let s3_10 := (SMask.node [s3_0, s3_0, s3_5])
  let s3_11 := (SMask.node [s3_2, s3_10])
  let s3_12 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.leaf])
  let s3_13 := (SMask.node [s3_0, SMask.empty, s3_12])
  let s3_14 := (SMask.node [s3_10, s3_13])
  let s3_15 := (SMask.node [(SMask.node [(SMask.node [s3_1, s3_10]), s3_14]), (SMask.node [(SMask.node [s3_1, s3_13])])])
  let s3_16 := (SMask.node [SMask.empty, (SMask.node [SMask.empty, s3_12])])
  let s3_17 := (SMask.node [SMask.empty, (SMask.node [s3_16])])
  let s3_18 := (SMask.node [s3_7, (SMask.node [s3_10, s3_9])])
  let s3_19 := (SMask.node [s3_14])
  let s3_20 := (SMask.node [s3_17])
  let s3_21 := (SMask.node [s3_12])
  let s3_22 := (SMask.node [s3_16, SMask.empty, (SMask.node [(SMask.node [SMask.empty, s3_5]), s3_21])])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [s3_3, (SMask.node [s3_1])])]), (SMask.node [(SMask.node [s3_3, (SMask.node [s3_2, s3_6])]), (SMask.node [s3_7, (SMask.node [(SMask.node [SMask.empty, s3_4])])])])]), (SMask.node [(SMask.node [(SMask.node [s3_3, (SMask.node [s3_2, s3_2])]), (SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.leaf, SMask.leaf]), s3_0]), s3_2]), (SMask.node [(SMask.node [(SMask.node [SMask.leaf]), s3_0]), s3_8])])]), (SMask.node [(SMask.node [s3_3, (SMask.node [s3_2, s3_9])]), (SMask.node [(SMask.node [s3_1, s3_9])])])])]), (SMask.node [(SMask.node [(SMask.node [(SMask.node [s3_3, s3_11]), (SMask.node [s3_11, s3_14])]), s3_15, s3_17]), (SMask.node [(SMask.node [s3_18, s3_19])]), s3_20])]), (SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [s3_3, (SMask.node [s3_1, s3_8])])]), s3_15, s3_17]), (SMask.node [(SMask.node [s3_18, s3_19, s3_22]), SMask.empty, (SMask.node [s3_22, SMask.empty, (SMask.node [(SMask.node [SMask.empty, s3_21])])])]), s3_20])])])])

def k4N11_3_m4 : SMask :=
  let s4_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s4_1 := (SMask.node [SMask.empty, s4_0])
  let s4_2 := (SMask.node [s4_0, s4_0])
  let s4_3 := (SMask.node [s4_1, s4_2])
  let s4_4 := (SMask.node [s4_1])
  let s4_5 := (SMask.node [SMask.empty, (SMask.node [s4_3, s4_4])])
  let s4_6 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf])
  let s4_7 := (SMask.node [s4_1, (SMask.node [s4_0, s4_6])])
  let s4_8 := (SMask.node [SMask.empty, s4_6])
  let s4_9 := (SMask.node [s4_8])
  let s4_10 := (SMask.node [s4_7, s4_9])
  let s4_11 := (SMask.node [SMask.empty, s4_10])
  let s4_12 := (SMask.node [s4_0, s4_6, (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.leaf])])
  let s4_13 := (SMask.node [s4_1, s4_12])
  let s4_14 := (SMask.node [SMask.empty, s4_8])
  let s4_15 := (SMask.node [(SMask.node [s4_14, s4_9])])
  let s4_16 := (SMask.node [(SMask.node [s4_13, (SMask.node [s4_12])])])
  let s4_17 := (SMask.node [SMask.empty, SMask.empty, (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.leaf])])])])])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [(SMask.node [s4_5, (SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [(SMask.node [SMask.leaf, SMask.leaf]), s4_0])]), s4_4]), (SMask.node [(SMask.node [SMask.empty, (SMask.node [(SMask.node [SMask.leaf]), s4_6])])])])]), (SMask.node [s4_11])])]), (SMask.node [(SMask.node [(SMask.node [s4_5, (SMask.node [(SMask.node [s4_3, (SMask.node [s4_2, s4_12])]), (SMask.node [s4_13, s4_9])])]), (SMask.node [(SMask.node [(SMask.node [SMask.empty, s4_7]), s4_10]), s4_15])]), (SMask.node [(SMask.node [s4_11, s4_16])])])]), (SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, (SMask.node [s4_14])])]), (SMask.node [s4_11, s4_15])]), (SMask.node [(SMask.node [s4_11, s4_16, s4_17]), SMask.empty, (SMask.node [s4_17])])])])])])

def k4N11Out_3 : List (List Tableau) :=
[
  [[[1, 2, 3, 5, 7, 9, 11], [4, 6, 8, 10]], [[1, 2, 3, 5, 6, 9, 11], [4, 7, 8, 10]]],
  [[[1, 3, 5, 7, 8, 9, 11], [2, 4, 6, 10]], [[1, 2, 5, 7, 8, 9, 11], [3, 4, 6, 10]]],
  [[[1, 3, 5, 7, 8, 10, 11], [2, 4, 6, 9]], [[1, 2, 5, 7, 8, 10, 11], [3, 4, 6, 9]]],
  [[[1, 2, 4, 5, 8, 10], [3, 6, 7, 9, 11]], [[1, 2, 4, 5, 7, 10], [3, 6, 8, 9, 11]], [[1, 2, 4, 5, 7, 9], [3, 6, 8, 10, 11]]],
  [[[1, 2, 4, 6, 7, 10], [3, 5, 8, 9, 11]], [[1, 2, 4, 6, 7, 9], [3, 5, 8, 10, 11]]],
  [[[1, 3, 5, 6, 8, 9, 11], [2, 4, 7, 10]], [[1, 2, 5, 6, 8, 9, 11], [3, 4, 7, 10]]],
  [[[1, 3, 5, 7, 8, 9], [2, 4, 6, 10, 11]], [[1, 2, 5, 7, 8, 9], [3, 4, 6, 10, 11]]],
  [[[1, 3, 5, 7, 8, 10], [2, 4, 6, 9, 11]], [[1, 2, 5, 7, 8, 10], [3, 4, 6, 9, 11]]],
  [[[1, 3, 5, 7, 9, 10], [2, 4, 6, 8, 11]], [[1, 2, 5, 7, 9, 10], [3, 4, 6, 8, 11]]],
  [[[1, 3, 5, 7, 8, 11], [2, 4, 6, 9, 10]], [[1, 2, 5, 7, 8, 11], [3, 4, 6, 9, 10]]],
  [[[1, 3, 5, 6, 9, 11], [2, 4, 7, 8, 10]], [[1, 2, 5, 6, 9, 11], [3, 4, 7, 8, 10]]],
  [[[1, 3, 5, 7, 9, 11], [2, 4, 6, 8, 10]], [[1, 3, 4, 7, 9, 11], [2, 5, 6, 8, 10]], [[1, 2, 5, 7, 9, 11], [3, 4, 6, 8, 10]], [[1, 2, 4, 7, 9, 11], [3, 5, 6, 8, 10]]],
  [[[1, 3, 5, 7, 8, 10], [2, 4, 6, 9], [11]], [[1, 2, 5, 7, 8, 10], [3, 4, 6, 9], [11]]],
  [[[1, 3, 5, 7, 8, 11], [2, 4, 6, 9], [10]], [[1, 2, 5, 7, 8, 11], [3, 4, 6, 9], [10]]]
]

theorem k4N11_3_check :
    checkMaskedSYTRefine 7 k4N11_3_m0 [k4N11_3_m4, k4N11_3_m3, k4N11_3_m2, k4N11_3_m1] ((k4N11Cand.drop 223).take 45) k4N11Out_3 = true := by
  decide +kernel

theorem k4N11_3_refines :
    ClassRefines 4 11 ((k4N11Cand.drop 223).take 45) k4N11Out_3 :=
  classRefines_of_checkMaskedSYT 7 k4N11_3_m0 k4N11_3_m4 [k4N11_3_m3, k4N11_3_m2, k4N11_3_m1] k4N11_3_check

end SytHookConjectureRefutation.MaxLean
