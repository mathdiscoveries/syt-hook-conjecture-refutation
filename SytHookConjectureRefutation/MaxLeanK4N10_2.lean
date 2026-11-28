/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache-2.0 license.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.MaxLeanK4Data
public import SytHookConjectureRefutation.MaxLeanSYTWord
import SytHookConjectureRefutation.MaxLeanK4N10_1 -- build-order serialization to cap CI peak RSS

@[expose] public section

namespace SytHookConjectureRefutation.MaxLean

open SytHookConjectureRefutation

def k4N10_2_m0 : SMask :=
  let s0_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s0_1 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s0_2 := (SMask.node [s0_0, s0_0, s0_1])
  let s0_3 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.leaf])
  let s0_4 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s0_5 := (SMask.node [s0_1, s0_3, SMask.empty, s0_4])
  let s0_6 := (SMask.node [s0_2, (SMask.node [s0_0, SMask.empty, s0_3]), s0_5])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, s0_0]), s0_2]), s0_6]), (SMask.node [s0_6, SMask.empty, (SMask.node [s0_5, SMask.empty, SMask.empty, (SMask.node [s0_4])])])])])

def k4N10_2_m1 : SMask :=
  let s1_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s1_1 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s1_2 := (SMask.node [SMask.empty, s1_0, s1_1])
  let s1_3 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.leaf])
  let s1_4 := (SMask.node [s1_0, (SMask.node [SMask.leaf, SMask.empty, SMask.leaf]), s1_3])
  let s1_5 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s1_6 := (SMask.node [s1_1, s1_3, SMask.empty, s1_5])
  let s1_7 := (SMask.node [s1_2, s1_4, s1_6])
  let s1_8 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.empty, SMask.leaf])
  let s1_9 := (SMask.node [s1_3, SMask.empty, (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.leaf]), s1_8])
  let s1_10 := (SMask.node [s1_5, s1_8])
  let s1_11 := (SMask.node [s1_6, s1_9, SMask.empty, s1_10])
  let s1_12 := (SMask.node [s1_7, (SMask.node [s1_4, SMask.empty, s1_9]), s1_11])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, s1_2]), s1_7]), s1_12]), (SMask.node [s1_12, SMask.empty, (SMask.node [s1_11, SMask.empty, SMask.empty, (SMask.node [s1_10])])])])])

def k4N10_2_m2 : SMask :=
  let s2_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s2_1 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s2_2 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.leaf])
  let s2_3 := (SMask.node [SMask.empty, s2_1, s2_2])
  let s2_4 := (SMask.node [SMask.empty, s2_3, (SMask.node [SMask.empty, s2_2])])
  let s2_5 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.leaf])
  let s2_6 := (SMask.node [s2_1, SMask.empty, s2_5])
  let s2_7 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s2_8 := (SMask.node [s2_2, s2_5, s2_0, s2_7])
  let s2_9 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s2_10 := (SMask.node [s2_9, s2_7])
  let s2_11 := (SMask.node [(SMask.node [SMask.empty, s2_2, SMask.empty, s2_9]), s2_8, SMask.empty, s2_10])
  let s2_12 := (SMask.node [s2_4, (SMask.node [s2_3, s2_6, s2_8]), s2_11])
  let s2_13 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.leaf, SMask.leaf])
  let s2_14 := (SMask.node [s2_0, SMask.empty, SMask.empty, s2_13])
  let s2_15 := (SMask.node [s2_7, SMask.empty, s2_13])
  let s2_16 := (SMask.node [s2_8, SMask.empty, s2_14, s2_15])
  let s2_17 := (SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.leaf]), s2_1]), s2_6, s2_8]), SMask.empty, s2_16])
  let s2_18 := (SMask.node [s2_10, s2_15])
  let s2_19 := (SMask.node [s2_11, s2_16, SMask.empty, s2_18])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s2_0]), (SMask.node [SMask.empty, s2_0])])]), s2_12]), (SMask.node [s2_12, s2_17, s2_19])]), (SMask.node [(SMask.node [(SMask.node [s2_4, (SMask.node [(SMask.node [SMask.empty, s2_1, s2_1]), (SMask.node [SMask.empty, SMask.empty, s2_5]), s2_8]), s2_11]), s2_17, s2_19]), SMask.empty, (SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, s2_2, SMask.empty, (SMask.node [SMask.empty, SMask.leaf])]), s2_8, SMask.empty, s2_10]), (SMask.node [(SMask.node [(SMask.node [SMask.empty, SMask.leaf, SMask.leaf]), s2_5, s2_0, s2_7]), SMask.empty, s2_14, s2_15]), SMask.empty, s2_18]), SMask.empty, SMask.empty, (SMask.node [(SMask.node [(SMask.node [SMask.empty, s2_7]), s2_15])])])])])])

def k4N10_2_m3 : SMask :=
  let s3_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s3_1 := (SMask.node [SMask.empty, SMask.empty, s3_0])
  let s3_2 := (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s3_1]), (SMask.node [SMask.empty, s3_1])])
  let s3_3 := (SMask.node [SMask.empty, SMask.empty, SMask.leaf])
  let s3_4 := (SMask.node [SMask.empty, SMask.leaf])
  let s3_5 := (SMask.node [SMask.empty, s3_3, s3_4])
  let s3_6 := (SMask.node [SMask.empty, SMask.empty, s3_5])
  let s3_7 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.leaf])
  let s3_8 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.leaf])
  let s3_9 := (SMask.node [SMask.empty, SMask.empty, (SMask.node [s3_7, SMask.empty, s3_8])])
  let s3_10 := (SMask.node [SMask.empty, SMask.leaf, SMask.leaf])
  let s3_11 := (SMask.node [SMask.empty, s3_3, s3_4, s3_10])
  let s3_12 := (SMask.node [SMask.empty, SMask.empty, s3_8])
  let s3_13 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf, SMask.leaf])
  let s3_14 := (SMask.node [s3_0, s3_8, SMask.empty, s3_13])
  let s3_15 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s3_16 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.empty, SMask.leaf])
  let s3_17 := (SMask.node [s3_15, s3_16, s3_13])
  let s3_18 := (SMask.node [SMask.empty, s3_15])
  let s3_19 := (SMask.node [SMask.empty, (SMask.node [SMask.empty, s3_7, s3_0, s3_15]), SMask.empty, s3_18])
  let s3_20 := (SMask.node [SMask.empty, s3_7, s3_4, s3_10])
  let s3_21 := (SMask.node [SMask.empty, SMask.empty, s3_13])
  let s3_22 := (SMask.node [s3_7, SMask.empty, s3_8, s3_16])
  let s3_23 := (SMask.node [s3_18, s3_17])
  let s3_24 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s3_25 := (SMask.node [SMask.empty, s3_3, s3_4, s3_24])
  let s3_26 := (SMask.node [s3_6, (SMask.node [SMask.empty, SMask.empty, s3_22]), (SMask.node [s3_25, s3_22, s3_14, s3_17])])
  let s3_27 := (SMask.node [s3_3, SMask.empty, s3_8, s3_16])
  let s3_28 := (SMask.node [s3_13, SMask.empty, SMask.empty, (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])])
  let s3_29 := (SMask.node [s3_14, SMask.empty, SMask.empty, s3_28])
  let s3_30 := (SMask.node [s3_17, SMask.empty, s3_28])
  let s3_31 := (SMask.node [SMask.empty, s3_8, SMask.empty, s3_13])
  let s3_32 := (SMask.node [s3_31, SMask.empty, SMask.empty, s3_28])
  let s3_33 := (SMask.node [SMask.empty, s3_16, s3_13])
  let s3_34 := (SMask.node [s3_33, SMask.empty, s3_28])
  let s3_35 := (SMask.node [SMask.empty, SMask.empty, s3_8, s3_16])
  let s3_36 := (SMask.node [SMask.empty, s3_7])
  let s3_37 := (SMask.node [(SMask.node [SMask.empty, s3_33]), s3_34])
  let s3_38 := (SMask.node [s3_10, s3_16, s3_13])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [s3_2, (SMask.node [s3_6, s3_9, (SMask.node [s3_11, s3_12, s3_14, s3_17])]), (SMask.node [s3_19, (SMask.node [s3_20, s3_12, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_13]), (SMask.node [s3_15, s3_3, s3_13])]), SMask.empty, (SMask.node [(SMask.node [SMask.empty, s3_4]), s3_21])])])]), (SMask.node [(SMask.node [s3_2, (SMask.node [s3_6, s3_9, (SMask.node [(SMask.node [SMask.empty, s3_3, s3_0, s3_10]), s3_22, s3_14, s3_17])]), (SMask.node [s3_19, (SMask.node [(SMask.node [SMask.empty, s3_7, s3_0]), s3_22, s3_14, s3_17]), SMask.empty, s3_23])]), (SMask.node [s3_26, SMask.empty, (SMask.node [(SMask.node [s3_25, s3_27, s3_14, s3_17]), SMask.empty, s3_29, s3_30])]), (SMask.node [(SMask.node [s3_19, (SMask.node [(SMask.node [SMask.empty, s3_7, s3_0, s3_24]), s3_12, s3_14, s3_17]), SMask.empty, s3_23]), (SMask.node [(SMask.node [s3_5, (SMask.node [s3_3]), (SMask.node [s3_4, s3_8, SMask.empty, s3_13]), s3_17]), SMask.empty, s3_32, s3_30]), SMask.empty, (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, s3_16])]), s3_34])])])]), (SMask.node [(SMask.node [(SMask.node [s3_2, (SMask.node [s3_6, (SMask.node [SMask.empty, SMask.empty, s3_35]), (SMask.node [s3_11, s3_35, s3_31, s3_17])]), (SMask.node [s3_19, (SMask.node [s3_36, s3_35, s3_31, s3_17]), SMask.empty, s3_23])]), (SMask.node [s3_26, SMask.empty, (SMask.node [(SMask.node [(SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.leaf])]), s3_35, (SMask.node [(SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.leaf]), s3_8, SMask.empty, s3_13]), s3_17]), SMask.empty, s3_29, s3_30])]), (SMask.node [(SMask.node [s3_19, (SMask.node [(SMask.node [SMask.empty, s3_7, SMask.empty, (SMask.node [SMask.leaf])]), s3_35, s3_31, s3_33]), SMask.empty, s3_23]), (SMask.node [(SMask.node [SMask.empty, s3_35, s3_31, s3_17]), SMask.empty, s3_32, s3_30]), SMask.empty, s3_37])]), SMask.empty, (SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, s3_36, SMask.empty, (SMask.node [SMask.empty, s3_3])]), (SMask.node [s3_20, s3_35, SMask.empty, s3_38]), SMask.empty, s3_23]), (SMask.node [(SMask.node [s3_5, s3_27, (SMask.node [s3_4, s3_8]), s3_38]), SMask.empty, (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.leaf, SMask.leaf]), SMask.empty, s3_13]), SMask.empty, SMask.empty, s3_28]), (SMask.node [(SMask.node [s3_3, s3_16, s3_13]), SMask.empty, s3_28])]), SMask.empty, s3_37]), SMask.empty, SMask.empty, (SMask.node [(SMask.node [SMask.empty, (SMask.node [s3_21, SMask.empty, (SMask.node [s3_13])])])])])])])])

def k4N10_2_m4 : SMask :=
  let s4_0 := (SMask.node [SMask.empty, SMask.empty, SMask.leaf])
  let s4_1 := (SMask.node [SMask.empty, SMask.leaf])
  let s4_2 := (SMask.node [SMask.empty, s4_0, s4_1])
  let s4_3 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_2])
  let s4_4 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s4_5 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_4])
  let s4_6 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_5])
  let s4_7 := (SMask.node [SMask.empty, SMask.empty, s4_5])
  let s4_8 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf, SMask.leaf])
  let s4_9 := (SMask.node [SMask.empty, SMask.empty, s4_8])
  let s4_10 := (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_9]), SMask.empty, (SMask.node [SMask.empty, s4_9])])
  let s4_11 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, s4_0])])
  let s4_12 := (SMask.node [SMask.empty, SMask.empty, s4_1])
  let s4_13 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s4_14 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [s4_13])])
  let s4_15 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.leaf, SMask.leaf])
  let s4_16 := (SMask.node [s4_8, s4_15, SMask.empty, s4_4])
  let s4_17 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_16])
  let s4_18 := (SMask.node [SMask.empty, s4_13])
  let s4_19 := (SMask.node [SMask.empty, s4_18])
  let s4_20 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [s4_13, SMask.empty, s4_15])])
  let s4_21 := (SMask.node [s4_0])
  let s4_22 := (SMask.node [s4_1, SMask.empty, SMask.empty, s4_4])
  let s4_23 := (SMask.node [SMask.empty, SMask.empty, s4_15])
  let s4_24 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_23])
  let s4_25 := (SMask.node [(SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.leaf])]), SMask.empty, SMask.empty, s4_5])
  let s4_26 := (SMask.node [s4_0, SMask.empty, s4_15])
  let s4_27 := (SMask.node [s4_2, s4_26, s4_22])
  let s4_28 := (SMask.node [s4_4])
  let s4_29 := (SMask.node [s4_17, SMask.empty, SMask.empty, (SMask.node [s4_16, SMask.empty, SMask.empty, s4_28])])
  let s4_30 := (SMask.node [s4_5, SMask.empty, SMask.empty, s4_28])
  let s4_31 := (SMask.node [SMask.empty, SMask.empty, s4_30])
  let s4_32 := (SMask.node [SMask.empty, s4_15, SMask.empty, s4_4])
  let s4_33 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_32])
  let s4_34 := (SMask.node [s4_33, SMask.empty, SMask.empty, (SMask.node [s4_32, SMask.empty, SMask.empty, s4_28])])
  let s4_35 := (SMask.node [SMask.empty, s4_15])
  let s4_36 := (SMask.node [(SMask.node [SMask.empty, SMask.empty, s4_35]), SMask.empty, s4_30])
  let s4_37 := (SMask.node [SMask.empty, s4_23, s4_5])
  let s4_38 := (SMask.node [SMask.empty, s4_24, s4_6, (SMask.node [SMask.empty, s4_23, s4_32])])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [s4_3, SMask.empty, s4_6, s4_7])]), (SMask.node [s4_10, (SMask.node [s4_11, SMask.empty, s4_6, (SMask.node [s4_12, SMask.empty, s4_5])])])])]), (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [s4_3, s4_14, s4_6, s4_7])]), (SMask.node [s4_10, (SMask.node [SMask.empty, s4_14, s4_17, (SMask.node [SMask.empty, SMask.empty, s4_16])]), SMask.empty, (SMask.node [s4_19, (SMask.node [s4_18, SMask.empty, s4_5])])])]), (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s4_14]), (SMask.node [s4_3, s4_20, s4_17, (SMask.node [s4_2, s4_21, s4_22])])]), SMask.empty, (SMask.node [(SMask.node [s4_3, s4_24, s4_25, s4_27]), SMask.empty, s4_29, s4_31])]), (SMask.node [(SMask.node [s4_10, (SMask.node [s4_11, SMask.empty, s4_33, (SMask.node [s4_9, s4_23, s4_16])]), SMask.empty, (SMask.node [s4_19, (SMask.node [(SMask.node [SMask.empty, s4_13, s4_8]), s4_23, s4_16])])]), (SMask.node [(SMask.node [SMask.empty, SMask.empty, s4_6, (SMask.node [s4_2, s4_21, (SMask.node [s4_1, s4_15, SMask.empty, s4_4])])]), SMask.empty, s4_34, s4_36])])])]), (SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s4_24]), (SMask.node [s4_3, s4_24, s4_6, s4_37])]), (SMask.node [s4_10, (SMask.node [SMask.empty, s4_24, s4_6, s4_37]), SMask.empty, (SMask.node [s4_19, (SMask.node [s4_18, s4_23, s4_5])])])]), (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s4_20]), (SMask.node [s4_3, s4_20, s4_17, s4_27])]), SMask.empty, (SMask.node [(SMask.node [SMask.empty, s4_24, s4_25, s4_37]), SMask.empty, s4_29, s4_31])]), (SMask.node [(SMask.node [s4_10, s4_38, SMask.empty, (SMask.node [s4_19, (SMask.node [s4_18, s4_23, s4_32])])]), (SMask.node [s4_38, SMask.empty, s4_34, s4_36]), SMask.empty, (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, s4_23, s4_35])]), s4_31])])]), SMask.empty, (SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [s4_11, s4_24, SMask.empty, (SMask.node [s4_12, s4_23])]), SMask.empty, (SMask.node [s4_19, (SMask.node [s4_18, s4_23])])]), (SMask.node [(SMask.node [SMask.empty, s4_24, SMask.empty, (SMask.node [s4_2, s4_26, (SMask.node [s4_1, s4_15])])]), SMask.empty, (SMask.node [(SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.leaf, SMask.leaf]), SMask.empty, s4_1])])]), s4_36]), SMask.empty, (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, s4_23])])])])])])])])

def k4N10Out_2 : List (List Tableau) :=
[
  [[[1, 2, 6], [3, 4, 7], [5, 9], [8, 10]], [[1, 2, 5], [3, 4, 7], [6, 9], [8, 10]]],
  [[[1, 3, 6], [2, 4, 7], [5, 9], [8, 10]], [[1, 3, 5], [2, 4, 7], [6, 9], [8, 10]]],
  [[[1, 3, 6], [2, 7, 9], [4, 8, 10], [5]], [[1, 3, 6], [2, 7, 8], [4, 9, 10], [5]]],
  [[[1, 3, 5], [2, 7, 9], [4, 8, 10], [6]], [[1, 3, 5], [2, 7, 8], [4, 9, 10], [6]]],
  [[[1, 3, 5], [2, 6, 9], [4, 8, 10], [7]], [[1, 3, 5], [2, 6, 8], [4, 9, 10], [7]]],
  [[[1, 3, 9], [2, 4], [5, 6], [7, 8], [10]], [[1, 2, 9], [3, 4], [5, 6], [7, 8], [10]]],
  [[[1, 3, 8], [2, 4], [5, 6], [7, 9], [10]], [[1, 2, 8], [3, 4], [5, 6], [7, 9], [10]]]
]

theorem k4N10_2_check :
    checkWordSYTRefine 6 k4N10_2_m0 [k4N10_2_m4, k4N10_2_m3, k4N10_2_m2, k4N10_2_m1] ((k4N10Cand.drop 379).take 191) k4N10Out_2 = true := by
  decide +kernel

theorem k4N10_2_refines :
    ClassRefines 4 10 ((k4N10Cand.drop 379).take 191) k4N10Out_2 :=
  classRefines_of_checkWordSYT 6 k4N10_2_m0 k4N10_2_m4 [k4N10_2_m3, k4N10_2_m2, k4N10_2_m1] k4N10_2_check

end SytHookConjectureRefutation.MaxLean
