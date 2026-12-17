/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache-2.0 license.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.MaxLeanK4Data
public import SytHookConjectureRefutation.MaxLeanSYTWord
import SytHookConjectureRefutation.MaxLeanK4N10_4 -- build-order serialization to cap CI peak RSS

@[expose] public section

namespace SytHookConjectureRefutation.MaxLean

open SytHookConjectureRefutation

def k4N10_5_m0 : SMask :=
  let s0_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s0_1 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s0_2 := (SMask.node [s0_0, s0_0, s0_1])
  let s0_3 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.leaf])
  let s0_4 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s0_5 := (SMask.node [s0_1, s0_3, SMask.empty, s0_4])
  let s0_6 := (SMask.node [s0_2, (SMask.node [s0_0, SMask.empty, s0_3]), s0_5])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.leaf, SMask.leaf]), s0_0]), s0_2]), s0_6]), (SMask.node [s0_6, SMask.empty, (SMask.node [s0_5, SMask.empty, SMask.empty, (SMask.node [s0_4])])])])])

def k4N10_5_m1 : SMask :=
  let s1_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s1_1 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s1_2 := (SMask.node [s1_0, s1_0, s1_1])
  let s1_3 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.leaf])
  let s1_4 := (SMask.node [s1_0, (SMask.node [SMask.leaf, SMask.empty, SMask.leaf]), s1_3])
  let s1_5 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s1_6 := (SMask.node [s1_1, s1_3, SMask.empty, s1_5])
  let s1_7 := (SMask.node [s1_2, s1_4, s1_6])
  let s1_8 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s1_9 := (SMask.node [s1_3, SMask.empty, s1_8])
  let s1_10 := (SMask.node [s1_4, SMask.empty, s1_9])
  let s1_11 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.empty, SMask.leaf])
  let s1_12 := (SMask.node [s1_5, s1_11])
  let s1_13 := (SMask.node [s1_6, (SMask.node [s1_3, SMask.empty, s1_8, s1_11]), SMask.empty, s1_12])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.leaf, SMask.leaf]), s1_0]), s1_2]), s1_7]), (SMask.node [s1_7, s1_10, (SMask.node [s1_6, s1_9, SMask.empty, s1_12])])]), (SMask.node [(SMask.node [s1_7, s1_10, s1_13]), SMask.empty, (SMask.node [s1_13, SMask.empty, SMask.empty, (SMask.node [s1_12])])])])])

def k4N10_5_m2 : SMask :=
  let s2_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s2_1 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s2_2 := (SMask.node [s2_0, s2_0, s2_1])
  let s2_3 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.leaf])
  let s2_4 := (SMask.node [s2_0, s2_0, s2_3])
  let s2_5 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s2_6 := (SMask.node [s2_1, s2_3, SMask.empty, s2_5])
  let s2_7 := (SMask.node [s2_2, s2_4, s2_6])
  let s2_8 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.leaf])
  let s2_9 := (SMask.node [s2_0, SMask.empty, s2_8])
  let s2_10 := (SMask.node [s2_3, s2_8, s2_1])
  let s2_11 := (SMask.node [s2_6, s2_10, SMask.empty, (SMask.node [s2_5])])
  let s2_12 := (SMask.node [s2_4, s2_9, s2_10])
  let s2_13 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s2_14 := (SMask.node [s2_5, s2_13])
  let s2_15 := (SMask.node [s2_6, s2_10, SMask.empty, s2_14])
  let s2_16 := (SMask.node [s2_1])
  let s2_17 := (SMask.node [s2_10, SMask.empty, s2_16])
  let s2_18 := (SMask.node [s2_12, SMask.empty, s2_17])
  let s2_19 := (SMask.node [s2_3, s2_8, s2_1, s2_13])
  let s2_20 := (SMask.node [s2_13])
  let s2_21 := (SMask.node [s2_19, SMask.empty, s2_16, s2_20])
  let s2_22 := (SMask.node [s2_14, s2_20])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.leaf, SMask.leaf]), s2_0]), s2_2]), (SMask.node [s2_2, s2_2, (SMask.node [s2_1, s2_3])])]), (SMask.node [s2_7, (SMask.node [s2_4, s2_9, (SMask.node [s2_3, s2_8])]), s2_11])]), (SMask.node [(SMask.node [s2_7, s2_12, s2_15]), s2_18, (SMask.node [s2_15, s2_17, SMask.empty, (SMask.node [s2_14])])])]), (SMask.node [(SMask.node [(SMask.node [s2_7, s2_12, s2_11]), s2_18, (SMask.node [(SMask.node [s2_6, s2_19, SMask.empty, s2_14]), s2_21, SMask.empty, s2_22])]), SMask.empty, (SMask.node [(SMask.node [(SMask.node [s2_6, (SMask.node [s2_3, s2_8, SMask.empty, s2_13]), SMask.empty, s2_14]), s2_21, SMask.empty, s2_22]), SMask.empty, SMask.empty, (SMask.node [(SMask.node [(SMask.node [SMask.empty, s2_13]), s2_20])])])])])])

def k4N10_5_m3 : SMask :=
  let s3_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s3_1 := (SMask.node [s3_0, s3_0])
  let s3_2 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s3_3 := (SMask.node [s3_0, s3_0, s3_2])
  let s3_4 := (SMask.node [s3_2])
  let s3_5 := (SMask.node [s3_3, s3_1, s3_4])
  let s3_6 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf])
  let s3_7 := (SMask.node [s3_0, s3_6])
  let s3_8 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.leaf])
  let s3_9 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s3_10 := (SMask.node [s3_2, s3_8, SMask.empty, s3_9])
  let s3_11 := (SMask.node [s3_3, s3_1, s3_10])
  let s3_12 := (SMask.node [s3_3, s3_7, (SMask.node [s3_2, s3_8])])
  let s3_13 := (SMask.node [s3_9])
  let s3_14 := (SMask.node [s3_8])
  let s3_15 := (SMask.node [(SMask.node [s3_0, s3_6, s3_8]), SMask.empty, s3_14])
  let s3_16 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.leaf])
  let s3_17 := (SMask.node [s3_2, s3_16])
  let s3_18 := (SMask.node [s3_0, s3_0, s3_8])
  let s3_19 := (SMask.node [s3_18, s3_7, (SMask.node [s3_8, s3_8])])
  let s3_20 := (SMask.node [s3_8, s3_8, s3_2])
  let s3_21 := (SMask.node [s3_8, SMask.empty, s3_16])
  let s3_22 := (SMask.node [s3_20, s3_21, s3_4])
  let s3_23 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s3_24 := (SMask.node [s3_9, s3_23])
  let s3_25 := (SMask.node [s3_24])
  let s3_26 := (SMask.node [SMask.empty, SMask.empty, s3_2])
  let s3_27 := (SMask.node [s3_26, s3_21, s3_4])
  let s3_28 := (SMask.node [SMask.empty, s3_8, s3_2])
  let s3_29 := (SMask.node [SMask.empty, SMask.leaf])
  let s3_30 := (SMask.node [s3_17])
  let s3_31 := (SMask.node [s3_23])
  let s3_32 := (SMask.node [s3_24, s3_31])
  let s3_33 := (SMask.node [(SMask.node [(SMask.node [SMask.empty, s3_23]), s3_31])])
  let s3_34 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_23])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.leaf, SMask.leaf]), s3_0]), s3_1]), s3_5]), (SMask.node [s3_5, (SMask.node [s3_3, s3_7, s3_4]), (SMask.node [s3_4])])]), (SMask.node [(SMask.node [s3_11, s3_12, (SMask.node [s3_10, SMask.empty, SMask.empty, s3_13])]), (SMask.node [s3_12, s3_15]), (SMask.node [(SMask.node [(SMask.node [s3_2, s3_2, SMask.empty, s3_9]), s3_17, SMask.empty, s3_13]), (SMask.node [(SMask.node [SMask.empty, s3_16, s3_2]), SMask.empty, s3_4])])])]), (SMask.node [(SMask.node [(SMask.node [s3_11, (SMask.node [s3_18, s3_7, s3_14]), (SMask.node [s3_10, (SMask.node [s3_8, SMask.empty, s3_2]), SMask.empty, s3_13])]), (SMask.node [s3_19, s3_15, s3_22]), (SMask.node [(SMask.node [s3_10, s3_20, SMask.empty, s3_24]), s3_22, SMask.empty, s3_25])]), (SMask.node [(SMask.node [(SMask.node [s3_1, s3_7]), s3_15, s3_27]), SMask.empty, (SMask.node [s3_27])]), (SMask.node [(SMask.node [(SMask.node [(SMask.node [s3_2, SMask.empty, SMask.empty, s3_9]), SMask.empty, SMask.empty, s3_24]), (SMask.node [s3_28, s3_14, s3_4]), SMask.empty, s3_25]), (SMask.node [(SMask.node [s3_26, SMask.empty, s3_4])])])])]), (SMask.node [(SMask.node [(SMask.node [(SMask.node [s3_5, s3_19, (SMask.node [s3_10, s3_14, SMask.empty, s3_13])]), (SMask.node [s3_19, s3_15, (SMask.node [s3_28, s3_21, s3_4])]), (SMask.node [(SMask.node [s3_10, s3_20, SMask.empty, s3_13]), (SMask.node [s3_28, SMask.empty, s3_17]), SMask.empty, (SMask.node [s3_13])])]), (SMask.node [(SMask.node [(SMask.node [(SMask.node [s3_0, s3_0, s3_29]), s3_7, (SMask.node [s3_29, s3_8])]), s3_15, (SMask.node [(SMask.node [(SMask.node [SMask.empty, SMask.leaf, SMask.leaf]), s3_8, s3_2]), s3_21, s3_17])]), SMask.empty, (SMask.node [(SMask.node [s3_28, s3_21, s3_17]), SMask.empty, s3_30])]), (SMask.node [(SMask.node [(SMask.node [s3_10, (SMask.node [s3_8, s3_8, SMask.empty, s3_23]), SMask.empty, s3_24]), (SMask.node [(SMask.node [s3_8, s3_8, s3_2, s3_23]), s3_14, s3_17, s3_31]), SMask.empty, s3_32]), (SMask.node [(SMask.node [(SMask.node [SMask.empty, SMask.empty, s3_2, s3_23]), SMask.empty, s3_17, s3_31]), SMask.empty, s3_30]), SMask.empty, s3_33])]), SMask.empty, (SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_13]), (SMask.node [s3_34, s3_14, SMask.empty, s3_31]), SMask.empty, s3_32]), (SMask.node [(SMask.node [s3_34, s3_14, s3_17, s3_31]), SMask.empty, s3_30]), SMask.empty, s3_33])])])])])

def k4N10_5_m4 : SMask :=
  let s4_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s4_1 := (SMask.node [s4_0])
  let s4_2 := (SMask.node [s4_0, s4_0])
  let s4_3 := (SMask.node [s4_1, s4_2])
  let s4_4 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s4_5 := (SMask.node [s4_4])
  let s4_6 := (SMask.node [s4_2, s4_2])
  let s4_7 := (SMask.node [s4_5])
  let s4_8 := (SMask.node [s4_2, s4_1])
  let s4_9 := (SMask.node [s4_6, s4_8])
  let s4_10 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s4_11 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_10])
  let s4_12 := (SMask.node [s4_10])
  let s4_13 := (SMask.node [s4_11, SMask.empty, SMask.empty, s4_12])
  let s4_14 := (SMask.node [(SMask.node [s4_4, SMask.empty, SMask.empty, s4_10]), SMask.empty, SMask.empty, s4_12])
  let s4_15 := (SMask.node [s4_14])
  let s4_16 := (SMask.node [SMask.empty, SMask.leaf])
  let s4_17 := (SMask.node [(SMask.node [SMask.empty, SMask.empty, s4_4]), SMask.empty, s4_5])
  let s4_18 := (SMask.node [SMask.empty, s4_0])
  let s4_19 := (SMask.node [(SMask.node [s4_18, s4_2]), s4_8])
  let s4_20 := (SMask.node [(SMask.node [s4_18, s4_1])])
  let s4_21 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.leaf])
  let s4_22 := (SMask.node [s4_21])
  let s4_23 := (SMask.node [(SMask.node [SMask.empty, SMask.empty, s4_21]), SMask.empty, s4_22])
  let s4_24 := (SMask.node [s4_17, s4_23])
  let s4_25 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s4_26 := (SMask.node [s4_10, s4_25])
  let s4_27 := (SMask.node [(SMask.node [SMask.empty, s4_2]), s4_8])
  let s4_28 := (SMask.node [s4_8])
  let s4_29 := (SMask.node [SMask.empty, s4_23])
  let s4_30 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_12])
  let s4_31 := (SMask.node [s4_12])
  let s4_32 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.leaf])
  let s4_33 := (SMask.node [(SMask.node [SMask.empty, s4_32, s4_21]), SMask.empty, s4_22])
  let s4_34 := (SMask.node [SMask.empty, s4_21])
  let s4_35 := (SMask.node [SMask.empty, SMask.empty, s4_34])
  let s4_36 := (SMask.node [SMask.empty, SMask.empty, SMask.leaf])
  let s4_37 := (SMask.node [s4_34, s4_22])
  let s4_38 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_25])
  let s4_39 := (SMask.node [s4_25])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [(SMask.node [s4_1]), s4_3])]), (SMask.node [(SMask.node [(SMask.node [(SMask.node [s4_0, s4_0, s4_4]), s4_2, s4_5]), s4_6, s4_7]), s4_9])]), (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, s4_0, s4_4]), s4_2, s4_5]), s4_6, s4_13]), s4_9, s4_15]), (SMask.node [(SMask.node [(SMask.node [(SMask.node [s4_16, s4_0]), s4_2]), s4_8]), (SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.leaf, SMask.leaf]), s4_0]), s4_1])])])])]), (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, s4_1]), s4_6, s4_14]), s4_9, (SMask.node [s4_14, s4_17])]), (SMask.node [s4_19, s4_20, s4_24]), (SMask.node [(SMask.node [(SMask.node [s4_11, SMask.empty, SMask.empty, s4_26]), s4_17, SMask.empty, (SMask.node [s4_26])]), s4_24])]), (SMask.node [(SMask.node [s4_27, s4_28, s4_29]), SMask.empty, (SMask.node [s4_29])]), (SMask.node [(SMask.node [(SMask.node [s4_30, SMask.empty, SMask.empty, s4_31])])])])]), (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, s4_3, s4_7]), s4_9, s4_15]), (SMask.node [s4_19, s4_20, (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, s4_32])]), s4_33])]), (SMask.node [(SMask.node [s4_13, s4_35, SMask.empty, s4_31]), (SMask.node [s4_35])])]), (SMask.node [(SMask.node [s4_27, s4_28, (SMask.node [(SMask.node [(SMask.node [SMask.empty, s4_36, s4_16]), (SMask.node [s4_36, s4_32]), (SMask.node [s4_16, s4_21])]), s4_33, (SMask.node [s4_34])])]), SMask.empty, (SMask.node [(SMask.node [SMask.empty, s4_23, s4_37])])]), (SMask.node [(SMask.node [(SMask.node [s4_30, (SMask.node [s4_38, SMask.empty, SMask.empty, s4_39]), SMask.empty, (SMask.node [s4_26, s4_39])]), (SMask.node [(SMask.node [s4_38, SMask.empty, s4_34, s4_39]), SMask.empty, s4_37]), SMask.empty, (SMask.node [(SMask.node [(SMask.node [SMask.empty, s4_25]), s4_39])])])])]), SMask.empty, (SMask.node [(SMask.node [SMask.empty, (SMask.node [(SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, s4_22])])])])])])])])

def k4N10Out_5 : List (List Tableau) :=
[
  [[[1, 2, 3, 4, 9, 10], [5, 6, 7, 8]], [[1, 2, 3, 4, 8, 9, 10], [5, 6, 7]]],
  [[[1, 2, 3, 4, 5, 10], [6, 7, 8, 9]], [[1, 2, 3, 4, 5, 9, 10], [6, 7, 8]]],
  [[[1, 2, 3, 7, 8, 9], [4, 5, 6, 10]], [[1, 2, 3, 6, 7, 8, 9], [4, 5, 10]]],
  [[[1, 2, 3, 4, 8, 9], [5, 6, 7, 10]], [[1, 2, 3, 4, 7, 8, 9], [5, 6, 10]]],
  [[[1, 2, 3, 7, 8, 10], [4, 5, 6, 9]], [[1, 2, 3, 6, 7, 8, 10], [4, 5, 9]]],
  [[[1, 2, 3, 4, 8, 10], [5, 6, 7, 9]], [[1, 2, 3, 4, 7, 8, 10], [5, 6, 9]]],
  [[[1, 2, 3, 5, 9, 10], [4, 6, 7, 8]], [[1, 2, 3, 5, 8, 9, 10], [4, 6, 7]]],
  [[[1, 2, 3, 4, 6, 10], [5, 7, 8, 9]], [[1, 2, 3, 4, 6, 9, 10], [5, 7, 8]]],
  [[[1, 2, 4, 5, 6, 8, 9, 10], [3, 7]], [[1, 2, 4, 5, 6, 7, 9, 10], [3, 8]]],
  [[[1, 2, 3, 5, 6, 10], [4, 7, 8, 9]], [[1, 2, 3, 5, 6, 9, 10], [4, 7, 8]]],
  [[[1, 2, 3, 5, 8, 9], [4, 6, 7, 10]], [[1, 2, 3, 5, 7, 8, 9], [4, 6, 10]]],
  [[[1, 2, 4, 6, 7, 9, 10], [3, 5, 8]], [[1, 2, 4, 6, 7, 8, 10], [3, 5, 9]]],
  [[[1, 2, 3, 5, 8, 10], [4, 6, 7, 9]], [[1, 2, 3, 5, 7, 8, 10], [4, 6, 9]]],
  [[[1, 2, 3, 5, 7, 9], [4, 6, 8, 10]], [[1, 2, 3, 5, 7, 8], [4, 6, 9, 10]], [[1, 2, 3, 5, 6, 9], [4, 7, 8, 10]], [[1, 2, 3, 5, 6, 8], [4, 7, 9, 10]]],
  [[[1, 3, 5, 7, 8, 9], [2, 4, 6, 10]], [[1, 2, 5, 7, 8, 9], [3, 4, 6, 10]]],
  [[[1, 3, 5, 6, 8, 9], [2, 4, 7, 10]], [[1, 2, 5, 6, 8, 9], [3, 4, 7, 10]], [[1, 2, 4, 5, 7, 8, 9], [3, 6, 10]], [[1, 2, 4, 5, 6, 8, 9], [3, 7, 10]]],
  [[[1, 3, 5, 7, 9, 10], [2, 4, 6, 8]], [[1, 2, 5, 7, 9, 10], [3, 4, 6, 8]]],
  [[[1, 3, 5, 7, 8, 10], [2, 4, 6, 9]], [[1, 2, 5, 7, 8, 10], [3, 4, 6, 9]]],
  [[[1, 3, 5, 6, 8, 10], [2, 4, 7, 9]], [[1, 2, 5, 6, 8, 10], [3, 4, 7, 9]], [[1, 2, 4, 5, 7, 9, 10], [3, 6, 8]], [[1, 2, 4, 5, 7, 8, 10], [3, 6, 9]], [[1, 2, 4, 5, 6, 8, 10], [3, 7, 9]]],
  [[[1, 2, 4, 5, 6, 9], [3, 7, 8, 10]], [[1, 2, 4, 5, 6, 8], [3, 7, 9, 10]]],
  [[[1, 3, 5, 7, 9], [2, 4, 6, 8, 10]], [[1, 3, 5, 7, 8], [2, 4, 6, 9, 10]], [[1, 3, 5, 6, 9], [2, 4, 7, 8, 10]], [[1, 3, 5, 6, 8], [2, 4, 7, 9, 10]], [[1, 3, 4, 7, 9], [2, 5, 6, 8, 10]], [[1, 3, 4, 7, 8], [2, 5, 6, 9, 10]], [[1, 3, 4, 6, 9], [2, 5, 7, 8, 10]], [[1, 3, 4, 6, 8], [2, 5, 7, 9, 10]], [[1, 3, 4, 5, 8], [2, 6, 7, 9, 10]], [[1, 2, 5, 7, 9], [3, 4, 6, 8, 10]], [[1, 2, 5, 7, 8], [3, 4, 6, 9, 10]], [[1, 2, 5, 6, 9], [3, 4, 7, 8, 10]], [[1, 2, 5, 6, 8], [3, 4, 7, 9, 10]], [[1, 2, 4, 7, 9], [3, 5, 6, 8, 10]], [[1, 2, 4, 7, 8], [3, 5, 6, 9, 10]], [[1, 2, 4, 6, 9], [3, 5, 7, 8, 10]], [[1, 2, 4, 6, 8], [3, 5, 7, 9, 10]], [[1, 2, 4, 6, 7], [3, 5, 8, 9, 10]], [[1, 2, 4, 5, 9], [3, 6, 7, 8, 10]], [[1, 2, 4, 5, 8], [3, 6, 7, 9, 10]], [[1, 2, 4, 5, 7], [3, 6, 8, 9, 10]], [[1, 2, 3, 6, 9], [4, 5, 7, 8, 10]], [[1, 2, 3, 6, 8], [4, 5, 7, 9, 10]], [[1, 2, 3, 5, 8], [4, 6, 7, 9, 10]]],
  [[[1, 3, 4, 6, 8, 10], [2, 5, 7, 9]], [[1, 3, 4, 6, 8, 9], [2, 5, 7, 10]], [[1, 2, 4, 6, 8, 10], [3, 5, 7, 9]], [[1, 2, 4, 6, 8, 9], [3, 5, 7, 10]], [[1, 2, 4, 6, 7, 10], [3, 5, 8, 9]], [[1, 2, 4, 6, 7, 9], [3, 5, 8, 10]], [[1, 2, 4, 5, 8, 10], [3, 6, 7, 9]], [[1, 2, 4, 5, 8, 9], [3, 6, 7, 10]], [[1, 2, 4, 5, 7, 10], [3, 6, 8, 9]], [[1, 2, 4, 5, 7, 9], [3, 6, 8, 10]], [[1, 2, 4, 5, 7, 8], [3, 6, 9, 10]], [[1, 2, 3, 6, 8, 10], [4, 5, 7, 9]], [[1, 2, 3, 6, 8, 9], [4, 5, 7, 10]], [[1, 2, 3, 5, 6, 8, 10], [4, 7, 9]], [[1, 2, 3, 5, 6, 8, 9], [4, 7, 10]]],
  [[[1, 2, 4, 5, 8], [3, 6, 7, 9], [10]], [[1, 2, 4, 5, 7], [3, 6, 8, 9], [10]]],
  [[[1, 3, 5, 7, 8], [2, 4, 6, 9], [10]], [[1, 2, 5, 7, 8], [3, 4, 6, 9], [10]]],
  [[[1, 3, 5, 7, 9], [2, 4, 6, 8], [10]], [[1, 2, 5, 7, 9], [3, 4, 6, 8], [10]]],
  [[[1, 3, 6, 8], [2, 4, 9, 10], [5, 7]], [[1, 3, 5, 8], [2, 4, 9, 10], [6, 7]]]
]

theorem k4N10_5_check :
    checkWordSYTRefine 6 k4N10_5_m0 [k4N10_5_m4, k4N10_5_m3, k4N10_5_m2, k4N10_5_m1] ((k4N10Cand.drop 921).take 136) k4N10Out_5 = true := by
  decide +kernel

theorem k4N10_5_refines :
    ClassRefines 4 10 ((k4N10Cand.drop 921).take 136) k4N10Out_5 :=
  classRefines_of_checkWordSYT 6 k4N10_5_m0 k4N10_5_m4 [k4N10_5_m3, k4N10_5_m2, k4N10_5_m1] k4N10_5_check

end SytHookConjectureRefutation.MaxLean
