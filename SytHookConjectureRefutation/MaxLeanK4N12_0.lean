/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache-2.0 license.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.MaxLeanK4Data
public import SytHookConjectureRefutation.MaxLeanSYTWord
import SytHookConjectureRefutation.MaxLeanK4N11_3 -- build-order serialization to cap CI peak RSS

@[expose] public section

namespace SytHookConjectureRefutation.MaxLean

open SytHookConjectureRefutation

def k4N12_0_m0 : SMask :=
  let s0_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s0_1 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s0_2 := (SMask.node [SMask.empty, SMask.empty, s0_0, s0_1])
  let s0_3 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s0_4 := (SMask.node [SMask.empty, s0_2, SMask.empty, (SMask.node [SMask.empty, s0_1, SMask.empty, SMask.empty, s0_3])])
  let s0_5 := (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s0_2]), s0_4])
  let s0_6 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s0_1])
  let s0_7 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.leaf, SMask.leaf])
  let s0_8 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s0_9 := (SMask.node [s0_1, SMask.empty, s0_7, SMask.empty, s0_8])
  let s0_10 := (SMask.node [s0_6, SMask.empty, (SMask.node [s0_0, SMask.empty, SMask.empty, s0_7]), s0_9])
  let s0_11 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s0_3])
  let s0_12 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s0_13 := (SMask.node [s0_3, s0_8, SMask.empty, SMask.empty, SMask.empty, s0_12])
  let s0_14 := (SMask.node [s0_11, s0_9, SMask.empty, SMask.empty, s0_13])
  let s0_15 := (SMask.node [s0_5, (SMask.node [SMask.empty, SMask.empty, s0_10]), (SMask.node [s0_4, s0_10, SMask.empty, s0_14])])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, s0_5]), s0_15]), (SMask.node [s0_15, SMask.empty, (SMask.node [(SMask.node [SMask.empty, (SMask.node [s0_6, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s0_7]), s0_9]), SMask.empty, s0_14]), SMask.empty, SMask.empty, (SMask.node [(SMask.node [s0_11, (SMask.node [SMask.empty, SMask.empty, s0_7, SMask.empty, s0_8]), SMask.empty, SMask.empty, s0_13]), SMask.empty, SMask.empty, SMask.empty, (SMask.node [s0_13, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [s0_12, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])])])])])])])])

def k4N12_0_m1 : SMask :=
  let s1_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s1_1 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s1_2 := (SMask.node [SMask.empty, SMask.empty, s1_0, SMask.empty, s1_1])
  let s1_3 := (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s1_0]), s1_2])
  let s1_4 := (SMask.node [SMask.empty, s1_2])
  let s1_5 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf, SMask.leaf])
  let s1_6 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s1_5])
  let s1_7 := (SMask.node [SMask.empty, SMask.empty, s1_6, (SMask.node [SMask.empty, SMask.empty, s1_5, SMask.empty, s1_1])])
  let s1_8 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s1_9 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.leaf, SMask.empty, SMask.leaf])
  let s1_10 := (SMask.node [s1_5, SMask.empty, SMask.empty, s1_8, s1_9])
  let s1_11 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s1_12 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s1_11])
  let s1_13 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s1_14 := (SMask.node [s1_11, SMask.empty, s1_9, SMask.empty, SMask.empty, s1_13])
  let s1_15 := (SMask.node [SMask.empty, SMask.empty, (SMask.node [s1_6, SMask.empty, SMask.empty, s1_10]), (SMask.node [s1_12, SMask.empty, s1_10, SMask.empty, s1_14])])
  let s1_16 := (SMask.node [SMask.empty, SMask.empty, s1_5, SMask.empty, s1_11])
  let s1_17 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s1_8, s1_9])
  let s1_18 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s1_19 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s1_18])
  let s1_20 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s1_21 := (SMask.node [s1_18, s1_13, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s1_20])
  let s1_22 := (SMask.node [SMask.empty, (SMask.node [s1_12, SMask.empty, s1_17, SMask.empty, s1_14]), SMask.empty, SMask.empty, (SMask.node [s1_19, s1_14, SMask.empty, SMask.empty, SMask.empty, s1_21])])
  let s1_23 := (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s1_7]), (SMask.node [SMask.empty, s1_7, SMask.empty, s1_4])]), (SMask.node [SMask.empty, SMask.empty, s1_15]), (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s1_6, s1_16]), SMask.empty, (SMask.node [SMask.empty, s1_16, SMask.empty, SMask.empty, (SMask.node [SMask.empty, s1_11])])]), s1_15, SMask.empty, s1_22])])
  let s1_24 := (SMask.node [SMask.empty, SMask.empty, s1_9, SMask.empty, SMask.empty, s1_13])
  let s1_25 := (SMask.node [SMask.empty, SMask.empty, s1_17, SMask.empty, s1_24])
  let s1_26 := (SMask.node [SMask.empty, s1_13, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s1_20])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s1_3]), (SMask.node [SMask.empty, s1_3, SMask.empty, s1_4])])]), s1_23]), (SMask.node [s1_23, SMask.empty, (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s1_17]), s1_25]), SMask.empty, s1_22]), SMask.empty, SMask.empty, (SMask.node [(SMask.node [SMask.empty, s1_25, SMask.empty, SMask.empty, (SMask.node [SMask.empty, s1_24, SMask.empty, SMask.empty, SMask.empty, s1_26])]), SMask.empty, SMask.empty, SMask.empty, (SMask.node [(SMask.node [s1_19, s1_24, SMask.empty, SMask.empty, SMask.empty, s1_21]), SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [s1_26, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [(SMask.node [SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf]), SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.leaf])])])])])])])])])

def k4N12_0_m2 : SMask :=
  let s2_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s2_1 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s2_0])])])
  let s2_2 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s2_3 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s2_2, s2_0])
  let s2_4 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s2_3])
  let s2_5 := (SMask.node [SMask.empty, SMask.empty, s2_4, (SMask.node [SMask.empty, SMask.empty, s2_3])])
  let s2_6 := (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s2_5]), (SMask.node [SMask.empty, s2_5])])
  let s2_7 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf, SMask.empty, SMask.leaf])
  let s2_8 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s2_7])
  let s2_9 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf, SMask.leaf])
  let s2_10 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s2_11 := (SMask.node [s2_7, SMask.empty, SMask.empty, s2_9, SMask.empty, s2_10])
  let s2_12 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s2_9])
  let s2_13 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s2_14 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s2_13])
  let s2_15 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s2_16 := (SMask.node [s2_13, SMask.empty, s2_10, SMask.empty, SMask.empty, SMask.empty, s2_15])
  let s2_17 := (SMask.node [SMask.empty, SMask.empty, (SMask.node [s2_8, SMask.empty, SMask.empty, s2_12, s2_11]), SMask.empty, (SMask.node [s2_14, SMask.empty, s2_11, SMask.empty, SMask.empty, s2_16])])
  let s2_18 := (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [s2_8, SMask.empty, SMask.empty, (SMask.node [s2_2, SMask.empty, SMask.empty, SMask.empty, s2_9]), s2_11])]), s2_17])])
  let s2_19 := (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s2_2, s2_7]), SMask.empty, (SMask.node [SMask.empty, SMask.empty, s2_7])])
  let s2_20 := (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s2_4, s2_19]), SMask.empty, (SMask.node [SMask.empty, s2_19, SMask.empty, SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s2_0])])])])
  let s2_21 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s2_9, SMask.empty, s2_10])
  let s2_22 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s2_12, s2_21])
  let s2_23 := (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s2_22]), s2_17])
  let s2_24 := (SMask.node [SMask.empty, SMask.empty, s2_10, SMask.empty, SMask.empty, SMask.empty, s2_15])
  let s2_25 := (SMask.node [SMask.empty, SMask.empty, s2_21, SMask.empty, SMask.empty, s2_24])
  let s2_26 := (SMask.node [SMask.empty, SMask.empty, s2_22, SMask.empty, s2_25])
  let s2_27 := (SMask.node [SMask.empty, s2_24])
  let s2_28 := (SMask.node [s2_14, SMask.empty, s2_21, SMask.empty, SMask.empty, s2_16])
  let s2_29 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s2_30 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s2_31 := (SMask.node [SMask.empty, SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s2_32 := (SMask.node [SMask.empty, SMask.leaf])
  let s2_33 := (SMask.node [SMask.empty, s2_24, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, s2_31, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s2_32])])
  let s2_34 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s2_32])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s2_1]), (SMask.node [SMask.empty, s2_1])])]), (SMask.node [s2_6, s2_18, (SMask.node [s2_20, s2_23, SMask.empty, (SMask.node [SMask.empty, s2_26, SMask.empty, SMask.empty, (SMask.node [SMask.empty, (SMask.node [s2_14, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s2_10]), SMask.empty, SMask.empty, s2_16]), SMask.empty, SMask.empty, SMask.empty, s2_27])])])])]), (SMask.node [(SMask.node [s2_6, s2_18, (SMask.node [s2_20, s2_23, SMask.empty, (SMask.node [SMask.empty, s2_26, SMask.empty, SMask.empty, (SMask.node [SMask.empty, s2_28, SMask.empty, SMask.empty, SMask.empty, s2_27])])])]), SMask.empty, (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s2_12, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s2_29, SMask.empty, s2_30])])]), (SMask.node [SMask.empty, SMask.empty, s2_22, SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf]), SMask.empty, s2_10]), SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, s2_30, SMask.empty, SMask.empty, SMask.empty, s2_31])])])]), SMask.empty, (SMask.node [SMask.empty, s2_26, SMask.empty, SMask.empty, (SMask.node [SMask.empty, s2_28, SMask.empty, SMask.empty, SMask.empty, s2_33])])]), SMask.empty, SMask.empty, (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s2_29]), (SMask.node [SMask.empty, SMask.empty, SMask.empty, s2_9, SMask.empty, s2_30])]), SMask.empty, (SMask.node [SMask.empty, SMask.empty, s2_21, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, s2_10, SMask.empty, SMask.empty, SMask.empty, s2_31])])]), SMask.empty, SMask.empty, (SMask.node [SMask.empty, s2_25, SMask.empty, SMask.empty, SMask.empty, s2_33])]), SMask.empty, SMask.empty, SMask.empty, (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s2_29, SMask.empty, s2_10]), SMask.empty, SMask.empty, s2_24]), SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, s2_24, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s2_34])]), SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [s2_34])])])])])])])])

def k4N12_0_m3 : SMask :=
  let s3_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s3_1 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_0])
  let s3_2 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_1])])
  let s3_3 := (SMask.node [SMask.empty, SMask.empty, s3_2])
  let s3_4 := (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s3_3]), (SMask.node [SMask.empty, s3_3])])
  let s3_5 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf, SMask.leaf])
  let s3_6 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s3_7 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf, SMask.empty, SMask.leaf])
  let s3_8 := (SMask.node [s3_5, SMask.empty, SMask.empty, SMask.empty, s3_6, s3_7])
  let s3_9 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s3_10 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_9])
  let s3_11 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s3_12 := (SMask.node [s3_9, SMask.empty, SMask.empty, s3_7, SMask.empty, SMask.empty, s3_11])
  let s3_13 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_6, s3_7])
  let s3_14 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_13])
  let s3_15 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_7, SMask.empty, SMask.empty, s3_11])
  let s3_16 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_7])
  let s3_17 := (SMask.node [SMask.empty, SMask.empty, s3_15])
  let s3_18 := (SMask.node [SMask.empty, SMask.empty, (SMask.node [s3_10, SMask.empty, SMask.empty, s3_16, SMask.empty, s3_12]), SMask.empty, SMask.empty, s3_17])
  let s3_19 := (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [(SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_5]), SMask.empty, SMask.empty, SMask.empty, s3_8]), (SMask.node [s3_10, SMask.empty, SMask.empty, s3_8, SMask.empty, s3_12])])]), (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_14, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_13, SMask.empty, s3_15])]), SMask.empty, s3_18])])])
  let s3_20 := (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_1, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_5])]), SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_0])])])
  let s3_21 := (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s3_2, s3_20]), SMask.empty, (SMask.node [SMask.empty, s3_20])])
  let s3_22 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_14, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_16])])])
  let s3_23 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_7])
  let s3_24 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_13, SMask.empty, s3_23])
  let s3_25 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_6])]), s3_24])
  let s3_26 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_13])])
  let s3_27 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_11])
  let s3_28 := (SMask.node [SMask.empty, SMask.empty, s3_27])
  let s3_29 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_23])
  let s3_30 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s3_31 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_30])
  let s3_32 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s3_33 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_31, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_30, SMask.empty, SMask.empty, s3_32])])
  let s3_34 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_32])
  let s3_35 := (SMask.node [SMask.empty, SMask.empty, SMask.leaf])
  let s3_36 := (SMask.node [SMask.empty, SMask.empty, s3_34, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, s3_32, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_35])])
  let s3_37 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_31])
  let s3_38 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_16, SMask.empty, s3_15])
  let s3_39 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_35])
  let s3_40 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, s3_39])])
  (SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [s3_4, s3_19, (SMask.node [s3_21, (SMask.node [SMask.empty, SMask.empty, s3_22, (SMask.node [SMask.empty, SMask.empty, s3_25, SMask.empty, s3_18])]), SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s3_26, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_28])])])])])]), (SMask.node [(SMask.node [s3_4, s3_19, (SMask.node [s3_21, (SMask.node [SMask.empty, SMask.empty, s3_22, (SMask.node [SMask.empty, SMask.empty, s3_25, SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [s3_10, SMask.empty, SMask.empty, s3_13, SMask.empty, s3_12]), SMask.empty, SMask.empty, s3_17])])]), SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s3_25, SMask.empty, (SMask.node [SMask.empty, SMask.empty, s3_24, SMask.empty, SMask.empty, s3_17])]), SMask.empty, SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s3_29, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, s3_23])])])])])]), SMask.empty, (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_33])]), (SMask.node [SMask.empty, SMask.empty, s3_26, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_36])])]), SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_37, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_13, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.leaf])])])]), SMask.empty, (SMask.node [SMask.empty, SMask.empty, s3_38, SMask.empty, SMask.empty, s3_28])]), SMask.empty, SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s3_38, SMask.empty, SMask.empty, s3_17]), SMask.empty, SMask.empty, SMask.empty, s3_40])])]), SMask.empty, SMask.empty, (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_37, s3_33]), SMask.empty, (SMask.node [SMask.empty, SMask.empty, s3_29, SMask.empty, SMask.empty, s3_36])]), SMask.empty, SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_31, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_7, SMask.empty, SMask.empty, s3_32])]), SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, s3_15, SMask.empty, SMask.empty, SMask.empty, s3_39])]), SMask.empty, SMask.empty, SMask.empty, s3_40])]), SMask.empty, SMask.empty, SMask.empty, (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_31, SMask.empty, s3_34]), SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, s3_27, SMask.empty, SMask.empty, SMask.empty, s3_39])])])])])])])])])

def k4N12_0_m4 : SMask :=
  let s4_0 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf, SMask.leaf])
  let s4_1 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_0])
  let s4_2 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_0])
  let s4_3 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf, SMask.empty, SMask.leaf])
  let s4_4 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s4_5 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_1])])
  let s4_6 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_4])])])
  let s4_7 := (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_1, s4_2])]), (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [(SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_3]), SMask.empty, SMask.empty, SMask.empty, s4_1, (SMask.node [s4_3, SMask.empty, SMask.empty, SMask.empty, s4_0, SMask.empty, s4_4])]), SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_0, SMask.empty, s4_4])])])])]), (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_5, s4_6])])])])
  let s4_8 := (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])])])])])
  let s4_9 := (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_8]), SMask.empty, (SMask.node [SMask.empty, s4_8])])
  let s4_10 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_5])])
  let s4_11 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_2])
  let s4_12 := (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_11, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_2])])])
  let s4_13 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])])
  let s4_14 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.leaf])])
  let s4_15 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, s4_14])])])
  let s4_16 := (SMask.node [SMask.empty, SMask.empty, s4_6])
  let s4_17 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_13])
  let s4_18 := (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_17, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_14])])])])
  (SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, s4_7, (SMask.node [s4_9, (SMask.node [SMask.empty, SMask.empty, s4_10])])])]), (SMask.node [(SMask.node [SMask.empty, s4_7, (SMask.node [s4_9, (SMask.node [SMask.empty, SMask.empty, s4_10, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_12])]), SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_11])]), SMask.empty, s4_12])])])]), SMask.empty, (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_13])])])]), (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_15])]), SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_16]), SMask.empty, SMask.empty, (SMask.node [SMask.empty, s4_16])])]), SMask.empty, SMask.empty, (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_17]), (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_13, SMask.empty, SMask.empty, s4_14])])]), SMask.empty, s4_15]), SMask.empty, SMask.empty, s4_18]), SMask.empty, SMask.empty, SMask.empty, (SMask.node [s4_18])])])])])])

def k4N12Out_0 : List (List Tableau) :=
[
  [[[1, 3], [2, 6], [4, 8], [5, 9], [7, 11], [10, 12]], [[1, 3], [2, 6], [4, 7], [5, 9], [8, 11], [10, 12]]],
  [[[1, 3], [2, 4], [5, 6], [7, 9], [8, 11], [10], [12]], [[1, 2], [3, 4], [5, 6], [7, 9], [8, 11], [10], [12]]],
  [[[1, 3], [2, 4], [5, 6], [7, 9], [8, 12], [10], [11]], [[1, 2], [3, 4], [5, 6], [7, 9], [8, 12], [10], [11]]]
]

theorem k4N12_0_check :
    checkWordSYTRefine 8 k4N12_0_m0 [k4N12_0_m4, k4N12_0_m3, k4N12_0_m2, k4N12_0_m1] ((k4N12Cand.drop 0).take 55) k4N12Out_0 = true := by
  decide +kernel

theorem k4N12_0_refines :
    ClassRefines 4 12 ((k4N12Cand.drop 0).take 55) k4N12Out_0 :=
  classRefines_of_checkWordSYT 8 k4N12_0_m0 k4N12_0_m4 [k4N12_0_m3, k4N12_0_m2, k4N12_0_m1] k4N12_0_check

end SytHookConjectureRefutation.MaxLean
