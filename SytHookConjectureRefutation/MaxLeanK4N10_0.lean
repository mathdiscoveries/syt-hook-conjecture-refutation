/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache-2.0 license.
Authors: Tyler B. Hughes
-/
module

public import SytHookConjectureRefutation.MaxLeanK4Data
public import SytHookConjectureRefutation.MaxLeanSYTWord
import SytHookConjectureRefutation.MaxLeanK4N9_3 -- build-order serialization to cap CI peak RSS

@[expose] public section

namespace SytHookConjectureRefutation.MaxLean

open SytHookConjectureRefutation

def k4N10_0_m0 : SMask :=
  let s0_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf])
  let s0_1 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s0_2 := (SMask.node [s0_0, s0_0, s0_1])
  let s0_3 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.leaf])
  let s0_4 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s0_5 := (SMask.node [s0_1, s0_3, SMask.empty, s0_4])
  let s0_6 := (SMask.node [s0_2, (SMask.node [s0_0, SMask.empty, s0_3]), s0_5])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, s0_0]), s0_2]), s0_6]), (SMask.node [s0_6, SMask.empty, (SMask.node [s0_5, SMask.empty, SMask.empty, (SMask.node [s0_4, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])])])])])])

def k4N10_0_m1 : SMask :=
  let s1_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s1_1 := (SMask.node [SMask.empty, SMask.empty, s1_0])
  let s1_2 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf])
  let s1_3 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.leaf])
  let s1_4 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s1_5 := (SMask.node [s1_0, s1_3, SMask.empty, s1_4])
  let s1_6 := (SMask.node [s1_1, (SMask.node [(SMask.node [SMask.leaf, SMask.leaf, SMask.leaf]), s1_2, s1_3]), s1_5])
  let s1_7 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s1_8 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.empty, SMask.leaf])
  let s1_9 := (SMask.node [s1_3, SMask.empty, s1_7, s1_8])
  let s1_10 := (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.leaf]), s1_3]), SMask.empty, s1_9])
  let s1_11 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s1_12 := (SMask.node [s1_4, s1_8, SMask.empty, SMask.empty, s1_11])
  let s1_13 := (SMask.node [s1_0, (SMask.node [SMask.empty, SMask.leaf, SMask.leaf, SMask.leaf]), SMask.empty, s1_4])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, s1_1]), s1_6]), (SMask.node [s1_6, s1_10, (SMask.node [s1_5, s1_9, SMask.empty, s1_12])])]), (SMask.node [(SMask.node [(SMask.node [s1_1, (SMask.node [SMask.empty, s1_2, s1_3]), s1_5]), s1_10, (SMask.node [s1_13, s1_9, SMask.empty, s1_12])]), SMask.empty, (SMask.node [(SMask.node [s1_13, (SMask.node [SMask.empty, SMask.empty, s1_7, s1_8]), SMask.empty, s1_12]), SMask.empty, SMask.empty, (SMask.node [s1_12, SMask.empty, SMask.empty, SMask.empty, (SMask.node [s1_11, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])])])])])])])

def k4N10_0_m2 : SMask :=
  let s2_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s2_1 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s2_0])
  let s2_2 := (SMask.node [SMask.empty, SMask.empty, s2_1])
  let s2_3 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.leaf])
  let s2_4 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.leaf])
  let s2_5 := (SMask.node [SMask.empty, SMask.empty, s2_4])
  let s2_6 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s2_7 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s2_8 := (SMask.node [s2_3, s2_4, s2_6, s2_7])
  let s2_9 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s2_10 := (SMask.node [s2_0, s2_7, SMask.empty, SMask.empty, s2_9])
  let s2_11 := (SMask.node [s2_2, (SMask.node [(SMask.node [SMask.empty, SMask.empty, s2_3]), s2_5, s2_8]), (SMask.node [s2_1, s2_8, SMask.empty, s2_10])])
  let s2_12 := (SMask.node [SMask.empty, SMask.empty, SMask.leaf, SMask.leaf])
  let s2_13 := (SMask.node [SMask.empty, s2_12, (SMask.node [SMask.empty, SMask.leaf, SMask.empty, SMask.leaf]), s2_7])
  let s2_14 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.leaf, SMask.leaf])
  let s2_15 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s2_16 := (SMask.node [s2_7, SMask.empty, s2_14, SMask.empty, s2_15])
  let s2_17 := (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s2_12]), (SMask.node [SMask.empty, SMask.empty, SMask.empty, s2_7])]), SMask.empty, (SMask.node [s2_13, SMask.empty, (SMask.node [s2_6, SMask.empty, SMask.empty, s2_14]), s2_16])])
  let s2_18 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s2_14])
  let s2_19 := (SMask.node [s2_13, SMask.empty, s2_18, s2_16])
  let s2_20 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s2_21 := (SMask.node [s2_9, s2_15, SMask.empty, SMask.empty, SMask.empty, s2_20])
  let s2_22 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s2_23 := (SMask.node [s2_0, SMask.empty, SMask.empty, SMask.empty, s2_9])
  let s2_24 := (SMask.node [s2_1, (SMask.node [SMask.empty, SMask.empty, s2_22, (SMask.node [SMask.empty, SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])]), SMask.empty, s2_23])
  let s2_25 := (SMask.node [SMask.empty, SMask.empty, s2_14, SMask.empty, s2_15])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, s2_11]), (SMask.node [s2_11, s2_17, (SMask.node [(SMask.node [s2_1, (SMask.node [SMask.empty, SMask.empty, s2_6, s2_7]), SMask.empty, s2_10]), s2_19, SMask.empty, (SMask.node [s2_10, s2_16, SMask.empty, SMask.empty, s2_21])])])]), (SMask.node [(SMask.node [(SMask.node [s2_2, (SMask.node [SMask.empty, s2_5, (SMask.node [SMask.empty, s2_4, s2_22, s2_7])]), (SMask.node [s2_1, (SMask.node [SMask.empty, s2_4, SMask.empty, s2_7]), SMask.empty, s2_10])]), s2_17, (SMask.node [s2_24, s2_19, SMask.empty, (SMask.node [s2_23, s2_16, SMask.empty, SMask.empty, s2_21])])]), SMask.empty, (SMask.node [(SMask.node [s2_24, (SMask.node [SMask.empty, SMask.empty, s2_18, s2_25]), SMask.empty, (SMask.node [s2_23, s2_25, SMask.empty, SMask.empty, s2_21])]), SMask.empty, SMask.empty, (SMask.node [(SMask.node [(SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s2_9]), s2_25, SMask.empty, SMask.empty, s2_21]), SMask.empty, SMask.empty, SMask.empty, (SMask.node [s2_21, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [s2_20, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])])])])])])])])

def k4N10_0_m3 : SMask :=
  let s3_0 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf])
  let s3_1 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_0])
  let s3_2 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.empty, SMask.leaf])
  let s3_3 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_2])
  let s3_4 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf, SMask.leaf])
  let s3_5 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_4])
  let s3_6 := (SMask.node [SMask.empty, SMask.empty, SMask.leaf])
  let s3_7 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s3_8 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_7])
  let s3_9 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_8])
  let s3_10 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s3_11 := (SMask.node [s3_0, s3_2, s3_4, SMask.empty, s3_10])
  let s3_12 := (SMask.node [s3_1, s3_3, s3_5, s3_11])
  let s3_13 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_10])
  let s3_14 := (SMask.node [SMask.empty, SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s3_15 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s3_16 := (SMask.node [s3_7, s3_10, SMask.empty, SMask.empty, SMask.empty, s3_15])
  let s3_17 := (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.leaf, SMask.empty, SMask.leaf])]), (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])]), s3_13])
  let s3_18 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s3_19 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.leaf, SMask.empty, SMask.leaf])
  let s3_20 := (SMask.node [s3_4, SMask.empty, SMask.empty, s3_18, s3_19])
  let s3_21 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s3_22 := (SMask.node [s3_10, SMask.empty, s3_19, SMask.empty, SMask.empty, s3_21])
  let s3_23 := (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_6])]), (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.leaf])])])]), SMask.empty, (SMask.node [s3_17, SMask.empty, (SMask.node [s3_5, SMask.empty, SMask.empty, s3_20]), (SMask.node [s3_13, SMask.empty, s3_20, SMask.empty, s3_22])])])
  let s3_24 := (SMask.node [SMask.empty, SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s3_25 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_18, s3_19])
  let s3_26 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_25])
  let s3_27 := (SMask.node [s3_13, SMask.empty, s3_25, SMask.empty, s3_22])
  let s3_28 := (SMask.node [s3_17, SMask.empty, s3_26, s3_27])
  let s3_29 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_15])
  let s3_30 := (SMask.node [SMask.empty, SMask.empty, s3_19, SMask.empty, SMask.empty, s3_21])
  let s3_31 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s3_32 := (SMask.node [s3_15, s3_21, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_31])
  let s3_33 := (SMask.node [s3_29, s3_30, SMask.empty, SMask.empty, SMask.empty, s3_32])
  let s3_34 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s3_35 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s3_34])
  let s3_36 := (SMask.node [SMask.empty, s3_2, SMask.empty, SMask.empty, s3_10])
  let s3_37 := (SMask.node [SMask.empty, SMask.empty, s3_35, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_24])])
  let s3_38 := (SMask.node [s3_7, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_15])
  let s3_39 := (SMask.node [s3_8, SMask.empty, SMask.empty, SMask.empty, s3_38])
  let s3_40 := (SMask.node [SMask.empty, SMask.empty, s3_25, SMask.empty, s3_30])
  (SMask.node [(SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [s3_1, s3_3, s3_5, (SMask.node [s3_0, s3_2, s3_4, SMask.empty, s3_6])])]), (SMask.node [s3_9, s3_12, SMask.empty, (SMask.node [s3_8, s3_13])])])]), (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [s3_1, s3_3, s3_5, (SMask.node [s3_0, s3_2, s3_4, SMask.empty, s3_14])])]), (SMask.node [s3_9, s3_12, SMask.empty, (SMask.node [s3_8, s3_11, SMask.empty, SMask.empty, s3_16])])]), s3_23, (SMask.node [(SMask.node [s3_9, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.leaf, SMask.leaf])]), (SMask.node [SMask.empty, SMask.empty, s3_4, SMask.empty, s3_24])]), SMask.empty, (SMask.node [s3_8, (SMask.node [SMask.empty, SMask.empty, s3_4, SMask.empty, s3_14]), SMask.empty, SMask.empty, s3_16])]), s3_28, SMask.empty, (SMask.node [(SMask.node [s3_8, (SMask.node [SMask.empty, SMask.empty, s3_4, SMask.empty, s3_10]), SMask.empty, SMask.empty, s3_16]), s3_27, SMask.empty, SMask.empty, s3_33])])])]), (SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, s3_3, s3_35, (SMask.node [SMask.empty, s3_2, s3_34, SMask.empty, s3_14])])]), (SMask.node [s3_9, (SMask.node [SMask.empty, s3_3, SMask.empty, s3_36]), SMask.empty, (SMask.node [s3_8, s3_36, SMask.empty, SMask.empty, s3_16])])]), s3_23, (SMask.node [(SMask.node [s3_9, s3_37, SMask.empty, s3_39]), s3_28, SMask.empty, (SMask.node [s3_39, s3_27, SMask.empty, SMask.empty, (SMask.node [s3_38, s3_22, SMask.empty, SMask.empty, SMask.empty, s3_32])])])]), SMask.empty, (SMask.node [(SMask.node [(SMask.node [SMask.empty, s3_37, SMask.empty, s3_39]), (SMask.node [SMask.empty, SMask.empty, s3_26, s3_40]), SMask.empty, (SMask.node [s3_39, s3_40, SMask.empty, SMask.empty, (SMask.node [s3_38, s3_30, SMask.empty, SMask.empty, SMask.empty, s3_32])])]), SMask.empty, SMask.empty, (SMask.node [(SMask.node [(SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_29]), s3_40, SMask.empty, SMask.empty, s3_33]), SMask.empty, SMask.empty, SMask.empty, (SMask.node [s3_33, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [(SMask.node [SMask.empty, s3_21, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s3_31]), SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [s3_31, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])])])])])])])])])

def k4N10_0_m4 : SMask :=
  let s4_0 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])])
  let s4_1 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_0])
  let s4_2 := (SMask.node [SMask.empty, SMask.empty, s4_0])
  let s4_3 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s4_4 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_3])
  let s4_5 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s4_6 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_5])
  let s4_7 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.leaf, SMask.empty, SMask.leaf])
  let s4_8 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_7])
  let s4_9 := (SMask.node [SMask.empty, SMask.empty, SMask.leaf])
  let s4_10 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s4_11 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_10])
  let s4_12 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_11])
  let s4_13 := (SMask.node [SMask.leaf, SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s4_14 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_13])
  let s4_15 := (SMask.node [s4_11, s4_14])
  let s4_16 := (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_9])]), (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.leaf])])])])
  let s4_17 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.leaf, SMask.leaf])
  let s4_18 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_17])
  let s4_19 := (SMask.node [SMask.leaf, SMask.empty, SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])
  let s4_20 := (SMask.node [s4_8, SMask.empty, SMask.empty, s4_18, (SMask.node [s4_7, SMask.empty, SMask.empty, s4_17, SMask.empty, s4_19])])
  let s4_21 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_17, SMask.empty, s4_19])
  let s4_22 := (SMask.node [SMask.empty, SMask.empty, (SMask.node [s4_16, SMask.empty, (SMask.node [(SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_8]), SMask.empty, SMask.empty, s4_20]), (SMask.node [SMask.empty, SMask.empty, s4_20, SMask.empty, (SMask.node [SMask.empty, SMask.empty, s4_21])])])])
  let s4_23 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.leaf, SMask.empty, SMask.leaf])
  let s4_24 := (SMask.node [SMask.empty, SMask.empty, s4_23, SMask.empty, SMask.empty, s4_9])
  let s4_25 := (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_23]), SMask.empty, s4_24])
  let s4_26 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_18, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_17])])])
  let s4_27 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_18, s4_21])
  let s4_28 := (SMask.node [SMask.empty, SMask.empty, s4_7, SMask.empty, SMask.empty, s4_9])
  let s4_29 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s4_30 := (SMask.node [SMask.leaf, SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  let s4_31 := (SMask.node [s4_14, SMask.empty, s4_21, SMask.empty, SMask.empty, (SMask.node [s4_13, SMask.empty, s4_19, SMask.empty, SMask.empty, SMask.empty, s4_30])])
  let s4_32 := (SMask.node [SMask.empty, SMask.empty, s4_27, SMask.empty, s4_31])
  let s4_33 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_29])
  let s4_34 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_33])
  let s4_35 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_30])
  let s4_36 := (SMask.node [SMask.empty, SMask.empty, s4_21, SMask.empty, SMask.empty, s4_35])
  let s4_37 := (SMask.node [SMask.empty, SMask.empty, s4_1, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_9])])])
  let s4_38 := (SMask.node [s4_11, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [s4_10])])
  let s4_39 := (SMask.node [s4_11, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [s4_10, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_29])])
  let s4_40 := (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_39])
  let s4_41 := (SMask.node [SMask.empty, SMask.empty, s4_19, SMask.empty, SMask.empty, SMask.empty, s4_30])
  let s4_42 := (SMask.node [SMask.empty, SMask.empty, s4_21, SMask.empty, SMask.empty, s4_41])
  let s4_43 := (SMask.node [SMask.empty, SMask.empty, s4_27, SMask.empty, s4_42])
  let s4_44 := (SMask.node [SMask.leaf, SMask.leaf, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.leaf])
  (SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, s4_1, s4_2])]), (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [s4_4, s4_6, s4_8, SMask.empty, (SMask.node [s4_3, s4_5, s4_7, SMask.empty, SMask.empty, s4_9])])]), SMask.empty, (SMask.node [s4_12, (SMask.node [s4_4, s4_6, s4_8, SMask.empty, (SMask.node [s4_3, s4_5, s4_7, SMask.empty, SMask.empty, s4_13])]), SMask.empty, SMask.empty, s4_15])])]), s4_22, (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s4_1, s4_25]), SMask.empty, (SMask.node [s4_12, s4_25, SMask.empty, SMask.empty, (SMask.node [s4_11, s4_24, SMask.empty, SMask.empty, SMask.empty, (SMask.node [s4_10, s4_13])])])]), (SMask.node [s4_16, SMask.empty, s4_26, (SMask.node [SMask.empty, SMask.empty, s4_27, SMask.empty, (SMask.node [s4_14, SMask.empty, s4_21, SMask.empty, SMask.empty, (SMask.node [s4_13, SMask.empty, s4_19])])])]), SMask.empty, (SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, s4_0, SMask.empty, s4_28]), SMask.empty, SMask.empty, (SMask.node [s4_11, s4_28, SMask.empty, SMask.empty, SMask.empty, (SMask.node [s4_10, s4_13, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_29])])]), s4_32, SMask.empty, SMask.empty, (SMask.node [s4_34, s4_36])])])])]), (SMask.node [(SMask.node [(SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_2])]), (SMask.node [SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, s4_6, SMask.empty, SMask.empty, (SMask.node [SMask.empty, s4_5])])]), SMask.empty, (SMask.node [s4_12, (SMask.node [SMask.empty, s4_6, SMask.empty, SMask.empty, (SMask.node [SMask.empty, s4_5, SMask.empty, SMask.empty, SMask.empty, s4_13])]), SMask.empty, SMask.empty, s4_15])])]), s4_22, (SMask.node [(SMask.node [SMask.empty, s4_37, SMask.empty, (SMask.node [s4_12, SMask.empty, SMask.empty, SMask.empty, s4_38])]), (SMask.node [s4_16, SMask.empty, s4_26, (SMask.node [SMask.empty, SMask.empty, s4_27, SMask.empty, (SMask.node [SMask.empty, SMask.empty, s4_21, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, s4_19])])])]), SMask.empty, (SMask.node [s4_40, s4_32, SMask.empty, SMask.empty, (SMask.node [s4_39, s4_31, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, s4_35])])])])]), SMask.empty, (SMask.node [(SMask.node [(SMask.node [SMask.empty, s4_37]), (SMask.node [SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_18, (SMask.node [SMask.empty, SMask.empty, SMask.empty, s4_17, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.leaf, SMask.empty, SMask.empty, SMask.leaf])])])]), (SMask.node [SMask.empty, SMask.empty, s4_27, SMask.empty, (SMask.node [SMask.empty, SMask.empty, s4_21, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, s4_19, SMask.empty, SMask.empty, SMask.empty, s4_9])])])]), SMask.empty, (SMask.node [s4_40, s4_43, SMask.empty, SMask.empty, (SMask.node [s4_38, s4_42, SMask.empty, SMask.empty, SMask.empty, (SMask.node [s4_33, s4_41, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [s4_29, s4_30])])])])]), SMask.empty, SMask.empty, (SMask.node [(SMask.node [SMask.empty, s4_43, SMask.empty, SMask.empty, (SMask.node [s4_34, s4_42, SMask.empty, SMask.empty, SMask.empty, (SMask.node [s4_33, s4_41, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [s4_29, s4_30, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_44])])])]), SMask.empty, SMask.empty, SMask.empty, (SMask.node [(SMask.node [SMask.empty, s4_36, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, (SMask.node [SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, SMask.empty, s4_44])])])])])])])])])

def k4N10Out_0 : List (List Tableau) :=
[
  [[[1, 3, 10], [2, 4], [5, 6], [7, 9], [8]], [[1, 2, 10], [3, 4], [5, 6], [7, 9], [8]]],
  [[[1, 3, 9], [2, 4], [5, 6], [7, 10], [8]], [[1, 2, 9], [3, 4], [5, 6], [7, 10], [8]]],
  [[[1, 3, 10], [2, 4], [5, 6], [7, 8], [9]], [[1, 2, 10], [3, 4], [5, 6], [7, 8], [9]]],
  [[[1, 2, 4], [3, 7], [5, 9], [6, 10], [8]], [[1, 2, 4], [3, 7], [5, 8], [6, 10], [9]]],
  [[[1, 2, 5], [3, 7], [4, 9], [6, 10], [8]], [[1, 2, 5], [3, 7], [4, 8], [6, 10], [9]], [[1, 2, 5], [3, 6], [4, 8], [7, 10], [9]]],
  [[[1, 4], [2, 6], [3, 7], [5, 9], [8, 10]], [[1, 4], [2, 5], [3, 7], [6, 9], [8, 10]], [[1, 4], [2, 5], [3, 7], [6, 8], [9, 10]], [[1, 3], [2, 6], [4, 8], [5, 9], [7, 10]], [[1, 3], [2, 6], [4, 7], [5, 9], [8, 10]], [[1, 3], [2, 6], [4, 7], [5, 8], [9, 10]], [[1, 3], [2, 5], [4, 8], [6, 9], [7, 10]], [[1, 3], [2, 5], [4, 7], [6, 9], [8, 10]], [[1, 3], [2, 5], [4, 7], [6, 8], [9, 10]], [[1, 3], [2, 5], [4, 6], [7, 9], [8, 10]], [[1, 3], [2, 5], [4, 6], [7, 8], [9, 10]], [[1, 3], [2, 4], [5, 7], [6, 9], [8, 10]], [[1, 3], [2, 4], [5, 7], [6, 8], [9, 10]], [[1, 3], [2, 4], [5, 6], [7, 9], [8, 10]], [[1, 3], [2, 4], [5, 6], [7, 8], [9, 10]], [[1, 2], [3, 6], [4, 7], [5, 9], [8, 10]], [[1, 2], [3, 5], [4, 7], [6, 9], [8, 10]], [[1, 2], [3, 5], [4, 7], [6, 8], [9, 10]], [[1, 2], [3, 5], [4, 6], [7, 9], [8, 10]], [[1, 2], [3, 5], [4, 6], [7, 8], [9, 10]], [[1, 2], [3, 4], [5, 7], [6, 9], [8, 10]], [[1, 2], [3, 4], [5, 7], [6, 8], [9, 10]], [[1, 2], [3, 4], [5, 6], [7, 9], [8, 10]], [[1, 2], [3, 4], [5, 6], [7, 8], [9, 10]]],
  [[[1, 3, 8], [2, 4], [5, 6], [7, 10], [9]], [[1, 2, 8], [3, 4], [5, 6], [7, 10], [9]]],
  [[[1, 3, 10], [2, 6], [4, 8], [5, 9], [7]], [[1, 3, 10], [2, 6], [4, 7], [5, 9], [8]]],
  [[[1, 3], [2, 4], [5, 6], [7, 8], [9], [10]], [[1, 2], [3, 4], [5, 6], [7, 8], [9], [10]]],
  [[[1, 5], [2, 6], [3, 7], [4], [8], [9], [10]], [[1, 5], [2, 6], [3, 7], [4, 8], [9], [10]]],
  [[[1, 4], [2, 6], [3, 7], [5], [8], [9], [10]], [[1, 4], [2, 6], [3, 7], [5, 8], [9], [10]]],
  [[[1, 3], [2, 4], [5, 6], [7, 10], [8], [9]], [[1, 2], [3, 4], [5, 6], [7, 10], [8], [9]]],
  [[[1, 4], [2, 5], [3, 10], [6], [7], [8], [9]], [[1, 4], [2, 5], [3, 6], [7, 10], [8], [9]]],
  [[[1, 3], [2, 8], [4], [5], [6], [7], [9], [10]], [[1, 3], [2, 7], [4], [5], [6], [8], [9], [10]]],
  [[[1, 3], [2, 5], [4, 9], [6], [7], [8], [10]], [[1, 3], [2, 5], [4, 8], [6], [7], [9], [10]]],
  [[[1, 3], [2, 4], [5, 6], [7, 9], [8], [10]], [[1, 2], [3, 4], [5, 6], [7, 9], [8], [10]]],
  [[[1, 4], [2, 5], [3, 9], [6], [7], [8], [10]], [[1, 4], [2, 5], [3, 6], [7, 9], [8], [10]]],
  [[[1, 3], [2, 7], [4, 9], [5, 10], [6], [8]], [[1, 3], [2, 7], [4, 8], [5, 10], [6], [9]]],
  [[[1, 6], [2, 7], [3, 8], [4], [5], [9], [10]], [[1, 6], [2, 7], [3, 8], [4, 9], [5], [10]]],
  [[[1, 3], [2, 7], [4, 10], [5], [6], [8], [9]], [[1, 3], [2, 6], [4, 10], [5], [7], [8], [9]], [[1, 3], [2, 4], [5, 7], [6, 10], [8], [9]], [[1, 2], [3, 4], [5, 7], [6, 10], [8], [9]]],
  [[[1, 3], [2, 7], [4, 9], [5], [6], [8], [10]], [[1, 3], [2, 6], [4, 9], [5], [7], [8], [10]], [[1, 3], [2, 6], [4, 8], [5], [7], [9], [10]], [[1, 3], [2, 4], [5, 7], [6, 9], [8], [10]], [[1, 2], [3, 4], [5, 7], [6, 9], [8], [10]]],
  [[[1, 5], [2, 7], [3, 8], [4], [6], [9], [10]], [[1, 5], [2, 7], [3, 8], [4, 9], [6], [10]]],
  [[[1, 5], [2, 6], [3, 10], [4], [7], [8], [9]], [[1, 5], [2, 6], [3, 7], [4, 10], [8], [9]]],
  [[[1, 5], [2, 6], [3, 9], [4], [7], [8], [10]], [[1, 5], [2, 6], [3, 7], [4, 9], [8], [10]]],
  [[[1, 4], [2, 7], [3, 8], [5], [6], [9], [10]], [[1, 4], [2, 7], [3, 8], [5, 9], [6], [10]]],
  [[[1, 4], [2, 7], [3, 9], [5, 10], [6], [8]], [[1, 4], [2, 7], [3, 8], [5, 10], [6], [9]], [[1, 4], [2, 6], [3, 9], [5, 10], [7], [8]], [[1, 4], [2, 6], [3, 8], [5, 10], [7], [9]]],
  [[[1, 4], [2, 6], [3, 10], [5], [7], [8], [9]], [[1, 4], [2, 6], [3, 7], [5, 10], [8], [9]]],
  [[[1, 4], [2, 6], [3, 9], [5], [7], [8], [10]], [[1, 4], [2, 6], [3, 7], [5, 9], [8], [10]]],
  [[[1, 4], [2, 7], [3, 10], [5], [6], [8], [9]], [[1, 4], [2, 7], [3, 9], [5], [6], [8], [10]], [[1, 4], [2, 5], [3, 7], [6, 10], [8], [9]], [[1, 4], [2, 5], [3, 7], [6, 9], [8], [10]], [[1, 3], [2, 6], [4, 9], [5, 10], [7], [8]], [[1, 3], [2, 6], [4, 8], [5, 10], [7], [9]], [[1, 3], [2, 6], [4, 8], [5, 9], [7], [10]], [[1, 3], [2, 6], [4, 7], [5, 10], [8], [9]], [[1, 3], [2, 6], [4, 7], [5, 9], [8], [10]], [[1, 3], [2, 5], [4, 8], [6, 10], [7], [9]], [[1, 3], [2, 5], [4, 8], [6, 9], [7], [10]], [[1, 3], [2, 5], [4, 7], [6, 10], [8], [9]], [[1, 3], [2, 5], [4, 7], [6, 9], [8], [10]], [[1, 2], [3, 5], [4, 7], [6, 10], [8], [9]], [[1, 2], [3, 5], [4, 7], [6, 9], [8], [10]]],
  [[[1, 2, 5], [3, 7], [4, 10], [6], [8], [9]], [[1, 2, 5], [3, 7], [4, 9], [6], [8], [10]]]
]

theorem k4N10_0_check :
    checkWordSYTRefine 6 k4N10_0_m0 [k4N10_0_m4, k4N10_0_m3, k4N10_0_m2, k4N10_0_m1] ((k4N10Cand.drop 0).take 162) k4N10Out_0 = true := by
  decide +kernel

theorem k4N10_0_refines :
    ClassRefines 4 10 ((k4N10Cand.drop 0).take 162) k4N10Out_0 :=
  classRefines_of_checkWordSYT 6 k4N10_0_m0 k4N10_0_m4 [k4N10_0_m3, k4N10_0_m2, k4N10_0_m1] k4N10_0_check

end SytHookConjectureRefutation.MaxLean
